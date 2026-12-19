/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Defs.Examples
import Deterrence.Recruitment

/-!
# General Technologies: Sincere Invitations, Targeting Orders, and Non-PM Boundary (`§6`, `App. C`)

Proves the general-technology characterization results of *Strategic Fairness in Criminal Networks*
(`current version/main.tex` §6 and `current version/online_appendix.tex` Apps. C.2–C.4):

- **Propositions C.2 & C.3 (`prop_sincere_and_orders`):** under $v(\varnothing) = 0$ and strictly
  positive Shapley shares, population monotonicity of the Shapley value is necessary and sufficient
  both for sincere answers to fair invitations to be obviously dominant in every starting pool and
  order, and for every Shapley plan to block every fair-division contract.
- **Appendix C.4 (`prop_non_pm_boundary`):** on the symmetric `1–4–5` technology (`nonPMProceeds`),
  the Shapley value fails population monotonicity and $P(N) = 14/3$, yet an OSP pair-then-solo
  procedure reliably implements fair division with stopping cost $R(M) = 5 > 14/3$.
-/

namespace Deterrence

open Set

/-! ## 1. Fair-Division Rule and Sequential-Invitation Helpers (`App. C.2`) -/

/-- Fair division rule paying Shapley shares when `v ∅ = 0` and all Shapley shares are positive. -/
private noncomputable def fairDivisionRule {V : Type*} [Finite V] {v : Set V → ℝ}
    (hv0 : v ∅ = 0) (hpos : HasPositiveShapleyShares v) : DivisionRule v where
  contract S hS :=
    { team := S
      pay := shapleyShare v S
      nonempty := hS
      pay_pos := fun i hi ↦ hpos S i hi
      pay_sum := shapleyShare_sum hv0 S
      pay_outside := fun i hi ↦ by simp [shapleyShare, dif_neg hi] }
  team_eq _ _ := rfl

private lemma invitationsProcedure_obviouslyDominant_of_isInv {V : Type} {v : Set V → ℝ}
    {b : DivisionRule v} {A₀ : Set V} {order : List V} {M : Procedure.{0, 0} V v}
    (hInv : IsInvitationsProcedure b A₀ order M) {i : V} {t : ℝ}
    (hOD : IsObviouslyDominant M.protocol (M.prescribed i t) t) :
    IsObviouslyDominant (invitationsProcedure b A₀ order).protocol
      (sincereInvitationStrategy b i t) t := by
  rcases M with ⟨⟨info, tree, hfd, hpr⟩, pres⟩
  rcases hInv with ⟨hinfo, htree, hpres⟩
  dsimp only at hinfo htree hpres hOD
  subst hinfo
  dsimp only at htree hpres hOD
  subst htree
  rw [← hpres i t]
  exact hOD

private lemma invitationTreeAux_play_subset {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V)
      (σ : StrategyProfile (invitationInfo V)) (c : Contract v),
      (invitationTreeAux b order fuel hist A rem).play σ = some c →
      ∃ (T : Set V) (hT : T.Nonempty), T ⊆ A ∧ c = b.contract T hT
  | 0, _, _, _, _, _, h => by simp [invitationTreeAux, GameTree.play] at h
  | _ + 1, _, A, [], _, c, h => by
    simp only [invitationTreeAux] at h
    split_ifs at h with hA
    · simp only [GameTree.play, Option.some.injEq] at h
      exact ⟨A, hA, Subset.rfl, h.symm⟩
    · simp [GameTree.play] at h
  | fuel + 1, hist, A, i :: rem, σ, c, h => by
    simp only [invitationTreeAux] at h
    by_cases hi : i ∈ A
    · rw [if_pos hi] at h
      simp only [GameTree.play] at h
      cases hb : (σ i (hist, A, i :: rem)).down with
      | true =>
        simp only [hb] at h
        exact invitationTreeAux_play_subset b order fuel (true :: hist) A rem σ c h
      | false =>
        simp only [hb] at h
        rcases invitationTreeAux_play_subset b order fuel (false :: hist) (A \ {i}) _ σ c h with
          ⟨T, hT, hTA, hEq⟩
        exact ⟨T, hT, hTA.trans sdiff_subset, hEq⟩
    · rw [if_neg hi] at h
      exact invitationTreeAux_play_subset b order fuel hist A rem σ c h

private lemma invitationTreeAux_play_all_accept {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) (σ : StrategyProfile (invitationInfo V))
    (A : Set V) (hA : A.Nonempty) :
    ∀ (L : List V) (fuel : ℕ) (hist : List Bool),
      L.length + 1 ≤ fuel →
      (∀ x ∈ L, x ∈ A ∧ ∀ I, σ x I = ULift.up true) →
      (invitationTreeAux b order fuel hist A L).play σ = some (b.contract A hA)
  | [], 0, _, hfuel, _ => by omega
  | [], _ + 1, _, _, _ => by simp [invitationTreeAux, dif_pos hA, GameTree.play]
  | x :: L, 0, _, hfuel, _ => by omega
  | x :: L, fuel + 1, hist, hfuel, hall => by
    have hx := hall x (List.mem_cons_self ..)
    simp only [invitationTreeAux, if_pos hx.1, GameTree.play]
    rw [hx.2 (hist, A, x :: L)]
    exact invitationTreeAux_play_all_accept b order σ A hA L fuel (true :: hist)
      (by simp at hfuel; omega) (fun y hy ↦ hall y (List.mem_cons_of_mem x hy))

private lemma exists_single_departure_drop {V : Type*} [Finite V] {v : Set V → ℝ}
    (hnot : ¬ IsShapleyPopMonotonic v) :
    ∃ (A : Set V) (i j : V),
      i ∈ A ∧ j ∈ A ∧ i ≠ j ∧ shapleyShare v A i < shapleyShare v (A \ {j}) i := by
  have hex : ∃ T A : Set V, T ⊆ A ∧ ∃ i ∈ T, shapleyShare v A i < shapleyShare v T i := by
    by_contra hall
    push Not at hall
    exact hnot hall
  suffices h : ∀ n : ℕ, ∀ T A : Set V, T ⊆ A → (A \ T).ncard = n →
      ∀ i ∈ T, shapleyShare v A i < shapleyShare v T i →
      ∃ (B : Set V) (u w : V),
        u ∈ B ∧ w ∈ B ∧ u ≠ w ∧ shapleyShare v B u < shapleyShare v (B \ {w}) u by
    rcases hex with ⟨T, A, hTA, i, hiT, hlt⟩
    exact h (A \ T).ncard T A hTA rfl i hiT hlt
  intro n
  induction n with
  | zero =>
    intro T A hTA hcard i hiT hlt
    have hempty : A \ T = ∅ := (ncard_eq_zero (toFinite (A \ T))).mp hcard
    have hEq : T = A := Subset.antisymm hTA fun x hxA ↦ by
      by_contra hxT
      have : x ∈ A \ T := ⟨hxA, hxT⟩
      rw [hempty] at this
      exact notMem_empty x this
    subst hEq
    exact False.elim (lt_irrefl _ hlt)
  | succ k ih =>
    intro T A hTA hcard i hiT hlt
    have hne : (A \ T).Nonempty := (ncard_pos (toFinite (A \ T))).mp (by omega)
    rcases hne with ⟨j, hjA, hjT⟩
    have hiA : i ∈ A := hTA hiT
    have hij : i ≠ j := fun hEq ↦ hjT (hEq ▸ hiT)
    by_cases hdrop : shapleyShare v A i < shapleyShare v (A \ {j}) i
    · exact ⟨A, i, j, hiA, hjA, hij, hdrop⟩
    · have hTA' : T ⊆ A \ {j} := fun x hxT ↦ ⟨hTA hxT, fun hEq ↦ hjT (hEq ▸ hxT)⟩
      have hsdiff : (A \ {j}) \ T = (A \ T) \ {j} := by
        ext x
        simp only [mem_sdiff, mem_singleton_iff]
        tauto
      have hcard' : ((A \ {j}) \ T).ncard = k := by
        rw [hsdiff]
        have h1 : ((A \ T) \ {j}).ncard + 1 = (A \ T).ncard :=
          ncard_sdiff_singleton_add_one ⟨hjA, hjT⟩
        omega
      exact ih T (A \ {j}) hTA' hcard' i hiT (lt_of_le_of_lt (not_lt.mp hdrop) hlt)

private lemma not_obviouslyDominant_of_root_gt {V : Type*} [Finite V] {v : Set V → ℝ}
    {P : Protocol V v} {i : V} {I : P.info.InfoSet i}
    {next : P.info.Act I → GameTree P.info (Option (Contract v))}
    (hroot : P.tree = .node I next) {σ₁ σ₂ : StrategyProfile P.info} {t : ℝ}
    (hne : σ₁ i I ≠ σ₂ i I)
    (hlt : memberPayoff (P.tree.play σ₁) i t < memberPayoff (P.tree.play σ₂) i t) :
    ¬ IsObviouslyDominant P (σ₁ i) t := by
  intro hOD
  have hpr : (GameTree.node I next).PerfectRecall := hroot ▸ P.perfect_recall
  have hdep' : IsEarliestDeparture (.node I next) (σ₁ i) (σ₂ i) I :=
    isEarliestDeparture_of_followedBy hpr (.nil (.node I next)) trivial trivial hne
  have hdep : IsEarliestDeparture P.tree (σ₁ i) (σ₂ i) I := hroot.symm ▸ hdep'
  have hp : Nonempty (TreePath P.tree (.node I next)) := hroot.symm ▸ ⟨.nil (.node I next)⟩
  have hle := (isObviouslyDominant_iff_forall P (σ₁ i) t).mp hOD (σ₂ i) I hdep
    next next hp hp σ₁ σ₂ rfl rfl
  rw [← hroot] at hle
  exact hlt.not_ge hle

/-! ## 2. Propositions C.2 & C.3 (`prop_sincere_and_orders`) -/

private lemma prop_sincere_iff {V : Type} [Finite V] (v : Set V → ℝ)
    (hv0 : v ∅ = 0) (hpos : HasPositiveShapleyShares v) :
    (∃ b : DivisionRule v, IsFairDivisionRule v b ∧
        ∀ (A₀ : Set V) (order : List V), IsOrderOf A₀ order →
          ∃ M : Procedure.{0, 0} V v,
            IsInvitationsProcedure b A₀ order M ∧
            ∀ (i : V) (t : ℝ), 0 ≤ t →
              IsObviouslyDominant M.protocol (M.prescribed i t) t) ↔
      IsShapleyPopMonotonic v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb_fair, hall⟩
    classical
    by_contra hnot_pm
    rcases exists_single_departure_drop hnot_pm with ⟨A, i, j, hiA, hjA, hij, hdrop⟩
    let rest : List V := (toFinite (A \ {i, j})).toFinset.toList
    have hrest_mem : ∀ x : V, x ∈ rest ↔ x ∈ A \ {i, j} := fun x ↦ by
      simp [rest]
    have hrest_nodup : rest.Nodup := (toFinite (A \ {i, j})).toFinset.nodup_toList
    let order : List V := i :: j :: rest
    have horder : IsOrderOf A order := by
      refine ⟨?_, fun x ↦ ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrest_nodup⟩⟩
        · simp only [List.mem_cons, not_or, hrest_mem]
          exact ⟨hij, fun h ↦ h.2 (Or.inl rfl)⟩
        · rw [hrest_mem]
          exact fun h ↦ h.2 (Or.inr rfl)
      · simp only [order, List.mem_cons, hrest_mem, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        refine ⟨?_, fun hxA ↦ ?_⟩
        · rintro (rfl | rfl | ⟨hxA, -⟩)
          · exact hiA
          · exact hjA
          · exact hxA
        · by_cases hxi : x = i
          · exact Or.inl hxi
          · by_cases hxj : x = j
            · exact Or.inr (Or.inl hxj)
            · exact Or.inr (Or.inr ⟨hxA, by tauto⟩)
    rcases hall A order horder with ⟨M, hInv, hOD_M⟩
    let t : ℝ := (shapleyShare v A i + shapleyShare v (A \ {j}) i) / 2
    have ht_nonneg : 0 ≤ t := by
      have hposA := hpos A i hiA
      dsimp only [t]
      linarith
    have ht_gt : shapleyShare v A i < t := by dsimp only [t]; linarith
    have ht_lt : t < shapleyShare v (A \ {j}) i := by dsimp only [t]; linarith
    have hOD := invitationsProcedure_obviouslyDominant_of_isInv hInv (hOD_M i t ht_nonneg)
    have hfiltA : order.filter (· ∈ A) = i :: j :: rest := by
      rw [List.filter_eq_self]
      intro x hx
      simp [(horder.2 x).mp hx]
    have hfiltAj : order.filter (· ∈ A \ {j}) = i :: rest := by
      simp only [order, List.filter_cons, decide_eq_true_eq]
      rw [if_pos ⟨hiA, hij⟩, if_neg (fun h ↦ h.2 rfl)]
      congr 1
      rw [List.filter_eq_self]
      intro x hx
      have hx' : x ∈ A \ {i, j} := (hrest_mem x).mp hx
      simp [hx'.1, show x ≠ j from fun hEq ↦ hx'.2 (Or.inr hEq)]
    let f₂ : ℕ := invitationFuel order - 2
    have hfuel_eq : invitationFuel order = f₂ + 2 := by
      have hlen : order.length = rest.length + 2 := by simp [order]
      have hge : 2 ≤ invitationFuel order := by
        rw [invitationFuel, hlen]
        nlinarith
      omega
    have hroot : (invitationsProcedure b A order).protocol.tree =
        .node (i := i) ([], A, i :: j :: rest) (fun accept ↦
          match accept.down with
          | true => invitationTreeAux b order (f₂ + 1) [true] A (j :: rest)
          | false =>
            invitationTreeAux b order (f₂ + 1) [false] (A \ {i}) (order.filter (· ∈ A \ {i}))) := by
      change invitationTree b A order = _
      rw [invitationTree, hfiltA, hfuel_eq]
      simp only [invitationTreeAux, if_pos hiA]
      rfl
    let σ₁ : StrategyProfile (invitationInfo V) := fun k ↦
      if h : k = i then h ▸ sincereInvitationStrategy b i t else fun _ ↦ ULift.up false
    let σ₂ : StrategyProfile (invitationInfo V) := fun k ↦
      if k = j then fun _ ↦ ULift.up false else fun _ ↦ ULift.up true
    have hσ₁i : σ₁ i = sincereInvitationStrategy b i t := by simp [σ₁]
    have hA_ne : A.Nonempty := ⟨i, hiA⟩
    have hAj_ne : (A \ {j}).Nonempty := ⟨i, hiA, hij⟩
    have hact₁ : σ₁ i ([], A, i :: j :: rest) = ULift.up false := by
      rw [hσ₁i]
      have hnot_lt : ¬ t < b.payOf A hA_ne i := by
        rw [hb_fair A hA_ne i hiA]
        linarith
      simp [sincereInvitationStrategy, dif_pos hA_ne, hnot_lt]
      rfl
    have hact₂ : σ₂ i ([], A, i :: j :: rest) = ULift.up true := by
      simp [σ₂, hij]
      rfl
    have hact_ne : σ₁ i ([], A, i :: j :: rest) ≠ σ₂ i ([], A, i :: j :: rest) := by
      rw [hact₁, hact₂]
      intro hEq
      have := congrArg ULift.down hEq
      cases this
    have hplay₁_zero :
        memberPayoff ((invitationsProcedure b A order).protocol.tree.play σ₁) i t = 0 := by
      rw [hroot]
      simp only [GameTree.play, hact₁]
      cases ho : (invitationTreeAux b order (f₂ + 1) [false] (A \ {i})
          (order.filter (· ∈ A \ {i}))).play σ₁ with
      | none => simp [memberPayoff]
      | some c =>
        rcases invitationTreeAux_play_subset b order _ _ _ _ σ₁ c ho with ⟨T, hT, hTA', rfl⟩
        have hiT : i ∉ (b.contract T hT).team := by
          rw [b.team_eq T hT]
          intro hiT
          exact (hTA' hiT).2 rfl
        simp [memberPayoff, if_neg hiT]
    have hplay₂_eq :
        (invitationsProcedure b A order).protocol.tree.play σ₂ =
          some (b.contract (A \ {j}) hAj_ne) := by
      rw [hroot]
      simp only [GameTree.play, hact₂, invitationTreeAux, if_pos hjA]
      have hact_j : σ₂ j ([true], A, j :: rest) = ULift.up false := by
        simp [σ₂]
        rfl
      simp only [hact_j, hfiltAj]
      refine invitationTreeAux_play_all_accept b order σ₂ (A \ {j}) hAj_ne (i :: rest) f₂
        [false, true] ?_ ?_
      · have hlen : order.length = rest.length + 2 := by simp [order]
        have hfuel_val : invitationFuel order = (rest.length + 3) * (rest.length + 3) := by
          rw [invitationFuel, hlen]
        have hsq : rest.length + 4 ≤ (rest.length + 3) * (rest.length + 3) := by nlinarith
        simp only [List.length_cons]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxrest
        · exact ⟨⟨hiA, hij⟩, fun _ ↦ by simp [σ₂, hij]; rfl⟩
        · have hx' : x ∈ A \ {i, j} := (hrest_mem x).mp hxrest
          have hxj : x ≠ j := fun hEq ↦ hx'.2 (Or.inr hEq)
          exact ⟨⟨hx'.1, hxj⟩, fun _ ↦ by simp [σ₂, hxj]; rfl⟩
    have hplay₂_pos :
        0 < memberPayoff ((invitationsProcedure b A order).protocol.tree.play σ₂) i t := by
      rw [hplay₂_eq]
      have hiAj : i ∈ (b.contract (A \ {j}) hAj_ne).team := by
        rw [b.team_eq (A \ {j}) hAj_ne]
        exact ⟨hiA, hij⟩
      simp only [memberPayoff, if_pos hiAj]
      change 0 < b.payOf (A \ {j}) hAj_ne i - t
      rw [hb_fair (A \ {j}) hAj_ne i ⟨hiA, hij⟩]
      linarith
    have hlt_pay :
        memberPayoff ((invitationsProcedure b A order).protocol.tree.play σ₁) i t <
          memberPayoff ((invitationsProcedure b A order).protocol.tree.play σ₂) i t := by
      linarith
    exact not_obviouslyDominant_of_root_gt hroot hact_ne hlt_pay (hσ₁i.symm ▸ hOD)
  · intro hpm
    let b : DivisionRule v := fairDivisionRule hv0 hpos
    have hb_fair : IsFairDivisionRule v b := fun _ _ _ _ ↦ rfl
    have hb_pm : IsRulePopMonotonic b := fun T A _ _ hTA i hi ↦ hpm T A hTA i hi
    refine ⟨b, hb_fair, fun A₀ order horder ↦ ?_⟩
    refine ⟨invitationsProcedure b A₀ order, ⟨rfl, rfl, fun _ _ ↦ rfl⟩, fun i t _ ↦ ?_⟩
    exact invitationTree_sincere_obviouslyDominant b hb_pm A₀ order
      (fun x hx ↦ (horder.2 x).mpr hx) i t

private lemma prop_orders_iff {V : Type} [Finite V] (v : Set V → ℝ) (hv0 : v ∅ = 0) :
    (∀ (σ : Fin (univ : Set V).ncard ≃ V) (T : Set V), T.Nonempty →
        ∃ i ∈ T, shapleyShare v T i ≤ shapleyPlan v σ i) ↔
      IsShapleyPopMonotonic v := by
  refine ⟨?_, ?_⟩
  · intro horders
    classical
    by_contra hnot_pm
    let badPools : Set (Set V) :=
      {A : Set V | ∃ T ⊆ A, ∃ i ∈ T, shapleyShare v A i < shapleyShare v T i}
    have hbad_ne : badPools.Nonempty := by
      by_contra hempty
      apply hnot_pm
      intro T A hTA i hiT
      by_contra hlt
      exact hempty ⟨A, T, hTA, i, hiT, lt_of_not_ge hlt⟩
    obtain ⟨A, ⟨T₀, hT₀A, i, hiT₀, hlt₀⟩, hAmin⟩ :=
      Set.exists_min_image badPools Set.ncard (toFinite badPools) hbad_ne
    have hpm_lt : ∀ B : Set V, B.ncard < A.ncard →
        ∀ S ⊆ B, ∀ k ∈ S, shapleyShare v S k ≤ shapleyShare v B k := by
      intro B hBcard S hSB k hkS
      by_contra hlt
      have hB_bad : B ∈ badPools := ⟨S, hSB, k, hkS, lt_of_not_ge hlt⟩
      exact hBcard.not_ge (hAmin B hB_bad)
    let badSub : Set (Set V) :=
      {T : Set V | T ⊆ A ∧ i ∈ T ∧ shapleyShare v A i < shapleyShare v T i}
    obtain ⟨T, ⟨hTA, hiT, hltAi⟩, hTmin⟩ :=
      Set.exists_min_image badSub Set.ncard (toFinite badSub) ⟨T₀, hT₀A, hiT₀, hlt₀⟩
    have hiA : i ∈ A := hTA hiT
    have hk_drop : ∀ k ∈ T \ {i}, shapleyShare v (T \ {i}) k < shapleyShare v T k := by
      intro k hk
      have hkT : k ∈ T := hk.1
      have hki : k ≠ i := hk.2
      have hcard_lt : (T \ {k}).ncard < T.ncard := ncard_sdiff_singleton_lt_of_mem hkT
      have hnot_bad : T \ {k} ∉ badSub := fun hmem ↦ hcard_lt.not_ge (hTmin (T \ {k}) hmem)
      have hle_i : shapleyShare v (T \ {k}) i ≤ shapleyShare v A i := by
        by_contra hgt
        exact hnot_bad ⟨sdiff_subset.trans hTA, ⟨hiT, hki.symm⟩, lt_of_not_ge hgt⟩
      have h1 := potential_identity v hv0 T k hkT
      have h2 := potential_identity v hv0 (T \ {i}) k hk
      have h3 := potential_identity v hv0 T i hiT
      have h4 := potential_identity v hv0 (T \ {k}) i ⟨hiT, hki.symm⟩
      have hsdiff_comm : (T \ {i}) \ {k} = (T \ {k}) \ {i} := by
        ext x
        simp only [mem_sdiff, mem_singleton_iff]
        tauto
      rw [hsdiff_comm] at h2
      linarith
    cases nonempty_fintype V
    let L₁ : List V := (toFinite Aᶜ).toFinset.toList
    let L₃ : List V := (toFinite (A \ T)).toFinset.toList
    let L₄ : List V := (toFinite (T \ {i})).toFinset.toList
    have hL₁_mem : ∀ x, x ∈ L₁ ↔ x ∉ A := fun x ↦ by simp [L₁]
    have hL₃_mem : ∀ x, x ∈ L₃ ↔ x ∈ A ∧ x ∉ T := fun x ↦ by simp [L₃]
    have hL₄_mem : ∀ x, x ∈ L₄ ↔ x ∈ T ∧ x ≠ i := fun x ↦ by simp [L₄]
    have hL₁_nd : L₁.Nodup := (toFinite Aᶜ).toFinset.nodup_toList
    have hL₃_nd : L₃.Nodup := (toFinite (A \ T)).toFinset.nodup_toList
    have hL₄_nd : L₄.Nodup := (toFinite (T \ {i})).toFinset.nodup_toList
    let L : List V := L₁ ++ (i :: (L₃ ++ L₄))
    have hL₃₄_nd : (L₃ ++ L₄).Nodup := List.nodup_append.mpr ⟨hL₃_nd, hL₄_nd, fun x hx₃ y hy₄ hxy ↦
      (hL₃_mem x).mp hx₃ |>.2 (hxy ▸ ((hL₄_mem y).mp hy₄).1)⟩
    have hiL₃₄_nd : (i :: (L₃ ++ L₄)).Nodup := List.nodup_cons.mpr ⟨by
      simp only [List.mem_append, hL₃_mem, hL₄_mem, not_or]
      exact ⟨fun h ↦ h.2 hiT, fun h ↦ h.2 rfl⟩, hL₃₄_nd⟩
    have hL_nd : L.Nodup := List.nodup_append.mpr ⟨hL₁_nd, hiL₃₄_nd, fun x hx₁ y hy hxy ↦ by
      subst hxy
      have hx_notA : x ∉ A := (hL₁_mem x).mp hx₁
      simp only [List.mem_cons, List.mem_append, hL₃_mem, hL₄_mem] at hy
      rcases hy with rfl | ⟨hxA, -⟩ | ⟨hxT, -⟩
      · exact hx_notA hiA
      · exact hx_notA hxA
      · exact hx_notA (hTA hxT)⟩
    have hL_all : ∀ x : V, x ∈ L := by
      intro x
      simp only [L, List.mem_append, List.mem_cons, hL₁_mem, hL₃_mem, hL₄_mem]
      by_cases hxA : x ∈ A
      · by_cases hxi : x = i
        · exact Or.inr (Or.inl hxi)
        · by_cases hxT : x ∈ T
          · exact Or.inr (Or.inr (Or.inr ⟨hxT, hxi⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hxA, hxT⟩))
      · exact Or.inl hxA
    have hL_len : L.length = (univ : Set V).ncard := by
      have hset : L.toFinset = Finset.univ := by
        ext x
        simp [hL_all x]
      rw [ncard_univ, Nat.card_eq_fintype_card, ← Finset.card_univ, ← hset,
        List.toFinset_card_of_nodup hL_nd]
    let f : Fin (univ : Set V).ncard → V := fun k ↦ L[k.1]'(by omega)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hEq)
    have hf_surj : Function.Surjective f := by
      intro x
      rcases List.mem_iff_getElem.mp (hL_all x) with ⟨idx, hidx, hget⟩
      exact ⟨⟨idx, by omega⟩, hget⟩
    let σ : Fin (univ : Set V).ncard ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hσ_apply : ∀ m : Fin (univ : Set V).ncard, σ m = L[m.1]'(by omega) := fun _ ↦ rfl
    have hL₁_lt : L₁.length < (univ : Set V).ncard := by
      have : L₁.length < L.length := by simp [L]
      omega
    have hsymm_i : σ.symm i = ⟨L₁.length, hL₁_lt⟩ := by
      rw [Equiv.symm_apply_eq, hσ_apply]
      simp [L]
    have hpool_i : remainingPool σ (σ.symm i) = A := by
      ext x
      simp only [remainingPool, hsymm_i, Fin.le_def]
      refine ⟨fun hle ↦ ?_, fun hxA ↦ ?_⟩
      · have hx_get : L[(σ.symm x).1]'(by omega) = x := by
          rw [← hσ_apply, σ.apply_symm_apply]
        have hx_mem : x ∈ i :: (L₃ ++ L₄) := by
          rw [← hx_get]
          simp only [L, List.getElem_append_right hle]
          exact List.getElem_mem _
        simp only [List.mem_cons, List.mem_append, hL₃_mem, hL₄_mem] at hx_mem
        rcases hx_mem with rfl | ⟨hxA, -⟩ | ⟨hxT, -⟩
        · exact hiA
        · exact hxA
        · exact hTA hxT
      · by_contra hnot_le
        have hlt : (σ.symm x).1 < L₁.length := lt_of_not_ge hnot_le
        have hx_get : L[(σ.symm x).1]'(by omega) = x := by
          rw [← hσ_apply, σ.apply_symm_apply]
        have hx_mem : x ∈ L₁ := by
          rw [← hx_get]
          simp only [L, List.getElem_append_left hlt]
          exact List.getElem_mem _
        exact (hL₁_mem x).mp hx_mem hxA
    let pre : List V := L₁ ++ i :: L₃
    have hL_split : L = pre ++ L₄ := by
      simp [L, pre, List.append_assoc]
    have hpool_k : ∀ k ∈ T \ {i}, remainingPool σ (σ.symm k) ⊆ T \ {i} := by
      intro k hk y hy
      have hk_ge : pre.length ≤ (σ.symm k).1 := by
        by_contra hlt
        have hlt' : (σ.symm k).1 < pre.length := lt_of_not_ge hlt
        have hk_get : L[(σ.symm k).1]'(by omega) = k := by
          rw [← hσ_apply, σ.apply_symm_apply]
        have hk_pre : k ∈ pre := by
          rw [← hk_get]
          simp only [hL_split, List.getElem_append_left hlt']
          exact List.getElem_mem _
        simp only [pre, List.mem_append, List.mem_cons, hL₁_mem, hL₃_mem] at hk_pre
        rcases hk_pre with hk_notA | rfl | ⟨-, hk_notT⟩
        · exact hk_notA (hTA hk.1)
        · exact hk.2 rfl
        · exact hk_notT hk.1
      have hy_ge : pre.length ≤ (σ.symm y).1 := hk_ge.trans (Fin.le_def.mp hy)
      have hy_get : L[(σ.symm y).1]'(by omega) = y := by
        rw [← hσ_apply, σ.apply_symm_apply]
      have hy_L₄ : y ∈ L₄ := by
        rw [← hy_get]
        simp only [hL_split, List.getElem_append_right hy_ge]
        exact List.getElem_mem _
      exact (hL₄_mem y).mp hy_L₄
    rcases horders σ T ⟨i, hiT⟩ with ⟨x, hxT, hle⟩
    by_cases hxi : x = i
    · subst hxi
      have hplan_i : shapleyPlan v σ x = shapleyShare v A x := by
        rw [shapleyPlan, hpool_i]
      linarith
    · have hxTi : x ∈ T \ {i} := ⟨hxT, hxi⟩
      have hTi_card : (T \ {i}).ncard < A.ncard := by
        have hsub : T \ {i} ⊆ A \ {i} := sdiff_subset_sdiff hTA Subset.rfl
        exact (ncard_le_ncard hsub).trans_lt (ncard_sdiff_singleton_lt_of_mem hiA)
      have hx_in_pool : x ∈ remainingPool σ (σ.symm x) := by simp [remainingPool]
      have hle_Ti : shapleyPlan v σ x ≤ shapleyShare v (T \ {i}) x :=
        hpm_lt (T \ {i}) hTi_card (remainingPool σ (σ.symm x)) (hpool_k x hxTi) x hx_in_pool
      have hlt_Ti : shapleyShare v (T \ {i}) x < shapleyShare v T x := hk_drop x hxTi
      linarith
  · intro hpm σ T hT
    obtain ⟨i, hiT, hmin⟩ :=
      Set.exists_min_image T (fun j ↦ (σ.symm j : ℕ)) (toFinite T) hT
    have hsub : T ⊆ remainingPool σ (σ.symm i) := fun j hjT ↦ Fin.le_def.mpr (hmin j hjT)
    exact ⟨i, hiT, hpm T (remainingPool σ (σ.symm i)) hsub i hiT⟩

/-- **Propositions C.2 & C.3 (Sincere invitations and targeting orders)**
(`propSincereAndOrdersSpec`, `main.tex` §6, `online_appendix.tex` Apps. C.2–C.3). -/
theorem prop_sincere_and_orders :
    ∀ (V : Type) [Finite V] (v : Set V → ℝ),
      v ∅ = 0 → HasPositiveShapleyShares v →
        ((∃ b : DivisionRule v, IsFairDivisionRule v b ∧
            ∀ (A₀ : Set V) (order : List V), IsOrderOf A₀ order →
              ∃ M : Procedure.{0, 0} V v,
                IsInvitationsProcedure b A₀ order M ∧
                ∀ (i : V) (t : ℝ), 0 ≤ t →
                  IsObviouslyDominant M.protocol (M.prescribed i t) t) ↔
          IsShapleyPopMonotonic v) ∧
        ((∀ (σ : Fin (univ : Set V).ncard ≃ V) (T : Set V), T.Nonempty →
            ∃ i ∈ T, shapleyShare v T i ≤ shapleyPlan v σ i) ↔
          IsShapleyPopMonotonic v) :=
  fun _ _ v hv0 hpos ↦ ⟨prop_sincere_iff v hv0 hpos, prop_orders_iff v hv0⟩

/-! ## 3. Non-Population-Monotonic `1–4–5` Boundary (`App. C.4`) -/

private lemma star_univ_ncard : (univ : Set StarMember).ncard = 3 := by
  rw [ncard_univ, Nat.card_eq_fintype_card]
  decide

private lemma star_finsum_eq (f : StarMember → ℝ) :
    (∑ᶠ i : StarMember, f i) = f .h + f .a + f .b := by
  rw [finsum_eq_sum_of_fintype]
  change ∑ i ∈ ({StarMember.h, StarMember.a, StarMember.b} : Finset StarMember), f i =
    f .h + f .a + f .b
  simp [add_assoc]

private lemma nonPMProceeds_empty : nonPMProceeds ∅ = 0 := by
  simp [nonPMProceeds]

private lemma finsum_mem_const_star (S : Set StarMember) (c : ℝ) :
    (∑ᶠ _ ∈ S, c) = (S.ncard : ℝ) * c := by
  have hS : S.Finite := toFinite S
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, ← ncard_eq_toFinset_card S hS,
    nsmul_eq_mul]

private lemma potential_nonPM_card1 {S : Set StarMember} (h : S.ncard = 1) :
    potential nonPMProceeds S = 1 := by
  have hrec := potential_recursion nonPMProceeds_empty S
  have hsum : (∑ᶠ j ∈ S, potential nonPMProceeds (S \ {j})) = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun j hj ↦ ?_
    have hc : (S \ {j}).ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hj
    have h0 : S \ {j} = ∅ := (ncard_eq_zero (toFinite _)).mp (by omega)
    rw [h0, potential_empty]
  have hv : nonPMProceeds S = 1 := by simp [nonPMProceeds, h]
  rw [h, hv, hsum] at hrec
  norm_num at hrec
  linarith

private lemma potential_nonPM_card2 {S : Set StarMember} (h : S.ncard = 2) :
    potential nonPMProceeds S = 3 := by
  have hrec := potential_recursion nonPMProceeds_empty S
  have hsum : (∑ᶠ j ∈ S, potential nonPMProceeds (S \ {j})) = 2 := by
    have hcongr : (∑ᶠ j ∈ S, potential nonPMProceeds (S \ {j})) = ∑ᶠ _ ∈ S, (1 : ℝ) := by
      refine finsum_mem_congr rfl fun j hj ↦ ?_
      have hc : (S \ {j}).ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hj
      exact potential_nonPM_card1 (by omega)
    rw [hcongr, finsum_mem_const_star, h]
    norm_num
  have hv : nonPMProceeds S = 4 := by simp [nonPMProceeds, h]
  rw [h, hv, hsum] at hrec
  norm_num at hrec
  linarith

private lemma potential_nonPM_card3 {S : Set StarMember} (h : S.ncard = 3) :
    potential nonPMProceeds S = 14 / 3 := by
  have hrec := potential_recursion nonPMProceeds_empty S
  have hsum : (∑ᶠ j ∈ S, potential nonPMProceeds (S \ {j})) = 9 := by
    have hcongr : (∑ᶠ j ∈ S, potential nonPMProceeds (S \ {j})) = ∑ᶠ _ ∈ S, (3 : ℝ) := by
      refine finsum_mem_congr rfl fun j hj ↦ ?_
      have hc : (S \ {j}).ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hj
      exact potential_nonPM_card2 (by omega)
    rw [hcongr, finsum_mem_const_star, h]
    norm_num
  have hv : nonPMProceeds S = 5 := by simp [nonPMProceeds, h]
  rw [h, hv, hsum] at hrec
  norm_num at hrec
  linarith

private lemma potential_nonPM_univ : potential nonPMProceeds univ = 14 / 3 :=
  potential_nonPM_card3 star_univ_ncard

private lemma shapleyShare_nonPM_card1 {S : Set StarMember} (h : S.ncard = 1)
    {i : StarMember} (hi : i ∈ S) :
    shapleyShare nonPMProceeds S i = 1 := by
  rw [potential_identity nonPMProceeds nonPMProceeds_empty S i hi, potential_nonPM_card1 h]
  have hc : (S \ {i}).ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hi
  have h0 : S \ {i} = ∅ := (ncard_eq_zero (toFinite _)).mp (by omega)
  rw [h0, potential_empty]
  norm_num

private lemma shapleyShare_nonPM_card2 {S : Set StarMember} (h : S.ncard = 2)
    {i : StarMember} (hi : i ∈ S) :
    shapleyShare nonPMProceeds S i = 2 := by
  rw [potential_identity nonPMProceeds nonPMProceeds_empty S i hi, potential_nonPM_card2 h]
  have hc : (S \ {i}).ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hi
  rw [potential_nonPM_card1 (by omega)]
  norm_num

private lemma shapleyShare_nonPM_card3 {S : Set StarMember} (h : S.ncard = 3)
    {i : StarMember} (hi : i ∈ S) :
    shapleyShare nonPMProceeds S i = 5 / 3 := by
  rw [potential_identity nonPMProceeds nonPMProceeds_empty S i hi, potential_nonPM_card3 h]
  have hc : (S \ {i}).ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hi
  rw [potential_nonPM_card2 (by omega)]
  norm_num

private lemma nonPMProceeds_hasPositiveShapleyShares :
    HasPositiveShapleyShares nonPMProceeds := by
  intro S i hi
  have hpos : 0 < S.ncard := (ncard_pos (toFinite S)).mpr ⟨i, hi⟩
  have hle : S.ncard ≤ 3 := star_univ_ncard ▸ ncard_le_ncard (subset_univ S)
  have hcases : S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rw [shapleyShare_nonPM_card1 h1 hi]; norm_num
  · rw [shapleyShare_nonPM_card2 h2 hi]; norm_num
  · rw [shapleyShare_nonPM_card3 h3 hi]; norm_num

private lemma nonPMProceeds_not_popMonotonic : ¬ IsShapleyPopMonotonic nonPMProceeds := by
  intro hpm
  have hcard2 : ({StarMember.h, StarMember.a} : Set StarMember).ncard = 2 :=
    ncard_pair (by decide)
  have hle := hpm {StarMember.h, StarMember.a} univ (subset_univ _) StarMember.h (by simp)
  rw [shapleyShare_nonPM_card2 hcard2 (by simp),
    shapleyShare_nonPM_card3 star_univ_ncard (mem_univ _)] at hle
  norm_num at hle

/-- Fair division rule for the `1–4–5` technology (`nonPMProceeds`). -/
private noncomputable def fairNonPMRule : DivisionRule nonPMProceeds :=
  fairDivisionRule nonPMProceeds_empty nonPMProceeds_hasPositiveShapleyShares

private lemma fairNonPM_pay_singleton (x : StarMember) :
    (fairNonPMRule.contract ({x} : Set StarMember) (singleton_nonempty x)).pay x = 1 :=
  shapleyShare_nonPM_card1 (ncard_singleton x) (mem_singleton x)

private lemma fairNonPM_pay_pair_left {x y : StarMember} (hxy : x ≠ y) :
    (fairNonPMRule.contract ({x, y} : Set StarMember) (by simp)).pay x = 2 :=
  shapleyShare_nonPM_card2 (ncard_pair hxy) (by simp)

private lemma fairNonPM_pay_pair_right {x y : StarMember} (hxy : x ≠ y) :
    (fairNonPMRule.contract ({x, y} : Set StarMember) (by simp)).pay y = 2 :=
  shapleyShare_nonPM_card2 (ncard_pair hxy) (by simp)

/-- Perfect-information decision nodes for the pair-then-solo OSP procedure (`App. C.4`). -/
private inductive NonPMInfo : StarMember → Type
  | h2 : NonPMInfo .h
  | h1 : NonPMInfo .h
  | a2H : NonPMInfo .a
  | a2NoH : NonPMInfo .a
  | a1 : NonPMInfo .a
  | b2H : NonPMInfo .b
  | b2A : NonPMInfo .b
  | b1 : NonPMInfo .b
  deriving DecidableEq

private def nonPMInfo : InfoStructure.{0, 0} StarMember where
  InfoSet := NonPMInfo
  Act _ := Bool
  act_nonempty _ := ⟨false⟩

private def nonPMOffer : ∀ {i : StarMember}, NonPMInfo i → ℝ
  | _, .h2 | _, .a2H | _, .a2NoH | _, .b2H | _, .b2A => 2
  | _, .h1 | _, .a1 | _, .b1 => 1

private noncomputable def nonPMPrescribed (i : StarMember) (t : ℝ) : Strategy nonPMInfo i :=
  open scoped Classical in
  fun I ↦ decide (t < nonPMOffer I)

private lemma nonPMPrescribed_eq_true {i : StarMember} {I : NonPMInfo i} {t : ℝ}
    (h : t < nonPMOffer I) : nonPMPrescribed i t I = true := by
  simp [nonPMPrescribed, h]
  rfl

private lemma nonPMPrescribed_eq_false {i : StarMember} {I : NonPMInfo i} {t : ℝ}
    (h : ¬ t < nonPMOffer I) : nonPMPrescribed i t I = false := by
  simp [nonPMPrescribed, h]
  rfl

private noncomputable def nonPMNextH1 :
    Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | true => .term (some (fairNonPMRule.contract {.h} (singleton_nonempty StarMember.h)))
  | false => .term none

private noncomputable def nonPMNextA1 :
    Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | true => .term (some (fairNonPMRule.contract {.a} (singleton_nonempty StarMember.a)))
  | false => .term none

private noncomputable def nonPMNextB1 :
    Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | true => .term (some (fairNonPMRule.contract {.b} (singleton_nonempty StarMember.b)))
  | false => .term none

private noncomputable def nonPMNextB2H :
    Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | true => .term (some (fairNonPMRule.contract {.h, .b} (by simp)))
  | false => .node .h1 nonPMNextH1

private noncomputable def nonPMNextB2A :
    Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | true => .term (some (fairNonPMRule.contract {.a, .b} (by simp)))
  | false => .node .a1 nonPMNextA1

private noncomputable def nonPMNextA2H :
    Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | true => .term (some (fairNonPMRule.contract {.h, .a} (by simp)))
  | false => .node .b2H nonPMNextB2H

private noncomputable def nonPMNextA2NoH :
    Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | true => .node .b2A nonPMNextB2A
  | false => .node .b1 nonPMNextB1

private noncomputable def nonPMNextH2 :
    Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | true => .node .a2H nonPMNextA2H
  | false => .node .a2NoH nonPMNextA2NoH

private noncomputable def nonPMTree : GameTree nonPMInfo (Option (Contract nonPMProceeds)) :=
  .node .h2 nonPMNextH2

private noncomputable def nonPMNext :
    ∀ {i : StarMember}, NonPMInfo i → Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))
  | _, .h2 => nonPMNextH2
  | _, .h1 => nonPMNextH1
  | _, .a2H => nonPMNextA2H
  | _, .a2NoH => nonPMNextA2NoH
  | _, .a1 => nonPMNextA1
  | _, .b2H => nonPMNextB2H
  | _, .b2A => nonPMNextB2A
  | _, .b1 => nonPMNextB1

private def nonPMExp : ∀ {i : StarMember}, NonPMInfo i → List (OwnMove nonPMInfo i)
  | _, .h2 => []
  | _, .h1 => [⟨.h2, true⟩]
  | _, .a2H => []
  | _, .a2NoH => []
  | _, .a1 => [⟨.a2NoH, true⟩]
  | _, .b2H => []
  | _, .b2A => []
  | _, .b1 => []

private lemma nonPMTree_boundedDepth : nonPMTree.BoundedDepth 4 := by
  rintro (_ | _)
  · rintro (_ | _)
    · rintro (_ | _) <;> exact trivial
    · rintro (_ | _)
      · rintro (_ | _) <;> exact trivial
      · exact trivial
  · rintro (_ | _)
    · rintro (_ | _)
      · rintro (_ | _) <;> exact trivial
      · exact trivial
    · exact trivial

private lemma nonPMTree_node_char {i : StarMember} (I : NonPMInfo i)
    {next : Bool → GameTree nonPMInfo (Option (Contract nonPMProceeds))}
    (p : TreePath nonPMTree (.node I next)) :
    next = nonPMNext I ∧ p.experience i = nonPMExp I := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons a₁ p₁ =>
    cases a₁
    · dsimp only [nonPMNextH2] at p₁
      cases p₁ with
      | nil => exact ⟨rfl, by simp [TreePath.experience, nonPMExp]⟩
      | cons a₂ p₂ =>
        cases a₂
        · dsimp only [nonPMNextA2NoH] at p₂
          cases p₂ with
          | nil => exact ⟨rfl, by simp [TreePath.experience, nonPMExp]⟩
          | cons a₃ p₃ => cases a₃ <;> cases p₃
        · dsimp only [nonPMNextA2NoH] at p₂
          cases p₂ with
          | nil => exact ⟨rfl, by simp [TreePath.experience, nonPMExp]⟩
          | cons a₃ p₃ =>
            cases a₃
            · dsimp only [nonPMNextB2A] at p₃
              cases p₃ with
              | nil => exact ⟨rfl, by simp [TreePath.experience, nonPMExp]⟩
              | cons a₄ p₄ => cases a₄ <;> cases p₄
            · cases p₃
    · dsimp only [nonPMNextH2] at p₁
      cases p₁ with
      | nil => exact ⟨rfl, by simp [TreePath.experience, nonPMExp]⟩
      | cons a₂ p₂ =>
        cases a₂
        · dsimp only [nonPMNextA2H] at p₂
          cases p₂ with
          | nil => exact ⟨rfl, by simp [TreePath.experience, nonPMExp]⟩
          | cons a₃ p₃ =>
            cases a₃
            · dsimp only [nonPMNextB2H] at p₃
              cases p₃ with
              | nil => exact ⟨rfl, by simp [TreePath.experience, nonPMExp]⟩
              | cons a₄ p₄ => cases a₄ <;> cases p₄
            · cases p₃
        · cases p₂

private lemma nonPMTree_perfectRecall : nonPMTree.PerfectRecall := by
  intro _ I _ _ p₁ p₂
  exact (nonPMTree_node_char I p₁).2.trans (nonPMTree_node_char I p₂).2.symm

private noncomputable def nonPMProcedure : Procedure.{0, 0} StarMember nonPMProceeds where
  protocol :=
    { info := nonPMInfo
      tree := nonPMTree
      finite_depth := ⟨4, nonPMTree_boundedDepth⟩
      perfect_recall := nonPMTree_perfectRecall }
  prescribed := nonPMPrescribed

private lemma nonPMProcedure_menu_sub : nonPMProcedure.menu ⊆ fairNonPMRule.fullMenu := by
  rintro c ⟨p⟩
  change TreePath nonPMTree (.term (some c)) at p
  cases p with
  | cons a₁ p₁ =>
    cases a₁
    · dsimp only [nonPMNextH2] at p₁
      cases p₁ with
      | cons a₂ p₂ =>
        cases a₂
        · dsimp only [nonPMNextA2NoH] at p₂
          cases p₂ with
          | cons a₃ p₃ =>
            cases a₃
            · cases p₃
            · cases p₃; exact ⟨{.b}, singleton_nonempty StarMember.b, rfl⟩
        · dsimp only [nonPMNextA2NoH] at p₂
          cases p₂ with
          | cons a₃ p₃ =>
            cases a₃
            · dsimp only [nonPMNextB2A] at p₃
              cases p₃ with
              | cons a₄ p₄ =>
                cases a₄
                · cases p₄
                · cases p₄; exact ⟨{.a}, singleton_nonempty StarMember.a, rfl⟩
            · cases p₃; exact ⟨{.a, .b}, by simp, rfl⟩
    · dsimp only [nonPMNextH2] at p₁
      cases p₁ with
      | cons a₂ p₂ =>
        cases a₂
        · dsimp only [nonPMNextA2H] at p₂
          cases p₂ with
          | cons a₃ p₃ =>
            cases a₃
            · dsimp only [nonPMNextB2H] at p₃
              cases p₃ with
              | cons a₄ p₄ =>
                cases a₄
                · cases p₄
                · cases p₄; exact ⟨{.h}, singleton_nonempty StarMember.h, rfl⟩
            · cases p₃; exact ⟨{.h, .b}, by simp, rfl⟩
        · cases p₂; exact ⟨{.h, .a}, by simp, rfl⟩

private lemma bool_ne_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private lemma nonPM_play_h1_payoff_ne (σ : StrategyProfile nonPMInfo) {j : StarMember}
    (hj : j ≠ .h) (t : ℝ) :
    memberPayoff ((GameTree.node NonPMInfo.h1 nonPMNextH1).play σ) j t = 0 := by
  simp only [GameTree.play]
  cases σ .h .h1 <;> simp [GameTree.play, nonPMNextH1, memberPayoff, fairNonPMRule.team_eq, hj]

private lemma nonPM_play_a1_payoff_ne (σ : StrategyProfile nonPMInfo) {j : StarMember}
    (hj : j ≠ .a) (t : ℝ) :
    memberPayoff ((GameTree.node NonPMInfo.a1 nonPMNextA1).play σ) j t = 0 := by
  simp only [GameTree.play]
  cases σ .a .a1 <;> simp [GameTree.play, nonPMNextA1, memberPayoff, fairNonPMRule.team_eq, hj]

private lemma nonPM_play_b1_payoff_ne (σ : StrategyProfile nonPMInfo) {j : StarMember}
    (hj : j ≠ .b) (t : ℝ) :
    memberPayoff ((GameTree.node NonPMInfo.b1 nonPMNextB1).play σ) j t = 0 := by
  simp only [GameTree.play]
  cases σ .b .b1 <;> simp [GameTree.play, nonPMNextB1, memberPayoff, fairNonPMRule.team_eq, hj]

private lemma nonPM_play_b2H_payoff_a (σ : StrategyProfile nonPMInfo) (t : ℝ) :
    memberPayoff ((GameTree.node NonPMInfo.b2H nonPMNextB2H).play σ) .a t = 0 := by
  simp only [GameTree.play]
  cases σ .b .b2H
  · exact nonPM_play_h1_payoff_ne σ (by decide) t
  · simp [GameTree.play, nonPMNextB2H, memberPayoff, fairNonPMRule.team_eq]

private lemma nonPM_play_b2A_payoff_h (σ : StrategyProfile nonPMInfo) (t : ℝ) :
    memberPayoff ((GameTree.node NonPMInfo.b2A nonPMNextB2A).play σ) .h t = 0 := by
  simp only [GameTree.play]
  cases σ .b .b2A
  · exact nonPM_play_a1_payoff_ne σ (by decide) t
  · simp [GameTree.play, nonPMNextB2A, memberPayoff, fairNonPMRule.team_eq]

private lemma nonPM_play_a2NoH_payoff_h (σ : StrategyProfile nonPMInfo) (t : ℝ) :
    memberPayoff ((GameTree.node NonPMInfo.a2NoH nonPMNextA2NoH).play σ) .h t = 0 := by
  simp only [GameTree.play]
  cases σ .a .a2NoH
  · exact nonPM_play_b1_payoff_ne σ (by decide) t
  · exact nonPM_play_b2A_payoff_h σ t

private lemma nonPM_play_b2A_payoff_a_nonneg (σ : StrategyProfile nonPMInfo) (t : ℝ)
    (hσa : σ .a = nonPMPrescribed .a t) (hlt : t < 2) :
    0 ≤ memberPayoff ((GameTree.node NonPMInfo.b2A nonPMNextB2A).play σ) .a t := by
  simp only [GameTree.play]
  cases σ .b .b2A
  · simp only [nonPMNextB2A, GameTree.play, hσa]
    by_cases hlt1 : t < 1
    · rw [nonPMPrescribed_eq_true (I := .a1) hlt1]
      simp only [nonPMNextA1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .a]
      linarith
    · rw [nonPMPrescribed_eq_false (I := .a1) hlt1]
      simp [nonPMNextA1, GameTree.play, memberPayoff]
  · simp only [nonPMNextB2A, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
      mem_insert_iff, true_or, ↓reduceIte, fairNonPM_pay_pair_left (by decide : StarMember.a ≠ .b)]
    linarith

private lemma nonPM_play_b2A_payoff_a_nonpos (σ : StrategyProfile nonPMInfo) (t : ℝ)
    (hle : ¬ t < 2) :
    memberPayoff ((GameTree.node NonPMInfo.b2A nonPMNextB2A).play σ) .a t ≤ 0 := by
  simp only [GameTree.play]
  cases σ .b .b2A
  · simp only [nonPMNextB2A, GameTree.play]
    cases σ .a .a1
    · simp [nonPMNextA1, GameTree.play, memberPayoff]
    · simp only [nonPMNextA1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .a]
      linarith
  · simp only [nonPMNextB2A, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
      mem_insert_iff, true_or, ↓reduceIte, fairNonPM_pay_pair_left (by decide : StarMember.a ≠ .b)]
    linarith

private lemma nonPM_play_a2H_payoff_h_nonneg (σ : StrategyProfile nonPMInfo) (t : ℝ)
    (hσh : σ .h = nonPMPrescribed .h t) (hlt : t < 2) :
    0 ≤ memberPayoff ((GameTree.node NonPMInfo.a2H nonPMNextA2H).play σ) .h t := by
  simp only [GameTree.play]
  cases σ .a .a2H
  · simp only [nonPMNextA2H, GameTree.play]
    cases σ .b .b2H
    · simp only [nonPMNextB2H, GameTree.play, hσh]
      by_cases hlt1 : t < 1
      · rw [nonPMPrescribed_eq_true (I := .h1) hlt1]
        simp only [nonPMNextH1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
          mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .h]
        linarith
      · rw [nonPMPrescribed_eq_false (I := .h1) hlt1]
        simp [nonPMNextH1, GameTree.play, memberPayoff]
    · simp only [nonPMNextB2H, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_insert_iff, true_or, ↓reduceIte,
        fairNonPM_pay_pair_left (by decide : StarMember.h ≠ .b)]
      linarith
  · simp only [nonPMNextA2H, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
      mem_insert_iff, true_or, ↓reduceIte, fairNonPM_pay_pair_left (by decide : StarMember.h ≠ .a)]
    linarith

private lemma nonPM_play_a2H_payoff_h_nonpos (σ : StrategyProfile nonPMInfo) (t : ℝ)
    (hle : ¬ t < 2) :
    memberPayoff ((GameTree.node NonPMInfo.a2H nonPMNextA2H).play σ) .h t ≤ 0 := by
  simp only [GameTree.play]
  cases σ .a .a2H
  · simp only [nonPMNextA2H, GameTree.play]
    cases σ .b .b2H
    · simp only [nonPMNextB2H, GameTree.play]
      cases σ .h .h1
      · simp [nonPMNextH1, GameTree.play, memberPayoff]
      · simp only [nonPMNextH1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
          mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .h]
        linarith
    · simp only [nonPMNextB2H, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_insert_iff, true_or, ↓reduceIte,
        fairNonPM_pay_pair_left (by decide : StarMember.h ≠ .b)]
      linarith
  · simp only [nonPMNextA2H, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
      mem_insert_iff, true_or, ↓reduceIte, fairNonPM_pay_pair_left (by decide : StarMember.h ≠ .a)]
    linarith

private lemma nonPMProcedure_obviouslyDominant (i : StarMember) (t : ℝ) :
    IsObviouslyDominant nonPMProcedure.protocol (nonPMPrescribed i t) t := by
  change IsObviouslyDominant
    ({ info := nonPMInfo
       tree := nonPMTree
       finite_depth := ⟨4, nonPMTree_boundedDepth⟩
       perfect_recall := nonPMTree_perfectRecall } : Protocol StarMember nonPMProceeds)
    (nonPMPrescribed i t) t
  rw [isObviouslyDominant_iff_forall]
  intro σi' I hdep next₁ next₂ ⟨p₁⟩ ⟨p₂⟩ σ₁ σ₂ hσ₁ hσ₂
  have hnext₁ : next₁ = nonPMNext I := (nonPMTree_node_char I p₁).1
  have hnext₂ : next₂ = nonPMNext I := (nonPMTree_node_char I p₂).1
  subst hnext₁ hnext₂
  change memberPayoff ((nonPMNext I (σ₂ i I)).play σ₂) i t ≤
    memberPayoff ((nonPMNext I (σ₁ i I)).play σ₁) i t
  by_cases hlt : t < nonPMOffer I
  · have hpres : nonPMPrescribed i t I = true := nonPMPrescribed_eq_true hlt
    have h1 : σ₁ i I = true := by rw [hσ₁]; exact hpres
    have h2 : σ₂ i I = false := by
      rw [hσ₂]
      exact bool_ne_eq_not (hpres ▸ hdep.1)
    rw [h1, h2]
    cases I with
    | h1 =>
      simp only [nonPMNext, nonPMNextH1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .h]
      dsimp only [nonPMOffer] at hlt
      linarith
    | a1 =>
      simp only [nonPMNext, nonPMNextA1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .a]
      dsimp only [nonPMOffer] at hlt
      linarith
    | b1 =>
      simp only [nonPMNext, nonPMNextB1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .b]
      dsimp only [nonPMOffer] at hlt
      linarith
    | b2H =>
      simp only [nonPMNext, nonPMNextB2H]
      rw [nonPM_play_h1_payoff_ne σ₂ (by decide) t]
      simp only [GameTree.play, memberPayoff, fairNonPMRule.team_eq, mem_insert_iff,
        mem_singleton_iff, or_true, ↓reduceIte,
        fairNonPM_pay_pair_right (by decide : StarMember.h ≠ .b)]
      dsimp only [nonPMOffer] at hlt
      linarith
    | b2A =>
      simp only [nonPMNext, nonPMNextB2A]
      rw [nonPM_play_a1_payoff_ne σ₂ (by decide) t]
      simp only [GameTree.play, memberPayoff, fairNonPMRule.team_eq, mem_insert_iff,
        mem_singleton_iff, or_true, ↓reduceIte,
        fairNonPM_pay_pair_right (by decide : StarMember.a ≠ .b)]
      dsimp only [nonPMOffer] at hlt
      linarith
    | a2H =>
      simp only [nonPMNext, nonPMNextA2H]
      rw [nonPM_play_b2H_payoff_a σ₂ t]
      simp only [GameTree.play, memberPayoff, fairNonPMRule.team_eq, mem_insert_iff,
        mem_singleton_iff, or_true, ↓reduceIte,
        fairNonPM_pay_pair_right (by decide : StarMember.h ≠ .a)]
      dsimp only [nonPMOffer] at hlt
      linarith
    | a2NoH =>
      simp only [nonPMNext, nonPMNextA2NoH]
      rw [nonPM_play_b1_payoff_ne σ₂ (by decide) t]
      exact nonPM_play_b2A_payoff_a_nonneg σ₁ t hσ₁ hlt
    | h2 =>
      simp only [nonPMNext, nonPMNextH2]
      rw [nonPM_play_a2NoH_payoff_h σ₂ t]
      exact nonPM_play_a2H_payoff_h_nonneg σ₁ t hσ₁ hlt
  · have hpres : nonPMPrescribed i t I = false := nonPMPrescribed_eq_false hlt
    have h1 : σ₁ i I = false := by rw [hσ₁]; exact hpres
    have h2 : σ₂ i I = true := by
      rw [hσ₂]
      exact bool_ne_eq_not (hpres ▸ hdep.1)
    rw [h1, h2]
    cases I with
    | h1 =>
      simp only [nonPMNext, nonPMNextH1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .h]
      dsimp only [nonPMOffer] at hlt
      linarith
    | a1 =>
      simp only [nonPMNext, nonPMNextA1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .a]
      dsimp only [nonPMOffer] at hlt
      linarith
    | b1 =>
      simp only [nonPMNext, nonPMNextB1, GameTree.play, memberPayoff, fairNonPMRule.team_eq,
        mem_singleton_iff, ↓reduceIte, fairNonPM_pay_singleton .b]
      dsimp only [nonPMOffer] at hlt
      linarith
    | b2H =>
      simp only [nonPMNext, nonPMNextB2H]
      rw [nonPM_play_h1_payoff_ne σ₁ (by decide) t]
      simp only [GameTree.play, memberPayoff, fairNonPMRule.team_eq, mem_insert_iff,
        mem_singleton_iff, or_true, ↓reduceIte,
        fairNonPM_pay_pair_right (by decide : StarMember.h ≠ .b)]
      dsimp only [nonPMOffer] at hlt
      linarith
    | b2A =>
      simp only [nonPMNext, nonPMNextB2A]
      rw [nonPM_play_a1_payoff_ne σ₁ (by decide) t]
      simp only [GameTree.play, memberPayoff, fairNonPMRule.team_eq, mem_insert_iff,
        mem_singleton_iff, or_true, ↓reduceIte,
        fairNonPM_pay_pair_right (by decide : StarMember.a ≠ .b)]
      dsimp only [nonPMOffer] at hlt
      linarith
    | a2H =>
      simp only [nonPMNext, nonPMNextA2H]
      rw [nonPM_play_b2H_payoff_a σ₁ t]
      simp only [GameTree.play, memberPayoff, fairNonPMRule.team_eq, mem_insert_iff,
        mem_singleton_iff, or_true, ↓reduceIte,
        fairNonPM_pay_pair_right (by decide : StarMember.h ≠ .a)]
      dsimp only [nonPMOffer] at hlt
      linarith
    | a2NoH =>
      simp only [nonPMNext, nonPMNextA2NoH]
      rw [nonPM_play_b1_payoff_ne σ₁ (by decide) t]
      exact nonPM_play_b2A_payoff_a_nonpos σ₂ t hlt
    | h2 =>
      simp only [nonPMNext, nonPMNextH2]
      rw [nonPM_play_a2NoH_payoff_h σ₁ t]
      exact nonPM_play_a2H_payoff_h_nonpos σ₂ t hlt

private lemma nonPMProcedure_vp : HasVoluntaryParticipation nonPMProcedure := by
  intro e _ c hc
  dsimp only [prescribedOutcome, nonPMProcedure, nonPMTree] at hc
  by_cases hh2 : e .h < 2
  · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .h2) hh2, nonPMNextH2] at hc
    by_cases ha2 : e .a < 2
    · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .a2H) ha2, nonPMNextA2H,
        Option.some.injEq] at hc
      subst hc
      intro j hj
      simp only [fairNonPMRule.team_eq, mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl
      · simpa [fairNonPM_pay_pair_left (by decide : StarMember.h ≠ .a)] using hh2
      · simpa [fairNonPM_pay_pair_right (by decide : StarMember.h ≠ .a)] using ha2
    · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .a2H) ha2, nonPMNextA2H] at hc
      by_cases hb2 : e .b < 2
      · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .b2H) hb2, nonPMNextB2H,
          Option.some.injEq] at hc
        subst hc
        intro j hj
        simp only [fairNonPMRule.team_eq, mem_insert_iff, mem_singleton_iff] at hj
        rcases hj with rfl | rfl
        · simpa [fairNonPM_pay_pair_left (by decide : StarMember.h ≠ .b)] using hh2
        · simpa [fairNonPM_pay_pair_right (by decide : StarMember.h ≠ .b)] using hb2
      · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .b2H) hb2, nonPMNextB2H] at hc
        by_cases hh1 : e .h < 1
        · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .h1) hh1, nonPMNextH1,
            Option.some.injEq] at hc
          subst hc
          intro j hj
          simp only [fairNonPMRule.team_eq, mem_singleton_iff] at hj
          subst hj
          simpa [fairNonPM_pay_singleton .h] using hh1
        · simp [GameTree.play, nonPMPrescribed_eq_false (I := .h1) hh1, nonPMNextH1] at hc
  · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .h2) hh2, nonPMNextH2] at hc
    by_cases ha2 : e .a < 2
    · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .a2NoH) ha2, nonPMNextA2NoH] at hc
      by_cases hb2 : e .b < 2
      · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .b2A) hb2, nonPMNextB2A,
          Option.some.injEq] at hc
        subst hc
        intro j hj
        simp only [fairNonPMRule.team_eq, mem_insert_iff, mem_singleton_iff] at hj
        rcases hj with rfl | rfl
        · simpa [fairNonPM_pay_pair_left (by decide : StarMember.a ≠ .b)] using ha2
        · simpa [fairNonPM_pay_pair_right (by decide : StarMember.a ≠ .b)] using hb2
      · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .b2A) hb2, nonPMNextB2A] at hc
        by_cases ha1 : e .a < 1
        · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .a1) ha1, nonPMNextA1,
            Option.some.injEq] at hc
          subst hc
          intro j hj
          simp only [fairNonPMRule.team_eq, mem_singleton_iff] at hj
          subst hj
          simpa [fairNonPM_pay_singleton .a] using ha1
        · simp [GameTree.play, nonPMPrescribed_eq_false (I := .a1) ha1, nonPMNextA1] at hc
    · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .a2NoH) ha2, nonPMNextA2NoH] at hc
      by_cases hb1 : e .b < 1
      · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .b1) hb1, nonPMNextB1,
          Option.some.injEq] at hc
        subst hc
        intro j hj
        simp only [fairNonPMRule.team_eq, mem_singleton_iff] at hj
        subst hj
        simpa [fairNonPM_pay_singleton .b] using hb1
      · simp [GameTree.play, nonPMPrescribed_eq_false (I := .b1) hb1, nonPMNextB1] at hc

private lemma nonPMProcedure_none_iff (e : StarMember → ℝ) :
    prescribedOutcome nonPMProcedure e = none ↔
      (1 ≤ e .h ∧ 2 ≤ e .a ∧ 2 ≤ e .b) ∨
      (2 ≤ e .h ∧ 1 ≤ e .a ∧ 2 ≤ e .b) ∨
      (2 ≤ e .h ∧ 2 ≤ e .a ∧ 1 ≤ e .b) := by
  dsimp only [prescribedOutcome, nonPMProcedure, nonPMTree]
  by_cases hh2 : e .h < 2
  · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .h2) hh2, nonPMNextH2]
    by_cases ha2 : e .a < 2
    · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .a2H) ha2, nonPMNextA2H,
        reduceCtorEq, false_iff]
      rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> linarith
    · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .a2H) ha2, nonPMNextA2H]
      by_cases hb2 : e .b < 2
      · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .b2H) hb2, nonPMNextB2H,
          reduceCtorEq, false_iff]
        rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> linarith
      · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .b2H) hb2, nonPMNextB2H]
        by_cases hh1 : e .h < 1
        · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .h1) hh1, nonPMNextH1,
            reduceCtorEq, false_iff]
          rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> linarith
        · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .h1) hh1, nonPMNextH1,
            true_iff]
          left; exact ⟨by linarith, by linarith, by linarith⟩
  · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .h2) hh2, nonPMNextH2]
    by_cases ha2 : e .a < 2
    · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .a2NoH) ha2, nonPMNextA2NoH]
      by_cases hb2 : e .b < 2
      · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .b2A) hb2, nonPMNextB2A,
          reduceCtorEq, false_iff]
        rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> linarith
      · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .b2A) hb2, nonPMNextB2A]
        by_cases ha1 : e .a < 1
        · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .a1) ha1, nonPMNextA1,
            reduceCtorEq, false_iff]
          rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> linarith
        · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .a1) ha1, nonPMNextA1,
            true_iff]
          right; left; exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .a2NoH) ha2, nonPMNextA2NoH]
      by_cases hb1 : e .b < 1
      · simp only [GameTree.play, nonPMPrescribed_eq_true (I := .b1) hb1, nonPMNextB1,
          reduceCtorEq, false_iff]
        rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> linarith
      · simp only [GameTree.play, nonPMPrescribed_eq_false (I := .b1) hb1, nonPMNextB1,
          true_iff]
        right; right; exact ⟨by linarith, by linarith, by linarith⟩

private lemma nonPMProcedure_reliablyImplements :
    ReliablyImplements nonPMProcedure fairNonPMRule := by
  refine ⟨nonPMProcedure_vp, nonPMProcedure_menu_sub, ?_⟩
  rintro e _ ⟨c, ⟨S, hS, rfl⟩, hviab⟩
  by_contra hnot
  have hnone : prescribedOutcome nonPMProcedure e = none := Option.not_isSome_iff_eq_none.mp hnot
  have hcond := (nonPMProcedure_none_iff e).mp hnone
  have hpos : 0 < S.ncard := (ncard_pos (toFinite S)).mpr hS
  have hle : S.ncard ≤ 3 := star_univ_ncard ▸ ncard_le_ncard (subset_univ S)
  have hcases : S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rcases hS with ⟨x, hxS⟩
    have hlt := hviab x hxS
    change e x < shapleyShare nonPMProceeds S x at hlt
    rw [shapleyShare_nonPM_card1 h1 hxS] at hlt
    cases x <;> rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith
  · have hlt_all : ∀ x ∈ S, e x < 2 := fun x hxS ↦ by
      have hlt := hviab x hxS
      change e x < shapleyShare nonPMProceeds S x at hlt
      rwa [shapleyShare_nonPM_card2 h2 hxS] at hlt
    have htwo : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
      rcases hS with ⟨x, hxS⟩
      have hne' : (S \ {x}).Nonempty := by
        have hc : (S \ {x}).ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hxS
        exact (ncard_pos (toFinite _)).mp (by omega)
      rcases hne' with ⟨y, hyS, hyx⟩
      exact ⟨x, hxS, y, hyS, fun hEq ↦ hyx (hEq ▸ mem_singleton x)⟩
    rcases htwo with ⟨x, hxS, y, hyS, hxy⟩
    have hlt_x := hlt_all x hxS
    have hlt_y := hlt_all y hyS
    cases x <;> cases y <;>
      first
      | exact False.elim (hxy rfl)
      | (rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith)
  · have hS_univ : S = univ :=
      eq_of_subset_of_ncard_le (subset_univ S) (by rw [star_univ_ncard]; omega)
    subst hS_univ
    have hlt_h : e .h < 5 / 3 := by
      have h := hviab .h (mem_univ StarMember.h)
      change e .h < shapleyShare nonPMProceeds univ .h at h
      rwa [shapleyShare_nonPM_card3 h3 (mem_univ StarMember.h)] at h
    have hlt_a : e .a < 5 / 3 := by
      have h := hviab .a (mem_univ StarMember.a)
      change e .a < shapleyShare nonPMProceeds univ .a at h
      rwa [shapleyShare_nonPM_card3 h3 (mem_univ StarMember.a)] at h
    have hlt_b : e .b < 5 / 3 := by
      have h := hviab .b (mem_univ StarMember.b)
      change e .b < shapleyShare nonPMProceeds univ .b at h
      rwa [shapleyShare_nonPM_card3 h3 (mem_univ StarMember.b)] at h
    rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith

private lemma nonPMProcedure_stoppingCosts_isLeast :
    IsLeast (stoppingCosts nonPMProcedure) 5 := by
  refine ⟨?_, ?_⟩
  · let e₀ : StarMember → ℝ := fun i ↦ match i with | .h => 2 | .a => 2 | .b => 1
    refine ⟨e₀, fun i ↦ by cases i <;> norm_num [e₀], ?_, ?_⟩
    · exact (nonPMProcedure_none_iff e₀).mpr (Or.inr (Or.inr (by norm_num [e₀])))
    · rw [star_finsum_eq]; norm_num [e₀]
  · rintro _ ⟨e, -, hnone, rfl⟩
    rw [star_finsum_eq]
    rcases (nonPMProcedure_none_iff e).mp hnone with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith

/-- **Appendix C.4 (Fair division without population monotonicity)**
(`propNonPMBoundarySpec`, `online_appendix.tex` App. C.4): on `nonPMProceeds` (`1, 4, 5`), the
Shapley value is not population monotonic and $P(N) = 14/3$, yet an OSP procedure reliably
implements fair division with stopping cost $R(M) = 5 > 14/3$. -/
theorem prop_non_pm_boundary :
    ¬ IsShapleyPopMonotonic nonPMProceeds ∧
    potential nonPMProceeds univ = 14 / 3 ∧
    ∃ (b : DivisionRule nonPMProceeds) (M : Procedure.{0, 0} StarMember nonPMProceeds),
      IsFairDivisionRule nonPMProceeds b ∧
      IsOSPProcedure M ∧
      ReliablyImplements M b ∧
      IsLeast (stoppingCosts M) 5 :=
  ⟨nonPMProceeds_not_popMonotonic,
   potential_nonPM_univ,
   fairNonPMRule,
   nonPMProcedure,
   fun _ _ _ _ ↦ rfl,
   ⟨fun i t _ ↦ nonPMProcedure_obviouslyDominant i t, nonPMProcedure_vp⟩,
   nonPMProcedure_reliablyImplements,
   nonPMProcedure_stoppingCosts_isLeast⟩

end Deterrence
