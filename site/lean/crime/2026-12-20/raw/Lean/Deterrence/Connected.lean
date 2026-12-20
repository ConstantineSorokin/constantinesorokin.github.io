/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.NetworkExtras
import Deterrence.Recruitment

/-!
# Theorem 1 (Optimal Recruitment) and Corollary 1 (Connected Teams) (`v28`)

Proves the two network-specific recruitment optimality results for
*Strategic Fairness in Criminal Networks*
(`current version/main.tex` §§4–5 and `current version/online_appendix.tex` Appendix A.4):

- **Theorem 1** (`thm_optimal_recruitment`): optimal deterrence cost $R(M) \le P(N)$ across all
  OSP procedures, attained by reliable fair invitations with order-invariant Shapley plans;
- **Corollary 1** (`cor_connected_teams`):
  - Part (a) (Necessity: every connected team): every optimal OSP procedure recruits each
    connected team $B$ at its Shapley shares under some plan blocking all proper subteams of $B$;
  - Part (b) (Characterization for reliable OSP procedures): a reliable OSP procedure is optimal
    iff its essential contracts are precisely the Shapley divisions of connected teams.
-/

namespace Deterrence

open Set

/-! ## 1. Local Finite-Sum, Connectedness, and Potential Helpers -/

private lemma finsum_mem_nonneg_c {V : Type*} [Finite V] {s : Set V} {f : V → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ᶠ i ∈ s, f i := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum f hs]
  exact Finset.sum_nonneg fun i hi ↦ hf i (hs.mem_toFinset.mp hi)

private lemma finsum_mem_le_c {V : Type*} [Finite V] {s : Set V} {f g : V → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ᶠ i ∈ s, f i) ≤ ∑ᶠ i ∈ s, g i := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum f hs, finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_le_sum fun i hi ↦ h i (hs.mem_toFinset.mp hi)

private lemma finsum_mem_lt_c {V : Type*} [Finite V] {s : Set V} (hne : s.Nonempty) {f g : V → ℝ}
    (h : ∀ i ∈ s, f i < g i) : (∑ᶠ i ∈ s, f i) < ∑ᶠ i ∈ s, g i := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum f hs, finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_lt_sum_of_nonempty (hs.toFinset_nonempty.mpr hne) fun i hi ↦
    h i (hs.mem_toFinset.mp hi)

private lemma finsum_mem_split_singleton_c {V : Type*} [Finite V] {A : Set V} {i : V}
    (hi : i ∈ A) (f : V → ℝ) :
    f i + (∑ᶠ j ∈ A \ {i}, f j) = ∑ᶠ j ∈ A, f j := by
  have h := finsum_mem_add_sdiff (f := f) (singleton_subset_iff.mpr hi) (toFinite A)
  rwa [finsum_mem_singleton] at h

private lemma finsum_mem_const_c {V : Type*} [Finite V] (s : Set V) (c : ℝ) :
    (∑ᶠ _ ∈ s, c) = (s.ncard : ℝ) * c := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, ← ncard_eq_toFinset_card s hs,
    nsmul_eq_mul]

private lemma eq_of_le_of_finsum_eq {V : Type*} [Finite V] {s : Set V} {f g : V → ℝ}
    (hle : ∀ i ∈ s, f i ≤ g i) (hsum : (∑ᶠ i ∈ s, f i) = ∑ᶠ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  intro i hi
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i hi) hne
  have hsf := finsum_mem_split_singleton_c hi f
  have hsg := finsum_mem_split_singleton_c hi g
  have hrest : (∑ᶠ j ∈ s \ {i}, f j) ≤ ∑ᶠ j ∈ s \ {i}, g j :=
    finsum_mem_le_c fun j hj ↦ hle j hj.1
  linarith

private def netAdj {V : Type*} (G : Network V) (X : Set V) (u w : V) : Prop :=
  u ∈ X ∧ w ∈ X ∧ 0 < G.g u w

private lemma netAdj_symm {V : Type*} {G : Network V} {X : Set V} {u w : V}
    (h : netAdj G X u w) : netAdj G X w u :=
  ⟨h.2.1, h.1, G.symm u w ▸ h.2.2⟩

private lemma reflTransGen_netAdj_symm {V : Type*} {G : Network V} {X : Set V} {x y : V}
    (h : Relation.ReflTransGen (netAdj G X) x y) :
    Relation.ReflTransGen (netAdj G X) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head (netAdj_symm hbc)

private lemma reflTransGen_netAdj_mono {V : Type*} {G : Network V} {X Y : Set V}
    (hXY : X ⊆ Y) {x y : V} (h : Relation.ReflTransGen (netAdj G X) x y) :
    Relation.ReflTransGen (netAdj G Y) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hXY hbc.1, hXY hbc.2.1, hbc.2.2⟩

private lemma exists_crossing_edge_of_connected {V : Type*} {G : Network V} {B T : Set V}
    (hB : IsConnectedSubnetwork G B) (hT_ne : T.Nonempty) (hTB : T ⊆ B)
    (hBT : (B \ T).Nonempty) :
    ∃ i ∈ T, ∃ j ∈ B \ T, 0 < G.g i j := by
  rcases hT_ne with ⟨a, haT⟩
  rcases hBT with ⟨b, hbB, hbT⟩
  have hpath : Relation.ReflTransGen (netAdj G B) a b := hB.2 a (hTB haT) b hbB
  suffices h : ∀ x : V, Relation.ReflTransGen (netAdj G B) a x →
      x ∈ B → x ∉ T → ∃ i ∈ T, ∃ j ∈ B \ T, 0 < G.g i j from
    h b hpath hbB hbT
  intro x hx
  induction hx with
  | refl =>
    intro _ ha_not
    exact False.elim (ha_not haT)
  | @tail u z _ huz ih =>
    intro hzB hzT
    by_cases huT : u ∈ T
    · exact ⟨u, huT, z, ⟨hzB, hzT⟩, huz.2.2⟩
    · exact ih huz.1 huT

private def connectedComp {V : Type*} (G : Network V) (A : Set V) (x : V) : Set V :=
  {y : V | y ∈ A ∧ Relation.ReflTransGen (netAdj G A) x y}

private lemma connectedComp_subset {V : Type*} (G : Network V) (A : Set V) (x : V) :
    connectedComp G A x ⊆ A :=
  fun _ hy ↦ hy.1

private lemma mem_connectedComp_self {V : Type*} (G : Network V) {A : Set V} {x : V}
    (hx : x ∈ A) : x ∈ connectedComp G A x :=
  ⟨hx, .refl⟩

private lemma connectedComp_isConnected {V : Type*} (G : Network V) {A : Set V} {x : V}
    (hx : x ∈ A) : IsConnectedSubnetwork G (connectedComp G A x) := by
  let K := connectedComp G A x
  have hlift : ∀ {y : V}, Relation.ReflTransGen (netAdj G A) x y →
      Relation.ReflTransGen (netAdj G K) x y := by
    intro y h
    induction h with
    | refl => exact .refl
    | @tail z w hxz hzw ih =>
      exact ih.tail ⟨⟨hzw.1, hxz⟩, ⟨hzw.2.1, hxz.tail hzw⟩, hzw.2.2⟩
  refine ⟨⟨x, mem_connectedComp_self G hx⟩, fun u hu w hw ↦ ?_⟩
  exact (reflTransGen_netAdj_symm (hlift hu.2)).trans (hlift hw.2)

private lemma connectedComp_no_crossing {V : Type*} (G : Network V) {A : Set V} {x : V} :
    ∀ u ∈ connectedComp G A x, ∀ w ∈ A \ connectedComp G A x, G.g u w = 0 := by
  intro u hu w hw
  by_contra hne
  have hpos : 0 < G.g u w := lt_of_le_of_ne (G.nonneg u w) (Ne.symm hne)
  exact hw.2 ⟨hw.1, hu.2.tail ⟨hu.1, hw.1, hpos⟩⟩

private lemma connectedComp_subset_of_no_crossing {V : Type*} (G : Network V) {A U : Set V}
    (hno : ∀ u ∈ U, ∀ w ∈ A \ U, G.g u w = 0) {x : V} (hx : x ∈ U) :
    connectedComp G A x ⊆ U := by
  rintro y ⟨hyA, hpath⟩
  induction hpath with
  | refl => exact hx
  | @tail u z _ huz ih =>
    have huU : u ∈ U := ih huz.1
    by_contra hzU
    have h0 := hno u huU z ⟨huz.2.1, hzU⟩
    linarith [huz.2.2]

private lemma mem_connectedComp_symm {V : Type*} (G : Network V) {A : Set V} {x y : V}
    (hx : x ∈ A) (hy : y ∈ connectedComp G A x) : x ∈ connectedComp G A y :=
  ⟨hx, reflTransGen_netAdj_symm hy.2⟩

private lemma mem_menu_of_prescribedOutcome {V : Type*} {v : Set V → ℝ}
    {M : Procedure V v} {e : V → ℝ} {c : Contract v}
    (hc : prescribedOutcome M e = some c) : c ∈ M.menu := by
  have hp := play_mem_path M.protocol.tree (fun j ↦ M.prescribed j (e j))
  change Nonempty (TreePath M.protocol.tree (.term (prescribedOutcome M e))) at hp
  rwa [hc] at hp

private lemma stoppingCosts_bddBelow {V : Type*} [Finite V] {v : Set V → ℝ}
    (M : Procedure V v) : BddBelow (stoppingCosts M) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨e, he, _, rfl⟩
  rw [← finsum_mem_univ]
  exact finsum_mem_nonneg_c fun i _ ↦ he i

private lemma potential_lqProceeds_pos {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1) {A : Set V} (hA : A.Nonempty) :
    0 < potential (lqProceeds G η) A := by
  obtain ⟨hv0, hwalks, hγ_nn, -, -, -, -, -, -, -, hbud, -⟩ :=
    prop_walks_and_gains_v28 G η hη hρ
  rcases hA with ⟨i, hiA⟩
  have hv_nn : ∀ S : Set V, 0 ≤ lqProceeds G η S := fun S ↦ by
    rw [hwalks S]
    exact finsum_mem_nonneg_c fun D _ ↦ hγ_nn D
  have hid := potential_identity (lqProceeds G η) hv0 A i hiA
  have hsh_pos : 0 < shapleyShare (lqProceeds G η) A i := ((hbud A A Subset.rfl).1 i hiA).1
  have hpot_nn : 0 ≤ potential (lqProceeds G η) (A \ {i}) := potential_nonneg hv_nn (A \ {i})
  linarith

private lemma potential_le_of_blocks_all_shapley {V : Type*} [Finite V] {v : Set V → ℝ}
    (hv0 : v ∅ = 0) {e : V → ℝ}
    (hblk : ∀ T : Set V, T.Nonempty → ∃ i ∈ T, shapleyShare v T i ≤ e i)
    (A : Set V) :
    potential v A ≤ ∑ᶠ i ∈ A, e i := by
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n → potential v B ≤ ∑ᶠ i ∈ B, e i from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    rcases B.eq_empty_or_nonempty with rfl | hB_ne
    · rw [potential_empty, finsum_mem_empty]
    · rcases hblk B hB_ne with ⟨i, hiB, hle⟩
      have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
      have hih := ih _ hlt (B \ {i}) rfl
      have hid := potential_identity v hv0 B i hiB
      have hsplit := finsum_mem_split_singleton_c hiB e
      linarith

/-! ## 2. Theorem 1 (Optimal Recruitment) (`main.tex` §4) -/

/-- **Theorem 1 (Optimal recruitment)** (`thmOptimalRecruitmentSpec`; `main.tex` §4): in the
linear-quadratic network model, $R(M) \le P(N)$ across all OSP procedures, attained by reliable
fair invitations in any order with order-invariant cheapest stopping plans. -/
theorem thm_optimal_recruitment :
    ∀ (V : Type) [Finite V] (G : Network V) (η : ℝ),
      0 < η → η * spectralRadius G < 1 →
        let v := lqProceeds G η
        (∀ M : Procedure.{0, 0} V v, IsOSPProcedure M →
          (∃ e : V → ℝ, IsPlan e ∧ prescribedOutcome M e = none ∧
            (∑ᶠ i : V, e i) ≤ potential v univ) ∧
          stoppingCost M ≤ potential v univ) ∧
        (∃ b : DivisionRule v, IsFairDivisionRule v b ∧
          ∀ order : List V, IsOrderOf (univ : Set V) order →
            ∃ M : Procedure.{0, 0} V v,
              IsInvitationsProcedure b univ order M ∧
              IsOSPProcedure M ∧
              IsReliable M ∧
              IsLeast (stoppingCosts M) (potential v univ) ∧
              ∀ σ : Fin (univ : Set V).ncard ≃ V,
                IsPlan (shapleyPlan v σ) ∧
                prescribedOutcome M (shapleyPlan v σ) = none ∧
                (∑ᶠ i : V, shapleyPlan v σ i) = potential v univ) := by
  intro V _ G η hη hρ
  obtain ⟨hv0, -, -, hsolo, -, -, -, -, -, -, hbud, -⟩ :=
    prop_walks_and_gains_v28 G η hη hρ
  have hpos : ∀ i : V, 0 < lqProceeds G η {i} := fun i ↦ by linarith [(hsolo i).2]
  have hpm : IsShapleyPopMonotonic (lqProceeds G η) :=
    fun T A hTA i hi ↦ ((hbud T A hTA).1 i hi).2
  exact thm_pop_monotonic_opt V (lqProceeds G η) hv0 hpos hpm

/-! ## 3. Corollary 1 Part (a) — Necessity: Every Connected Team (`App. A.4`) -/

private lemma cor_connected_slice_none {V : Type*} [Finite V] {G : Network V} {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1)
    {M : Procedure V (lqProceeds G η)} (hOSP : IsOSPProcedure M)
    {B A : Set V} (hB : IsConnectedSubnetwork G B) (hBA : B ⊆ A)
    {e₀ : V → ℝ} (he₀ : ∀ j ∉ A, 0 ≤ e₀ j)
    (hexcl : ∀ e : V → ℝ,
      (∀ j ∉ A, e j = e₀ j) →
      (∀ j ∈ B, 0 ≤ e j ∧ e j < shapleyShare (lqProceeds G η) A j) →
      (∀ j ∈ A \ B, 0 ≤ e j ∧ e j ≤ shapleyShare (lqProceeds G η) A j) →
      ∀ c : Contract (lqProceeds G η), prescribedOutcome M e = some c → c.team ⊆ A)
    (hno_rec : ¬ ∃ (e : V → ℝ) (c : Contract (lqProceeds G η)),
      IsPlan e ∧
      (∀ T : Set V, T.Nonempty → T ⊂ B → BlocksTeam M.menu e T) ∧
      prescribedOutcome M e = some c ∧
      c.team = B ∧
      ∀ i ∈ B, c.pay i = shapleyShare (lqProceeds G η) B i) :
    ∃ d : V → ℝ,
      (∀ j ∉ A, d j = e₀ j) ∧
      (∀ j ∈ B, 0 ≤ d j ∧ d j < shapleyShare (lqProceeds G η) A j) ∧
      (∀ j ∈ A \ B, 0 ≤ d j ∧ d j ≤ shapleyShare (lqProceeds G η) A j) ∧
      prescribedOutcome M d = none := by
  classical
  let v := lqProceeds G η
  let c : V → ℝ := shapleyShare v A
  obtain ⟨hv0, -, -, -, -, -, -, -, -, -, hbud, hslack⟩ :=
    prop_walks_and_gains_v28 G η hη hρ
  have hc_pos : ∀ j ∈ A, 0 < c j := fun j hj ↦ ((hbud A A Subset.rfl).1 j hj).1
  have hB_pos : (0 : ℝ) < (B.ncard : ℝ) :=
    Nat.cast_pos.mpr ((ncard_pos (toFinite B)).mpr hB.1)
  let badU : Set (Set V) := {U : Set V | U ⊆ A ∧ (U ∩ B).Nonempty ∧ (B \ U).Nonempty}
  have hbad_pos : ∀ U ∈ badU, 0 < (∑ᶠ j ∈ U, c j) - v U := by
    rintro U ⟨hUA, hUB, hBU⟩
    rw [(hslack A U hUA).2]
    have hdiff_ne : (B \ (U ∩ B)).Nonempty := by
      rcases hBU with ⟨x, hxB, hxU⟩
      exact ⟨x, hxB, fun h ↦ hxU h.1⟩
    obtain ⟨i, hiUB, j, hjB, hg⟩ :=
      exists_crossing_edge_of_connected hB hUB inter_subset_right hdiff_ne
    have hjU : j ∉ U := fun hjU ↦ hjB.2 ⟨hjU, hjB.1⟩
    exact ⟨i, hiUB.1, j, ⟨hBA hjB.1, hjU⟩, hg⟩
  let posSet : Set ℝ :=
    c '' B ∪ (fun U ↦ ((∑ᶠ j ∈ U, c j) - v U) / (B.ncard : ℝ)) '' badU
  have hpos_fin : posSet.Finite :=
    ((toFinite B).image c).union ((toFinite badU).image _)
  have hpos_ne : posSet.Nonempty := by
    rcases hB.1 with ⟨i₀, hi₀⟩
    exact ⟨c i₀, Or.inl ⟨i₀, hi₀, rfl⟩⟩
  obtain ⟨m, hm_mem, hm_min⟩ := Set.exists_min_image posSet id hpos_fin hpos_ne
  have hm_pos : 0 < m := by
    rcases hm_mem with ⟨j, hjB, rfl⟩ | ⟨U, hU, rfl⟩
    · exact hc_pos j (hBA hjB)
    · exact div_pos (hbad_pos U hU) hB_pos
  let δ : ℝ := m / 2
  have hδ_pos : 0 < δ := half_pos hm_pos
  have hδ_lt_m : δ < m := by dsimp only [δ]; linarith
  have hδ_lt_c : ∀ j ∈ B, δ < c j := fun j hjB ↦ by
    have hle : m ≤ c j := hm_min _ (Or.inl ⟨j, hjB, rfl⟩)
    linarith
  have hδ_slack : ∀ U ∈ badU, (B.ncard : ℝ) * δ < (∑ᶠ j ∈ U, c j) - v U := by
    intro U hU
    have hle : m ≤ ((∑ᶠ j ∈ U, c j) - v U) / (B.ncard : ℝ) :=
      hm_min _ (Or.inr ⟨U, hU, rfl⟩)
    have hlt : δ < ((∑ᶠ j ∈ U, c j) - v U) / (B.ncard : ℝ) := by linarith
    exact (lt_div_iff₀' hB_pos).mp hlt
  let S_slice : Set (V → ℝ) :=
    {e | (∀ j ∉ A, e j = e₀ j) ∧ (∀ j ∈ A \ B, e j = c j) ∧
      ∀ j ∈ B, c j - δ < e j ∧ e j < c j}
  have hslice_in_E : ∀ e ∈ S_slice,
      (∀ j ∉ A, e j = e₀ j) ∧
      (∀ j ∈ B, 0 ≤ e j ∧ e j < c j) ∧
      (∀ j ∈ A \ B, 0 ≤ e j ∧ e j ≤ c j) := by
    rintro e ⟨hout, hAB, hBin⟩
    refine ⟨hout, fun j hjB ↦ ?_, fun j hjAB ↦ ?_⟩
    · rcases hBin j hjB with ⟨h1, h2⟩
      exact ⟨by linarith [hδ_lt_c j hjB], h2⟩
    · rw [hAB j hjAB]
      exact ⟨(hc_pos j hjAB.1).le, le_rfl⟩
  have hslice_plan : ∀ e ∈ S_slice, IsPlan e := by
    intro e he j
    rcases hslice_in_E e he with ⟨hout, hBin, hAB⟩
    by_cases hjA : j ∈ A
    · by_cases hjB : j ∈ B
      · exact (hBin j hjB).1
      · exact (hAB j ⟨hjA, hjB⟩).1
    · rw [hout j hjA]
      exact he₀ j hjA
  have hslice_contains_B : ∀ e ∈ S_slice, ∀ q : Contract v,
      q.team ⊆ A → q.IsViable e → B ⊆ q.team := by
    intro e ⟨_, hAB, hBin⟩ q hqA hq_viab
    by_contra hnot_sub
    have hBU : (B \ q.team).Nonempty := by
      by_contra hempty
      exact hnot_sub fun x hxB ↦ by
        by_contra hxU
        exact hempty ⟨x, hxB, hxU⟩
    by_cases hUB : (q.team ∩ B).Nonempty
    · have hbad : q.team ∈ badU := ⟨hqA, hUB, hBU⟩
      have hdisj : Disjoint (q.team ∩ B) (q.team \ B) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have hsplit_q : (∑ᶠ j ∈ q.team, q.pay j) =
          (∑ᶠ j ∈ q.team ∩ B, q.pay j) + ∑ᶠ j ∈ q.team \ B, q.pay j := by
        rw [← finsum_mem_union hdisj (toFinite _) (toFinite _), inter_union_sdiff]
      have hsplit_c : (∑ᶠ j ∈ q.team, c j) =
          (∑ᶠ j ∈ q.team ∩ B, c j) + ∑ᶠ j ∈ q.team \ B, c j := by
        rw [← finsum_mem_union hdisj (toFinite _) (toFinite _), inter_union_sdiff]
      have hle_in : (∑ᶠ j ∈ q.team ∩ B, (c j - δ)) ≤ ∑ᶠ j ∈ q.team ∩ B, q.pay j :=
        finsum_mem_le_c fun j hj ↦ by linarith [(hBin j hj.2).1, hq_viab j hj.1]
      rw [finsum_mem_sub_distrib _ _ (toFinite (q.team ∩ B)),
        finsum_mem_const_c (q.team ∩ B) δ] at hle_in
      have hle_out : (∑ᶠ j ∈ q.team \ B, c j) ≤ ∑ᶠ j ∈ q.team \ B, q.pay j :=
        finsum_mem_le_c fun j hj ↦ by
          have hvj := hq_viab j hj.1
          rw [hAB j ⟨hqA hj.1, hj.2⟩] at hvj
          exact hvj.le
      have hcard_le : ((q.team ∩ B).ncard : ℝ) ≤ (B.ncard : ℝ) :=
        Nat.cast_le.mpr (ncard_le_ncard inter_subset_right)
      have hmul_le : ((q.team ∩ B).ncard : ℝ) * δ ≤ (B.ncard : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hcard_le hδ_pos.le
      have hsl := hδ_slack q.team hbad
      rw [q.pay_sum] at hsplit_q
      linarith
    · have hlt : (∑ᶠ j ∈ q.team, c j) < ∑ᶠ j ∈ q.team, q.pay j :=
        finsum_mem_lt_c q.nonempty fun j hj ↦ by
          have hjnotB : j ∉ B := fun hjB ↦ hUB ⟨j, hj, hjB⟩
          have hvj := hq_viab j hj
          rwa [hAB j ⟨hqA hj, hjnotB⟩] at hvj
      have hcore : v q.team ≤ ∑ᶠ j ∈ q.team, c j := (hbud q.team A hqA).2
      rw [q.pay_sum] at hlt
      linarith
  have hslice_blocks_proper : ∀ e ∈ S_slice,
      ∀ T : Set V, T.Nonempty → T ⊂ B → BlocksTeam M.menu e T := by
    intro e he T _ hTB q _ hq_team hq_viab
    have hB_sub : B ⊆ q.team :=
      hslice_contains_B e he q (hq_team ▸ hTB.subset.trans hBA) hq_viab
    rw [hq_team] at hB_sub
    exact hTB.not_subset hB_sub
  by_contra hnone
  push Not at hnone
  have hrec_slice : ∀ e ∈ S_slice, ∃ q : Contract v, prescribedOutcome M e = some q := by
    intro e he
    rcases hslice_in_E e he with ⟨h1, h2, h3⟩
    exact Option.ne_none_iff_exists'.mp (hnone e h1 h2 h3)
  let e_mid : V → ℝ := fun j ↦ if j ∈ B then c j - δ / 2 else if j ∈ A then c j else e₀ j
  have he_mid_mem : e_mid ∈ S_slice := by
    refine ⟨fun j hjA ↦ ?_, fun j hjAB ↦ ?_, fun j hjB ↦ ?_⟩
    · have hjB : j ∉ B := fun h ↦ hjA (hBA h)
      simp [e_mid, hjA, hjB]
    · simp [e_mid, hjAB.1, hjAB.2]
    · simp only [e_mid, if_pos hjB]
      constructor <;> linarith
  rcases hrec_slice e_mid he_mid_mem with ⟨q₀, hq₀⟩
  have hq₀_sub : q₀.team ⊆ A := by
    rcases hslice_in_E e_mid he_mid_mem with ⟨h1, h2, h3⟩
    exact hexcl e_mid h1 h2 h3 q₀ hq₀
  have hq₀_viab : q₀.IsViable e_mid := hOSP.2 e_mid (hslice_plan e_mid he_mid_mem) q₀ hq₀
  have hB_sub_q₀ : B ⊆ q₀.team := hslice_contains_B e_mid he_mid_mem q₀ hq₀_sub hq₀_viab
  have hpay_ge : ∀ i ∈ B, c i ≤ q₀.pay i := by
    intro i hiB
    have hlt_all : ∀ t : ℝ, c i - δ < t → t < c i → t < q₀.pay i := by
      intro t ht1 ht2
      let e_t : V → ℝ := Function.update e_mid i t
      have he_t_mem : e_t ∈ S_slice := by
        refine ⟨fun j hjA ↦ ?_, fun j hjAB ↦ ?_, fun j hjB ↦ ?_⟩
        · have hji : j ≠ i := fun hEq ↦ hjA (hEq ▸ hBA hiB)
          simp [e_t, Function.update_of_ne hji, he_mid_mem.1 j hjA]
        · have hji : j ≠ i := fun hEq ↦ hjAB.2 (hEq ▸ hiB)
          simp [e_t, Function.update_of_ne hji, he_mid_mem.2.1 j hjAB]
        · by_cases hji : j = i
          · subst hji
            simp only [e_t, Function.update_self]
            exact ⟨ht1, ht2⟩
          · simp only [e_t, Function.update_of_ne hji]
            exact he_mid_mem.2.2 j hjB
      rcases hrec_slice e_t he_t_mem with ⟨q_t, hq_t⟩
      have hqt_sub : q_t.team ⊆ A := by
        rcases hslice_in_E e_t he_t_mem with ⟨h1, h2, h3⟩
        exact hexcl e_t h1 h2 h3 q_t hq_t
      have hqt_viab : q_t.IsViable e_t := hOSP.2 e_t (hslice_plan e_t he_t_mem) q_t hq_t
      have hi_qt : i ∈ q_t.team := hslice_contains_B e_t he_t_mem q_t hqt_sub hqt_viab hiB
      have hpay_eq : q₀.pay i = q_t.pay i := by
        by_cases hEq : prescribedOutcome M e_mid = prescribedOutcome M e_t
        · rw [hq₀, hq_t] at hEq
          injection hEq with hq_eq
          exact congrArg (fun q : Contract v ↦ q.pay i) hq_eq
        · rcases exists_firstDisagreement_of_play_ne hEq with ⟨k, hk⟩
          rcases firstDisagreement_spec M.protocol.perfect_recall hk with
            ⟨_, _, _, _, _, hact_ne, -, -⟩
          have hki : k = i := by
            by_contra hne_ki
            have he_eq : e_mid k = e_t k := by simp [e_t, Function.update_of_ne hne_ki]
            exact hact_ne (by simp [he_eq])
          subst hki
          exact (first_disagreement_payoffs hOSP (hslice_plan e_mid he_mid_mem)
            (hslice_plan e_t he_t_mem) hk).1 q₀ q_t hq₀ hq_t (hB_sub_q₀ hiB) hi_qt
      have hv_t := hqt_viab i hi_qt
      simp only [e_t, Function.update_self] at hv_t
      linarith
    by_contra hlt_q
    push Not at hlt_q
    let t := max (c i - δ / 2) ((q₀.pay i + c i) / 2)
    have ht1 : c i - δ < t := (by linarith : c i - δ < c i - δ / 2).trans_le (le_max_left _ _)
    have ht2 : t < c i := max_lt (by linarith) (by linarith)
    have ht3 : q₀.pay i < t :=
      (by linarith : q₀.pay i < (q₀.pay i + c i) / 2).trans_le (le_max_right _ _)
    linarith [hlt_all t ht1 ht2]
  have hq₀_team : q₀.team = B := by
    refine Subset.antisymm ?_ hB_sub_q₀
    by_contra hnot_sub
    have hdiff_ne : (q₀.team \ B).Nonempty := by
      by_contra hempty
      exact hnot_sub fun x hx ↦ by
        by_contra hxB
        exact hempty ⟨x, hx, hxB⟩
    have hsplit_q : (∑ᶠ j ∈ q₀.team, q₀.pay j) =
        (∑ᶠ j ∈ B, q₀.pay j) + ∑ᶠ j ∈ q₀.team \ B, q₀.pay j := by
      rw [← finsum_mem_union disjoint_sdiff_self_right (toFinite B) (toFinite _),
        union_sdiff_cancel hB_sub_q₀]
    have hsplit_c : (∑ᶠ j ∈ q₀.team, c j) =
        (∑ᶠ j ∈ B, c j) + ∑ᶠ j ∈ q₀.team \ B, c j := by
      rw [← finsum_mem_union disjoint_sdiff_self_right (toFinite B) (toFinite _),
        union_sdiff_cancel hB_sub_q₀]
    have hle_B : (∑ᶠ j ∈ B, c j) ≤ ∑ᶠ j ∈ B, q₀.pay j := finsum_mem_le_c hpay_ge
    have hlt_diff : (∑ᶠ j ∈ q₀.team \ B, c j) < ∑ᶠ j ∈ q₀.team \ B, q₀.pay j :=
      finsum_mem_lt_c hdiff_ne fun j hj ↦ by
        have hvj := hq₀_viab j hj.1
        rwa [he_mid_mem.2.1 j ⟨hq₀_sub hj.1, hj.2⟩] at hvj
    have hcore : v q₀.team ≤ ∑ᶠ j ∈ q₀.team, c j := (hbud q₀.team A hq₀_sub).2
    rw [q₀.pay_sum] at hsplit_q
    linarith
  have hpay_sh : ∀ i ∈ B, q₀.pay i = shapleyShare v B i := by
    have hle_sh : ∀ i ∈ B, shapleyShare v B i ≤ q₀.pay i := fun i hiB ↦
      (((hbud B A hBA).1 i hiB).2).trans (hpay_ge i hiB)
    have hsum_eq : (∑ᶠ i ∈ B, shapleyShare v B i) = ∑ᶠ i ∈ B, q₀.pay i := by
      rw [shapleyShare_sum hv0 B, ← hq₀_team, q₀.pay_sum]
    intro i hiB
    exact (eq_of_le_of_finsum_eq hle_sh hsum_eq i hiB).symm
  exact hno_rec ⟨e_mid, q₀, hslice_plan e_mid he_mid_mem,
    hslice_blocks_proper e_mid he_mid_mem, hq₀, hq₀_team, hpay_sh⟩

private lemma cor_connected_pool_cheap_stopping {V : Type*} [Finite V] {G : Network V} {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1)
    {M : Procedure V (lqProceeds G η)} (hOSP : IsOSPProcedure M)
    {B : Set V} (hB : IsConnectedSubnetwork G B)
    (hno_rec : ¬ ∃ (e : V → ℝ) (c : Contract (lqProceeds G η)),
      IsPlan e ∧
      (∀ T : Set V, T.Nonempty → T ⊂ B → BlocksTeam M.menu e T) ∧
      prescribedOutcome M e = some c ∧
      c.team = B ∧
      ∀ i ∈ B, c.pay i = shapleyShare (lqProceeds G η) B i) :
    ∀ (A : Set V), B ⊆ A →
      ∀ (e₀ : V → ℝ), (∀ j ∉ A, 0 ≤ e₀ j) →
      (∀ e : V → ℝ,
        (∀ j ∉ A, e j = e₀ j) →
        (∀ j ∈ B, 0 ≤ e j ∧ e j < shapleyShare (lqProceeds G η) A j) →
        (∀ j ∈ A \ B, 0 ≤ e j ∧ e j ≤ shapleyShare (lqProceeds G η) A j) →
        ∀ c : Contract (lqProceeds G η), prescribedOutcome M e = some c → c.team ⊆ A) →
      ∃ e : V → ℝ,
        IsPlan e ∧
        (∀ j ∉ A, e j = e₀ j) ∧
        prescribedOutcome M e = none ∧
        (∑ᶠ j ∈ A, e j) < potential (lqProceeds G η) A := by
  classical
  let v := lqProceeds G η
  obtain ⟨hv0, -, -, hsolo, -, -, -, -, -, hdrop, hbud, -⟩ :=
    prop_walks_and_gains_v28 G η hη hρ
  have hsolo_nn : ∀ i : V, 0 ≤ v {i} := fun i ↦ by linarith [(hsolo i).2]
  have hpm : IsShapleyPopMonotonic v := fun T S hTS i hi ↦ ((hbud T S hTS).1 i hi).2
  suffices h : ∀ n : ℕ, ∀ (A : Set V), A.ncard = n → B ⊆ A →
      ∀ (e₀ : V → ℝ), (∀ j ∉ A, 0 ≤ e₀ j) →
      (∀ e : V → ℝ,
        (∀ j ∉ A, e j = e₀ j) →
        (∀ j ∈ B, 0 ≤ e j ∧ e j < shapleyShare v A j) →
        (∀ j ∈ A \ B, 0 ≤ e j ∧ e j ≤ shapleyShare v A j) →
        ∀ c : Contract v, prescribedOutcome M e = some c → c.team ⊆ A) →
      ∃ e : V → ℝ,
        IsPlan e ∧
        (∀ j ∉ A, e j = e₀ j) ∧
        prescribedOutcome M e = none ∧
        (∑ᶠ j ∈ A, e j) < potential v A from
    fun A hBA e₀ he₀ hexcl ↦ h A.ncard A rfl hBA e₀ he₀ hexcl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hcard hBA e₀ he₀ hexcl
    let E : Set (V → ℝ) :=
      {e | (∀ j ∉ A, e j = e₀ j) ∧
        (∀ j ∈ B, 0 ≤ e j ∧ e j < shapleyShare v A j) ∧
        (∀ j ∈ A \ B, 0 ≤ e j ∧ e j ≤ shapleyShare v A j)}
    have hE_plan : ∀ e ∈ E, IsPlan e := by
      intro e he j
      by_cases hjA : j ∈ A
      · by_cases hjB : j ∈ B
        · exact (he.2.1 j hjB).1
        · exact (he.2.2 j ⟨hjA, hjB⟩).1
      · rw [he.1 j hjA]
        exact he₀ j hjA
    obtain ⟨d, hd1, hd2, hd3, hd_none⟩ :=
      cor_connected_slice_none hη hρ hOSP hB hBA he₀ hexcl hno_rec
    have hd_mem : d ∈ E := ⟨hd1, hd2, hd3⟩
    by_cases hvar : ∃ e₁ ∈ E, ∃ e₂ ∈ E, prescribedOutcome M e₁ ≠ prescribedOutcome M e₂
    · rcases pay_bound_on_box hOSP hE_plan hd_mem hd_none hvar with
        ⟨i, d', hd'_mem, hd'_ne, hcap⟩
      have hiA : i ∈ A := by
        by_contra hi
        exact hd'_ne ((hd'_mem.1 i hi).trans (hd_mem.1 i hi).symm)
      let m_i : ℝ := max (d i) (d' i)
      have hm_nn : 0 ≤ m_i := (hE_plan d hd_mem i).trans (le_max_left (d i) (d' i))
      let A' := A \ {i}
      let e₀' : V → ℝ := Function.update e₀ i m_i
      have he₀' : ∀ j ∉ A', 0 ≤ e₀' j := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simpa [e₀'] using hm_nn
        · have hjA : j ∉ A := fun h ↦ hj ⟨h, hji⟩
          simpa [e₀', Function.update_of_ne hji] using he₀ j hjA
      by_cases hiB : i ∈ B
      · have hm_lt : m_i < shapleyShare v A i :=
          max_lt (hd_mem.2.1 i hiB).2 (hd'_mem.2.1 i hiB).2
        have hbox_sub : ∀ e : V → ℝ, (∀ j ∉ A', e j = e₀' j) →
            (∀ j ∈ A', 0 ≤ e j ∧ e j ≤ shapleyShare v A' j) → e ∈ E := by
          intro e he_out he_in
          refine ⟨fun j hjA ↦ ?_, fun j hjB ↦ ?_, fun j hjAB ↦ ?_⟩
          · have hji : j ≠ i := fun hEq ↦ hjA (hEq ▸ hiA)
            have hjA' : j ∉ A' := fun h ↦ hjA h.1
            rw [he_out j hjA']
            simp [e₀', Function.update_of_ne hji]
          · by_cases hji : j = i
            · subst hji
              rw [he_out j (fun h ↦ h.2 rfl)]
              simpa [e₀'] using And.intro hm_nn hm_lt
            · have hjA' : j ∈ A' := ⟨hBA hjB, hji⟩
              have hdrop_pos : 0 < shapleyShare v A j - shapleyShare v A' j := by
                rw [(hdrop A j i (hBA hjB) hiA hji).2.2]
                exact reflTransGen_netAdj_mono hBA (hB.2 j hjB i hiB)
              exact ⟨(he_in j hjA').1, by linarith [(he_in j hjA').2]⟩
          · have hji : j ≠ i := fun hEq ↦ hjAB.2 (hEq ▸ hiB)
            have hjA' : j ∈ A' := ⟨hjAB.1, hji⟩
            exact ⟨(he_in j hjA').1, (he_in j hjA').2.trans (hpm A' A sdiff_subset j hjA')⟩
        have hexcl' : ∀ e : V → ℝ, (∀ j ∉ A', e j = e₀' j) →
            (∀ j ∈ A', 0 ≤ e j ∧ e j ≤ shapleyShare v A' j) →
            ∀ c : Contract v, prescribedOutcome M e = some c → c.team ⊆ A' := by
          intro e he_out he_in c hc
          have heE : e ∈ E := hbox_sub e he_out he_in
          have hcA : c.team ⊆ A := hexcl e heE.1 heE.2.1 heE.2.2 c hc
          intro j hj
          refine ⟨hcA hj, fun hji ↦ ?_⟩
          subst hji
          have hpay_le : c.pay j ≤ m_i := hcap e heE c hc hj
          have hej : e j = m_i := by rw [he_out j (fun h ↦ h.2 rfl)]; simp [e₀']
          have hviab := hOSP.2 e (hE_plan e heE) c hc j hj
          linarith
        rcases bound_from_pool_box hv0 hsolo_nn hpm hOSP A' e₀' he₀' hexcl' with
          ⟨e, he_plan, he_out, -, he_none, he_sum⟩
        have he_out_A : ∀ j ∉ A, e j = e₀ j := by
          intro j hjA
          have hji : j ≠ i := fun hEq ↦ hjA (hEq ▸ hiA)
          rw [he_out j (fun h ↦ hjA h.1)]
          simp [e₀', Function.update_of_ne hji]
        have hei : e i = m_i := by rw [he_out i (fun h ↦ h.2 rfl)]; simp [e₀']
        have htot : (∑ᶠ j ∈ A, e j) < potential v A := by
          rw [← finsum_mem_split_singleton_c hiA e, hei]
          have hid := potential_identity v hv0 A i hiA
          linarith
        exact ⟨e, he_plan, he_out_A, he_none, htot⟩
      · have hm_le : m_i ≤ shapleyShare v A i :=
          max_le (hd_mem.2.2 i ⟨hiA, hiB⟩).2 (hd'_mem.2.2 i ⟨hiA, hiB⟩).2
        have hBA' : B ⊆ A' := fun j hjB ↦ ⟨hBA hjB, fun hji ↦ hiB (hji ▸ hjB)⟩
        have hlt_card : A'.ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiA
        have hsub_E : ∀ e : V → ℝ,
            (∀ j ∉ A', e j = e₀' j) →
            (∀ j ∈ B, 0 ≤ e j ∧ e j < shapleyShare v A' j) →
            (∀ j ∈ A' \ B, 0 ≤ e j ∧ e j ≤ shapleyShare v A' j) →
            e ∈ E := by
          intro e he_out he_B he_AB
          refine ⟨fun j hjA ↦ ?_, fun j hjB ↦ ?_, fun j hjAB ↦ ?_⟩
          · have hji : j ≠ i := fun hEq ↦ hjA (hEq ▸ hiA)
            rw [he_out j (fun h ↦ hjA h.1)]
            simp [e₀', Function.update_of_ne hji]
          · exact ⟨(he_B j hjB).1,
              (he_B j hjB).2.trans_le (hpm A' A sdiff_subset j (hBA' hjB))⟩
          · by_cases hji : j = i
            · subst hji
              rw [he_out j (fun h ↦ h.2 rfl)]
              simpa [e₀'] using And.intro hm_nn hm_le
            · have hjA' : j ∈ A' := ⟨hjAB.1, hji⟩
              exact ⟨(he_AB j ⟨hjA', hjAB.2⟩).1,
                (he_AB j ⟨hjA', hjAB.2⟩).2.trans (hpm A' A sdiff_subset j hjA')⟩
        have hexcl' : ∀ e : V → ℝ,
            (∀ j ∉ A', e j = e₀' j) →
            (∀ j ∈ B, 0 ≤ e j ∧ e j < shapleyShare v A' j) →
            (∀ j ∈ A' \ B, 0 ≤ e j ∧ e j ≤ shapleyShare v A' j) →
            ∀ c : Contract v, prescribedOutcome M e = some c → c.team ⊆ A' := by
          intro e he_out he_B he_AB c hc
          have heE : e ∈ E := hsub_E e he_out he_B he_AB
          have hcA : c.team ⊆ A := hexcl e heE.1 heE.2.1 heE.2.2 c hc
          intro j hj
          refine ⟨hcA hj, fun hji ↦ ?_⟩
          subst hji
          have hpay_le : c.pay j ≤ m_i := hcap e heE c hc hj
          have hej : e j = m_i := by rw [he_out j (fun h ↦ h.2 rfl)]; simp [e₀']
          have hviab := hOSP.2 e (hE_plan e heE) c hc j hj
          linarith
        rcases ih A'.ncard hlt_card A' rfl hBA' e₀' he₀' hexcl' with
          ⟨e, he_plan, he_out, he_none, he_sum⟩
        have he_out_A : ∀ j ∉ A, e j = e₀ j := by
          intro j hjA
          have hji : j ≠ i := fun hEq ↦ hjA (hEq ▸ hiA)
          rw [he_out j (fun h ↦ hjA h.1)]
          simp [e₀', Function.update_of_ne hji]
        have hei : e i = m_i := by rw [he_out i (fun h ↦ h.2 rfl)]; simp [e₀']
        have htot : (∑ᶠ j ∈ A, e j) < potential v A := by
          rw [← finsum_mem_split_singleton_c hiA e, hei]
          have hid := potential_identity v hv0 A i hiA
          linarith
        exact ⟨e, he_plan, he_out_A, he_none, htot⟩
    · push Not at hvar
      let e_zero : V → ℝ := fun j ↦ if j ∈ A then 0 else e₀ j
      have he_zero_mem : e_zero ∈ E := by
        refine ⟨fun j hjA ↦ by simp [e_zero, hjA], fun j hjB ↦ ?_, fun j hjAB ↦ ?_⟩
        · simp only [e_zero, if_pos (hBA hjB)]
          exact ⟨le_rfl, ((hbud A A Subset.rfl).1 j (hBA hjB)).1⟩
        · simp only [e_zero, if_pos hjAB.1]
          exact ⟨le_rfl, ((hbud A A Subset.rfl).1 j hjAB.1).1.le⟩
      have he_zero_none : prescribedOutcome M e_zero = none :=
        (hvar e_zero he_zero_mem d hd_mem).trans hd_none
      have he_zero_sum : (∑ᶠ j ∈ A, e_zero j) = 0 :=
        finsum_mem_eq_zero_of_forall_eq_zero fun j hj ↦ by simp [e_zero, hj]
      have hpot_pos : 0 < potential v A := potential_lqProceeds_pos G hη hρ (hB.1.mono hBA)
      exact ⟨e_zero, hE_plan e_zero he_zero_mem, he_zero_mem.1, he_zero_none,
        by linarith⟩

private lemma cor_connected_part_a {V : Type*} [Finite V] {G : Network V} {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1)
    {M : Procedure V (lqProceeds G η)} (hOSP : IsOSPProcedure M)
    (hopt : stoppingCost M = potential (lqProceeds G η) univ)
    {B : Set V} (hB : IsConnectedSubnetwork G B) :
    ∃ (e : V → ℝ) (c : Contract (lqProceeds G η)),
      IsPlan e ∧
      (∀ T : Set V, T.Nonempty → T ⊂ B → BlocksTeam M.menu e T) ∧
      prescribedOutcome M e = some c ∧
      c.team = B ∧
      ∀ i ∈ B, c.pay i = shapleyShare (lqProceeds G η) B i := by
  by_contra hno_rec
  rcases cor_connected_pool_cheap_stopping hη hρ hOSP hB hno_rec univ (subset_univ B)
    (fun _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ _ _ c _ ↦ subset_univ c.team) with
    ⟨e, he_plan, -, he_none, he_sum⟩
  rw [finsum_mem_univ] at he_sum
  have hle : stoppingCost M ≤ ∑ᶠ i : V, e i :=
    csInf_le (stoppingCosts_bddBelow M) ⟨e, he_plan, he_none, rfl⟩
  linarith

/-! ## 4. Corollary 1 Part (b) — Sufficiency & No Disconnected Essential Team (`App. A.4`) -/

private lemma cor_connected_sufficiency {V : Type} [Finite V] {G : Network V} {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1)
    {M : Procedure.{0, 0} V (lqProceeds G η)} (hOSP : IsOSPProcedure M) (hRel : IsReliable M)
    (hEssAll : ∀ B : Set V, IsConnectedSubnetwork G B →
      ∃ c : Contract (lqProceeds G η), IsEssential M.menu c ∧ c.team = B ∧
        ∀ i ∈ B, c.pay i = shapleyShare (lqProceeds G η) B i) :
    stoppingCost M = potential (lqProceeds G η) univ := by
  let v := lqProceeds G η
  obtain ⟨hv0, -, -, -, -, -, -, -, -, -, -, -⟩ := prop_walks_and_gains_v28 G η hη hρ
  rcases (thm_optimal_recruitment V G η hη hρ).1 M hOSP with ⟨⟨e₀, he₀_plan, he₀_none, _⟩, hle⟩
  have hne : (stoppingCosts M).Nonempty := ⟨∑ᶠ i : V, e₀ i, e₀, he₀_plan, he₀_none, rfl⟩
  have hge : potential v univ ≤ stoppingCost M := by
    refine le_csInf hne ?_
    rintro _ ⟨e, he_plan, he_none, rfl⟩
    have hblk : ∀ T : Set V, T.Nonempty → ∃ i ∈ T, shapleyShare v T i ≤ e i := by
      intro T hT
      rcases hT with ⟨x₀, hx₀T⟩
      let K := connectedComp G T x₀
      have hKT : K ⊆ T := connectedComp_subset G T x₀
      have hK_conn : IsConnectedSubnetwork G K := connectedComp_isConnected G hx₀T
      have hK_no : ∀ u ∈ K, ∀ w ∈ T \ K, G.g u w = 0 := connectedComp_no_crossing G
      have hK_sh := shapleyShare_lqProceeds_eq_on_component G hη.le hρ hKT hK_no
      rcases hEssAll K hK_conn with ⟨c, hc_ess, hc_team, hc_pay⟩
      have hnot_viab : ¬ c.IsViable e := by
        intro hviab
        have hsome := hRel e he_plan ⟨c, hc_ess.1, hviab⟩
        rw [he_none] at hsome
        simp at hsome
      simp only [Contract.IsViable, not_forall, not_lt] at hnot_viab
      rcases hnot_viab with ⟨i, hi_team, hle_i⟩
      have hiK : i ∈ K := hc_team ▸ hi_team
      refine ⟨i, hKT hiK, ?_⟩
      rw [hK_sh i hiK, ← hc_pay i hiK]
      exact hle_i
    have hpot := potential_le_of_blocks_all_shapley hv0 hblk univ
    rwa [finsum_mem_univ] at hpot
  exact le_antisymm hle hge

private lemma cor_connected_no_disconnected_essential {V : Type} [Finite V] {G : Network V} {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1)
    {M : Procedure.{0, 0} V (lqProceeds G η)} (hOSP : IsOSPProcedure M) (hRel : IsReliable M)
    (hEssAll : ∀ B : Set V, IsConnectedSubnetwork G B →
      ∃ c : Contract (lqProceeds G η), IsEssential M.menu c ∧ c.team = B ∧
        ∀ i ∈ B, c.pay i = shapleyShare (lqProceeds G η) B i)
    {c_T : Contract (lqProceeds G η)} (hcT_ess : IsEssential M.menu c_T) :
    IsConnectedSubnetwork G c_T.team := by
  classical
  by_contra hnot_conn
  let v := lqProceeds G η
  obtain ⟨hv0, -, -, -, -, -, -, -, -, -, hbud, hslack⟩ :=
    prop_walks_and_gains_v28 G η hη hρ
  let T : Set V := c_T.team
  let p : V → ℝ := c_T.pay
  let c : V → ℝ := shapleyShare v T
  let H : Set V := {j ∈ T | c j < p j}
  let L : Set V := T \ H
  have hT_ne : T.Nonempty := c_T.nonempty
  have hc_pos : ∀ j ∈ T, 0 < c j := fun j hj ↦ ((hbud T T Subset.rfl).1 j hj).1
  rcases hcT_ess with ⟨hcT_mem, e_ess, he_ess_plan, hcT_viab_ess, hblk_ess⟩
  have hcomp_meets_H : ∀ x ∈ T, (connectedComp G T x ∩ H).Nonempty := by
    intro x hxT
    by_contra hnoH
    let K := connectedComp G T x
    have hKT : K ⊆ T := connectedComp_subset G T x
    have hK_conn : IsConnectedSubnetwork G K := connectedComp_isConnected G hxT
    have hK_no : ∀ u ∈ K, ∀ w ∈ T \ K, G.g u w = 0 := connectedComp_no_crossing G
    have hK_sh := shapleyShare_lqProceeds_eq_on_component G hη.le hρ hKT hK_no
    have hK_ssub : K ⊂ T := ⟨hKT, fun hTK ↦ by
      have hEq : K = c_T.team := Subset.antisymm hKT hTK
      exact hnot_conn (hEq ▸ hK_conn)⟩
    rcases hEssAll K hK_conn with ⟨c_K, hcK_ess, hcK_team, hcK_pay⟩
    have hcK_viab : c_K.IsViable e_ess := by
      intro j hj
      have hjK : j ∈ K := hcK_team ▸ hj
      have hjnotH : j ∉ H := fun hjH ↦ hnoH ⟨j, hjK, hjH⟩
      have hp_le : p j ≤ c j := by
        by_contra hlt
        push Not at hlt
        exact hjnotH ⟨hKT hjK, hlt⟩
      rw [hcK_pay j hjK, ← hK_sh j hjK]
      exact (hcT_viab_ess j (hKT hjK)).trans_le hp_le
    exact hblk_ess K hK_conn.1 hK_ssub c_K hcK_ess.1 hcK_team hcK_viab
  have hrange_fin : (range v).Finite := (toFinite (univ : Set (Set V))).image v |>.subset
    (by rintro _ ⟨S, rfl⟩; exact ⟨S, mem_univ S, rfl⟩)
  let B_out : ℝ := max 0 (sSup (range v)) + 1
  have hBout_nn : 0 ≤ B_out := by
    have : (0 : ℝ) ≤ max 0 (sSup (range v)) := le_max_left 0 _
    linarith
  have hteam_sub_T : ∀ (e : V → ℝ), (∀ j ∉ T, e j = B_out) →
      ∀ q : Contract v, q.IsViable e → q.team ⊆ T := by
    intro e hout q hq_viab j hj
    by_contra hjT
    have hlt := hq_viab j hj
    rw [hout j hjT] at hlt
    have hpay : q.pay j ≤ sSup (range v) :=
      (q.pay_le_proceeds hj).trans (le_csSup hrange_fin.bddAbove ⟨q.team, rfl⟩)
    have hleB : sSup (range v) ≤ max 0 (sSup (range v)) := le_max_right 0 _
    linarith
  let e_star : V → ℝ := fun j ↦
    if j ∈ H then (max (e_ess j) (c j) + p j) / 2
    else if j ∈ L then (e_ess j + p j) / 2
    else B_out
  have he_star_out : ∀ j ∉ T, e_star j = B_out := fun j hjT ↦ by
    have hjH : j ∉ H := fun h ↦ hjT h.1
    have hjL : j ∉ L := fun h ↦ hjT h.1
    simp [e_star, hjH, hjL]
  have he_star_H : ∀ j ∈ H, e_ess j ≤ e_star j ∧ c j < e_star j ∧ e_star j < p j := by
    intro j hjH
    have h1 : e_ess j < p j := hcT_viab_ess j hjH.1
    have h2 : c j < p j := hjH.2
    have hmax : max (e_ess j) (c j) < p j := max_lt h1 h2
    simp only [e_star, if_pos hjH]
    refine ⟨?_, ?_, ?_⟩
    · linarith [le_max_left (e_ess j) (c j)]
    · linarith [le_max_right (e_ess j) (c j)]
    · linarith
  have he_star_L : ∀ j ∈ L, e_ess j ≤ e_star j ∧ e_star j < p j ∧ e_star j < c j := by
    intro j hjL
    have hjnotH : j ∉ H := hjL.2
    have hp_le : p j ≤ c j := by
      by_contra hlt
      push Not at hlt
      exact hjnotH ⟨hjL.1, hlt⟩
    have h1 : e_ess j < p j := hcT_viab_ess j hjL.1
    simp only [e_star, if_neg hjnotH, if_pos hjL]
    refine ⟨by linarith, by linarith, by linarith⟩
  have he_star_plan : IsPlan e_star := by
    intro j
    by_cases hjH : j ∈ H
    · exact (he_ess_plan j).trans (he_star_H j hjH).1
    · by_cases hjL : j ∈ L
      · exact (he_ess_plan j).trans (he_star_L j hjL).1
      · have hjT : j ∉ T := fun hjT ↦ hjL ⟨hjT, hjH⟩
        rw [he_star_out j hjT]
        exact hBout_nn
  have he_star_out_T : prescribedOutcome M e_star = some c_T := by
    have hcT_viab_star : c_T.IsViable e_star := by
      intro j hjT
      by_cases hjH : j ∈ H
      · exact (he_star_H j hjH).2.2
      · exact (he_star_L j ⟨hjT, hjH⟩).2.1
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
      (hRel e_star he_star_plan ⟨c_T, hcT_mem, hcT_viab_star⟩)
    have hq_mem : q ∈ M.menu := mem_menu_of_prescribedOutcome hq
    have hq_viab_star : q.IsViable e_star := hOSP.2 e_star he_star_plan q hq
    have hq_sub : q.team ⊆ T := hteam_sub_T e_star he_star_out q hq_viab_star
    have hq_viab_ess : q.IsViable e_ess := by
      intro j hj
      have hjT : j ∈ T := hq_sub hj
      by_cases hjH : j ∈ H
      · exact (he_star_H j hjH).1.trans_lt (hq_viab_star j hj)
      · exact (he_star_L j ⟨hjT, hjH⟩).1.trans_lt (hq_viab_star j hj)
    have hq_team : q.team = T := by
      by_contra hne
      have hssub : q.team ⊂ T := ⟨hq_sub, fun h ↦ hne (Subset.antisymm hq_sub h)⟩
      exact hblk_ess q.team q.nonempty hssub q hq_mem rfl hq_viab_ess
    have hq_ess : IsEssential M.menu q :=
      ⟨hq_mem, e_ess, he_ess_plan, hq_viab_ess, hq_team.symm ▸ hblk_ess⟩
    have hq_eq : q = c_T :=
      (thm_essential_divisions V v M hOSP).2 hRel T q c_T hq_ess
        ⟨hcT_mem, e_ess, he_ess_plan, hcT_viab_ess, hblk_ess⟩ hq_team rfl
    rwa [hq_eq] at hq
  let essSet : Set (Contract v) := {q : Contract v | IsEssential M.menu q}
  have hess_inj : essSet.InjOn Contract.team := fun q₁ hq₁ q₂ hq₂ hteam ↦
    (thm_essential_divisions V v M hOSP).2 hRel q₁.team q₁ q₂ hq₁ hq₂ rfl hteam.symm
  have hess_fin : essSet.Finite :=
    (toFinite (Contract.team '' essSet)).of_finite_image hess_inj
  let diffPairs : Set (Contract v × V) :=
    {x | x.1 ∈ essSet ∧ x.2 ∈ x.1.team ∩ T ∧ x.1.pay x.2 < c x.2}
  have hdp_fin : diffPairs.Finite :=
    (hess_fin.prod (toFinite (univ : Set V))).subset fun x hx ↦ ⟨hx.1, mem_univ x.2⟩
  let posDiff : Set ℝ := c '' T ∪ (fun x : Contract v × V ↦ c x.2 - x.1.pay x.2) '' diffPairs
  have hpd_fin : posDiff.Finite := ((toFinite T).image c).union (hdp_fin.image _)
  have hpd_ne : posDiff.Nonempty := by
    rcases hT_ne with ⟨j₀, hj₀⟩
    exact ⟨c j₀, Or.inl ⟨j₀, hj₀, rfl⟩⟩
  obtain ⟨m, hm_mem, hm_min⟩ := Set.exists_min_image posDiff id hpd_fin hpd_ne
  have hm_pos : 0 < m := by
    rcases hm_mem with ⟨j, hjT, rfl⟩ | ⟨x, hx, rfl⟩
    · exact hc_pos j hjT
    · linarith [hx.2.2]
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_lt_m : ε < m := by dsimp only [ε]; linarith
  have hε_lt_c : ∀ j ∈ T, ε < c j := fun j hjT ↦ by
    have hle : m ≤ c j := hm_min _ (Or.inl ⟨j, hjT, rfl⟩)
    linarith
  have hε_gap : ∀ q ∈ essSet, ∀ j ∈ q.team ∩ T, c j - ε < q.pay j → c j ≤ q.pay j := by
    intro q hq j hj hlt
    by_contra hnot
    push Not at hnot
    have hle : m ≤ c j - q.pay j := hm_min _ (Or.inr ⟨(q, j), ⟨hq, hj, hnot⟩, rfl⟩)
    linarith
  have hess_viable_char : ∀ (e : V → ℝ), (∀ j ∉ T, e j = B_out) →
      (∀ j ∈ T, c j - ε ≤ e j) →
      ∀ q : Contract v, IsEssential M.menu q → q.IsViable e →
        q.team ⊆ T ∧
        (∀ j ∈ q.team, q.pay j = c j) ∧
        (∀ x ∈ q.team, connectedComp G T x ⊆ q.team) ∧
        (q.team ∩ H).Nonempty := by
    intro e hout hlow q hq_ess hq_viab
    have hq_sub : q.team ⊆ T := hteam_sub_T e hout q hq_viab
    have hge_c : ∀ j ∈ q.team, c j ≤ q.pay j := fun j hj ↦
      hε_gap q hq_ess j ⟨hj, hq_sub hj⟩ ((hlow j (hq_sub hj)).trans_lt (hq_viab j hj))
    have hsum_le : (∑ᶠ j ∈ q.team, c j) ≤ v q.team := by
      rw [← q.pay_sum]
      exact finsum_mem_le_c hge_c
    have hcore : v q.team ≤ ∑ᶠ j ∈ q.team, c j := (hbud q.team T hq_sub).2
    have hsum_eq : (∑ᶠ j ∈ q.team, c j) = ∑ᶠ j ∈ q.team, q.pay j := by
      rw [q.pay_sum]
      linarith
    have hpay_eq : ∀ j ∈ q.team, q.pay j = c j := fun j hj ↦
      (eq_of_le_of_finsum_eq hge_c hsum_eq j hj).symm
    have hno_cross : ∀ u ∈ q.team, ∀ w ∈ T \ q.team, G.g u w = 0 := by
      intro u hu w hw
      by_contra hne
      have hpos : 0 < G.g u w := lt_of_le_of_ne (G.nonneg u w) (Ne.symm hne)
      have hsl : 0 < (∑ᶠ j ∈ q.team, c j) - v q.team :=
        (hslack T q.team hq_sub).2.mpr ⟨u, hu, w, hw, hpos⟩
      linarith
    have hcomp_sub : ∀ x ∈ q.team, connectedComp G T x ⊆ q.team := fun x hx ↦
      connectedComp_subset_of_no_crossing G hno_cross hx
    rcases q.nonempty with ⟨x₀, hx₀⟩
    rcases hcomp_meets_H x₀ (hq_sub hx₀) with ⟨h, hh_comp, hhH⟩
    exact ⟨hq_sub, hpay_eq, hcomp_sub, ⟨h, hcomp_sub x₀ hx₀ hh_comp, hhH⟩⟩
  let E_box : Set (V → ℝ) :=
    {e | (∀ j ∉ T, e j = B_out) ∧ (∀ j ∈ H, 0 ≤ e j ∧ e j ≤ e_star j) ∧
      ∀ j ∈ L, 0 ≤ e j ∧ e j < c j}
  have hE_box_plan : ∀ e ∈ E_box, IsPlan e := by
    intro e he j
    by_cases hjH : j ∈ H
    · exact (he.2.1 j hjH).1
    · by_cases hjL : j ∈ L
      · exact (he.2.2 j hjL).1
      · have hjT : j ∉ T := fun hjT ↦ hjL ⟨hjT, hjH⟩
        rw [he.1 j hjT]
        exact hBout_nn
  have he_star_box : e_star ∈ E_box := by
    refine ⟨he_star_out, fun j hjH ↦ ⟨he_star_plan j, le_rfl⟩, fun j hjL ↦ ?_⟩
    exact ⟨he_star_plan j, (he_star_L j hjL).2.2⟩
  let d : V → ℝ := fun j ↦ if j ∈ H then c j else if j ∈ L then c j - ε else B_out
  have hd_out : ∀ j ∉ T, d j = B_out := fun j hjT ↦ by
    have hjH : j ∉ H := fun h ↦ hjT h.1
    have hjL : j ∉ L := fun h ↦ hjT h.1
    simp [d, hjH, hjL]
  have hd_low : ∀ j ∈ T, c j - ε ≤ d j := by
    intro j hjT
    by_cases hjH : j ∈ H
    · simp only [d, if_pos hjH]; linarith
    · simp only [d, if_neg hjH, if_pos (show j ∈ L from ⟨hjT, hjH⟩)]; exact le_rfl
  have hd_box : d ∈ E_box := by
    refine ⟨hd_out, fun j hjH ↦ ?_, fun j hjL ↦ ?_⟩
    · simp only [d, if_pos hjH]
      exact ⟨(hc_pos j hjH.1).le, (he_star_H j hjH).2.1.le⟩
    · simp only [d, if_neg hjL.2, if_pos hjL]
      exact ⟨by linarith [hε_lt_c j hjL.1], by linarith⟩
  have hd_none : prescribedOutcome M d = none := by
    cases ho : prescribedOutcome M d with
    | none => rfl
    | some q₀ =>
      have hq₀_mem : q₀ ∈ M.menu := mem_menu_of_prescribedOutcome ho
      have hq₀_viab : q₀.IsViable d := hOSP.2 d (hE_box_plan d hd_box) q₀ ho
      rcases exists_essential_of_viable (hE_box_plan d hd_box) hq₀_mem hq₀_viab with
        ⟨q, hq_ess, -, hq_viab⟩
      rcases hess_viable_char d hd_out hd_low q hq_ess hq_viab with
        ⟨-, hpay_eq, -, h, hh_team, hhH⟩
      have hlt := hq_viab h hh_team
      rw [hpay_eq h hh_team] at hlt
      simp only [d, if_pos hhH] at hlt
      linarith
  have hvar : ∃ e₁ ∈ E_box, ∃ e₂ ∈ E_box, prescribedOutcome M e₁ ≠ prescribedOutcome M e₂ := by
    refine ⟨d, hd_box, e_star, he_star_box, ?_⟩
    rw [hd_none, he_star_out_T]
    simp
  rcases pay_bound_on_box hOSP hE_box_plan hd_box hd_none hvar with
    ⟨i, d', hd'_box, hd'_ne, hcap⟩
  let m_i : ℝ := max (d i) (d' i)
  have hiT : i ∈ T := by
    by_contra hi
    exact hd'_ne ((hd'_box.1 i hi).trans (hd_box.1 i hi).symm)
  have hi_not_H : i ∉ H := by
    intro hiH
    have hm_le : m_i ≤ e_star i := max_le (hd_box.2.1 i hiH).2 (hd'_box.2.1 i hiH).2
    have hcap_star : p i ≤ m_i := hcap e_star he_star_box c_T he_star_out_T hiT
    linarith [(he_star_H i hiH).2.2]
  have hiL : i ∈ L := ⟨hiT, hi_not_H⟩
  have hm_lt_c : m_i < c i := max_lt (hd_box.2.2 i hiL).2 (hd'_box.2.2 i hiL).2
  let K := connectedComp G T i
  have hKT : K ⊆ T := connectedComp_subset G T i
  have hK_conn : IsConnectedSubnetwork G K := connectedComp_isConnected G hiT
  have hK_no : ∀ u ∈ K, ∀ w ∈ T \ K, G.g u w = 0 := connectedComp_no_crossing G
  have hK_sh := shapleyShare_lqProceeds_eq_on_component G hη.le hρ hKT hK_no
  let δ : ℝ := min ε (c i - m_i) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hε_pos (by linarith))
  have hδ_lt_min : δ < min ε (c i - m_i) := by
    have hmin_pos : 0 < min ε (c i - m_i) := lt_min hε_pos (by linarith)
    dsimp only [δ]
    linarith
  have hδ_lt_ε : δ < ε := hδ_lt_min.trans_le (min_le_left _ _)
  have hδ_lt_gap : δ < c i - m_i := hδ_lt_min.trans_le (min_le_right _ _)
  let e_K : V → ℝ := fun j ↦ if j ∈ K then c j - δ else d j
  have heK_out : ∀ j ∉ T, e_K j = B_out := fun j hjT ↦ by
    have hjK : j ∉ K := fun h ↦ hjT (hKT h)
    simp [e_K, hjK, hd_out j hjT]
  have heK_low : ∀ j ∈ T, c j - ε ≤ e_K j := by
    intro j hjT
    by_cases hjK : j ∈ K
    · simp only [e_K, if_pos hjK]; linarith
    · simp only [e_K, if_neg hjK]; exact hd_low j hjT
  have heK_box : e_K ∈ E_box := by
    refine ⟨heK_out, fun j hjH ↦ ?_, fun j hjL ↦ ?_⟩
    · by_cases hjK : j ∈ K
      · simp only [e_K, if_pos hjK]
        exact ⟨by linarith [hε_lt_c j hjH.1], by linarith [(he_star_H j hjH).2.1]⟩
      · simp only [e_K, if_neg hjK]
        exact hd_box.2.1 j hjH
    · by_cases hjK : j ∈ K
      · simp only [e_K, if_pos hjK]
        exact ⟨by linarith [hε_lt_c j hjL.1], by linarith⟩
      · simp only [e_K, if_neg hjK]
        exact hd_box.2.2 j hjL
  rcases hEssAll K hK_conn with ⟨c_K, hcK_ess, hcK_team, hcK_pay⟩
  have hcK_viab : c_K.IsViable e_K := by
    intro j hj
    have hjK : j ∈ K := hcK_team ▸ hj
    simp only [e_K, if_pos hjK]
    rw [hcK_pay j hjK, ← hK_sh j hjK]
    linarith
  obtain ⟨q_W, hqW⟩ :=
    Option.isSome_iff_exists.mp (hRel e_K (hE_box_plan e_K heK_box) ⟨c_K, hcK_ess.1, hcK_viab⟩)
  have hqW_mem : q_W ∈ M.menu := mem_menu_of_prescribedOutcome hqW
  have hqW_viab : q_W.IsViable e_K := hOSP.2 e_K (hE_box_plan e_K heK_box) q_W hqW
  rcases exists_essential_of_viable (hE_box_plan e_K heK_box) hqW_mem hqW_viab with
    ⟨q, hq_ess, hq_sub_W, hq_viab⟩
  rcases hess_viable_char e_K heK_out heK_low q hq_ess hq_viab with
    ⟨-, hpay_eq, hcomp_sub, h, hh_team, hhH⟩
  have hhK : h ∈ K := by
    by_contra hhnotK
    have hlt := hq_viab h hh_team
    rw [hpay_eq h hh_team] at hlt
    simp only [e_K, if_neg hhnotK, d, if_pos hhH] at hlt
    linarith
  have hi_in_W : i ∈ q_W.team :=
    hq_sub_W (hcomp_sub h hh_team (mem_connectedComp_symm G hiT hhK))
  have hpay_gt : c i - δ < q_W.pay i := by
    have h := hqW_viab i hi_in_W
    have hiK : i ∈ K := mem_connectedComp_self G hiT
    simpa [e_K, if_pos hiK] using h
  have hpay_le : q_W.pay i ≤ m_i := hcap e_K heK_box q_W hqW hi_in_W
  linarith

/-- **Corollary 1 (Connected teams)** (`corConnectedTeamsSpec`; `main.tex` §5,
`online_appendix.tex` App. A.4):
(a) Every optimal OSP procedure ($R(M) = P(N)$) recruits each connected team $B$ at its Shapley
shares under some plan blocking all proper subteams of $B$ under $\Gamma(M)$.
(b) A reliable OSP procedure is optimal iff its essential contracts are precisely the Shapley
divisions of connected teams. -/
theorem cor_connected_teams :
    ∀ (V : Type) [Finite V] (G : Network V) (η : ℝ),
      0 < η → η * spectralRadius G < 1 →
        let v := lqProceeds G η
        (∀ M : Procedure.{0, 0} V v, IsOSPProcedure M → stoppingCost M = potential v univ →
          ∀ B : Set V, IsConnectedSubnetwork G B →
            ∃ (e : V → ℝ) (c : Contract v),
              IsPlan e ∧
              (∀ T : Set V, T.Nonempty → T ⊂ B → BlocksTeam M.menu e T) ∧
              prescribedOutcome M e = some c ∧
              c.team = B ∧
              ∀ i ∈ B, c.pay i = shapleyShare v B i) ∧
        (∀ M : Procedure.{0, 0} V v, IsOSPProcedure M → IsReliable M →
          (stoppingCost M = potential v univ ↔
            (∀ c : Contract v, IsEssential M.menu c →
              IsConnectedSubnetwork G c.team ∧ ∀ i ∈ c.team, c.pay i = shapleyShare v c.team i) ∧
            (∀ B : Set V, IsConnectedSubnetwork G B →
              ∃ c : Contract v, IsEssential M.menu c ∧ c.team = B ∧
                ∀ i ∈ B, c.pay i = shapleyShare v B i))) := by
  intro V _ G η hη hρ
  refine ⟨fun M hOSP hopt B hB ↦ cor_connected_part_a hη hρ hOSP hopt hB,
    fun M hOSP hRel ↦ ⟨fun hopt ↦ ?_, fun ⟨_, hEssAll⟩ ↦
      cor_connected_sufficiency hη hρ hOSP hRel hEssAll⟩⟩
  have hEssAll : ∀ B : Set V, IsConnectedSubnetwork G B →
      ∃ c : Contract (lqProceeds G η), IsEssential M.menu c ∧ c.team = B ∧
        ∀ i ∈ B, c.pay i = shapleyShare (lqProceeds G η) B i := by
    intro B hB
    rcases cor_connected_part_a hη hρ hOSP hopt hB with ⟨e, c, he_plan, hblk, hc, hc_team, hc_pay⟩
    have hc_ess : IsEssential M.menu c :=
      ⟨mem_menu_of_prescribedOutcome hc, e, he_plan, hOSP.2 e he_plan c hc, hc_team.symm ▸ hblk⟩
    exact ⟨c, hc_ess, hc_team, hc_pay⟩
  refine ⟨fun c hc_ess ↦ ?_, hEssAll⟩
  have hconn : IsConnectedSubnetwork G c.team :=
    cor_connected_no_disconnected_essential hη hρ hOSP hRel hEssAll hc_ess
  rcases hEssAll c.team hconn with ⟨c_sh, hcsh_ess, hcsh_team, hcsh_pay⟩
  have hEq : c = c_sh :=
    (thm_essential_divisions V (lqProceeds G η) M hOSP).2 hRel c.team c c_sh
      hc_ess hcsh_ess rfl hcsh_team
  exact ⟨hconn, fun i hi ↦ (congrArg (fun q : Contract _ ↦ q.pay i) hEq).trans (hcsh_pay i hi)⟩

end Deterrence
