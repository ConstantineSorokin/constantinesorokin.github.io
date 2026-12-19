/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Defs.Recruitment
import Deterrence.Foundation
import Deterrence.Shapley
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coordinating Menus, Strict-Last-Choice Impossibility, and Cost Sharing (`v28`)

Proves the three main results of `online_appendix.tex` Appendices C.5 and D:
1. `coordinating_dp_v28`: the coordinating dynamic-programming recursion (App. C.5(a));
2. `strict_last_choice_impossible_expost`: impossibility of reliable ex post implementation when
   every viable team is some member's strict last choice, via a shortest chordless cycle and a
   fixed-point-free involution on its $2^k - 1$ nonempty subsets (App. C.5(b));
3. `prop_cost_sharing_equiv` relates the maximum sum of charges over exit orders to the
   cost of blocking a fixed population-monotonic division on the full menu (App. D).
-/

namespace Deterrence

open Set

/-! ## 1. Coordinating Dynamic-Programming Recursion (Appendix C.5(a)) -/

/-- **Appendix C.5(a)** (`online_appendix.tex`, lines 644–651): for a coordinating norm, the
deterrence cost is zero when no permitted team lies in pool `A`, and otherwise attains
$\min_{i \in I(A)} [q_i(A) + C(A \setminus \{i\})]$. -/
theorem coordinating_dp_v28 {V : Type*} [Finite V] {v : Set V → ℝ} (norm : DivisionNorm v)
    (hcoord : IsCoordinating norm) (A : Set V) :
    (permittedInPool norm A = ∅ → deterrenceCost norm A = 0) ∧
    ((permittedInPool norm A).Nonempty →
      IsLeast
        {x : ℝ | ∃ i ∈ activeMembers norm A,
          x = bestOffer norm A i + deterrenceCost norm (A \ {i})}
        (deterrenceCost norm A)) := by
  refine ⟨deterrenceCost_eq_zero_of_empty norm A, fun hne ↦ ?_⟩
  have hdp := thm_removal_dp norm hcoord A hne
  have hset :
      ((fun i ↦ bestOffer norm A i + deterrenceCost norm (A \ {i})) '' activeMembers norm A) =
        {x : ℝ | ∃ i ∈ activeMembers norm A,
          x = bestOffer norm A i + deterrenceCost norm (A \ {i})} := by
    ext x
    simp [eq_comm]
  rwa [hset] at hdp

/-! ## 2. Strict-Last-Choice Ex Post Impossibility (Appendix C.5(b)) -/

private lemma treePath_of_play {V : Type*} {S : InfoStructure V} {O : Type*}
    (σ : StrategyProfile S) :
    ∀ t : GameTree S O, Nonempty (TreePath t (.term (t.play σ)))
  | .term _ => ⟨.nil _⟩
  | .node _ next =>
    let ⟨rest⟩ := treePath_of_play σ (next (σ _ _))
    ⟨.cons (σ _ _) rest⟩

private lemma prescribedOutcome_mem_menu {V : Type*} {v : Set V → ℝ} (M : Procedure V v)
    {e : V → ℝ} {c : Contract v} (h : prescribedOutcome M e = some c) :
    c ∈ M.menu := by
  have hpath := treePath_of_play (fun i ↦ M.prescribed i (e i)) M.protocol.tree
  change Nonempty (TreePath M.protocol.tree (.term (prescribedOutcome M e))) at hpath
  rwa [h] at hpath

private lemma exPost_payoff_ge_of_agree_except {V : Type*} {v : Set V → ℝ} {M : Procedure V v}
    (hEq : IsExPostEquilibrium M) {e₁ e₂ : V → ℝ} (he₁ : IsPlan e₁) {i : V}
    (hagree : ∀ j : V, j ≠ i → e₂ j = e₁ j) :
    memberPayoff (prescribedOutcome M e₂) i (e₁ i) ≤
      memberPayoff (prescribedOutcome M e₁) i (e₁ i) := by
  classical
  have hprof :
      Function.update (fun j ↦ M.prescribed j (e₁ j)) i (M.prescribed i (e₂ i)) =
        fun j ↦ M.prescribed j (e₂ j) := by
    funext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Function.update_of_ne hji, hagree j hji]
  have hdev := hEq e₁ he₁ i (M.prescribed i (e₂ i))
  simpa only [hprof, prescribedOutcome] using hdev

private lemma exists_even_card_of_fpf_involutive {α : Type*} [Fintype α]
    (g : α → α) (hinv : Function.Involutive g) (hfpf : ∀ x : α, g x ≠ x) :
    ∃ m : ℕ, Fintype.card α = 2 * m := by
  classical
  suffices h : ∀ n : ℕ, ∀ s : Finset α, s.card = n → (∀ x ∈ s, g x ∈ s) → ∃ m : ℕ, n = 2 * m by
    exact h (Fintype.card α) Finset.univ Finset.card_univ fun x _ ↦ Finset.mem_univ (g x)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hcard hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simpa using hcard.symm⟩
    · have hgx : g x ∈ s := hclosed x hx
      have hne : g x ≠ x := hfpf x
      let s' : Finset α := (s.erase x).erase (g x)
      have hgx_mem : g x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hgx⟩
      have hcard1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
      have hcard2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hgx_mem
      have hlt : s'.card < n := by omega
      have hclosed' : ∀ y ∈ s', g y ∈ s' := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hy_gx, hy_x, hy_s⟩
        refine ⟨fun hEq ↦ hy_x (hinv.injective hEq), fun hEq ↦ hy_gx ?_, hclosed y hy_s⟩
        calc
          y = g (g y) := (hinv y).symm
          _ = g x := congrArg g hEq
      obtain ⟨m, hm⟩ := ih s'.card hlt s' rfl hclosed'
      exact ⟨m + 1, by omega⟩

private lemma exists_shortest_chordless_cycle {α : Type*} [Finite α] [Nonempty α]
    (adj : α → α → Prop) (hirr : ∀ x : α, ¬ adj x x) (hout : ∀ x : α, ∃ y : α, adj x y) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (c : Fin k → α),
      Function.Injective c ∧
      (∀ j : Fin k, adj (c j) (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i j : Fin k, adj (c i) (c j) → j = ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let HasCycle : ℕ → Prop := fun k ↦
    2 ≤ k ∧ ∃ c : Fin k → α, Function.Injective c ∧
      ∀ j : Fin k, adj (c j) (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩)
  have hex : ∃ k : ℕ, HasCycle k := by
    let x₀ : α := Classical.arbitrary α
    let step : α → α := fun x ↦ (hout x).choose
    have hstep : ∀ x : α, adj x (step x) := fun x ↦ (hout x).choose_spec
    let iter : ℕ → α := fun n ↦ step^[n] x₀
    have hiter_succ : ∀ n : ℕ, iter (n + 1) = step (iter n) := fun n ↦
      Function.iterate_succ_apply' step n x₀
    have hrep : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, iter a = iter (a + d) := by
      obtain ⟨p, q, hpq, hEq⟩ := Finite.exists_ne_map_eq_of_infinite iter
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact ⟨q - p, by omega, p, by rwa [Nat.add_sub_of_le hlt.le]⟩
      · exact ⟨p - q, by omega, q, by rw [Nat.add_sub_of_le hgt.le]; exact hEq.symm⟩
    set k := Nat.find hrep
    obtain ⟨hk1, a, ha⟩ := Nat.find_spec hrep
    change 1 ≤ k at hk1
    change iter a = iter (a + k) at ha
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      rw [hk_eq, hiter_succ] at ha
      have h1 : adj (iter a) (step (iter a)) := hstep (iter a)
      rw [← ha] at h1
      exact hirr (iter a) h1
    let c : Fin k → α := fun j ↦ iter (a + j.1)
    have hc_inj : Function.Injective c := by
      intro j₁ j₂ hEq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hmin := Nat.find_min hrep (m := j₂.1 - j₁.1) (by omega)
        refine hmin ⟨by omega, a + j₁.1, ?_⟩
        have hsum : a + j₁.1 + (j₂.1 - j₁.1) = a + j₂.1 := by omega
        rw [hsum]
        exact hEq
      · have hmin := Nat.find_min hrep (m := j₁.1 - j₂.1) (by omega)
        refine hmin ⟨by omega, a + j₂.1, ?_⟩
        have hsum : a + j₂.1 + (j₁.1 - j₂.1) = a + j₁.1 := by omega
        rw [hsum]
        exact hEq.symm
    have hc_adj : ∀ j : Fin k,
        adj (c j) (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩) := by
      intro j
      by_cases hlt : j.1 + 1 < k
      · have hmod : (j.1 + 1) % k = j.1 + 1 := Nat.mod_eq_of_lt hlt
        change adj (iter (a + j.1)) (iter (a + (j.1 + 1) % k))
        rw [hmod, ← Nat.add_assoc, hiter_succ]
        exact hstep (iter (a + j.1))
      · have hEq : j.1 + 1 = k := by omega
        have hmod : (j.1 + 1) % k = 0 := by rw [hEq, Nat.mod_self]
        have hsum : a + k = a + j.1 + 1 := by omega
        change adj (iter (a + j.1)) (iter (a + (j.1 + 1) % k))
        rw [hmod, Nat.add_zero, ha, hsum, hiter_succ]
        exact hstep (iter (a + j.1))
    exact ⟨k, hk2, c, hc_inj, hc_adj⟩
  set k := Nat.find hex
  obtain ⟨hk2, c, hc_inj, hc_adj⟩ := Nat.find_spec hex
  refine ⟨k, hk2, c, hc_inj, hc_adj, fun i j hadj ↦ ?_⟩
  by_contra hne_next
  have hij : i ≠ j := fun hEq ↦ hirr (c i) (hEq ▸ hadj)
  let d : ℕ := (i.1 + k - j.1) % k
  have hd_bounds : 1 ≤ d ∧ d + 1 < k := by
    have hval_ne : j.1 ≠ (i.1 + 1) % k := fun hEq ↦ hne_next (Fin.ext hEq)
    have hval_ij : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hi_lt : i.1 < k := i.2
    have hj_lt : j.1 < k := j.2
    dsimp only [d]
    by_cases hlt : j.1 < i.1
    · have h1 : (i.1 + k - j.1) % k = i.1 - j.1 := by
        have hEq : i.1 + k - j.1 = (i.1 - j.1) + k := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      by_cases hi1 : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hi1] at hval_ne
        omega
      · have hi_eq : i.1 + 1 = k := by omega
        rw [hi_eq, Nat.mod_self] at hval_ne
        omega
    · have h1 : (i.1 + k - j.1) % k = i.1 + k - j.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have hi1 : i.1 + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hi1] at hval_ne
      omega
  have hshort : HasCycle (d + 1) := by
    let c' : Fin (d + 1) → α := fun t ↦ c ⟨(j.1 + t.1) % k, Nat.mod_lt _ (by omega)⟩
    have hc'_inj : Function.Injective c' := by
      intro t₁ t₂ hEq
      have hfin := congrArg Fin.val (hc_inj hEq)
      dsimp only at hfin
      have ht₁ : t₁.1 < k := by omega
      have ht₂ : t₂.1 < k := by omega
      have hj_lt : j.1 < k := j.2
      ext
      by_cases h1 : j.1 + t₁.1 < k <;> by_cases h2 : j.1 + t₂.1 < k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hfin
        omega
      · have hmod2 : (j.1 + t₂.1) % k = j.1 + t₂.1 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt h1, hmod2] at hfin
        omega
      · have hmod1 : (j.1 + t₁.1) % k = j.1 + t₁.1 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt h2] at hfin
        omega
      · have hmod1 : (j.1 + t₁.1) % k = j.1 + t₁.1 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (j.1 + t₂.1) % k = j.1 + t₂.1 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2] at hfin
        omega
    have hc'_adj : ∀ t : Fin (d + 1),
        adj (c' t) (c' ⟨(t.1 + 1) % (d + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt t.2)⟩) := by
      intro t
      by_cases hlt : t.1 + 1 < d + 1
      · have hmod : (t.1 + 1) % (d + 1) = t.1 + 1 := Nat.mod_eq_of_lt hlt
        let u : Fin k := ⟨(j.1 + t.1) % k, Nat.mod_lt _ (by omega)⟩
        have hnext :
            (⟨(j.1 + (t.1 + 1) % (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(u.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
          ext
          dsimp only [u]
          rw [hmod, Nat.mod_add_mod, ← Nat.add_assoc]
        change adj (c u) (c ⟨(j.1 + (t.1 + 1) % (d + 1)) % k, Nat.mod_lt _ (by omega)⟩)
        rw [hnext]
        exact hc_adj u
      · have ht_eq : t.1 = d := by omega
        have hmod_t : (t.1 + 1) % (d + 1) = 0 := by rw [ht_eq, Nat.mod_self]
        have hjd : (j.1 + d) % k = i.1 := by
          have hi_lt : i.1 < k := i.2
          have hj_lt : j.1 < k := j.2
          dsimp only [d]
          rw [Nat.add_mod_mod]
          have hEq : j.1 + (i.1 + k - j.1) = i.1 + k := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        have h1 : (⟨(j.1 + t.1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
          Fin.ext (by dsimp only; rw [ht_eq, hjd])
        have h2 : (⟨(j.1 + (t.1 + 1) % (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
          Fin.ext (by dsimp only; rw [hmod_t, Nat.add_zero, Nat.mod_eq_of_lt j.2])
        change adj (c ⟨(j.1 + t.1) % k, _⟩) (c ⟨(j.1 + (t.1 + 1) % (d + 1)) % k, _⟩)
        rw [h1, h2]
        exact hadj
    exact ⟨by omega, c', hc'_inj, hc'_adj⟩
  exact Nat.find_min hex hd_bounds.2 hshort

/-- **Appendix C.5(b)** (`online_appendix.tex`, lines 676–700): if at some plan `e` at least one
team is viable under division rule `b` and every viable team is some member's strict last choice,
then `b` admits no reliable implementation even in ex post equilibrium. -/
theorem strict_last_choice_impossible_expost.{u, w} {V : Type u} [Finite V] {v : Set V → ℝ}
    (b : DivisionRule v) (e : V → ℝ) (he : IsPlan e)
    (hne : ∃ (S : Set V) (hS : S.Nonempty), (b.contract S hS).IsViable e)
    (hlast : ∀ (S : Set V) (hS : S.Nonempty), (b.contract S hS).IsViable e →
      ∃ i : V, IsStrictLastChoice b e S i) :
    ¬ ∃ M : Procedure.{u, w} V v, IsExPostEquilibrium M ∧ ReliablyImplements M b := by
  cases nonempty_fintype V
  classical
  rintro ⟨M, hEq, hRel⟩
  let VTeam := {S : Set V // ∃ hS : S.Nonempty, (b.contract S hS).IsViable e}
  have hVT_ne : Nonempty VTeam := by
    rcases hne with ⟨S, hS, hviab⟩
    exact ⟨⟨S, hS, hviab⟩⟩
  let hS : ∀ S : VTeam, S.1.Nonempty := fun S ↦ S.2.1
  let hviab : ∀ S : VTeam, (b.contract S.1 (hS S)).IsViable e := fun S ↦ S.2.2
  let pay : VTeam → V → ℝ := fun S i ↦ b.payOf S.1 (hS S) i
  have hm_ex : ∀ S : VTeam, ∃ i : V, IsStrictLastChoice b e S.1 i :=
    fun S ↦ hlast S.1 (hS S) (hviab S)
  let m : VTeam → V := fun S ↦ (hm_ex S).choose
  have hm_spec : ∀ S : VTeam, IsStrictLastChoice b e S.1 (m S) :=
    fun S ↦ (hm_ex S).choose_spec
  have hm_mem : ∀ S : VTeam, m S ∈ S.1 := fun S ↦ (hm_spec S).2.2.1
  have hm_other : ∀ S : VTeam, ∃ S' : VTeam, S' ≠ S ∧ m S ∈ S'.1 := by
    intro S
    rcases (hm_spec S).2.2.2.1 with ⟨S', hS', hne', hiS', hviab'⟩
    exact ⟨⟨S', hS', hviab'⟩, fun hEq ↦ hne' (congrArg Subtype.val hEq), hiS'⟩
  have hm_lt : ∀ S S' : VTeam, S' ≠ S → m S ∈ S'.1 → pay S (m S) < pay S' (m S) := by
    intro S S' hne' hiS'
    exact (hm_spec S).2.2.2.2 S'.1 (hS S') (fun hEq ↦ hne' (Subtype.ext hEq)) hiS' (hviab S')
  have hm_inj : Function.Injective m := by
    intro S₁ S₂ hEq
    by_contra hne'
    have h1 : pay S₁ (m S₁) < pay S₂ (m S₁) := hm_lt S₁ S₂ (Ne.symm hne') (hEq ▸ hm_mem S₂)
    have h2 : pay S₂ (m S₂) < pay S₁ (m S₂) := hm_lt S₂ S₁ hne' (hEq.symm ▸ hm_mem S₁)
    rw [hEq] at h1
    linarith
  -- Step 1: Extract a shortest chordless cycle `c : Fin k → VTeam` (`k ≥ 2`).
  let adj : VTeam → VTeam → Prop := fun S T ↦ S ≠ T ∧ m S ∈ T.1
  obtain ⟨k, hk2, c, hc_inj, hc_adj, hc_nochord⟩ :=
    exists_shortest_chordless_cycle adj (fun _ h ↦ h.1 rfl)
      (fun S ↦ let ⟨S', hne', hmem⟩ := hm_other S; ⟨S', hne'.symm, hmem⟩)
  let next : Fin k → Fin k := fun r ↦ ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prev : Fin k → Fin k := fun r ↦ ⟨(r.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ r : Fin k, next (prev r) = r := by
    intro r
    ext
    dsimp only [next, prev]
    rw [Nat.mod_add_mod]
    have hr : r.1 < k := r.2
    have hEq : r.1 + k - 1 + 1 = r.1 + k := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hprev_ne : ∀ r : Fin k, prev r ≠ r := by
    intro r hEq
    have hval := congrArg Fin.val hEq
    dsimp only [prev] at hval
    have hr : r.1 < k := r.2
    by_cases h0 : r.1 = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have hmod : (r.1 + k - 1) % k = r.1 - 1 := by
        have hsum : r.1 + k - 1 = (r.1 - 1) + k := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval
      omega
  have hchord : ∀ r s : Fin k, m (c r) ∈ (c s).1 → s = r ∨ s = next r := by
    intro r s hmem
    by_cases hsr : s = r
    · exact Or.inl hsr
    · exact Or.inr (hc_nochord r s ⟨fun hEq ↦ hsr (hc_inj hEq).symm, hmem⟩)
  -- Step 2: For each nonempty `Y ⊆ Fin k`, build `eY Y` making exactly `{c r | r ∈ Y}` viable.
  let inY : Finset (Fin k) → VTeam → Prop := fun Y S ↦ ∃ r ∈ Y, c r = S
  let eY : Finset (Fin k) → V → ℝ := fun Y i ↦
    if h : ∃ S : VTeam, m S = i ∧ ¬ inY Y S then pay h.choose i else e i
  have heY_out : ∀ (Y : Finset (Fin k)) (S : VTeam), ¬ inY Y S → eY Y (m S) = pay S (m S) := by
    intro Y S hnot
    have hex : ∃ S' : VTeam, m S' = m S ∧ ¬ inY Y S' := ⟨S, rfl, hnot⟩
    simp only [eY, dif_pos hex]
    have hch : hex.choose = S := hm_inj hex.choose_spec.1
    rw [hch]
  have heY_in : ∀ (Y : Finset (Fin k)) (S : VTeam), inY Y S → eY Y (m S) = e (m S) := by
    intro Y S hin
    have hnot : ¬ ∃ S' : VTeam, m S' = m S ∧ ¬ inY Y S' := by
      rintro ⟨S', hEq, hS'⟩
      exact hS' (hm_inj hEq ▸ hin)
    simp only [eY, dif_neg hnot]
  have he_le_eY : ∀ (Y : Finset (Fin k)) (i : V), e i ≤ eY Y i := by
    intro Y i
    dsimp only [eY]
    split_ifs with h
    · let S := h.choose
      have hmi : m S = i := h.choose_spec.1
      have hiS : i ∈ (b.contract S.1 (hS S)).team := by
        rw [b.team_eq]
        exact hmi ▸ hm_mem S
      exact (hviab S i hiS).le
    · exact le_rfl
  have heY_plan : ∀ Y : Finset (Fin k), IsPlan (eY Y) :=
    fun Y i ↦ (he i).trans (he_le_eY Y i)
  have heY_viab_iff : ∀ (Y : Finset (Fin k)) (T : Set V) (hT : T.Nonempty),
      (b.contract T hT).IsViable (eY Y) ↔ ∃ r ∈ Y, (c r).1 = T := by
    intro Y T hT
    refine ⟨fun hvY ↦ ?_, fun ⟨r, hrY, hrT⟩ ↦ ?_⟩
    · have hv_e : (b.contract T hT).IsViable e := fun i hi ↦
        lt_of_le_of_lt (he_le_eY Y i) (hvY i hi)
      let T' : VTeam := ⟨T, hT, hv_e⟩
      by_contra hnot
      have hnot' : ¬ inY Y T' := by
        rintro ⟨r, hrY, hrEq⟩
        exact hnot ⟨r, hrY, congrArg Subtype.val hrEq⟩
      have hmem : m T' ∈ (b.contract T hT).team := by
        rw [b.team_eq]
        exact hm_mem T'
      have hlt := hvY (m T') hmem
      have hEq_e : eY Y (m T') = (b.contract T hT).pay (m T') := heY_out Y T' hnot'
      linarith
    · intro i hi
      rw [b.team_eq] at hi
      have hic : i ∈ (c r).1 := hrT ▸ hi
      have hpay_eq : (b.contract T hT).pay i = pay (c r) i := by
        subst hrT
        rfl
      rw [hpay_eq]
      dsimp only [eY]
      split_ifs with h
      · let S := h.choose
        have hmi : m S = i := h.choose_spec.1
        have hnotS : ¬ inY Y S := h.choose_spec.2
        have hne_cr : c r ≠ S := fun hEq ↦ hnotS ⟨r, hrY, hEq⟩
        have hlt := hm_lt S (c r) hne_cr (hmi.symm ▸ hic)
        rwa [hmi] at hlt
      · have hic' : i ∈ (b.contract (c r).1 (hS (c r))).team := by
          rw [b.team_eq]
          exact hic
        exact hviab (c r) i hic'
  have heY_agree_except : ∀ {Y₁ Y₂ : Finset (Fin k)} {s : Fin k},
      (∀ r : Fin k, r ≠ s → (r ∈ Y₁ ↔ r ∈ Y₂)) →
      ∀ i : V, i ≠ m (c s) → eY Y₂ i = eY Y₁ i := by
    intro Y₁ Y₂ s hiff i hi
    have hpred : ∀ S : VTeam, m S = i → (inY Y₂ S ↔ inY Y₁ S) := by
      intro S hmi
      have hne_cs : S ≠ c s := fun hEq ↦ hi (hEq ▸ hmi.symm)
      refine ⟨fun ⟨r, hr₂, hrS⟩ ↦ ?_, fun ⟨r, hr₁, hrS⟩ ↦ ?_⟩
      · have hrs : r ≠ s := fun hEq ↦ hne_cs (hEq ▸ hrS.symm)
        exact ⟨r, (hiff r hrs).mpr hr₂, hrS⟩
      · have hrs : r ≠ s := fun hEq ↦ hne_cs (hEq ▸ hrS.symm)
        exact ⟨r, (hiff r hrs).mp hr₁, hrS⟩
    dsimp only [eY]
    by_cases h₂ : ∃ S : VTeam, m S = i ∧ ¬ inY Y₂ S
    · have h₁ : ∃ S : VTeam, m S = i ∧ ¬ inY Y₁ S := by
        rcases h₂ with ⟨S, hmi, hnot⟩
        exact ⟨S, hmi, fun hin ↦ hnot ((hpred S hmi).mpr hin)⟩
      rw [dif_pos h₂, dif_pos h₁]
      have hch : h₂.choose = h₁.choose := hm_inj (h₂.choose_spec.1.trans h₁.choose_spec.1.symm)
      rw [hch]
    · have h₁ : ¬ ∃ S : VTeam, m S = i ∧ ¬ inY Y₁ S := by
        rintro ⟨S, hmi, hnot⟩
        exact h₂ ⟨S, hmi, fun hin ↦ hnot ((hpred S hmi).mp hin)⟩
      rw [dif_neg h₂, dif_neg h₁]
  -- Step 3: For each nonempty `Y ⊆ Fin k`, reliable implementation picks `f Y ∈ Y`.
  let NE := {Y : Finset (Fin k) // Y.Nonempty}
  have hpick : ∀ Y : NE, ∃ r ∈ Y.1,
      prescribedOutcome M (eY Y.1) = some (b.contract (c r).1 (hS (c r))) := by
    intro Y
    rcases Y.2 with ⟨r₀, hr₀⟩
    have hex_viab : ∃ ct ∈ b.fullMenu, ct.IsViable (eY Y.1) := by
      refine ⟨b.contract (c r₀).1 (hS (c r₀)), ⟨(c r₀).1, hS (c r₀), rfl⟩, ?_⟩
      exact (heY_viab_iff Y.1 (c r₀).1 (hS (c r₀))).mpr ⟨r₀, hr₀, rfl⟩
    have hsome := hRel.2.2 (eY Y.1) (heY_plan Y.1) hex_viab
    rcases Option.isSome_iff_exists.mp hsome with ⟨ct, hct⟩
    have hct_menu : ct ∈ b.fullMenu := hRel.2.1 (prescribedOutcome_mem_menu M hct)
    rcases hct_menu with ⟨T, hT, rfl⟩
    have hct_viab : (b.contract T hT).IsViable (eY Y.1) :=
      hRel.1 (eY Y.1) (heY_plan Y.1) _ hct
    rcases (heY_viab_iff Y.1 T hT).mp hct_viab with ⟨r, hrY, hrT⟩
    refine ⟨r, hrY, ?_⟩
    subst hrT
    exact hct
  let f : NE → Fin k := fun Y ↦ (hpick Y).choose
  have hf_mem : ∀ Y : NE, f Y ∈ Y.1 := fun Y ↦ (hpick Y).choose_spec.1
  have hf_out : ∀ Y : NE,
      prescribedOutcome M (eY Y.1) = some (b.contract (c (f Y)).1 (hS (c (f Y)))) :=
    fun Y ↦ (hpick Y).choose_spec.2
  -- Step 4: Flip `prev (f Y)` in `Y` to form a fixed-point-free involution `g : NE → NE`.
  let flip : Fin k → Finset (Fin k) → Finset (Fin k) :=
    fun s Y ↦ if s ∈ Y then Y.erase s else insert s Y
  have hflip_mem_ne : ∀ (s : Fin k) (Y : Finset (Fin k)) (r : Fin k),
      r ≠ s → (r ∈ Y ↔ r ∈ flip s Y) := by
    intro s Y r hrs
    dsimp only [flip]
    split_ifs <;> simp [hrs]
  have hflip_invol : ∀ (s : Fin k) (Y : Finset (Fin k)), flip s (flip s Y) = Y := by
    intro s Y
    dsimp only [flip]
    by_cases hs : s ∈ Y
    · rw [if_pos hs, if_neg (Finset.notMem_erase s Y), Finset.insert_erase hs]
    · rw [if_neg hs, if_pos (Finset.mem_insert_self s Y), Finset.erase_insert hs]
  have hflip_ne : ∀ (s : Fin k) (Y : Finset (Fin k)), flip s Y ≠ Y := by
    intro s Y hEq
    dsimp only [flip] at hEq
    by_cases hs : s ∈ Y
    · rw [if_pos hs] at hEq
      have : s ∈ Y.erase s := hEq.symm ▸ hs
      exact Finset.notMem_erase s Y this
    · rw [if_neg hs] at hEq
      have : s ∈ Y := hEq ▸ Finset.mem_insert_self s Y
      exact hs this
  let g : NE → NE := fun Y ↦
    ⟨flip (prev (f Y)) Y.1, ⟨f Y, (hflip_mem_ne (prev (f Y)) Y.1 (f Y) (hprev_ne (f Y)).symm).mp
      (hf_mem Y)⟩⟩
  -- Step 5: Ex post equilibrium forces `f (g Y) = f Y`.
  have hfg : ∀ Y : NE, f (g Y) = f Y := by
    intro Y
    let t := f Y
    let s := prev t
    let Y' := g Y
    let t' := f Y'
    have hnext_s : next s = t := hnext_prev t
    have hcs_ct : m (c s) ∈ (c t).1 := hnext_s ▸ (hc_adj s).2
    have hpay_lt : pay (c s) (m (c s)) < pay (c t) (m (c s)) :=
      hm_lt (c s) (c t) (fun hEq ↦ hprev_ne t (hc_inj hEq).symm) hcs_ct
    have heY'_le : eY Y'.1 (m (c s)) ≤ pay (c s) (m (c s)) := by
      by_cases hin : inY Y'.1 (c s)
      · rw [heY_in Y'.1 (c s) hin]
        have hmem : m (c s) ∈ (b.contract (c s).1 (hS (c s))).team := by
          rw [b.team_eq]
          exact hm_mem (c s)
        exact (hviab (c s) (m (c s)) hmem).le
      · rw [heY_out Y'.1 (c s) hin]
    have hagree : ∀ j : V, j ≠ m (c s) → eY Y.1 j = eY Y'.1 j := by
      intro j hj
      exact (heY_agree_except (fun r hrs ↦ hflip_mem_ne s Y.1 r hrs) j hj).symm
    have hdev := exPost_payoff_ge_of_agree_except hEq (heY_plan Y'.1) hagree
    rw [hf_out Y, hf_out Y'] at hdev
    have hlhs : memberPayoff (some (b.contract (c t).1 (hS (c t)))) (m (c s)) (eY Y'.1 (m (c s))) =
        pay (c t) (m (c s)) - eY Y'.1 (m (c s)) := by
      simp only [memberPayoff, b.team_eq, if_pos hcs_ct]
      rfl
    rw [hlhs] at hdev
    by_cases hmem' : m (c s) ∈ (c t').1
    · rcases hchord s t' hmem' with hts | hEq_next
      · have hrhs :
            memberPayoff (some (b.contract (c t').1 (hS (c t')))) (m (c s)) (eY Y'.1 (m (c s))) =
              pay (c s) (m (c s)) - eY Y'.1 (m (c s)) := by
          simp only [memberPayoff, b.team_eq, if_pos hmem']
          change pay (c t') (m (c s)) - eY Y'.1 (m (c s)) = pay (c s) (m (c s)) - eY Y'.1 (m (c s))
          rw [hts]
        rw [hrhs] at hdev
        linarith
      · exact hEq_next.trans hnext_s
    · have hrhs :
          memberPayoff (some (b.contract (c t').1 (hS (c t')))) (m (c s)) (eY Y'.1 (m (c s))) =
            0 := by
        simp only [memberPayoff, b.team_eq, if_neg hmem']
      rw [hrhs] at hdev
      linarith
  have hg_inv : Function.Involutive g := by
    intro Y
    apply Subtype.ext
    change flip (prev (f (g Y))) (flip (prev (f Y)) Y.1) = Y.1
    rw [hfg Y, hflip_invol]
  have hg_fpf : ∀ Y : NE, g Y ≠ Y := by
    intro Y hEq
    exact hflip_ne (prev (f Y)) Y.1 (congrArg Subtype.val hEq)
  -- Step 6: Parity contradiction: `|NE| = 2^k - 1` is odd, yet `g` pairs all elements of `NE`.
  obtain ⟨m_card, hm_card⟩ := exists_even_card_of_fpf_involutive g hg_inv hg_fpf
  let sNE : Finset (Finset (Fin k)) := Finset.univ.erase ∅
  let eNE : NE ≃ ↥sNE :=
    { toFun := fun Y ↦ ⟨Y.1, Finset.mem_erase.mpr ⟨Y.2.ne_empty, Finset.mem_univ Y.1⟩⟩
      invFun := fun Y ↦ ⟨Y.1, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp Y.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_eq : Fintype.card NE = sNE.card := by
    rw [Fintype.card_congr eNE, Fintype.card_coe]
  have hcard_add : sNE.card + 1 = 2 ^ k := by
    have h1 : sNE.card + 1 = (Finset.univ : Finset (Finset (Fin k))).card :=
      Finset.card_erase_add_one (Finset.mem_univ ∅)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
    exact h1
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [pow_succ']
  omega

/-! ## 3. Cost Shares and Exit Orders (Appendix D) -/

private def remainingPoolIn {V : Type*} {A : Set V} (σ : Fin A.ncard ≃ ↥A)
    (k : Fin A.ncard) : Set V :=
  {j : V | ∃ hj : j ∈ A, k ≤ σ.symm ⟨j, hj⟩}

private noncomputable def consOrderEquiv {V : Type*} {A : Set V} {i : V} (hiA : i ∈ A)
    (hcard : (A \ {i}).ncard + 1 = A.ncard) (τ : Fin (A \ {i}).ncard ≃ ↥(A \ {i})) :
    Fin A.ncard ≃ ↥A :=
  open scoped Classical in
  (finCongr hcard).symm.trans
    { toFun := Fin.cases ⟨i, hiA⟩ fun k ↦ ⟨(τ k).1, (τ k).2.1⟩
      invFun := fun x ↦ if hx : x.1 = i then 0 else (τ.symm ⟨x.1, x.2, hx⟩).succ
      left_inv := fun k ↦ by
        refine Fin.cases ?_ ?_ k
        · simp
        · intro k'
          have hne : (τ k').1 ≠ i := (τ k').2.2
          simp [hne]
      right_inv := fun x ↦ by
        by_cases hx : x.1 = i
        · simp only [dif_pos hx, Fin.cases_zero]
          exact Subtype.ext hx.symm
        · simp only [dif_neg hx, Fin.cases_succ, Equiv.apply_symm_apply] }

private noncomputable def tailOrderEquiv {V : Type*} {A : Set V} {i : V}
    (hcard : (A \ {i}).ncard + 1 = A.ncard) (σ : Fin A.ncard ≃ ↥A)
    (h0 : (σ (finCongr hcard 0)).1 = i) :
    Fin (A \ {i}).ncard ≃ ↥(A \ {i}) :=
  { toFun := fun k ↦
      ⟨(σ (finCongr hcard k.succ)).1, (σ (finCongr hcard k.succ)).2, by
        intro hEq
        have hsub : σ (finCongr hcard k.succ) = σ (finCongr hcard 0) :=
          Subtype.ext (hEq.trans h0.symm)
        have hfin : (finCongr hcard k.succ : Fin A.ncard) = finCongr hcard 0 := σ.injective hsub
        exact Fin.succ_ne_zero k ((finCongr hcard).injective hfin)⟩
    invFun := fun y ↦
      Fin.pred ((finCongr hcard).symm (σ.symm ⟨y.1, y.2.1⟩)) (by
        intro hEq
        have h1 : σ.symm ⟨y.1, y.2.1⟩ = finCongr hcard 0 := by
          simpa using congrArg (finCongr hcard) hEq
        have h2 : (⟨y.1, y.2.1⟩ : ↥A) = σ (finCongr hcard 0) :=
          (σ.symm_apply_eq).mp h1
        exact y.2.2 ((congrArg Subtype.val h2).trans h0))
    left_inv := fun k ↦ by
      simp
    right_inv := fun y ↦ by
      ext
      simp [Fin.succ_pred] }

private lemma consOrderEquiv_tailOrderEquiv {V : Type*} {A : Set V} {i : V} (hiA : i ∈ A)
    (hcard : (A \ {i}).ncard + 1 = A.ncard) (σ : Fin A.ncard ≃ ↥A)
    (h0 : (σ (finCongr hcard 0)).1 = i) :
    consOrderEquiv hiA hcard (tailOrderEquiv hcard σ h0) = σ := by
  ext m
  let m' := (finCongr hcard).symm m
  have hm : m = finCongr hcard m' := ((finCongr hcard).apply_symm_apply m).symm
  rw [hm]
  refine Fin.cases ?_ ?_ m'
  · change i = (σ (finCongr hcard 0)).1
    exact h0.symm
  · intro k
    change (σ (finCongr hcard k.succ)).1 = (σ (finCongr hcard k.succ)).1
    rfl

private lemma sum_remainingPoolIn_consOrderEquiv {V : Type*} {v : Set V → ℝ}
    (norm : DivisionNorm v) {A : Set V} {i : V} (hiA : i ∈ A)
    (hcard : (A \ {i}).ncard + 1 = A.ncard) (τ : Fin (A \ {i}).ncard ≃ ↥(A \ {i})) :
    (∑ k : Fin A.ncard,
        norm.pay (remainingPoolIn (consOrderEquiv hiA hcard τ) k)
          (consOrderEquiv hiA hcard τ k).1) =
      norm.pay A i +
        ∑ k : Fin (A \ {i}).ncard, norm.pay (remainingPoolIn τ k) (τ k).1 := by
  classical
  let σ := consOrderEquiv hiA hcard τ
  rw [← Equiv.sum_comp (finCongr hcard), Fin.sum_univ_succ]
  have hpool0 : remainingPoolIn σ (finCongr hcard 0) = A := by
    ext j
    refine ⟨fun ⟨hjA, _⟩ ↦ hjA, fun hjA ↦ ⟨hjA, ?_⟩⟩
    change (0 : ℕ) ≤ (σ.symm ⟨j, hjA⟩ : ℕ)
    exact Nat.zero_le _
  have hval0 : (σ (finCongr hcard 0)).1 = i := by
    simp [σ, consOrderEquiv]
  have hterm : ∀ k : Fin (A \ {i}).ncard,
      norm.pay (remainingPoolIn σ (finCongr hcard k.succ)) (σ (finCongr hcard k.succ)).1 =
        norm.pay (remainingPoolIn τ k) (τ k).1 := by
    intro k
    have hvalk : (σ (finCongr hcard k.succ)).1 = (τ k).1 := by
      simp [σ, consOrderEquiv]
    have hpoolk : remainingPoolIn σ (finCongr hcard k.succ) = remainingPoolIn τ k := by
      ext j
      change (∃ hj : j ∈ A, finCongr hcard k.succ ≤ σ.symm ⟨j, hj⟩) ↔
        ∃ hj : j ∈ A \ {i}, k ≤ τ.symm ⟨j, hj⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨hjA, hle⟩
        have hji : j ≠ i := by
          rintro rfl
          have hsymm : σ.symm ⟨j, hjA⟩ = finCongr hcard 0 := by
            simp [σ, consOrderEquiv]
          rw [hsymm] at hle
          have hval : k.1 + 1 ≤ 0 := hle
          omega
        refine ⟨⟨hjA, hji⟩, ?_⟩
        have hsymm : σ.symm ⟨j, hjA⟩ = finCongr hcard (τ.symm ⟨j, hjA, hji⟩).succ := by
          simp [σ, consOrderEquiv, hji]
        rw [hsymm] at hle
        have hval : k.1 + 1 ≤ (τ.symm ⟨j, hjA, hji⟩).1 + 1 := hle
        exact Nat.le_of_succ_le_succ hval
      · rintro ⟨⟨hjA, hji⟩, hle⟩
        have hji' : j ≠ i := hji
        refine ⟨hjA, ?_⟩
        have hsymm : σ.symm ⟨j, hjA⟩ = finCongr hcard (τ.symm ⟨j, hjA, hji⟩).succ := by
          simp [σ, consOrderEquiv, hji']
        rw [hsymm]
        have hval : k.1 ≤ (τ.symm ⟨j, hjA, hji⟩).1 := hle
        exact Nat.succ_le_succ hval
    rw [hvalk, hpoolk]
  change norm.pay (remainingPoolIn σ (finCongr hcard 0)) (σ (finCongr hcard 0)).1 +
      (∑ k : Fin (A \ {i}).ncard,
        norm.pay (remainingPoolIn σ (finCongr hcard k.succ)) (σ (finCongr hcard k.succ)).1) = _
  rw [hpool0, hval0]
  simp_rw [hterm]

private lemma popMono_fullMenu_bestOffer_eq {V : Type*} [Finite V] {v : Set V → ℝ}
    (norm : DivisionNorm v) (hmenu : norm.menu = {S : Set V | S.Nonempty})
    (hpm : IsPopulationMonotonic norm) {A : Set V} {i : V} (hiA : i ∈ A) :
    bestOffer norm A i = norm.pay A i := by
  have hA_menu : A ∈ norm.menu := by
    rw [hmenu]
    exact ⟨i, hiA⟩
  have hA_perm : A ∈ permittedInPool norm A := ⟨hA_menu, Subset.rfl⟩
  refine le_antisymm ?_ (pay_le_bestOffer norm hA_perm hiA)
  rcases (bestOffer_isGreatest norm A ⟨A, hA_perm, hiA⟩).1 with ⟨S, hS, hiS, hEq⟩
  rw [hEq]
  exact hpm S hS.1 A hA_menu hS.2 i hiS

private lemma popMono_fullMenu_isCoordinating {V : Type*} [Finite V] {v : Set V → ℝ}
    (norm : DivisionNorm v) (hmenu : norm.menu = {S : Set V | S.Nonempty})
    (hpm : IsPopulationMonotonic norm) :
    IsCoordinating norm := by
  intro A ⟨S, hS⟩
  have hA_ne : A.Nonempty := (norm.nonempty_of_mem S hS.1).mono hS.2
  have hA_menu : A ∈ norm.menu := by
    rw [hmenu]
    exact hA_ne
  refine ⟨A, ⟨hA_menu, Subset.rfl⟩,
    fun i hiA ↦ (popMono_fullMenu_bestOffer_eq norm hmenu hpm hiA).symm⟩

private lemma popMono_fullMenu_deterrenceCost_isLeast_orders {V : Type*} [Finite V]
    {v : Set V → ℝ} (norm : DivisionNorm v) (hmenu : norm.menu = {S : Set V | S.Nonempty})
    (hpm : IsPopulationMonotonic norm) (A : Set V) :
    IsLeast
      {c : ℝ | ∃ σ : Fin A.ncard ≃ ↥A,
        c = ∑ k : Fin A.ncard, norm.pay (remainingPoolIn σ k) (σ k).1}
      (deterrenceCost norm A) := by
  have hcoord : IsCoordinating norm := popMono_fullMenu_isCoordinating norm hmenu hpm
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n →
      IsLeast
        {c : ℝ | ∃ σ : Fin B.ncard ≃ ↥B,
          c = ∑ k : Fin B.ncard, norm.pay (remainingPoolIn σ k) (σ k).1}
        (deterrenceCost norm B) from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    rcases B.eq_empty_or_nonempty with rfl | hB_ne
    · have hempty : permittedInPool norm (∅ : Set V) = ∅ := by
        ext S
        simp only [permittedInPool, mem_sep_iff, mem_empty_iff_false, iff_false, not_and]
        intro hSm hSsub
        rcases norm.nonempty_of_mem S hSm with ⟨x, hx⟩
        exact notMem_empty x (hSsub hx)
      rw [deterrenceCost_eq_zero_of_empty norm ∅ hempty]
      have h0 : (∅ : Set V).ncard = 0 := ncard_empty V
      have : IsEmpty (Fin (∅ : Set V).ncard) := h0 ▸ inferInstance
      refine ⟨⟨Equiv.equivOfIsEmpty (Fin (∅ : Set V).ncard) ↥(∅ : Set V),
        (Fintype.sum_empty _).symm⟩, ?_⟩
      rintro _ ⟨σ, rfl⟩
      rw [Fintype.sum_empty]
    · have hB_menu : B ∈ norm.menu := by
        rw [hmenu]
        exact hB_ne
      have hB_perm : B ∈ permittedInPool norm B := ⟨hB_menu, Subset.rfl⟩
      have hdp := thm_removal_dp norm hcoord B ⟨B, hB_perm⟩
      refine ⟨?_, ?_⟩
      · rcases hdp.1 with ⟨i, hi_act, hEq⟩
        dsimp only at hEq
        have hiB : i ∈ B := by
          rcases hi_act with ⟨S, hS, hiS⟩
          exact hS.2 hiS
        have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
        have hcard1 : (B \ {i}).ncard + 1 = B.ncard := ncard_sdiff_singleton_add_one hiB
        rcases (ih _ hlt (B \ {i}) rfl).1 with ⟨τ, hτ⟩
        refine ⟨consOrderEquiv hiB hcard1 τ, ?_⟩
        rw [sum_remainingPoolIn_consOrderEquiv norm hiB hcard1 τ, ← hτ,
          ← popMono_fullMenu_bestOffer_eq norm hmenu hpm hiB, hEq]
      · rintro _ ⟨σ, rfl⟩
        have hB_pos : 0 < B.ncard := (ncard_pos (toFinite B)).mpr hB_ne
        let i : V := (σ ⟨0, hB_pos⟩).1
        have hiB : i ∈ B := (σ ⟨0, hB_pos⟩).2
        have hcard1 : (B \ {i}).ncard + 1 = B.ncard := ncard_sdiff_singleton_add_one hiB
        have h0 : (σ (finCongr hcard1 0)).1 = i := rfl
        let τ := tailOrderEquiv hcard1 σ h0
        have hσ_eq : consOrderEquiv hiB hcard1 τ = σ :=
          consOrderEquiv_tailOrderEquiv hiB hcard1 σ h0
        have hsum :
            (∑ k : Fin B.ncard, norm.pay (remainingPoolIn σ k) (σ k).1) =
              norm.pay B i +
                ∑ k : Fin (B \ {i}).ncard, norm.pay (remainingPoolIn τ k) (τ k).1 := by
          rw [← hσ_eq]
          exact sum_remainingPoolIn_consOrderEquiv norm hiB hcard1 τ
        have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
        have hsub : deterrenceCost norm (B \ {i}) ≤
            ∑ k : Fin (B \ {i}).ncard, norm.pay (remainingPoolIn τ k) (τ k).1 :=
          (ih _ hlt (B \ {i}) rfl).2 ⟨τ, rfl⟩
        have hhi : i ∈ activeMembers norm B := ⟨B, hB_perm, hiB⟩
        have hle := deterrenceCost_le_bestOffer_add norm B hhi
        rw [popMono_fullMenu_bestOffer_eq norm hmenu hpm hiB] at hle
        linarith

private lemma popMono_fullMenu_resilience_isLeast_orders {V : Type*} [Finite V]
    {v : Set V → ℝ} (norm : DivisionNorm v) (hmenu : norm.menu = {S : Set V | S.Nonempty})
    (hpm : IsPopulationMonotonic norm) :
    IsLeast
      {c : ℝ | ∃ σ : Fin (univ : Set V).ncard ≃ V,
        c = ∑ k : Fin (univ : Set V).ncard, norm.pay (remainingPool σ k) (σ k)}
      (resilience norm) := by
  have h := popMono_fullMenu_deterrenceCost_isLeast_orders norm hmenu hpm univ
  have hset :
      {c : ℝ | ∃ σ : Fin (univ : Set V).ncard ≃ ↥(univ : Set V),
        c = ∑ k : Fin (univ : Set V).ncard, norm.pay (remainingPoolIn σ k) (σ k).1} =
      {c : ℝ | ∃ σ : Fin (univ : Set V).ncard ≃ V,
        c = ∑ k : Fin (univ : Set V).ncard, norm.pay (remainingPool σ k) (σ k)} := by
    ext c
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.trans (Equiv.Set.univ V), Finset.sum_congr rfl fun k _ ↦ ?_⟩
      have hpool : remainingPoolIn σ k = remainingPool (σ.trans (Equiv.Set.univ V)) k := by
        ext j
        simp [remainingPoolIn, remainingPool]
      rw [hpool]
      rfl
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.trans (Equiv.Set.univ V).symm, Finset.sum_congr rfl fun k _ ↦ ?_⟩
      have hpool : remainingPoolIn (σ.trans (Equiv.Set.univ V).symm) k = remainingPool σ k := by
        ext j
        simp [remainingPoolIn, remainingPool]
      rw [hpool]
      rfl
  rwa [hset] at h

/-- **Appendix D**. For $K(S) = B|S| - v(S)$, the maximum sum of exit charges less $K(N)$
equals $v(N) - C_b(N)$. The welfare interpretation in the paper uses the separate result
of Moulin and Shenker (2001). -/
theorem prop_cost_sharing_equiv {V : Type*} [Finite V] (v : Set V → ℝ) (B : ℝ)
    (hv0 : v ∅ = 0) (hpos : ∀ i : V, 0 < v {i}) (hsup : IsSupermodular v) (hvB : v univ < B) :
    let K : Set V → ℝ := fun S ↦ B * (S.ncard : ℝ) - v S
    K ∅ = 0 ∧
    (∀ S T : Set V, S ⊆ T → K S ≤ K T) ∧
    (∀ S T : Set V, K (S ∪ T) + K (S ∩ T) ≤ K S + K T) ∧
    (∀ (A : Set V) (i : V), i ∈ A → shapleyShare K A i = B - shapleyShare v A i) ∧
    (∀ (T A : Set V), T ⊆ A → ∀ i ∈ T,
      shapleyShare K A i ≤ shapleyShare K T i) ∧
    (∀ (norm : DivisionNorm v),
      norm.menu = {S : Set V | S.Nonempty} →
      IsPopulationMonotonic norm →
      IsGreatest
        {w : ℝ | ∃ σ : Fin (univ : Set V).ncard ≃ V,
          w = (∑ k : Fin (univ : Set V).ncard, (B - norm.pay (remainingPool σ k) (σ k))) -
            K univ}
        (v univ - resilience norm)) ∧
    (potential K univ - K univ = v univ - potential v univ) ∧
    (∀ (norm : DivisionNorm v),
      IsFairDivisionNorm v norm →
      v univ - resilience norm = potential K univ - K univ) := by
  dsimp only
  let K : Set V → ℝ := fun S ↦ B * (S.ncard : ℝ) - v S
  have hv_mono : IsMonotoneGame v :=
    isMonotoneGame_of_supermodular hv0 hsup fun i ↦ (hpos i).le
  have hB_const : ∀ S : Set V, (∑ᶠ _ ∈ S, B) = B * (S.ncard : ℝ) := by
    intro S
    rw [finsum_mem_eq_finite_toFinset_sum _ (toFinite S), Finset.sum_const,
      ← ncard_eq_toFinset_card S (toFinite S), nsmul_eq_mul, mul_comm]
  have hK_eq : K = fun S ↦ (∑ᶠ _ ∈ S, B) - v S := by
    funext S
    simp [K, hB_const S]
  have hK_shap : ∀ (A : Set V) (i : V), i ∈ A → shapleyShare K A i = B - shapleyShare v A i := by
    intro A i hiA
    rw [hK_eq, shapleyShare_sub, shapleyShare_finsum_mem (fun _ ↦ B) hiA]
  have hpot_eq : potential K univ - K univ = v univ - potential v univ := by
    rw [hK_eq, potential_sub, potential_finsum_mem (fun _ ↦ B) univ]
    simp only [hB_const univ]
    ring
  refine ⟨?_, ?_, ?_, hK_shap, ?_, ?_, hpot_eq, ?_⟩
  · simp [hv0]
  · intro S T hST
    rcases eq_or_ssubset_of_subset hST with rfl | hssub
    · exact le_rfl
    · have hcard_lt : S.ncard + 1 ≤ T.ncard := ncard_lt_ncard hssub (toFinite T)
      have hcard_cast : (S.ncard : ℝ) + 1 ≤ (T.ncard : ℝ) := by exact_mod_cast hcard_lt
      have hvS : 0 ≤ v S := hv0 ▸ hv_mono ∅ S (empty_subset S)
      have hvT : v T ≤ v univ := hv_mono T univ (subset_univ T)
      have hB_pos : 0 < B := lt_of_le_of_lt (hv0 ▸ hv_mono ∅ univ (empty_subset univ)) hvB
      nlinarith
  · intro S T
    have hcard : (S ∪ T).ncard + (S ∩ T).ncard = S.ncard + T.ncard :=
      ncard_union_add_ncard_inter S T (toFinite S) (toFinite T)
    have hcardR : ((S ∪ T).ncard : ℝ) + ((S ∩ T).ncard : ℝ) = (S.ncard : ℝ) + (T.ncard : ℝ) := by
      exact_mod_cast hcard
    have hB_mul :
        B * (((S ∪ T).ncard : ℝ) + ((S ∩ T).ncard : ℝ)) = B * ((S.ncard : ℝ) + (T.ncard : ℝ)) :=
      congrArg (B * ·) hcardR
    have hv_st := hsup S T
    linarith
  · intro T A hTA i hiT
    rw [hK_shap A i (hTA hiT), hK_shap T i hiT]
    linarith [shapleyShare_popMono hv0 hsup hTA hiT]
  · intro norm hmenu hpm
    have hleast := popMono_fullMenu_resilience_isLeast_orders norm hmenu hpm
    have hsum_id : ∀ σ : Fin (univ : Set V).ncard ≃ V,
        (∑ k : Fin (univ : Set V).ncard, (B - norm.pay (remainingPool σ k) (σ k))) - K univ =
          v univ - ∑ k : Fin (univ : Set V).ncard, norm.pay (remainingPool σ k) (σ k) := by
      intro σ
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [K]
      ring
    refine ⟨?_, ?_⟩
    · rcases hleast.1 with ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      rw [hsum_id σ, hσ]
    · rintro _ ⟨σ, rfl⟩
      rw [hsum_id σ]
      linarith [hleast.2 ⟨σ, rfl⟩]
  · intro norm hfair
    have hres : resilience norm = potential v univ :=
      ((thm_fair_defence v hv0 hsup hpos).2.2 norm hfair).2.1 univ
    rw [hres, hpot_eq]

end Deterrence
