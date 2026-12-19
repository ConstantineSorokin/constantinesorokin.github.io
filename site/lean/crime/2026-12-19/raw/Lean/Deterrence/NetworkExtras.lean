/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Networks

/-!
# Linear-Quadratic Network Extras, Connectedness, and Proposition A.1 (`v28`)

Extends `Deterrence.Networks` with Nash-earnings monotonicity (`prop_lq_equilibrium_v28`),
the connectedness characterization of positive project values (`projectValue_pos_iff_connected`),
arbitrary-subset potential and departure-drop formulas, eq. `(A.1)` slack characterization,
disconnected-component invariance, and the full Proposition A.1 bundle (`prop_walks_and_gains_v28`).
-/

namespace Deterrence

open Set

/-! ## 1. Basic Sum, Walk, and Summability Helpers -/

private lemma finsum_mem_nonneg' {α : Type*} {s : Set α} (hs : s.Finite) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∑ᶠ x ∈ s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum f hs]
  exact Finset.sum_nonneg fun x hx ↦ hf x (hs.mem_toFinset.mp hx)

private lemma finsum_mem_subset_le' {α : Type*} {s t : Set α} (ht : t.Finite) (hst : s ⊆ t)
    {f : α → ℝ} (hf : ∀ x ∈ t, 0 ≤ f x) : (∑ᶠ x ∈ s, f x) ≤ ∑ᶠ x ∈ t, f x := by
  have hs : s.Finite := ht.subset hst
  rw [finsum_mem_eq_finite_toFinset_sum f hs, finsum_mem_eq_finite_toFinset_sum f ht]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
    (fun x hx _ ↦ hf x (ht.mem_toFinset.mp hx))
  exact ht.mem_toFinset.mpr (hst (hs.mem_toFinset.mp hx))

private lemma walkWeight_nonneg' {V : Type*} (G : Network V) {η : ℝ} (hη : 0 ≤ η) (k : ℕ)
    (w : Fin (k + 1) → V) : 0 ≤ walkWeight G η k w :=
  mul_nonneg (pow_nonneg hη k) (Finset.prod_nonneg fun _ _ ↦ G.nonneg _ _)

private lemma walkValue_nonneg' {V : Type*} (G : Network V) {η : ℝ} (hη : 0 ≤ η) (k : ℕ)
    (w : Fin (k + 1) → V) : 0 ≤ walkValue G η k w :=
  mul_nonneg (by positivity) (walkWeight_nonneg' G hη k w)

private lemma lqEffort_nonneg' {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (S : Set V) (i : V) : 0 ≤ lqEffort G η S i := by
  cases nonempty_fintype V
  exact tsum_nonneg fun k ↦ finsum_mem_nonneg' (toFinite _) fun w _ ↦ walkWeight_nonneg' G hη k w

private lemma summable_lqEffort_of_mem {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {S : Set V} {i : V} (hi : i ∈ S) :
    Summable (fun k : ℕ ↦
      ∑ᶠ w ∈ {w : Fin (k + 1) → V | (∀ t, w t ∈ S) ∧ w 0 = i}, walkWeight G η k w) := by
  have hfp := (prop_lq_equilibrium G η hη hρ S).2.2.1 i hi
  have hsum_nn : 0 ≤ ∑ᶠ j ∈ S, G.g i j * lqEffort G η S j :=
    finsum_mem_nonneg' (toFinite S) fun j _ ↦
      mul_nonneg (G.nonneg i j) (lqEffort_nonneg' G hη S j)
  have hpos : 0 < lqEffort G η S i := by nlinarith
  by_contra hnot
  have hzero : lqEffort G η S i = 0 := tsum_eq_zero_of_not_summable hnot
  linarith

private lemma lqEffort_mono {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (hρ : η * spectralRadius G < 1) {T S : Set V} (hTS : T ⊆ S) {i : V} (hiT : i ∈ T) :
    lqEffort G η T i ≤ lqEffort G η S i := by
  cases nonempty_fintype V
  let fT : ℕ → ℝ := fun k ↦
    ∑ᶠ w ∈ {w : Fin (k + 1) → V | (∀ t, w t ∈ T) ∧ w 0 = i}, walkWeight G η k w
  let fS : ℕ → ℝ := fun k ↦
    ∑ᶠ w ∈ {w : Fin (k + 1) → V | (∀ t, w t ∈ S) ∧ w 0 = i}, walkWeight G η k w
  have hsumS : Summable fS := summable_lqEffort_of_mem G hη hρ (hTS hiT)
  have hle : ∀ k : ℕ, fT k ≤ fS k := fun k ↦ by
    dsimp only [fT, fS]
    refine finsum_mem_subset_le' (toFinite _) ?_ fun w _ ↦ walkWeight_nonneg' G hη k w
    intro w hw
    exact ⟨fun t ↦ hTS (hw.1 t), hw.2⟩
  have hnn : ∀ k : ℕ, 0 ≤ fT k := fun k ↦
    finsum_mem_nonneg' (toFinite _) fun w _ ↦ walkWeight_nonneg' G hη k w
  have hsumT : Summable fT := Summable.of_nonneg_of_le hnn hle hsumS
  exact hsumT.tsum_le_tsum hle hsumS

/-! ## 2. Linear-Quadratic Equilibrium and Nash-Earnings Monotonicity (`v28`) -/

/-- **Linear-quadratic equilibrium, Nash earnings, and monotonicity** (`main.tex` §1, eq. `eq:lq`):
unique equilibrium, payoff identity, and weak monotonicity of Nash earnings as partners join. -/
theorem prop_lq_equilibrium_v28 {V : Type*} [Finite V] (G : Network V) (η : ℝ)
    (hη : 0 < η) (hρ : η * spectralRadius G < 1) :
    (∀ S : Set V,
      let xS : V → ℝ := open scoped Classical in fun i ↦ if i ∈ S then lqEffort G η S i else 0
      IsLQEquilibrium G η S xS ∧
        (∀ y : V → ℝ, IsLQEquilibrium G η S y → y = xS) ∧
        (∀ i ∈ S, lqEffort G η S i - η * (∑ᶠ j ∈ S, G.g i j * lqEffort G η S j) = 1) ∧
        (∀ i ∈ S, lqPayoff G η S xS i = lqNashEarnings G η S i)) ∧
    (∀ T S : Set V, T ⊆ S → ∀ i ∈ T, lqNashEarnings G η T i ≤ lqNashEarnings G η S i) := by
  refine ⟨fun S ↦ prop_lq_equilibrium G η hη.le hρ S, fun T S hTS i hiT ↦ ?_⟩
  have h0 : 0 ≤ lqEffort G η T i := lqEffort_nonneg' G hη.le T i
  have hle : lqEffort G η T i ≤ lqEffort G η S i := lqEffort_mono G hη.le hρ hTS hiT
  simp only [lqNashEarnings]
  nlinarith

/-! ## 3. Nonnegativity and Connectedness Characterization of `projectValue` -/

/-- Project values $\gamma_D$ are nonnegative for every subset $D \subseteq N$. -/
theorem projectValue_nonneg_pub {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (D : Set V) : 0 ≤ projectValue G η D := by
  cases nonempty_fintype V
  exact tsum_nonneg fun k ↦ finsum_mem_nonneg' (toFinite _) fun w _ ↦ walkValue_nonneg' G hη k w

private lemma summable_project_slice_of_nonempty {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {D : Set V} (hD : D.Nonempty) :
    Summable (fun k : ℕ ↦ ∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D}, walkValue G η k w) := by
  cases nonempty_fintype V
  rcases hD with ⟨i₀, _⟩
  obtain ⟨-, -, hsolo, -, hwalks, -, -, -⟩ := prop_walks_and_projects G η hη hρ
  let allWalk : ℕ → ℝ := fun k ↦
    ∑ᶠ w ∈ {w : Fin (k + 1) → V | ∀ t, w t ∈ (univ : Set V)}, walkValue G η k w
  have hv_univ : lqProceeds G η univ = ∑' k : ℕ, allWalk k := (hwalks univ).1
  have hv_proj : lqProceeds G η univ =
      ∑ᶠ E ∈ {E : Set V | E.Nonempty ∧ E ⊆ univ}, projectValue G η E := (hwalks univ).2
  have hv_pos : 0 < lqProceeds G η univ := by
    have hfin : {E : Set V | E.Nonempty ∧ E ⊆ (univ : Set V)}.Finite := toFinite _
    have hmem : ({i₀} : Set V) ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨singleton_nonempty i₀, subset_univ _⟩
    have hle : projectValue G η {i₀} ≤ lqProceeds G η univ := by
      rw [hv_proj, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.single_le_sum (fun E _ ↦ projectValue_nonneg_pub G hη E) hmem
    linarith [(hsolo i₀).1]
  have hsum_all : Summable allWalk := by
    by_contra hnot
    have hzero : lqProceeds G η univ = 0 := by rw [hv_univ, tsum_eq_zero_of_not_summable hnot]
    linarith
  refine Summable.of_nonneg_of_le
    (fun k ↦ finsum_mem_nonneg' (toFinite _) fun w _ ↦ walkValue_nonneg' G hη k w)
    (fun k ↦ by
      dsimp only [allWalk]
      refine finsum_mem_subset_le' (toFinite _) ?_ fun w _ ↦ walkValue_nonneg' G hη k w
      intro w _ _
      exact mem_univ _)
    hsum_all

private def netAdj' {V : Type*} (G : Network V) (X : Set V) (u w : V) : Prop :=
  u ∈ X ∧ w ∈ X ∧ 0 < G.g u w

private lemma netAdj'_symm {V : Type*} {G : Network V} {X : Set V} {u w : V}
    (h : netAdj' G X u w) : netAdj' G X w u :=
  ⟨h.2.1, h.1, G.symm u w ▸ h.2.2⟩

private lemma reflTransGen_netAdj'_symm {V : Type*} {G : Network V} {X : Set V} {x y : V}
    (h : Relation.ReflTransGen (netAdj' G X) x y) :
    Relation.ReflTransGen (netAdj' G X) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head (netAdj'_symm hbc)

private lemma reflTransGen_netAdj'_mono {V : Type*} {G : Network V} {X Y : Set V}
    (hXY : X ⊆ Y) {x y : V} (h : Relation.ReflTransGen (netAdj' G X) x y) :
    Relation.ReflTransGen (netAdj' G Y) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hXY hbc.1, hXY hbc.2.1, hbc.2.2⟩

private lemma isConnectedSubnetwork_of_projectValue_ne_zero {V : Type*} (G : Network V) (η : ℝ)
    {D : Set V} (hne : projectValue G η D ≠ 0) : IsConnectedSubnetwork G D := by
  have hex_k : ∃ k : ℕ,
      (∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D}, walkValue G η k w) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [projectValue]
    simp_rw [hall]
    exact tsum_zero
  rcases hex_k with ⟨k, hk⟩
  have hex_w : ∃ w : Fin (k + 1) → V, range w = D ∧ walkValue G η k w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (finsum_mem_eq_zero_of_forall_eq_zero fun w hw ↦ hall w hw)
  rcases hex_w with ⟨w, hrw, hw_ne⟩
  have hprod_ne : (∏ t : Fin k, G.g (w t.castSucc) (w t.succ)) ≠ 0 := by
    intro hp0
    exact hw_ne (by simp [walkValue, walkWeight, hp0])
  have hstep_pos : ∀ t : Fin k, 0 < G.g (w t.castSucc) (w t.succ) := by
    intro t
    have hne_t := (Finset.prod_ne_zero_iff.mp hprod_ne) t (Finset.mem_univ t)
    exact lt_of_le_of_ne (G.nonneg _ _) (Ne.symm hne_t)
  have hwD : ∀ s : Fin (k + 1), w s ∈ D := fun s ↦ hrw ▸ ⟨s, rfl⟩
  have hreach_nat : ∀ (m : ℕ) (hm : m < k + 1),
      Relation.ReflTransGen (netAdj' G D) (w 0) (w ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact .refl
    | succ m ih =>
      intro hm1
      let t : Fin k := ⟨m, by omega⟩
      exact (ih (by omega)).tail ⟨hwD t.castSucc, hwD t.succ, hstep_pos t⟩
  have h0_to : ∀ s : Fin (k + 1), Relation.ReflTransGen (netAdj' G D) (w 0) (w s) :=
    fun s ↦ hreach_nat s.1 s.2
  refine ⟨⟨w 0, hwD 0⟩, fun x hx y hy ↦ ?_⟩
  rcases (hrw ▸ hx : x ∈ range w) with ⟨s₁, rfl⟩
  rcases (hrw ▸ hy : y ∈ range w) with ⟨s₂, rfl⟩
  exact (reflTransGen_netAdj'_symm (h0_to s₁)).trans (h0_to s₂)

private lemma exists_crossing_edge' {V : Type*} {G : Network V} {B T : Set V}
    (hB : IsConnectedSubnetwork G B) (hT_ne : T.Nonempty) (hTB : T ⊆ B)
    (hBT : (B \ T).Nonempty) :
    ∃ i ∈ T, ∃ j ∈ B \ T, 0 < G.g i j := by
  rcases hT_ne with ⟨a, haT⟩
  rcases hBT with ⟨b, hbB, hbT⟩
  have hpath : Relation.ReflTransGen (netAdj' G B) a b := hB.2 a (hTB haT) b hbB
  suffices h : ∀ x : V, Relation.ReflTransGen (netAdj' G B) a x →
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

private lemma projectValue_eq_zero_of_split {V : Type*} (G : Network V) (η : ℝ)
    {A U D : Set V} (hDA : D ⊆ A) (hno : ∀ i ∈ U, ∀ j ∈ A \ U, G.g i j = 0)
    (hDU : (D ∩ U).Nonempty) (hDsU : (D \ U).Nonempty) :
    projectValue G η D = 0 := by
  by_contra hne
  have hconn := isConnectedSubnetwork_of_projectValue_ne_zero G η hne
  have hD_diff : (D \ (D ∩ U)).Nonempty := by
    rcases hDsU with ⟨j, hjD, hjU⟩
    exact ⟨j, hjD, fun h ↦ hjU h.2⟩
  obtain ⟨i, hi, j, hj, hpos⟩ := exists_crossing_edge' hconn hDU inter_subset_left hD_diff
  have hjU : j ∉ U := fun hjU ↦ hj.2 ⟨hj.1, hjU⟩
  have h0 := hno i hi.2 j ⟨hDA hj.1, hjU⟩
  linarith

private def snocWalk {V : Type*} {k : ℕ} (w : Fin (k + 1) → V) (c : V) : Fin (k + 2) → V :=
  fun t ↦ if h : t.1 < k + 1 then w ⟨t.1, h⟩ else c

private lemma exists_posWalk_between {V : Type*} {G : Network V} {D : Set V} {u v : V}
    (hu : u ∈ D) (h : Relation.ReflTransGen (netAdj' G D) u v) :
    ∃ (k : ℕ) (w : Fin (k + 1) → V),
      w 0 = u ∧ w (Fin.last k) = v ∧ (∀ t, w t ∈ D) ∧
        ∀ t : Fin k, 0 < G.g (w t.castSucc) (w t.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ ↦ u, rfl, rfl, fun _ ↦ hu, fun t ↦ Fin.elim0 t⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨k, w, hw0, hwlast, hwD, hwpos⟩
    refine ⟨k + 1, snocWalk w c, ?_, ?_, ?_, ?_⟩
    · simp only [snocWalk, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
      exact hw0
    · simp only [snocWalk, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    · intro t
      simp only [snocWalk]
      split_ifs
      · exact hwD _
      · exact hbc.2.1
    · intro t
      by_cases hlt : t.1 < k
      · have h1 : t.castSucc.1 < k + 1 := by change t.1 < k + 1; omega
        have h2 : t.succ.1 < k + 1 := by change t.1 + 1 < k + 1; omega
        simp only [snocWalk, dif_pos h1, dif_pos h2]
        exact hwpos ⟨t.1, hlt⟩
      · have heq : t.1 = k := by omega
        have h1 : t.castSucc.1 < k + 1 := by change t.1 < k + 1; omega
        have h2 : ¬ (t.succ.1 < k + 1) := by change ¬ (t.1 + 1 < k + 1); omega
        simp only [snocWalk, dif_pos h1, dif_neg h2]
        have hlast : (⟨t.castSucc.1, h1⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (by change t.1 = k; exact heq)
        rw [hlast, hwlast]
        exact hbc.2.2

private def concatWalk {V : Type*} {k₁ k₂ : ℕ}
    (w₁ : Fin (k₁ + 1) → V) (w₂ : Fin (k₂ + 1) → V) : Fin (k₁ + k₂ + 1) → V :=
  fun t ↦ if h : t.1 ≤ k₁ then w₁ ⟨t.1, by omega⟩ else w₂ ⟨t.1 - k₁, by omega⟩

private lemma range_concatWalk {V : Type*} {k₁ k₂ : ℕ}
    {w₁ : Fin (k₁ + 1) → V} {w₂ : Fin (k₂ + 1) → V} (hjoin : w₁ (Fin.last k₁) = w₂ 0) :
    range (concatWalk w₁ w₂) = range w₁ ∪ range w₂ := by
  ext x
  simp only [mem_range, mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    simp only [concatWalk]
    split_ifs with h
    · exact Or.inl ⟨⟨t.1, by omega⟩, rfl⟩
    · exact Or.inr ⟨⟨t.1 - k₁, by omega⟩, rfl⟩
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · refine ⟨⟨s.1, by omega⟩, ?_⟩
      have hs : s.1 ≤ k₁ := Nat.lt_succ_iff.mp s.2
      simp only [concatWalk, dif_pos hs]
    · by_cases hs0 : s.1 = 0
      · have hs : s = 0 := Fin.ext hs0
        subst hs
        refine ⟨⟨k₁, by omega⟩, ?_⟩
        simp only [concatWalk, le_rfl, ↓reduceDIte]
        exact hjoin
      · refine ⟨⟨k₁ + s.1, by omega⟩, ?_⟩
        have hnot : ¬ (k₁ + s.1 ≤ k₁) := by omega
        simp only [concatWalk, dif_neg hnot]
        exact congrArg w₂ (Fin.ext (by dsimp only; omega))

private lemma concatWalk_step_pos {V : Type*} {G : Network V} {k₁ k₂ : ℕ}
    {w₁ : Fin (k₁ + 1) → V} {w₂ : Fin (k₂ + 1) → V} (hjoin : w₁ (Fin.last k₁) = w₂ 0)
    (hw₁ : ∀ t : Fin k₁, 0 < G.g (w₁ t.castSucc) (w₁ t.succ))
    (hw₂ : ∀ t : Fin k₂, 0 < G.g (w₂ t.castSucc) (w₂ t.succ)) :
    ∀ t : Fin (k₁ + k₂),
      0 < G.g (concatWalk w₁ w₂ t.castSucc) (concatWalk w₁ w₂ t.succ) := by
  intro t
  by_cases hlt : t.1 < k₁
  · have h1 : t.castSucc.1 ≤ k₁ := by change t.1 ≤ k₁; omega
    have h2 : t.succ.1 ≤ k₁ := by change t.1 + 1 ≤ k₁; omega
    simp only [concatWalk, dif_pos h1, dif_pos h2]
    exact hw₁ ⟨t.1, hlt⟩
  · by_cases heq : t.1 = k₁
    · have hk₂ : 0 < k₂ := by omega
      have h1 : t.castSucc.1 ≤ k₁ := by change t.1 ≤ k₁; omega
      have h2 : ¬ (t.succ.1 ≤ k₁) := by change ¬ (t.1 + 1 ≤ k₁); omega
      simp only [concatWalk, dif_pos h1, dif_neg h2]
      have ha : w₁ ⟨t.castSucc.1, by omega⟩ = w₂ (⟨0, hk₂⟩ : Fin k₂).castSucc := by
        have hlast : (⟨t.castSucc.1, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ :=
          Fin.ext (by change t.1 = k₁; exact heq)
        rw [hlast, hjoin]
        rfl
      have hb : w₂ ⟨t.succ.1 - k₁, by omega⟩ = w₂ (⟨0, hk₂⟩ : Fin k₂).succ :=
        congrArg w₂ (Fin.ext (by change t.1 + 1 - k₁ = 1; omega))
      rw [ha, hb]
      exact hw₂ ⟨0, hk₂⟩
    · have h1 : ¬ (t.castSucc.1 ≤ k₁) := by change ¬ (t.1 ≤ k₁); omega
      have h2 : ¬ (t.succ.1 ≤ k₁) := by change ¬ (t.1 + 1 ≤ k₁); omega
      simp only [concatWalk, dif_neg h1, dif_neg h2]
      let s : Fin k₂ := ⟨t.1 - k₁, by omega⟩
      have ha : w₂ ⟨t.castSucc.1 - k₁, by omega⟩ = w₂ s.castSucc :=
        congrArg w₂ (Fin.ext rfl)
      have hb : w₂ ⟨t.succ.1 - k₁, by omega⟩ = w₂ s.succ :=
        congrArg w₂ (Fin.ext (by change t.1 + 1 - k₁ = t.1 - k₁ + 1; omega))
      rw [ha, hb]
      exact hw₂ s

private lemma exists_posWalk_covering {V : Type*} [Finite V] {G : Network V} {D : Set V}
    (hD : IsConnectedSubnetwork G D) :
    ∃ (k : ℕ) (w : Fin (k + 1) → V),
      range w = D ∧ ∀ t : Fin k, 0 < G.g (w t.castSucc) (w t.succ) := by
  classical
  have hcover : ∀ S : Finset V, S.Nonempty → (S : Set V) ⊆ D →
      ∃ (k : ℕ) (w : Fin (k + 1) → V),
        (S : Set V) ⊆ range w ∧ range w ⊆ D ∧
          ∀ t : Fin k, 0 < G.g (w t.castSucc) (w t.succ) := by
    intro S hSne
    induction hSne using Finset.Nonempty.cons_induction with
    | singleton a =>
      intro haD
      have ha : a ∈ D := haD (by simp)
      refine ⟨0, fun _ ↦ a, ?_, ?_, fun t ↦ Fin.elim0 t⟩
      · intro x hx
        rw [Finset.coe_singleton, mem_singleton_iff] at hx
        exact ⟨0, hx.symm⟩
      · rintro _ ⟨_, rfl⟩
        exact ha
    | cons a s ha hne ih =>
      intro hsub
      have haD : a ∈ D := hsub (by simp)
      have hsD : (s : Set V) ⊆ D := fun x hx ↦ hsub (by simp [hx])
      rcases ih hsD with ⟨k₁, w₁, hs_sub, hw₁D, hw₁pos⟩
      let b := w₁ (Fin.last k₁)
      have hbD : b ∈ D := hw₁D ⟨Fin.last k₁, rfl⟩
      rcases exists_posWalk_between hbD (hD.2 b hbD a haD) with
        ⟨k₂, w₂, hw₂0, hw₂last, hw₂D, hw₂pos⟩
      have hjoin : w₁ (Fin.last k₁) = w₂ 0 := hw₂0.symm
      refine ⟨k₁ + k₂, concatWalk w₁ w₂, ?_, ?_, concatWalk_step_pos hjoin hw₁pos hw₂pos⟩
      · rw [range_concatWalk hjoin]
        intro x hx
        rw [Finset.coe_cons, mem_insert_iff] at hx
        rcases hx with rfl | hxs
        · exact Or.inr ⟨Fin.last k₂, hw₂last⟩
        · exact Or.inl (hs_sub hxs)
      · rw [range_concatWalk hjoin]
        exact union_subset hw₁D (range_subset_iff.mpr hw₂D)
  have hD_fin : D.Finite := toFinite D
  have hD_ne : hD_fin.toFinset.Nonempty := by
    rcases hD.1 with ⟨a, ha⟩
    exact ⟨a, hD_fin.mem_toFinset.mpr ha⟩
  rcases hcover hD_fin.toFinset hD_ne (by simp) with ⟨k, w, hsub, hsup, hpos⟩
  exact ⟨k, w, Subset.antisymm hsup (by simpa using hsub), hpos⟩

/-- **Connectedness characterization of positive project values** (`Prop. A.1(a)`):
$\gamma_D > 0$ if and only if $D$ induces a nonempty connected subnetwork in $G$. -/
theorem projectValue_pos_iff_connected {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1) (D : Set V) :
    0 < projectValue G η D ↔ IsConnectedSubnetwork G D := by
  refine ⟨fun hpos ↦ isConnectedSubnetwork_of_projectValue_ne_zero G η hpos.ne', fun hconn ↦ ?_⟩
  cases nonempty_fintype V
  rcases exists_posWalk_covering hconn with ⟨k, w₀, hrw₀, hstep⟩
  have hw₀_pos : 0 < walkValue G η k w₀ := by
    simp only [walkValue, walkWeight]
    exact mul_pos (by positivity)
      (mul_pos (pow_pos hη k) (Finset.prod_pos fun t _ ↦ hstep t))
  have hfib : {w : Fin (k + 1) → V | range w = D}.Finite := toFinite _
  have hle_slice : walkValue G η k w₀ ≤
      ∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D}, walkValue G η k w := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfib]
    exact Finset.single_le_sum (fun w _ ↦ walkValue_nonneg' G hη.le k w)
      (hfib.mem_toFinset.mpr hrw₀)
  have hle_proj : (∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D}, walkValue G η k w) ≤
      projectValue G η D :=
    Summable.le_tsum (summable_project_slice_of_nonempty G hη.le hρ hconn.1) k fun m _ ↦
      finsum_mem_nonneg' (toFinite _) fun w _ ↦ walkValue_nonneg' G hη.le m w
  exact hw₀_pos.trans_le (hle_slice.trans hle_proj)

/-! ## 4. Potential, Departure Drops, Slack (Eq. A.1), and Component Invariance -/

/-- Shapley share formula on `lqProceeds` with `{D | i ∈ D ∧ D ⊆ A}` indexing. -/
theorem shapleyShare_lqProceeds_eq_projects_pub {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {A : Set V} {i : V} (hi : i ∈ A) :
    shapleyShare (lqProceeds G η) A i =
      ∑ᶠ D ∈ {D : Set V | i ∈ D ∧ D ⊆ A}, projectValue G η D / (D.ncard : ℝ) := by
  have h := (prop_walks_and_projects G η hη hρ).2.2.2.2.2.1 A i hi
  have hset : {D : Set V | D ⊆ A ∧ i ∈ D} = {D : Set V | i ∈ D ∧ D ⊆ A} := by
    ext D
    exact and_comm
  rwa [hset] at h

/-- **Potential project decomposition** (`Prop. A.1(c)`):
$P(A) = \sum_{\varnothing \ne D \subseteq A} \gamma_D / |D|$ for every pool $A \subseteq N$. -/
theorem potential_lqProceeds_eq_projects_pub {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) (A : Set V) :
    potential (lqProceeds G η) A =
      ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ A}, projectValue G η D / (D.ncard : ℝ) := by
  have hv0 : lqProceeds G η ∅ = 0 := (prop_walks_and_projects G η hη hρ).1.1
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n →
      potential (lqProceeds G η) B =
        ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ B}, projectValue G η D / (D.ncard : ℝ) from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    rcases B.eq_empty_or_nonempty with rfl | ⟨i, hiB⟩
    · rw [potential_empty]
      have hempty : {D : Set V | D.Nonempty ∧ D ⊆ ∅} = ∅ := by
        ext D
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨x, hx⟩ hsub
        exact notMem_empty x (hsub hx)
      rw [hempty, finsum_mem_empty]
    · have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
      have hid := potential_identity (lqProceeds G η) hv0 B i hiB
      have hih := ih _ hlt (B \ {i}) rfl
      have hshap := shapleyShare_lqProceeds_eq_projects_pub G hη hρ hiB
      let domIn : Set (Set V) := {D : Set V | i ∈ D ∧ D ⊆ B}
      let domOut : Set (Set V) := {D : Set V | D.Nonempty ∧ D ⊆ B \ {i}}
      have hunion : {D : Set V | D.Nonempty ∧ D ⊆ B} = domIn ∪ domOut := by
        ext D
        simp only [mem_ofPred_eq, mem_union, domIn, domOut]
        refine ⟨fun ⟨hne, hDB⟩ ↦ ?_, ?_⟩
        · by_cases hiD : i ∈ D
          · exact Or.inl ⟨hiD, hDB⟩
          · exact Or.inr ⟨hne, fun x hxD ↦ ⟨hDB hxD, fun hEq ↦ hiD (hEq ▸ hxD)⟩⟩
        · rintro (⟨hiD, hDB⟩ | ⟨hne, hDBi⟩)
          · exact ⟨⟨i, hiD⟩, hDB⟩
          · exact ⟨hne, hDBi.trans sdiff_subset⟩
      have hdisj : Disjoint domIn domOut :=
        Set.disjoint_left.mpr fun D hIn hOut ↦ (hOut.2 hIn.1).2 rfl
      have hsplit := finsum_mem_union (f := fun D ↦ projectValue G η D / (D.ncard : ℝ))
        hdisj (toFinite domIn) (toFinite domOut)
      rw [hunion, hsplit]
      linarith

/-- **Departure drop formula** (`Prop. A.1(c)`):
$\phi_i(A) - \phi_i(A \setminus \{j\}) = \sum_{i,j \in D \subseteq A} \gamma_D / |D|$. -/
theorem shapleyShare_lqProceeds_sub_eq {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {A : Set V} {i j : V}
    (hi : i ∈ A) (hij : i ≠ j) :
    shapleyShare (lqProceeds G η) A i - shapleyShare (lqProceeds G η) (A \ {j}) i =
      ∑ᶠ D ∈ {D : Set V | i ∈ D ∧ j ∈ D ∧ D ⊆ A}, projectValue G η D / (D.ncard : ℝ) := by
  have hiAj : i ∈ A \ {j} := ⟨hi, hij⟩
  rw [shapleyShare_lqProceeds_eq_projects_pub G hη hρ hi,
    shapleyShare_lqProceeds_eq_projects_pub G hη hρ hiAj]
  let domBoth : Set (Set V) := {D : Set V | i ∈ D ∧ j ∈ D ∧ D ⊆ A}
  let domNoJ : Set (Set V) := {D : Set V | i ∈ D ∧ D ⊆ A \ {j}}
  have hunion : {D : Set V | i ∈ D ∧ D ⊆ A} = domBoth ∪ domNoJ := by
    ext D
    simp only [mem_ofPred_eq, mem_union, domBoth, domNoJ]
    refine ⟨fun ⟨hiD, hDA⟩ ↦ ?_, ?_⟩
    · by_cases hjD : j ∈ D
      · exact Or.inl ⟨hiD, hjD, hDA⟩
      · exact Or.inr ⟨hiD, fun x hxD ↦ ⟨hDA hxD, fun hEq ↦ hjD (hEq ▸ hxD)⟩⟩
    · rintro (⟨hiD, -, hDA⟩ | ⟨hiD, hDAj⟩)
      · exact ⟨hiD, hDA⟩
      · exact ⟨hiD, hDAj.trans sdiff_subset⟩
  have hdisj : Disjoint domBoth domNoJ :=
    Set.disjoint_left.mpr fun D hB hN ↦ (hN.2 hB.2.1).2 rfl
  rw [hunion, finsum_mem_union hdisj (toFinite domBoth) (toFinite domNoJ), add_sub_cancel_right]

/-- **Departure drop symmetry** (`Prop. A.1(c)`):
$\phi_i(A) - \phi_i(A \setminus \{j\}) = \phi_j(A) - \phi_j(A \setminus \{i\})$. -/
theorem shapleyShare_lqProceeds_sub_symm {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {A : Set V} {i j : V}
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    shapleyShare (lqProceeds G η) A i - shapleyShare (lqProceeds G η) (A \ {j}) i =
      shapleyShare (lqProceeds G η) A j - shapleyShare (lqProceeds G η) (A \ {i}) j := by
  rw [shapleyShare_lqProceeds_sub_eq G hη hρ hi hij,
    shapleyShare_lqProceeds_sub_eq G hη hρ hj hij.symm]
  have hset : {D : Set V | i ∈ D ∧ j ∈ D ∧ D ⊆ A} = {D : Set V | j ∈ D ∧ i ∈ D ∧ D ⊆ A} := by
    ext D
    simp only [mem_ofPred_eq]
    tauto
  rw [hset]

private lemma isConnectedSubnetwork_comp {V : Type*} (G : Network V) {A : Set V} {i : V}
    (hi : i ∈ A) :
    IsConnectedSubnetwork G {x : V | x ∈ A ∧ Relation.ReflTransGen (netAdj' G A) i x} := by
  let K : Set V := {x : V | x ∈ A ∧ Relation.ReflTransGen (netAdj' G A) i x}
  have hiK : i ∈ K := ⟨hi, .refl⟩
  have hlift : ∀ {x : V}, Relation.ReflTransGen (netAdj' G A) i x →
      Relation.ReflTransGen (netAdj' G K) i x := by
    intro x h
    induction h with
    | refl => exact .refl
    | @tail z y hiz hzy ih =>
      exact ih.tail ⟨⟨hzy.1, hiz⟩, ⟨hzy.2.1, hiz.tail hzy⟩, hzy.2.2⟩
  refine ⟨⟨i, hiK⟩, fun x hx y hy ↦ ?_⟩
  exact (reflTransGen_netAdj'_symm (hlift hx.2)).trans (hlift hy.2)

/-- **Strict departure drop iff path-connected in $A$** (`Prop. A.1(c)`). -/
theorem shapleyShare_lqProceeds_sub_pos_iff {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1) {A : Set V} {i j : V}
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    0 < shapleyShare (lqProceeds G η) A i - shapleyShare (lqProceeds G η) (A \ {j}) i ↔
      Relation.ReflTransGen (fun u w ↦ u ∈ A ∧ w ∈ A ∧ 0 < G.g u w) i j := by
  rw [shapleyShare_lqProceeds_sub_eq G hη.le hρ hi hij]
  let dom : Set (Set V) := {D : Set V | i ∈ D ∧ j ∈ D ∧ D ⊆ A}
  have hdom : dom.Finite := toFinite dom
  refine ⟨fun hpos ↦ ?_, fun hreach ↦ ?_⟩
  · have hex : ∃ D ∈ dom, 0 < projectValue G η D / (D.ncard : ℝ) := by
      by_contra hall
      push Not at hall
      have hle0 : (∑ᶠ D ∈ dom, projectValue G η D / (D.ncard : ℝ)) ≤ 0 := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hdom]
        exact Finset.sum_nonpos fun D hD ↦ hall D (hdom.mem_toFinset.mp hD)
      linarith
    rcases hex with ⟨D, ⟨hiD, hjD, hDA⟩, hDpos⟩
    have hγ_pos : 0 < projectValue G η D := by
      by_contra hle
      push Not at hle
      have hdiv : projectValue G η D / (D.ncard : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
      linarith
    have hconn := (projectValue_pos_iff_connected G hη hρ D).mp hγ_pos
    exact reflTransGen_netAdj'_mono hDA (hconn.2 i hiD j hjD)
  · let K : Set V := {x : V | x ∈ A ∧ Relation.ReflTransGen (netAdj' G A) i x}
    have hK_conn : IsConnectedSubnetwork G K := isConnectedSubnetwork_comp G hi
    have hK_mem : K ∈ dom := ⟨⟨hi, .refl⟩, ⟨hj, hreach⟩, fun _ hx ↦ hx.1⟩
    have hK_pos : 0 < projectValue G η K / (K.ncard : ℝ) :=
      div_pos ((projectValue_pos_iff_connected G hη hρ K).mpr hK_conn)
        (Nat.cast_pos.mpr ((ncard_pos (toFinite K)).mpr hK_conn.1))
    rw [finsum_mem_eq_finite_toFinset_sum _ hdom]
    refine hK_pos.trans_le
      (Finset.single_le_sum (f := fun D ↦ projectValue G η D / (D.ncard : ℝ))
        (fun D _ ↦ div_nonneg (projectValue_nonneg_pub G hη.le D) (Nat.cast_nonneg _))
        (hdom.mem_toFinset.mpr hK_mem))

/-- **Exact budget slack formula** (`App. A.1`, eq. `(A.1)`):
$\sum_{i\in U} \phi_i(A) - v(U) =
\sum_{D \subseteq A:\ D\cap U \ne \varnothing,\ D\setminus U \ne \varnothing}
\frac{|D\cap U|}{|D|} \gamma_D$. -/
theorem shapleyShare_lqProceeds_slack_eq {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {A U : Set V} (hUA : U ⊆ A) :
    (∑ᶠ i ∈ U, shapleyShare (lqProceeds G η) A i) - lqProceeds G η U =
      ∑ᶠ D ∈ {D : Set V | D ⊆ A ∧ (D ∩ U).Nonempty ∧ (D \ U).Nonempty},
        ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * projectValue G η D := by
  classical
  have hU_fin : U.Finite := toFinite U
  have hdomA : {D : Set V | D.Nonempty ∧ D ⊆ A}.Finite := toFinite _
  have hdomU : {D : Set V | D.Nonempty ∧ D ⊆ U}.Finite := toFinite _
  have hcross : {D : Set V | D ⊆ A ∧ (D ∩ U).Nonempty ∧ (D \ U).Nonempty}.Finite := toFinite _
  have hvU : lqProceeds G η U =
      ∑ D ∈ hdomA.toFinset, if D ⊆ U then projectValue G η D else 0 := by
    rw [(prop_walks_and_projects G η hη hρ).2.2.2.2.1 U |>.2,
      finsum_mem_eq_finite_toFinset_sum _ hdomU, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext D
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, mem_ofPred_eq]
    exact ⟨fun ⟨hne, hDU⟩ ↦ ⟨⟨hne, hDU.trans hUA⟩, hDU⟩, fun ⟨⟨hne, _⟩, hDU⟩ ↦ ⟨hne, hDU⟩⟩
  have hshap_sum : (∑ᶠ i ∈ U, shapleyShare (lqProceeds G η) A i) =
      ∑ D ∈ hdomA.toFinset,
        ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * projectValue G η D := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hU_fin]
    have hterm : ∀ i ∈ hU_fin.toFinset,
        shapleyShare (lqProceeds G η) A i =
          ∑ D ∈ hdomA.toFinset, if i ∈ D then projectValue G η D / (D.ncard : ℝ) else 0 := by
      intro i hi
      have hiA : i ∈ A := hUA (hU_fin.mem_toFinset.mp hi)
      rw [shapleyShare_lqProceeds_eq_projects_pub G hη hρ hiA]
      have hdom_i : {D : Set V | i ∈ D ∧ D ⊆ A}.Finite := toFinite _
      rw [finsum_mem_eq_finite_toFinset_sum _ hdom_i, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext D
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter, mem_ofPred_eq]
      exact ⟨fun ⟨hiD, hDA⟩ ↦ ⟨⟨⟨i, hiD⟩, hDA⟩, hiD⟩, fun ⟨⟨_, hDA⟩, hiD⟩ ↦ ⟨hiD, hDA⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [← Finset.sum_filter]
    have hDU_fin : (D ∩ U).Finite := toFinite (D ∩ U)
    have hfilt : hU_fin.toFinset.filter (fun i ↦ i ∈ D) = hDU_fin.toFinset := by
      ext i
      simp [and_comm]
    rw [hfilt, Finset.sum_const, ← ncard_eq_toFinset_card (D ∩ U) hDU_fin, nsmul_eq_mul]
    ring
  rw [hshap_sum, hvU, ← Finset.sum_sub_distrib, finsum_mem_eq_finite_toFinset_sum _ hcross]
  have hcross_eq :
      (∑ D ∈ hcross.toFinset, ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * projectValue G η D) =
        ∑ D ∈ hcross.toFinset,
          (((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * projectValue G η D -
            if D ⊆ U then projectValue G η D else 0) := by
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    rcases (hcross.mem_toFinset.mp hD).2.2 with ⟨x, hxD, hxU⟩
    have hnot : ¬ (D ⊆ U) := fun hsub ↦ hxU (hsub hxD)
    rw [if_neg hnot, sub_zero]
  rw [hcross_eq]
  symm
  refine Finset.sum_subset (fun D hD ↦ ?_) (fun D hDA hDnot ↦ ?_)
  · rcases hcross.mem_toFinset.mp hD with ⟨hDA, ⟨x, hxD, _⟩, _⟩
    exact hdomA.mem_toFinset.mpr ⟨⟨x, hxD⟩, hDA⟩
  · rcases hdomA.mem_toFinset.mp hDA with ⟨hDne, hDsub⟩
    by_cases hDU : D ⊆ U
    · rw [if_pos hDU, inter_eq_left.mpr hDU]
      have hD_ne0 : (D.ncard : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((ncard_pos (toFinite D)).mpr hDne).ne'
      field_simp [hD_ne0]
      ring
    · rw [if_neg hDU, sub_zero]
      have hDsU : (D \ U).Nonempty := by
        by_contra hempty
        exact hDU fun x hxD ↦ by
          by_contra hxU
          exact hempty ⟨x, hxD, hxU⟩
      have hnot_inter : ¬ (D ∩ U).Nonempty := fun hinter ↦
        hDnot (hcross.mem_toFinset.mpr ⟨hDsub, hinter, hDsU⟩)
      have hinter_eq : D ∩ U = ∅ := not_nonempty_iff_eq_empty.mp hnot_inter
      simp [hinter_eq]

/-- **Strict budget slack iff crossing link exists** (`App. A.1`, eq. `(A.1)`):
$\sum_{i\in U}\phi_i(A) - v(U) > 0$ iff some $i \in U$ and $j \in A \setminus U$ have
$g_{ij} > 0$. -/
theorem shapleyShare_lqProceeds_slack_pos_iff {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1) {A U : Set V} (hUA : U ⊆ A) :
    0 < (∑ᶠ i ∈ U, shapleyShare (lqProceeds G η) A i) - lqProceeds G η U ↔
      ∃ i ∈ U, ∃ j ∈ A \ U, 0 < G.g i j := by
  rw [shapleyShare_lqProceeds_slack_eq G hη.le hρ hUA]
  let cross : Set (Set V) := {D : Set V | D ⊆ A ∧ (D ∩ U).Nonempty ∧ (D \ U).Nonempty}
  have hcross : cross.Finite := toFinite cross
  refine ⟨fun hpos ↦ ?_, fun hex ↦ ?_⟩
  · have hexD : ∃ D ∈ cross,
        0 < ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * projectValue G η D := by
      by_contra hall
      push Not at hall
      have hle0 : (∑ᶠ D ∈ cross,
          ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * projectValue G η D) ≤ 0 := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hcross]
        exact Finset.sum_nonpos fun D hD ↦ hall D (hcross.mem_toFinset.mp hD)
      linarith
    rcases hexD with ⟨D, ⟨hDA, hDU, hDsU⟩, hterm_pos⟩
    have hγ_pos : 0 < projectValue G η D := by
      by_contra hle
      push Not at hle
      have hmul : ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * projectValue G η D ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hle
      linarith
    have hconn := (projectValue_pos_iff_connected G hη hρ D).mp hγ_pos
    have hD_diff : (D \ (D ∩ U)).Nonempty := by
      rcases hDsU with ⟨j, hjD, hjU⟩
      exact ⟨j, hjD, fun h ↦ hjU h.2⟩
    obtain ⟨i, hi, j, hj, hg⟩ := exists_crossing_edge' hconn hDU inter_subset_left hD_diff
    have hjU : j ∉ U := fun hjU ↦ hj.2 ⟨hj.1, hjU⟩
    exact ⟨i, hi.2, j, ⟨hDA hj.1, hjU⟩, hg⟩
  · rcases hex with ⟨i, hiU, j, hjAU, hg⟩
    let D₀ : Set V := {i, j}
    have hD₀_sub : D₀ ⊆ A := by
      rintro x (rfl | hx)
      · exact hUA hiU
      · rw [mem_singleton_iff.mp hx]
        exact hjAU.1
    have hD₀_mem : D₀ ∈ cross :=
      ⟨hD₀_sub, ⟨i, by simp [D₀], hiU⟩, ⟨j, by simp [D₀], hjAU.2⟩⟩
    have hD₀_conn : IsConnectedSubnetwork G D₀ := by
      refine ⟨⟨i, by simp [D₀]⟩, fun x hx y hy ↦ ?_⟩
      simp only [D₀, mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]
      · rw [hx, hy]
        exact .single ⟨by simp [D₀], by simp [D₀], hg⟩
      · rw [hx, hy]
        exact .single ⟨by simp [D₀], by simp [D₀], G.symm i j ▸ hg⟩
      · rw [hx, hy]
    have hγ₀_pos : 0 < projectValue G η D₀ :=
      (projectValue_pos_iff_connected G hη hρ D₀).mpr hD₀_conn
    have hterm_pos : 0 < ((D₀ ∩ U).ncard : ℝ) / (D₀.ncard : ℝ) * projectValue G η D₀ :=
      mul_pos
        (div_pos (Nat.cast_pos.mpr ((ncard_pos (toFinite _)).mpr ⟨i, by simp [D₀], hiU⟩))
          (Nat.cast_pos.mpr ((ncard_pos (toFinite D₀)).mpr ⟨i, by simp [D₀]⟩)))
        hγ₀_pos
    rw [finsum_mem_eq_finite_toFinset_sum _ hcross]
    refine hterm_pos.trans_le
      (Finset.single_le_sum
        (f := fun D ↦ ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * projectValue G η D)
        (fun D _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (projectValue_nonneg_pub G hη.le D))
        (hcross.mem_toFinset.mpr hD₀_mem))

/-- **Component invariance of Shapley shares**: if $U \subseteq A$ has no crossing link to
$A \setminus U$, then every member $i \in U$ gets the same Shapley share in $A$ as in $U$. -/
theorem shapleyShare_lqProceeds_eq_on_component {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {A U : Set V} (hUA : U ⊆ A)
    (hno : ∀ i ∈ U, ∀ j ∈ A \ U, G.g i j = 0) :
    ∀ i ∈ U, shapleyShare (lqProceeds G η) A i = shapleyShare (lqProceeds G η) U i := by
  intro i hiU
  rw [shapleyShare_lqProceeds_eq_projects_pub G hη hρ (hUA hiU),
    shapleyShare_lqProceeds_eq_projects_pub G hη hρ hiU]
  have hdomA : {D : Set V | i ∈ D ∧ D ⊆ A}.Finite := toFinite _
  have hdomU : {D : Set V | i ∈ D ∧ D ⊆ U}.Finite := toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hdomA, finsum_mem_eq_finite_toFinset_sum _ hdomU]
  symm
  refine Finset.sum_subset (fun D hD ↦ ?_) (fun D hDA hDU ↦ ?_)
  · rcases hdomU.mem_toFinset.mp hD with ⟨hiD, hDU⟩
    exact hdomA.mem_toFinset.mpr ⟨hiD, hDU.trans hUA⟩
  · rcases hdomA.mem_toFinset.mp hDA with ⟨hiD, hDsub⟩
    have hnot : ¬ (D ⊆ U) := fun hsub ↦ hDU (hdomU.mem_toFinset.mpr ⟨hiD, hsub⟩)
    have hDsU : (D \ U).Nonempty := by
      by_contra hempty
      exact hnot fun x hxD ↦ by
        by_contra hxU
        exact hempty ⟨x, hxD, hxU⟩
    rw [projectValue_eq_zero_of_split G η hDsub hno ⟨i, hiD, hiU⟩ hDsU, zero_div]

/-- **Additivity across disconnected parts** (`Prop. A.1(b)`):
if $S, T$ are disjoint with $g_{ij} = 0$ for all $i \in S, j \in T$, then
$v(S \cup T) = v(S) + v(T)$. -/
theorem lqProceeds_union_of_no_crossing {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {S T : Set V} (hdisj : Disjoint S T)
    (hno : ∀ i ∈ S, ∀ j ∈ T, G.g i j = 0) :
    lqProceeds G η (S ∪ T) = lqProceeds G η S + lqProceeds G η T := by
  have hwalks := (prop_walks_and_projects G η hη hρ).2.2.2.2.1
  rw [(hwalks (S ∪ T)).2, (hwalks S).2, (hwalks T).2]
  let domST : Set (Set V) := {D : Set V | D.Nonempty ∧ D ⊆ S ∪ T}
  let domS : Set (Set V) := {D : Set V | D.Nonempty ∧ D ⊆ S}
  let domT : Set (Set V) := {D : Set V | D.Nonempty ∧ D ⊆ T}
  have hdomST : domST.Finite := toFinite domST
  have hdomS : domS.Finite := toFinite domS
  have hdomT : domT.Finite := toFinite domT
  have hdisjST : Disjoint domS domT := by
    refine Set.disjoint_left.mpr fun D hDS hDT ↦ ?_
    rcases hDS.1 with ⟨x, hxD⟩
    exact Set.disjoint_left.mp hdisj (hDS.2 hxD) (hDT.2 hxD)
  rw [← finsum_mem_union hdisjST hdomS hdomT, finsum_mem_eq_finite_toFinset_sum _ hdomST,
    finsum_mem_eq_finite_toFinset_sum _ (hdomS.union hdomT)]
  symm
  refine Finset.sum_subset (fun D hD ↦ ?_) (fun D hDST hDnot ↦ ?_)
  · rcases (hdomS.union hdomT).mem_toFinset.mp hD with ⟨hne, hDS⟩ | ⟨hne, hDT⟩
    · exact hdomST.mem_toFinset.mpr ⟨hne, hDS.trans subset_union_left⟩
    · exact hdomST.mem_toFinset.mpr ⟨hne, hDT.trans subset_union_right⟩
  · rcases hdomST.mem_toFinset.mp hDST with ⟨hne, hDsub⟩
    have hnotS : ¬ (D ⊆ S) := fun hsub ↦
      hDnot ((hdomS.union hdomT).mem_toFinset.mpr (Or.inl ⟨hne, hsub⟩))
    have hnotT : ¬ (D ⊆ T) := fun hsub ↦
      hDnot ((hdomS.union hdomT).mem_toFinset.mpr (Or.inr ⟨hne, hsub⟩))
    have hDS_ne : (D ∩ S).Nonempty := by
      by_contra hempty
      refine hnotT fun x hxD ↦ ?_
      rcases hDsub hxD with hxS | hxT
      · exact False.elim (hempty ⟨x, hxD, hxS⟩)
      · exact hxT
    have hDsS_ne : (D \ S).Nonempty := by
      by_contra hempty
      exact hnotS fun x hxD ↦ by
        by_contra hxS
        exact hempty ⟨x, hxD, hxS⟩
    have hno' : ∀ i ∈ S, ∀ j ∈ (S ∪ T) \ S, G.g i j = 0 := by
      intro i hiS j hj
      rcases hj.1 with hjS | hjT
      · exact False.elim (hj.2 hjS)
      · exact hno i hiS j hjT
    exact projectValue_eq_zero_of_split G η hDsub hno' hDS_ne hDsS_ne

/-! ## 5. Proposition A.1 Bundle (`prop_walks_and_gains_v28`) -/

/-- **Proposition A.1: Walks, gains, Shapley shares, potential, and strict slack**
(`main.tex` Proofs `\eqref{eq:walks}`–`\eqref{eq:budget}`; `App. A.1`, `\eqref{eq:strict}`). -/
theorem prop_walks_and_gains_v28 {V : Type*} [Finite V] (G : Network V) (η : ℝ)
    (hη : 0 < η) (hρ : η * spectralRadius G < 1) :
    let v := lqProceeds G η
    let γ := projectValue G η
    (v ∅ = 0) ∧
    (∀ S : Set V, v S = ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ S}, γ D) ∧
    (∀ D : Set V, 0 ≤ γ D) ∧
    (∀ i : V, γ {i} = 1 / 2 ∧ v {i} = 1 / 2) ∧
    (∀ D : Set V, 0 < γ D ↔ IsConnectedSubnetwork G D) ∧
    IsSupermodular v ∧
    (∀ S T : Set V, Disjoint S T → (∀ i ∈ S, ∀ j ∈ T, G.g i j = 0) →
      v (S ∪ T) = v S + v T) ∧
    (∀ (A : Set V) (i : V), i ∈ A →
      shapleyShare v A i = ∑ᶠ D ∈ {D : Set V | i ∈ D ∧ D ⊆ A}, γ D / (D.ncard : ℝ)) ∧
    (∀ A : Set V,
      potential v A = ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ A}, γ D / (D.ncard : ℝ)) ∧
    (∀ (A : Set V) (i j : V), i ∈ A → j ∈ A → i ≠ j →
      shapleyShare v A i - shapleyShare v (A \ {j}) i =
        ∑ᶠ D ∈ {D : Set V | i ∈ D ∧ j ∈ D ∧ D ⊆ A}, γ D / (D.ncard : ℝ) ∧
      shapleyShare v A i - shapleyShare v (A \ {j}) i =
        shapleyShare v A j - shapleyShare v (A \ {i}) j ∧
      (0 < shapleyShare v A i - shapleyShare v (A \ {j}) i ↔
        Relation.ReflTransGen (fun u w ↦ u ∈ A ∧ w ∈ A ∧ 0 < G.g u w) i j)) ∧
    (∀ (T A : Set V), T ⊆ A →
      (∀ i ∈ T, 0 < shapleyShare v T i ∧ shapleyShare v T i ≤ shapleyShare v A i) ∧
      v T ≤ ∑ᶠ j ∈ T, shapleyShare v A j) ∧
    (∀ (A U : Set V), U ⊆ A →
      (∑ᶠ i ∈ U, shapleyShare v A i) - v U =
        ∑ᶠ D ∈ {D : Set V | D ⊆ A ∧ (D ∩ U).Nonempty ∧ (D \ U).Nonempty},
          ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * γ D ∧
      (0 < (∑ᶠ i ∈ U, shapleyShare v A i) - v U ↔
        ∃ i ∈ U, ∃ j ∈ A \ U, 0 < G.g i j)) := by
  dsimp only
  obtain ⟨hproc, hsup, hsolo, -, hwalks, -, -, -⟩ := prop_walks_and_projects G η hη.le hρ
  refine ⟨hproc.1, fun S ↦ (hwalks S).2, projectValue_nonneg_pub G hη.le, hsolo,
    projectValue_pos_iff_connected G hη hρ, hsup,
    fun S T hdisj hno ↦ lqProceeds_union_of_no_crossing G hη.le hρ hdisj hno,
    fun A i hi ↦ shapleyShare_lqProceeds_eq_projects_pub G hη.le hρ hi,
    potential_lqProceeds_eq_projects_pub G hη.le hρ,
    fun A i j hi hj hij ↦
      ⟨shapleyShare_lqProceeds_sub_eq G hη.le hρ hi hij,
        shapleyShare_lqProceeds_sub_symm G hη.le hρ hi hj hij,
        shapleyShare_lqProceeds_sub_pos_iff G hη hρ hi hj hij⟩,
    fun T A hTA ↦ ⟨fun i hiT ↦ ⟨?_, shapleyShare_popMono hproc.1 hsup hTA hiT⟩,
      shapleyShare_core hproc.1 hsup hTA⟩,
    fun A U hUA ↦
      ⟨shapleyShare_lqProceeds_slack_eq G hη.le hρ hUA,
        shapleyShare_lqProceeds_slack_pos_iff G hη hρ hUA⟩⟩
  have hsing : shapleyShare (lqProceeds G η) {i} i = 1 / 2 := by
    have hsum := shapleyShare_sum hproc.1 ({i} : Set V)
    rw [finsum_mem_singleton, (hsolo i).2] at hsum
    exact hsum
  have hle := shapleyShare_popMono hproc.1 hsup (singleton_subset_iff.mpr hiT) (mem_singleton i)
  linarith

end Deterrence
