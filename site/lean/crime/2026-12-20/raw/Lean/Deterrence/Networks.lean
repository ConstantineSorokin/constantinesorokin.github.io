/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Shapley
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linear-Quadratic Networks, Walk Projects, and Connected-Network Selection

Proves linear-quadratic Nash equilibrium existence, uniqueness, and payoff identity (`eq:lq`),
walk-project decomposition and visit-occupancy vs. distinct-member shares (`Proposition C.1`), and
connected-network Shapley selection (`Proposition B.7`).
-/

namespace Deterrence

open Set

/-! ## 1. Spectral Polarization Bound, Walk Iteration, and Series Summability -/

private lemma finsum_mem_nonneg' {α : Type*} {s : Set α} (hs : s.Finite) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∑ᶠ x ∈ s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum f hs]
  exact Finset.sum_nonneg fun x hx ↦ hf x (hs.mem_toFinset.mp hx)

private noncomputable def quadForm {V : Type*} (G : Network V) (x y : V → ℝ) : ℝ :=
  ∑ᶠ i : V, ∑ᶠ j : V, x i * G.g i j * y j

private noncomputable def normSq {V : Type*} (x : V → ℝ) : ℝ :=
  ∑ᶠ i : V, (x i) ^ 2

private noncomputable def normL2 {V : Type*} (x : V → ℝ) : ℝ :=
  Real.sqrt (normSq x)

private noncomputable def posRadius {V : Type*} (G : Network V) : ℝ :=
  max 0 (spectralRadius G)

private lemma posRadius_nonneg {V : Type*} (G : Network V) : 0 ≤ posRadius G :=
  le_max_left 0 _

private lemma eta_mul_posRadius_lt_one {V : Type*} (G : Network V) {η : ℝ}
    (hρ : η * spectralRadius G < 1) : η * posRadius G < 1 := by
  rcases le_total 0 (spectralRadius G) with h0 | h0
  · rwa [posRadius, max_eq_right h0]
  · rw [posRadius, max_eq_left h0, mul_zero]
    exact zero_lt_one

private lemma normSq_nonneg {V : Type*} [Finite V] (x : V → ℝ) : 0 ≤ normSq x := by
  cases nonempty_fintype V
  rw [normSq, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

private lemma normL2_nonneg {V : Type*} (x : V → ℝ) : 0 ≤ normL2 x :=
  Real.sqrt_nonneg _

private lemma sq_normL2 {V : Type*} [Finite V] (x : V → ℝ) : (normL2 x) ^ 2 = normSq x :=
  Real.sq_sqrt (normSq_nonneg x)

private lemma sq_le_normSq {V : Type*} [Finite V] (x : V → ℝ) (i : V) :
    (x i) ^ 2 ≤ normSq x := by
  cases nonempty_fintype V
  rw [normSq, finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

private lemma abs_apply_le_normL2 {V : Type*} [Finite V] (x : V → ℝ) (i : V) :
    |x i| ≤ normL2 x :=
  Real.abs_le_sqrt (sq_le_normSq x i)

private lemma eq_zero_of_normSq_eq_zero {V : Type*} [Finite V] {x : V → ℝ}
    (hx : normSq x = 0) (i : V) : x i = 0 := by
  have hle : (x i) ^ 2 ≤ 0 := hx ▸ sq_le_normSq x i
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (x i)))

private lemma normL2_const_mul {V : Type*} [Finite V] {c : ℝ} (hc : 0 ≤ c) (x : V → ℝ) :
    normL2 (fun i ↦ c * x i) = c * normL2 x := by
  refine (Real.sqrt_eq_iff_eq_sq (normSq_nonneg _) (mul_nonneg hc (normL2_nonneg x))).mpr ?_
  cases nonempty_fintype V
  rw [mul_pow, sq_normL2, normSq, normSq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma quadForm_symm {V : Type*} [Finite V] (G : Network V) (x y : V → ℝ) :
    quadForm G x y = quadForm G y x := by
  cases nonempty_fintype V
  simp only [quadForm, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.symm i j]
  ring

private lemma abs_quadForm_self_le_of_unit {V : Type*} [Finite V] (G : Network V) {x : V → ℝ}
    (hx : normSq x = 1) : |quadForm G x x| ≤ posRadius G := by
  have hbdd : BddAbove {r : ℝ | ∃ z : V → ℝ, (∑ᶠ i : V, (z i) ^ 2) = 1 ∧
      r = |∑ᶠ i : V, ∑ᶠ j : V, z i * G.g i j * z j|} := by
    cases nonempty_fintype V
    refine ⟨∑ i : V, ∑ j : V, G.g i j, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : normSq z = 1 := hz
    have habs : ∀ i : V, |z i| ≤ 1 := by
      intro i
      have h := abs_apply_le_normL2 z i
      rwa [normL2, hz', Real.sqrt_one] at h
    simp only [finsum_eq_sum_of_fintype]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (G.nonneg i j)]
    have h1 : |z i| * G.g i j ≤ 1 * G.g i j :=
      mul_le_mul_of_nonneg_right (habs i) (G.nonneg i j)
    have h2 : |z i| * G.g i j * |z j| ≤ (1 * G.g i j) * 1 :=
      mul_le_mul h1 (habs j) (abs_nonneg _) (by linarith [G.nonneg i j])
    linarith
  have hmem : |quadForm G x x| ∈ {r : ℝ | ∃ z : V → ℝ, (∑ᶠ i : V, (z i) ^ 2) = 1 ∧
      r = |∑ᶠ i : V, ∑ᶠ j : V, z i * G.g i j * z j|} := ⟨x, hx, rfl⟩
  exact (le_csSup hbdd hmem).trans (le_max_right 0 _)

private lemma abs_quadForm_self_le {V : Type*} [Finite V] (G : Network V) (z : V → ℝ) :
    |quadForm G z z| ≤ posRadius G * normSq z := by
  by_cases hz0 : normSq z = 0
  · have hzero : ∀ i : V, z i = 0 := eq_zero_of_normSq_eq_zero hz0
    have hq : quadForm G z z = 0 := by
      cases nonempty_fintype V
      simp [quadForm, finsum_eq_sum_of_fintype, hzero]
    rw [hq, abs_zero, hz0, mul_zero]
  · have hz_pos : 0 < normSq z := lt_of_le_of_ne (normSq_nonneg z) (Ne.symm hz0)
    let s := normL2 z
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hz_pos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_sq : s ^ 2 = normSq z := sq_normL2 z
    let u : V → ℝ := fun i ↦ z i / s
    have hu_unit : normSq u = 1 := by
      cases nonempty_fintype V
      have hsum : (∑ i : V, (z i / s) ^ 2) = (∑ i : V, (z i) ^ 2) / s ^ 2 := by
        simp_rw [div_pow, div_eq_mul_inv]
        rw [← Finset.sum_mul, ← div_eq_mul_inv]
      have hns : (∑ i : V, (z i) ^ 2) = normSq z := by
        rw [normSq, finsum_eq_sum_of_fintype]
      rw [normSq, finsum_eq_sum_of_fintype]
      dsimp only [u]
      rw [hsum, hns, hs_sq, div_self hz0]
    have hscale : quadForm G z z = s ^ 2 * quadForm G u u := by
      cases nonempty_fintype V
      simp only [quadForm, finsum_eq_sum_of_fintype, u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hs_ne]
    rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg s), hs_sq, mul_comm (normSq z)]
    exact mul_le_mul_of_nonneg_right (abs_quadForm_self_le_of_unit G hu_unit) (normSq_nonneg z)

private lemma abs_quadForm_le_of_unit {V : Type*} [Finite V] (G : Network V) {u v : V → ℝ}
    (hu : normSq u = 1) (hv : normSq v = 1) : |quadForm G u v| ≤ posRadius G := by
  have hpol : 4 * quadForm G u v =
      quadForm G (fun i ↦ u i + v i) (fun i ↦ u i + v i) -
        quadForm G (fun i ↦ u i - v i) (fun i ↦ u i - v i) := by
    have hsym := quadForm_symm G u v
    cases nonempty_fintype V
    simp only [quadForm, finsum_eq_sum_of_fintype] at hsym ⊢
    have hsub :
        (∑ i : V, ∑ j : V, (u i + v i) * G.g i j * (u j + v j)) -
          (∑ i : V, ∑ j : V, (u i - v i) * G.g i j * (u j - v j)) =
        2 * (∑ i : V, ∑ j : V, u i * G.g i j * v j) +
          2 * (∑ i : V, ∑ j : V, v i * G.g i j * u j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  have hpar : normSq (fun i ↦ u i + v i) + normSq (fun i ↦ u i - v i) = 4 := by
    cases nonempty_fintype V
    simp only [normSq, finsum_eq_sum_of_fintype] at hu hv ⊢
    have hadd :
        (∑ i : V, (u i + v i) ^ 2) + (∑ i : V, (u i - v i) ^ 2) =
          2 * (∑ i : V, (u i) ^ 2) + 2 * (∑ i : V, (v i) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have h4 : 4 * |quadForm G u v| ≤ 4 * posRadius G := by
    have habs4 : 4 * |quadForm G u v| = |4 * quadForm G u v| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4)]
    rw [habs4, hpol]
    have htri := abs_sub
      (quadForm G (fun i ↦ u i + v i) (fun i ↦ u i + v i))
      (quadForm G (fun i ↦ u i - v i) (fun i ↦ u i - v i))
    have h1 := abs_quadForm_self_le G (fun i ↦ u i + v i)
    have h2 := abs_quadForm_self_le G (fun i ↦ u i - v i)
    have h3 : posRadius G * normSq (fun i ↦ u i + v i) +
        posRadius G * normSq (fun i ↦ u i - v i) = 4 * posRadius G := by
      rw [← mul_add, hpar, mul_comm]
    linarith
  linarith

private lemma abs_quadForm_le {V : Type*} [Finite V] (G : Network V) (x y : V → ℝ) :
    |quadForm G x y| ≤ posRadius G * normL2 x * normL2 y := by
  by_cases hx0 : normSq x = 0
  · have hzero : ∀ i : V, x i = 0 := eq_zero_of_normSq_eq_zero hx0
    have hq : quadForm G x y = 0 := by
      cases nonempty_fintype V
      simp [quadForm, finsum_eq_sum_of_fintype, hzero]
    rw [hq, abs_zero]
    exact mul_nonneg (mul_nonneg (posRadius_nonneg G) (normL2_nonneg x)) (normL2_nonneg y)
  · by_cases hy0 : normSq y = 0
    · have hzero : ∀ j : V, y j = 0 := eq_zero_of_normSq_eq_zero hy0
      have hq : quadForm G x y = 0 := by
        cases nonempty_fintype V
        simp [quadForm, finsum_eq_sum_of_fintype, hzero]
      rw [hq, abs_zero]
      exact mul_nonneg (mul_nonneg (posRadius_nonneg G) (normL2_nonneg x)) (normL2_nonneg y)
    · have hx_pos : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x) (Ne.symm hx0)
      have hy_pos : 0 < normSq y := lt_of_le_of_ne (normSq_nonneg y) (Ne.symm hy0)
      let sx := normL2 x
      let sy := normL2 y
      have hsx_ne : sx ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hsy_ne : sy ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
      let u : V → ℝ := fun i ↦ x i / sx
      let v : V → ℝ := fun i ↦ y i / sy
      have hu_unit : normSq u = 1 := by
        cases nonempty_fintype V
        rw [normSq, finsum_eq_sum_of_fintype]
        have hsum : (∑ i : V, (x i / sx) ^ 2) = (∑ i : V, (x i) ^ 2) / sx ^ 2 := by
          simp_rw [div_pow, div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv]
        have hns : (∑ i : V, (x i) ^ 2) = normSq x := by
          rw [normSq, finsum_eq_sum_of_fintype]
        dsimp only [u]
        rw [hsum, hns, sq_normL2 x, div_self hx0]
      have hv_unit : normSq v = 1 := by
        cases nonempty_fintype V
        rw [normSq, finsum_eq_sum_of_fintype]
        have hsum : (∑ i : V, (y i / sy) ^ 2) = (∑ i : V, (y i) ^ 2) / sy ^ 2 := by
          simp_rw [div_pow, div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv]
        have hns : (∑ i : V, (y i) ^ 2) = normSq y := by
          rw [normSq, finsum_eq_sum_of_fintype]
        dsimp only [v]
        rw [hsum, hns, sq_normL2 y, div_self hy0]
      have hscale : quadForm G x y = sx * sy * quadForm G u v := by
        cases nonempty_fintype V
        simp only [quadForm, finsum_eq_sum_of_fintype, u, v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hsx_ne, hsy_ne]
      rw [hscale, abs_mul, abs_mul, abs_of_nonneg (normL2_nonneg x),
        abs_of_nonneg (normL2_nonneg y)]
      have hunit := abs_quadForm_le_of_unit G hu_unit hv_unit
      have hmul : sx * sy * |quadForm G u v| ≤ sx * sy * posRadius G :=
        mul_le_mul_of_nonneg_left hunit (mul_nonneg (normL2_nonneg x) (normL2_nonneg y))
      linarith

private noncomputable def stepOp {V : Type*} (G : Network V) (S : Set V) (u : V → ℝ) : V → ℝ :=
  open scoped Classical in fun i ↦ if i ∈ S then ∑ᶠ j ∈ S, G.g i j * u j else 0

private lemma normL2_stepOp_le {V : Type*} [Finite V] (G : Network V) (S : Set V) {u : V → ℝ}
    (hu : ∀ i ∉ S, u i = 0) : normL2 (stepOp G S u) ≤ posRadius G * normL2 u := by
  have hsq_eq : normSq (stepOp G S u) = quadForm G (stepOp G S u) u := by
    cases nonempty_fintype V
    classical
    have hS : S.Finite := toFinite S
    simp only [normSq, quadForm, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · have hstep : stepOp G S u i = ∑ j ∈ hS.toFinset, G.g i j * u j := by
        simp [stepOp, hi, finsum_mem_eq_finite_toFinset_sum _ hS]
      have huniv : (∑ j : V, G.g i j * u j) = ∑ j ∈ hS.toFinset, G.g i j * u j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        rw [hu j (by simpa [hS.mem_toFinset] using hj), mul_zero]
      have hrow : (∑ j : V, stepOp G S u i * G.g i j * u j) =
          stepOp G S u i * ∑ j : V, G.g i j * u j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrow, huniv, ← hstep, sq]
    · have h0 : stepOp G S u i = 0 := by simp [stepOp, hi]
      simp [h0]
  have hle : (normL2 (stepOp G S u)) ^ 2 ≤ posRadius G * normL2 (stepOp G S u) * normL2 u := by
    rw [sq_normL2, hsq_eq]
    exact (le_abs_self _).trans (abs_quadForm_le G (stepOp G S u) u)
  rcases eq_or_lt_of_le (normL2_nonneg (stepOp G S u)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (posRadius_nonneg G) (normL2_nonneg u)
  · nlinarith

private noncomputable def walkVec {V : Type*} (G : Network V) (η : ℝ) (S : Set V)
    (k : ℕ) (i : V) : ℝ :=
  ∑ᶠ w ∈ {w : Fin (k + 1) → V | (∀ t, w t ∈ S) ∧ w 0 = i}, walkWeight G η k w

private lemma walkWeight_nonneg {V : Type*} (G : Network V) {η : ℝ} (hη : 0 ≤ η) (k : ℕ)
    (w : Fin (k + 1) → V) : 0 ≤ walkWeight G η k w :=
  mul_nonneg (pow_nonneg hη k) (Finset.prod_nonneg fun _ _ ↦ G.nonneg _ _)

private lemma walkValue_nonneg {V : Type*} (G : Network V) {η : ℝ} (hη : 0 ≤ η) (k : ℕ)
    (w : Fin (k + 1) → V) : 0 ≤ walkValue G η k w :=
  mul_nonneg (by positivity) (walkWeight_nonneg G hη k w)

private lemma walkVec_nonneg {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (S : Set V) (k : ℕ) (i : V) : 0 ≤ walkVec G η S k i := by
  cases nonempty_fintype V
  exact finsum_mem_nonneg' (toFinite _) fun w _ ↦ walkWeight_nonneg G hη k w

private lemma walkVec_eq_zero_of_notMem {V : Type*} (G : Network V) (η : ℝ) {S : Set V}
    (k : ℕ) {i : V} (hi : i ∉ S) : walkVec G η S k i = 0 := by
  have hempty : {w : Fin (k + 1) → V | (∀ t, w t ∈ S) ∧ w 0 = i} = ∅ := by
    ext w
    change ((∀ t, w t ∈ S) ∧ w 0 = i) ↔ w ∈ (∅ : Set (Fin (k + 1) → V))
    simp only [mem_empty_iff_false, iff_false, not_and]
    intro hw h0
    exact hi (h0 ▸ hw 0)
  rw [walkVec, hempty, finsum_mem_empty]

private lemma walkVec_zero {V : Type*} (G : Network V) (η : ℝ) (S : Set V) (i : V) :
    open scoped Classical in
    walkVec G η S 0 i = if i ∈ S then 1 else 0 := by
  classical
  by_cases hi : i ∈ S
  · rw [if_pos hi, walkVec]
    have hset : {w : Fin 1 → V | (∀ t, w t ∈ S) ∧ w 0 = i} = {fun _ ↦ i} := by
      ext w
      change ((∀ t, w t ∈ S) ∧ w 0 = i) ↔ w = fun _ ↦ i
      refine ⟨fun ⟨_, h0⟩ ↦ funext fun t ↦ by rw [Fin.eq_zero t, h0], ?_⟩
      rintro rfl
      exact ⟨fun _ ↦ hi, rfl⟩
    rw [hset, finsum_mem_singleton, walkWeight]
    simp
  · rw [if_neg hi]
    exact walkVec_eq_zero_of_notMem G η 0 hi

private lemma walkVec_succ {V : Type*} [Finite V] (G : Network V) (η : ℝ) (S : Set V)
    (k : ℕ) (i : V) : walkVec G η S (k + 1) i = η * stepOp G S (walkVec G η S k) i := by
  classical
  by_cases hi : i ∈ S
  · cases nonempty_fintype V
    have hS : S.Finite := toFinite S
    let Wnext : Finset (Fin (k + 2) → V) :=
      Finset.univ.filter fun w ↦ (∀ t, w t ∈ S) ∧ w 0 = i
    let Wcur : V → Finset (Fin (k + 1) → V) := fun j ↦
      Finset.univ.filter fun w' ↦ (∀ t, w' t ∈ S) ∧ w' 0 = j
    have hlhs : walkVec G η S (k + 1) i = ∑ w ∈ Wnext, walkWeight G η (k + 1) w := by
      rw [walkVec, finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext w
      simp [Wnext]
    have hrhs : η * stepOp G S (walkVec G η S k) i =
        ∑ p ∈ hS.toFinset.sigma Wcur, η * (G.g i p.1 * walkWeight G η k p.2) := by
      simp only [stepOp, if_pos hi, finsum_mem_eq_finite_toFinset_sum _ hS]
      rw [Finset.mul_sum, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_eq : walkVec G η S k j = ∑ w' ∈ Wcur j, walkWeight G η k w' := by
        rw [walkVec, finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w'
        simp [Wcur]
      rw [hj_eq, Finset.mul_sum, Finset.mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_nbij'
      (fun w ↦ ⟨w (Fin.succ 0), fun t ↦ w t.succ⟩)
      (fun p ↦ Fin.cons i p.2) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Wnext, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_sigma, hS.mem_toFinset, Wcur, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hw.1 (Fin.succ 0), fun t ↦ hw.1 t.succ, trivial⟩
    · intro p hp
      simp only [Finset.mem_sigma, hS.mem_toFinset, Wcur, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      simp only [Wnext, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun t ↦ Fin.cases hi hp.2.1 t, rfl⟩
    · intro w hw
      simp only [Wnext, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      ext t
      exact Fin.cases hw.2.symm (fun _ ↦ rfl) t
    · intro p hp
      simp only [Finset.mem_sigma, hS.mem_toFinset, Wcur, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      ext
      · exact hp.2.2
      · rfl
    · intro w hw
      simp only [Wnext, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [walkWeight]
      rw [pow_succ', Fin.prod_univ_succ]
      have h0 : w ((0 : Fin (k + 1)).castSucc) = i := hw.2
      have htail : (∏ t : Fin k, G.g (w t.succ.castSucc) (w t.succ.succ)) =
          ∏ t : Fin k, G.g (w t.castSucc.succ) (w t.succ.succ) := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [Fin.succ_castSucc]
      rw [h0, htail]
      ring
  · rw [walkVec_eq_zero_of_notMem G η (k + 1) hi]
    simp [stepOp, hi]

private lemma normL2_walkVec_le {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (S : Set V) (k : ℕ) :
    normL2 (walkVec G η S k) ≤ (η * posRadius G) ^ k * Real.sqrt (S.ncard : ℝ) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    have hns : normSq (walkVec G η S 0) = (S.ncard : ℝ) := by
      cases nonempty_fintype V
      classical
      have hS : S.Finite := toFinite S
      rw [normSq, finsum_eq_sum_of_fintype]
      have hterm : ∀ i : V, (walkVec G η S 0 i) ^ 2 = if i ∈ S then (1 : ℝ) else 0 := by
        intro i
        rw [walkVec_zero]
        split_ifs <;> norm_num
      simp_rw [hterm]
      have hfilt : (∑ i : V, if i ∈ S then (1 : ℝ) else 0) = ∑ _ ∈ hS.toFinset, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp
      rw [hfilt, Finset.sum_const, ← ncard_eq_toFinset_card S hS, nsmul_eq_mul, mul_one]
    rw [normL2, hns]
  | succ k ih =>
    have hfun : walkVec G η S (k + 1) = fun i ↦ η * stepOp G S (walkVec G η S k) i :=
      funext (walkVec_succ G η S k)
    rw [hfun, normL2_const_mul hη]
    have hstep := normL2_stepOp_le G S (fun i hi ↦ walkVec_eq_zero_of_notMem G η k hi)
    have h1 : η * normL2 (stepOp G S (walkVec G η S k)) ≤
        (η * posRadius G) * normL2 (walkVec G η S k) := by
      have := mul_le_mul_of_nonneg_left hstep hη
      linarith
    have h2 : (η * posRadius G) * normL2 (walkVec G η S k) ≤
        (η * posRadius G) * ((η * posRadius G) ^ k * Real.sqrt (S.ncard : ℝ)) :=
      mul_le_mul_of_nonneg_left ih (mul_nonneg hη (posRadius_nonneg G))
    calc η * normL2 (stepOp G S (walkVec G η S k))
      _ ≤ (η * posRadius G) * ((η * posRadius G) ^ k * Real.sqrt (S.ncard : ℝ)) := h1.trans h2
      _ = (η * posRadius G) ^ (k + 1) * Real.sqrt (S.ncard : ℝ) := by rw [pow_succ']; ring

private lemma summable_walkVec {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (hρ : η * spectralRadius G < 1) (S : Set V) (i : V) :
    Summable (fun k : ℕ ↦ walkVec G η S k i) := by
  have hr0 : 0 ≤ η * posRadius G := mul_nonneg hη (posRadius_nonneg G)
  have hr1 : η * posRadius G < 1 := eta_mul_posRadius_lt_one G hρ
  have hgeom : Summable (fun k : ℕ ↦ (η * posRadius G) ^ k * Real.sqrt (S.ncard : ℝ)) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right _
  refine Summable.of_nonneg_of_le (fun k ↦ walkVec_nonneg G hη S k i) (fun k ↦ ?_) hgeom
  exact (le_abs_self _).trans ((abs_apply_le_normL2 _ i).trans (normL2_walkVec_le G hη S k))

private lemma summable_allWalkValue {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (hρ : η * spectralRadius G < 1) :
    Summable (fun k : ℕ ↦ ∑ᶠ w : Fin (k + 1) → V, walkValue G η k w) := by
  cases nonempty_fintype V
  classical
  let r := η * posRadius G
  have hr0 : 0 ≤ r := mul_nonneg hη (posRadius_nonneg G)
  have hr1 : r < 1 := eta_mul_posRadius_lt_one G hρ
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  let C : ℝ := ((Fintype.card V : ℝ) * Real.sqrt ((univ : Set V).ncard : ℝ)) / 2
  have hlin : Summable (fun k : ℕ ↦ C * (((k : ℝ) + 1) * r ^ k)) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * r ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h2 : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
    refine (Summable.add h1 h2).mul_left C |>.congr fun k ↦ ?_
    ring
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hlin
  · rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun w _ ↦ walkValue_nonneg G hη k w
  · rw [finsum_eq_sum_of_fintype]
    have hpart : (∑ w : Fin (k + 1) → V, walkValue G η k w) =
        (((k : ℝ) + 1) / 2) * ∑ i : V, walkVec G η univ k i := by
      simp only [walkValue, ← Finset.mul_sum]
      refine congrArg ((((k : ℝ) + 1) / 2) * ·) ?_
      have hvec : ∀ i : V, walkVec G η univ k i =
          ∑ w ∈ Finset.univ.filter (fun w : Fin (k + 1) → V ↦ w 0 = i), walkWeight G η k w := by
        intro i
        rw [walkVec, finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w
        simp
      simp_rw [hvec]
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hpart]
    have hsum_le : (∑ i : V, walkVec G η univ k i) ≤
        (Fintype.card V : ℝ) * (r ^ k * Real.sqrt ((univ : Set V).ncard : ℝ)) := by
      calc (∑ i : V, walkVec G η univ k i)
        _ ≤ ∑ _ : V, (r ^ k * Real.sqrt ((univ : Set V).ncard : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans ((abs_apply_le_normL2 _ i).trans (normL2_walkVec_le G hη univ k))
        _ = (Fintype.card V : ℝ) * (r ^ k * Real.sqrt ((univ : Set V).ncard : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2)
    refine hmul.trans (le_of_eq ?_)
    dsimp only [C]
    ring

private lemma summable_of_le_walkValue {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1)
    {f : ∀ k : ℕ, (Fin (k + 1) → V) → ℝ} (hf0 : ∀ k w, 0 ≤ f k w)
    (hf_le : ∀ k w, f k w ≤ walkValue G η k w) (P : ∀ k : ℕ, Set (Fin (k + 1) → V)) :
    Summable (fun k : ℕ ↦ ∑ᶠ w ∈ P k, f k w) := by
  cases nonempty_fintype V
  refine Summable.of_nonneg_of_le
    (fun k ↦ finsum_mem_nonneg' (toFinite _) fun w _ ↦ hf0 k w) (fun k ↦ ?_)
    (summable_allWalkValue G hη hρ)
  classical
  have hP : (P k).Finite := toFinite (P k)
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_eq_sum_of_fintype]
  calc (∑ w ∈ hP.toFinset, f k w)
    _ ≤ ∑ w ∈ hP.toFinset, walkValue G η k w := Finset.sum_le_sum fun w _ ↦ hf_le k w
    _ ≤ ∑ w : Fin (k + 1) → V, walkValue G η k w :=
      Finset.sum_le_univ_sum_of_nonneg fun w ↦ walkValue_nonneg G hη k w

/-! ## 2. Linear-Quadratic Equilibrium (`prop_lq_equilibrium`) -/

private lemma lqEffort_nonneg {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (S : Set V) (i : V) : 0 ≤ lqEffort G η S i :=
  tsum_nonneg fun k ↦ walkVec_nonneg G hη S k i

private lemma lqEffort_fixed_point {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (hρ : η * spectralRadius G < 1) {S : Set V} {i : V} (hi : i ∈ S) :
    lqEffort G η S i = 1 + η * ∑ᶠ j ∈ S, G.g i j * lqEffort G η S j := by
  cases nonempty_fintype V
  classical
  have hS : S.Finite := toFinite S
  change (∑' k : ℕ, walkVec G η S k i) = _
  rw [(summable_walkVec G hη hρ S i).tsum_eq_zero_add, walkVec_zero, if_pos hi]
  refine congrArg (1 + ·) ?_
  have hsucc : (fun k : ℕ ↦ walkVec G η S (k + 1) i) =
      fun k : ℕ ↦ η * ∑ j ∈ hS.toFinset, G.g i j * walkVec G η S k j := by
    ext k
    rw [walkVec_succ, stepOp, if_pos hi, finsum_mem_eq_finite_toFinset_sum _ hS]
  rw [hsucc, tsum_mul_left]
  refine congrArg (η * ·) ?_
  rw [Summable.tsum_finsetSum (fun j _ ↦ (summable_walkVec G hη hρ S j).mul_left (G.g i j)),
    finsum_mem_eq_finite_toFinset_sum _ hS]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left]
  rfl

private lemma lqPayoff_update_diff {V : Type*} (G : Network V) (η : ℝ) (S : Set V)
    (y : V → ℝ) (i : V) (x' : ℝ) :
    open scoped Classical in
    lqPayoff G η S y i - lqPayoff G η S (Function.update y i x') i =
      ((x' - (1 + η * ∑ᶠ j ∈ S, G.g i j * y j)) ^ 2 -
        (y i - (1 + η * ∑ᶠ j ∈ S, G.g i j * y j)) ^ 2) / 2 := by
  classical
  have hsum : (∑ᶠ j ∈ S, G.g i j * Function.update y i x' j) = ∑ᶠ j ∈ S, G.g i j * y j := by
    refine finsum_mem_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp [G.diag_zero]
    · simp [Function.update_of_ne hji]
  simp only [lqPayoff, Function.update_self, hsum]
  ring

theorem prop_lq_equilibrium {V : Type*} [Finite V] (G : Network V) (η : ℝ)
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) (S : Set V) :
    let xS : V → ℝ := open scoped Classical in fun i ↦ if i ∈ S then lqEffort G η S i else 0
    IsLQEquilibrium G η S xS ∧
      (∀ y : V → ℝ, IsLQEquilibrium G η S y → y = xS) ∧
      (∀ i ∈ S, lqEffort G η S i - η * (∑ᶠ j ∈ S, G.g i j * lqEffort G η S j) = 1) ∧
      (∀ i ∈ S, lqPayoff G η S xS i = lqNashEarnings G η S i) := by
  classical
  dsimp only
  let xS : V → ℝ := fun i ↦ if i ∈ S then lqEffort G η S i else 0
  have hxS_sum : ∀ i : V, (∑ᶠ j ∈ S, G.g i j * xS j) = ∑ᶠ j ∈ S, G.g i j * lqEffort G η S j :=
    fun i ↦ finsum_mem_congr rfl fun j hj ↦ by simp [xS, hj]
  have hfp : ∀ i ∈ S, lqEffort G η S i - η * (∑ᶠ j ∈ S, G.g i j * lqEffort G η S j) = 1 := by
    intro i hi
    linarith [lqEffort_fixed_point G hη hρ hi]
  have hxS_fp : ∀ i ∈ S, 1 + η * (∑ᶠ j ∈ S, G.g i j * xS j) = xS i := by
    intro i hi
    simp only [xS, if_pos hi, hxS_sum i]
    exact (lqEffort_fixed_point G hη hρ hi).symm
  have hpay : ∀ i ∈ S, lqPayoff G η S xS i = lqNashEarnings G η S i := by
    intro i hi
    have hc := hxS_fp i hi
    have hxi : xS i = lqEffort G η S i := if_pos hi
    simp only [lqPayoff, lqNashEarnings]
    have : xS i - xS i ^ 2 / 2 + η * xS i * (∑ᶠ j ∈ S, G.g i j * xS j) =
        xS i * (1 + η * ∑ᶠ j ∈ S, G.g i j * xS j) - xS i ^ 2 / 2 := by ring
    rw [this, hc, hxi]
    ring
  have heq : IsLQEquilibrium G η S xS := by
    refine ⟨fun i hi ↦ if_neg hi, fun i hi ↦ ⟨?_, fun x' _ ↦ ?_⟩⟩
    · simp only [xS, if_pos hi]
      exact lqEffort_nonneg G hη S i
    · have hdiff := lqPayoff_update_diff G η S xS i x'
      rw [hxS_fp i hi, sub_self] at hdiff
      have hnn : 0 ≤ (x' - xS i) ^ 2 := sq_nonneg (x' - xS i)
      linarith
  have huniq : ∀ y : V → ℝ, IsLQEquilibrium G η S y → y = xS := by
    intro y hy
    have hy_fp : ∀ i ∈ S, y i = 1 + η * ∑ᶠ j ∈ S, G.g i j * y j := by
      intro i hi
      let c := 1 + η * ∑ᶠ j ∈ S, G.g i j * y j
      have hc_nn : 0 ≤ c := by
        have hsum_nn : 0 ≤ ∑ᶠ j ∈ S, G.g i j * y j :=
          finsum_mem_nonneg' (toFinite S) fun j hj ↦ mul_nonneg (G.nonneg i j) (hy.2 j hj).1
        have := mul_nonneg hη hsum_nn
        linarith
      have hbest := (hy.2 i hi).2 c hc_nn
      have hdiff := lqPayoff_update_diff G η S y i c
      change lqPayoff G η S y i - lqPayoff G η S (Function.update y i c) i =
        ((c - c) ^ 2 - (y i - c) ^ 2) / 2 at hdiff
      have hle0 : (y i - c) ^ 2 ≤ 0 := by linarith
      have hsq0 : (y i - c) ^ 2 = 0 := le_antisymm hle0 (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hsq0]
    let d : V → ℝ := fun i ↦ y i - xS i
    have hd_out : ∀ i ∉ S, d i = 0 := fun i hi ↦ by simp [d, hy.1 i hi, xS, hi]
    have hd_step : d = fun i ↦ η * stepOp G S d i := by
      ext i
      by_cases hi : i ∈ S
      · have h1 := hy_fp i hi
        have h2 := (hxS_fp i hi).symm
        have hsub : (∑ᶠ j ∈ S, G.g i j * d j) =
            (∑ᶠ j ∈ S, G.g i j * y j) - ∑ᶠ j ∈ S, G.g i j * xS j := by
          rw [← finsum_mem_sub_distrib _ _ (toFinite S)]
          exact finsum_mem_congr rfl fun j _ ↦ by dsimp only [d]; ring
        simp only [d, stepOp, if_pos hi, hsub]
        linarith
      · simp [hd_out i hi, stepOp, hi]
    have hnorm_eq : normL2 d = η * normL2 (stepOp G S d) := by
      conv_lhs => rw [hd_step]
      exact normL2_const_mul hη (stepOp G S d)
    have hnorm_le : normL2 d ≤ (η * posRadius G) * normL2 d := by
      calc normL2 d
        _ = η * normL2 (stepOp G S d) := hnorm_eq
        _ ≤ η * (posRadius G * normL2 d) :=
          mul_le_mul_of_nonneg_left (normL2_stepOp_le G S hd_out) hη
        _ = (η * posRadius G) * normL2 d := by ring
    have hr_lt : η * posRadius G < 1 := eta_mul_posRadius_lt_one G hρ
    have hnorm0 : normL2 d ≤ 0 := by nlinarith [normL2_nonneg d]
    ext i
    have hdi : |d i| ≤ 0 := (abs_apply_le_normL2 d i).trans hnorm0
    linarith [abs_eq_zero.mp (le_antisymm hdi (abs_nonneg _))]
  exact ⟨heq, huniq, hfp, hpay⟩

/-! ## 3. Walk Occupancy, Projects, and Shapley Shares (`prop_walks_and_projects`) -/

private lemma finset_sum_div {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x) / c = ∑ x ∈ s, f x / c := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

private lemma walkOccupancy_cast {V : Type*} (k : ℕ) (w : Fin (k + 1) → V) (i : V) :
    open scoped Classical in
    (walkOccupancy k w i : ℝ) = ∑ r : Fin (k + 1), if w r = i then (1 : ℝ) else 0 := by
  classical
  have hfin : {t : Fin (k + 1) | w t = i}.Finite := toFinite _
  have hEq : hfin.toFinset = Finset.univ.filter (fun r : Fin (k + 1) ↦ w r = i) := by
    ext r
    simp
  rw [walkOccupancy, ncard_eq_toFinset_card _ hfin, hEq, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp

private lemma walkOccupancy_le {V : Type*} (k : ℕ) (w : Fin (k + 1) → V) (i : V) :
    walkOccupancy k w i ≤ k + 1 := by
  have hle : {t : Fin (k + 1) | w t = i}.ncard ≤ (univ : Set (Fin (k + 1))).ncard :=
    ncard_le_ncard (subset_univ _)
  simpa [walkOccupancy] using hle

private lemma finsum_walkOccupancy {V : Type*} [Finite V] {S : Set V} {k : ℕ}
    {w : Fin (k + 1) → V} (hw : ∀ t, w t ∈ S) :
    (∑ᶠ i ∈ S, (walkOccupancy k w i : ℝ)) = (k : ℝ) + 1 := by
  cases nonempty_fintype V
  classical
  have hS : S.Finite := toFinite S
  rw [finsum_mem_eq_finite_toFinset_sum _ hS]
  simp_rw [walkOccupancy_cast]
  rw [Finset.sum_comm]
  have hrow : ∀ r : Fin (k + 1),
      (∑ i ∈ hS.toFinset, if w r = i then (1 : ℝ) else 0) = 1 := by
    intro r
    have hmem : w r ∈ hS.toFinset := hS.mem_toFinset.mpr (hw r)
    rw [Finset.sum_ite_eq, if_pos hmem]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  rfl

private def splitLeft {V : Type*} {k : ℕ} (r : Fin (k + 1)) (w : Fin (k + 1) → V) :
    Fin (r.1 + 1) → V :=
  fun t ↦ w ⟨r.1 - t.1, by omega⟩

private def splitRight {V : Type*} {k : ℕ} (r : Fin (k + 1)) (w : Fin (k + 1) → V) :
    Fin (k - r.1 + 1) → V :=
  fun t ↦ w ⟨r.1 + t.1, by omega⟩

private def joinWalk {V : Type*} {k : ℕ} (r : Fin (k + 1)) (w₁ : Fin (r.1 + 1) → V)
    (w₂ : Fin (k - r.1 + 1) → V) : Fin (k + 1) → V :=
  fun t ↦ if h : t.1 ≤ r.1 then w₁ ⟨r.1 - t.1, by omega⟩ else w₂ ⟨t.1 - r.1, by omega⟩

private lemma walkWeight_eq_mul_split {V : Type*} (G : Network V) (η : ℝ) {k : ℕ}
    (r : Fin (k + 1)) (w : Fin (k + 1) → V) :
    walkWeight G η k w =
      walkWeight G η r.1 (splitLeft r w) * walkWeight G η (k - r.1) (splitRight r w) := by
  have hr : r.1 ≤ k := Nat.lt_succ_iff.mp r.2
  let wNat : ℕ → V := fun m ↦ if hm : m < k + 1 then w ⟨m, hm⟩ else w 0
  let step : ℕ → ℝ := fun m ↦ G.g (wNat m) (wNat (m + 1))
  have hfull : (∏ t : Fin k, G.g (w t.castSucc) (w t.succ)) = ∏ m ∈ Finset.range k, step m := by
    rw [← Fin.prod_univ_eq_prod_range step k]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have h1 : t.1 < k + 1 := by omega
    have h2 : t.1 + 1 < k + 1 := by omega
    simp only [step, wNat, dif_pos h1, dif_pos h2]
    rfl
  have hright : (∏ m ∈ Finset.range (k - r.1), step (r.1 + m)) =
      ∏ t : Fin (k - r.1), G.g (splitRight r w t.castSucc) (splitRight r w t.succ) := by
    rw [← Fin.prod_univ_eq_prod_range (fun m ↦ step (r.1 + m)) (k - r.1)]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have h1 : r.1 + t.1 < k + 1 := by omega
    have h2 : r.1 + t.1 + 1 < k + 1 := by omega
    simp only [step, wNat, dif_pos h1, dif_pos h2, splitRight]
    have hidx : (⟨r.1 + t.1 + 1, h2⟩ : Fin (k + 1)) = ⟨r.1 + (t.1 + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    rfl
  have hleft : (∏ m ∈ Finset.range r.1, step m) =
      ∏ t : Fin r.1, G.g (splitLeft r w t.castSucc) (splitLeft r w t.succ) := by
    rw [← Finset.prod_range_reflect step r.1]
    have href : (∏ m ∈ Finset.range r.1, step (r.1 - 1 - m)) =
        ∏ m ∈ Finset.range r.1, G.g (wNat (r.1 - m)) (wNat (r.1 - (m + 1))) := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hm_lt : m < r.1 := Finset.mem_range.mp hm
      have ha : r.1 - 1 - m = r.1 - (m + 1) := by omega
      have hb : r.1 - 1 - m + 1 = r.1 - m := by omega
      dsimp only [step]
      rw [hb, ha]
      exact G.symm _ _
    rw [href, ← Fin.prod_univ_eq_prod_range
      (fun m ↦ G.g (wNat (r.1 - m)) (wNat (r.1 - (m + 1)))) r.1]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have h1 : r.1 - t.1 < k + 1 := by omega
    have h2 : r.1 - (t.1 + 1) < k + 1 := by omega
    simp only [wNat, dif_pos h1, dif_pos h2, splitLeft]
    rfl
  have hpow : η ^ k = η ^ r.1 * η ^ (k - r.1) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  simp only [walkWeight]
  rw [hfull, ← Finset.prod_range_mul_prod_Ico step hr, Finset.prod_Ico_eq_prod_range,
    hleft, hright, hpow]
  ring

private lemma walkVec_mul_walkVec {V : Type*} [Finite V] (G : Network V) (η : ℝ) (S : Set V)
    {k : ℕ} (r : Fin (k + 1)) (i : V) :
    open scoped Classical in
    walkVec G η S r.1 i * walkVec G η S (k - r.1) i =
      ∑ᶠ w ∈ {w : Fin (k + 1) → V | ∀ t, w t ∈ S},
        if w r = i then walkWeight G η k w else 0 := by
  cases nonempty_fintype V
  classical
  let W₁ : Finset (Fin (r.1 + 1) → V) :=
    Finset.univ.filter fun w₁ ↦ (∀ t, w₁ t ∈ S) ∧ w₁ 0 = i
  let W₂ : Finset (Fin (k - r.1 + 1) → V) :=
    Finset.univ.filter fun w₂ ↦ (∀ t, w₂ t ∈ S) ∧ w₂ 0 = i
  let WS : Finset (Fin (k + 1) → V) :=
    Finset.univ.filter fun w ↦ ∀ t, w t ∈ S
  let Wr : Finset (Fin (k + 1) → V) :=
    Finset.univ.filter fun w ↦ (∀ t, w t ∈ S) ∧ w r = i
  have h1 : walkVec G η S r.1 i = ∑ w₁ ∈ W₁, walkWeight G η r.1 w₁ := by
    rw [walkVec, finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w₁
    simp [W₁]
  have h2 : walkVec G η S (k - r.1) i = ∑ w₂ ∈ W₂, walkWeight G η (k - r.1) w₂ := by
    rw [walkVec, finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w₂
    simp [W₂]
  have hrhs : (∑ᶠ w ∈ {w : Fin (k + 1) → V | ∀ t, w t ∈ S},
      if w r = i then walkWeight G η k w else 0) = ∑ w ∈ Wr, walkWeight G η k w := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
    have hEq : (toFinite {w : Fin (k + 1) → V | ∀ t, w t ∈ S}).toFinset = WS := by
      ext w
      simp [WS]
    rw [hEq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w
    simp [WS, Wr]
  rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product', hrhs]
  symm
  refine Finset.sum_nbij'
    (fun w ↦ (splitLeft r w, splitRight r w))
    (fun p ↦ joinWalk r p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Wr, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_product, W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨fun t ↦ hw.1 _, ?_⟩, ⟨fun t ↦ hw.1 _, ?_⟩⟩
    · simp only [splitLeft, Fin.val_zero, Nat.sub_zero, Fin.eta]
      exact hw.2
    · simp only [splitRight, Fin.val_zero, Nat.add_zero, Fin.eta]
      exact hw.2
  · intro p hp
    simp only [Finset.mem_product, W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Wr, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t ↦ ?_, ?_⟩
    · simp only [joinWalk]
      split_ifs
      · exact hp.1.1 _
      · exact hp.2.1 _
    · simp only [joinWalk, le_rfl, ↓reduceDIte]
      have h0 : (⟨r.1 - r.1, by omega⟩ : Fin (r.1 + 1)) = 0 := Fin.ext (Nat.sub_self r.1)
      rw [h0]
      exact hp.1.2
  · intro w _
    ext t
    simp only [joinWalk, splitLeft, splitRight]
    split_ifs with hle
    · congr 1
      exact Fin.ext (by dsimp only; omega)
    · congr 1
      exact Fin.ext (by dsimp only; omega)
  · intro p hp
    simp only [Finset.mem_product, W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Prod.ext ?_ ?_
    · ext t
      have ht : t.1 ≤ r.1 := Nat.lt_succ_iff.mp t.2
      have hle : r.1 - t.1 ≤ r.1 := Nat.sub_le r.1 t.1
      simp only [splitLeft, joinWalk, dif_pos hle]
      exact congrArg p.1 (Fin.ext (by dsimp only; omega))
    · ext t
      by_cases ht0 : t.1 = 0
      · have ht_eq : t = 0 := Fin.ext ht0
        subst ht_eq
        simp only [splitRight, Fin.val_zero, Nat.add_zero, joinWalk, le_rfl, ↓reduceDIte]
        have h0 : (⟨r.1 - r.1, by omega⟩ : Fin (r.1 + 1)) = 0 := Fin.ext (Nat.sub_self r.1)
        rw [h0, hp.1.2, hp.2.2]
      · have hnot : ¬ (r.1 + t.1 ≤ r.1) := by omega
        simp only [splitRight, joinWalk, dif_neg hnot]
        exact congrArg p.2 (Fin.ext (by dsimp only; omega))
  · intro w _
    exact walkWeight_eq_mul_split G η r w

private lemma lqNashEarnings_eq_occupancy {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) (S : Set V) (i : V) :
    lqNashEarnings G η S i =
      ∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | ∀ t, w t ∈ S},
        walkValue G η k w * ((walkOccupancy k w i : ℝ) / ((k : ℝ) + 1)) := by
  cases nonempty_fintype V
  classical
  have hsum_vec : Summable (fun k : ℕ ↦ ‖walkVec G η S k i‖) :=
    (summable_walkVec G hη hρ S i).congr fun k ↦
      (Real.norm_of_nonneg (walkVec_nonneg G hη S k i)).symm
  have hcauchy : (lqEffort G η S i) ^ 2 =
      ∑' k : ℕ, ∑ m ∈ Finset.range (k + 1), walkVec G η S m i * walkVec G η S (k - m) i := by
    change (∑' k : ℕ, walkVec G η S k i) ^ 2 = _
    rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_vec hsum_vec]
  rw [lqNashEarnings, hcauchy, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ walkVec G η S m i * walkVec G η S (k - m) i) (k + 1)]
  simp_rw [walkVec_mul_walkVec G η S _ i]
  have hWS : {w : Fin (k + 1) → V | ∀ t, w t ∈ S}.Finite := toFinite _
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hWS]
  rw [Finset.sum_comm, finset_sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hocc : (∑ r : Fin (k + 1), if w r = i then walkWeight G η k w else 0) =
      walkWeight G η k w * (walkOccupancy k w i : ℝ) := by
    rw [walkOccupancy_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hocc, walkValue]
  field_simp [hk_ne]

private lemma summable_occupancy_slice {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) (S : Set V) (i : V) :
    Summable (fun k : ℕ ↦ ∑ᶠ w ∈ {w : Fin (k + 1) → V | ∀ t, w t ∈ S},
      walkValue G η k w * ((walkOccupancy k w i : ℝ) / ((k : ℝ) + 1))) := by
  refine summable_of_le_walkValue G hη hρ (fun k w ↦ ?_) (fun k w ↦ ?_) _
  · exact mul_nonneg (walkValue_nonneg G hη k w) (by positivity)
  · have hle : (walkOccupancy k w i : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast walkOccupancy_le k w i
    have hdiv : (walkOccupancy k w i : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr hle
    calc walkValue G η k w * ((walkOccupancy k w i : ℝ) / ((k : ℝ) + 1))
      _ ≤ walkValue G η k w * 1 :=
        mul_le_mul_of_nonneg_left hdiv (walkValue_nonneg G hη k w)
      _ = walkValue G η k w := mul_one _

private lemma lqProceeds_eq_walks {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) (S : Set V) :
    lqProceeds G η S =
      ∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | ∀ t, w t ∈ S}, walkValue G η k w := by
  cases nonempty_fintype V
  classical
  have hS : S.Finite := toFinite S
  have hproc : lqProceeds G η S = ∑ i ∈ hS.toFinset, lqNashEarnings G η S i := by
    rw [lqProceeds, finsum_mem_eq_finite_toFinset_sum _ hS, finset_sum_div]
    rfl
  rw [hproc]
  simp_rw [lqNashEarnings_eq_occupancy G hη hρ S]
  rw [← Summable.tsum_finsetSum (fun i _ ↦ summable_occupancy_slice G hη hρ S i)]
  refine tsum_congr fun k ↦ ?_
  have hWS : {w : Fin (k + 1) → V | ∀ t, w t ∈ S}.Finite := toFinite _
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hWS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwS : ∀ t, w t ∈ S := hWS.mem_toFinset.mp hw
  rw [← Finset.mul_sum]
  have hsum_occ : (∑ i ∈ hS.toFinset, (walkOccupancy k w i : ℝ) / ((k : ℝ) + 1)) = 1 := by
    rw [← finset_sum_div]
    have hnum : (∑ i ∈ hS.toFinset, (walkOccupancy k w i : ℝ)) = (k : ℝ) + 1 := by
      rw [← finsum_mem_eq_finite_toFinset_sum _ hS]
      exact finsum_walkOccupancy hwS
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hnum, div_self hk_ne]
  rw [hsum_occ, mul_one]

private lemma summable_project_slice {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) (D : Set V) :
    Summable (fun k : ℕ ↦ ∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D}, walkValue G η k w) :=
  summable_of_le_walkValue G hη hρ (fun k w ↦ walkValue_nonneg G hη k w) (fun _ _ ↦ le_rfl) _

private lemma lqProceeds_eq_projects {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) (S : Set V) :
    lqProceeds G η S =
      ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ S}, projectValue G η D := by
  cases nonempty_fintype V
  classical
  let dom : Set (Set V) := {D : Set V | D.Nonempty ∧ D ⊆ S}
  have hdom : dom.Finite := toFinite dom
  rw [lqProceeds_eq_walks G hη hρ S, finsum_mem_eq_finite_toFinset_sum _ hdom]
  simp only [projectValue]
  rw [← Summable.tsum_finsetSum (fun D _ ↦ summable_project_slice G hη hρ D)]
  refine tsum_congr fun k ↦ ?_
  let fib : Set V → Set (Fin (k + 1) → V) := fun D ↦ {w : Fin (k + 1) → V | range w = D}
  have hunion : {w : Fin (k + 1) → V | ∀ t, w t ∈ S} = ⋃ D ∈ dom, fib D := by
    ext w
    change (∀ t, w t ∈ S) ↔ w ∈ ⋃ D ∈ dom, fib D
    simp only [mem_iUnion, dom, fib]
    refine ⟨fun hw ↦ ⟨range w, ⟨⟨w 0, 0, rfl⟩, range_subset_iff.mpr hw⟩, rfl⟩, ?_⟩
    rintro ⟨D, ⟨_, hDS⟩, rfl⟩ t
    exact hDS ⟨t, rfl⟩
  have hdisj : dom.PairwiseDisjoint fib := by
    intro D₁ _ D₂ _ hne
    exact Set.disjoint_left.mpr fun w h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hunion, finsum_mem_biUnion hdisj hdom (fun D _ ↦ toFinite (fib D)),
    finsum_mem_eq_finite_toFinset_sum _ hdom]

private lemma projectValue_nonneg {V : Type*} [Finite V] (G : Network V) {η : ℝ} (hη : 0 ≤ η)
    (D : Set V) : 0 ≤ projectValue G η D := by
  cases nonempty_fintype V
  exact tsum_nonneg fun k ↦ finsum_mem_nonneg' (toFinite _) fun w _ ↦ walkValue_nonneg G hη k w

private lemma projectValue_singleton {V : Type*} (G : Network V) (η : ℝ) (i : V) :
    projectValue G η {i} = 1 / 2 := by
  have hset : ∀ k : ℕ, {w : Fin (k + 1) → V | range w = {i}} = {fun _ ↦ i} := by
    intro k
    ext w
    change range w = {i} ↔ w = fun _ ↦ i
    refine ⟨fun hr ↦ funext fun t ↦ ?_, ?_⟩
    · have hmem : w t ∈ ({i} : Set V) := hr ▸ ⟨t, rfl⟩
      exact mem_singleton_iff.mp hmem
    · rintro rfl
      ext x
      simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [projectValue]
  simp_rw [hset, finsum_mem_singleton]
  rw [tsum_eq_single 0]
  · simp [walkValue, walkWeight]
  · intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
    simp [walkValue, walkWeight, G.diag_zero i]

private noncomputable def unanimity {V : Type*} (D S : Set V) : ℝ :=
  open scoped Classical in if D ⊆ S then 1 else 0

private lemma unanimity_supermodular {V : Type*} (D : Set V) :
    IsSupermodular (unanimity D) := by
  classical
  intro S T
  simp only [unanimity]
  by_cases hS : D ⊆ S <;> by_cases hT : D ⊆ T
  · have hU : D ⊆ S ∪ T := hS.trans subset_union_left
    have hI : D ⊆ S ∩ T := subset_inter hS hT
    simp [hS, hT, hU, hI]
  · have hU : D ⊆ S ∪ T := hS.trans subset_union_left
    have hI : ¬ (D ⊆ S ∩ T) := fun h ↦ hT (h.trans inter_subset_right)
    simp [hS, hT, hU, hI]
  · have hU : D ⊆ S ∪ T := hT.trans subset_union_right
    have hI : ¬ (D ⊆ S ∩ T) := fun h ↦ hS (h.trans inter_subset_left)
    simp [hS, hT, hU, hI]
  · have hI : ¬ (D ⊆ S ∩ T) := fun h ↦ hS (h.trans inter_subset_left)
    by_cases hU : D ⊆ S ∪ T <;> simp [hS, hT, hU, hI]

private lemma potential_finset_linear {V α : Type*} [Finite V] (s : Finset α) (c : α → ℝ)
    (f : α → Set V → ℝ) (A : Set V) :
    potential (fun S ↦ ∑ d ∈ s, c d * f d S) A = ∑ d ∈ s, c d * potential (f d) A := by
  have hdom : {S : Set V | S.Nonempty ∧ S ⊆ A}.Finite := toFinite _
  simp only [potential, finsum_mem_eq_finite_toFinset_sum _ hdom]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  ring

private lemma potential_unanimity {V : Type*} [Finite V] {D : Set V} (hD : D.Nonempty)
    (A : Set V) :
    open scoped Classical in
    potential (unanimity D) A = if D ⊆ A then 1 / (D.ncard : ℝ) else 0 := by
  classical
  have hu0 : unanimity D ∅ = 0 := by
    rcases hD with ⟨x, hx⟩
    have hnot : ¬ (D ⊆ ∅) := fun h ↦ notMem_empty x (h hx)
    simp [unanimity, hnot]
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n →
      potential (unanimity D) B = if D ⊆ B then 1 / (D.ncard : ℝ) else 0 from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    rcases B.eq_empty_or_nonempty with rfl | hB_ne
    · rw [potential_empty]
      rcases hD with ⟨x, hx⟩
      have hnot : ¬ (D ⊆ ∅) := fun h ↦ notMem_empty x (h hx)
      simp [hnot]
    · have hB_pos : (0 : ℝ) < (B.ncard : ℝ) :=
        Nat.cast_pos.mpr ((ncard_pos (toFinite B)).mpr hB_ne)
      have hB_ne0 : (B.ncard : ℝ) ≠ 0 := hB_pos.ne'
      have hrec := potential_recursion hu0 B
      have hsum_ih : (∑ᶠ j ∈ B, potential (unanimity D) (B \ {j})) =
          ∑ᶠ j ∈ B, (if D ⊆ B \ {j} then 1 / (D.ncard : ℝ) else 0) := by
        refine finsum_mem_congr rfl fun j hjB ↦ ?_
        have hlt : (B \ {j}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hjB
        exact ih _ hlt (B \ {j}) rfl
      rw [hsum_ih] at hrec
      by_cases hDB : D ⊆ B
      · rw [if_pos hDB]
        have huB : unanimity D B = 1 := if_pos hDB
        have hiff : ∀ j ∈ B, (D ⊆ B \ {j} ↔ j ∉ D) := by
          intro j hjB
          refine ⟨fun h hjD ↦ (h hjD).2 rfl, fun hjD x hxD ↦ ⟨hDB hxD, fun hxj ↦ hjD (hxj ▸ hxD)⟩⟩
        have hsum_eq : (∑ᶠ j ∈ B, (if D ⊆ B \ {j} then 1 / (D.ncard : ℝ) else 0)) =
            ((B \ D).ncard : ℝ) * (1 / (D.ncard : ℝ)) := by
          have hB_fin : B.Finite := toFinite B
          have hBD_fin : (B \ D).Finite := toFinite (B \ D)
          rw [finsum_mem_eq_finite_toFinset_sum _ hB_fin]
          have hcongr : (∑ j ∈ hB_fin.toFinset, if D ⊆ B \ {j} then 1 / (D.ncard : ℝ) else 0) =
              ∑ j ∈ hB_fin.toFinset, if j ∉ D then 1 / (D.ncard : ℝ) else 0 :=
            Finset.sum_congr rfl fun j hj ↦ if_congr (hiff j (hB_fin.mem_toFinset.mp hj)) rfl rfl
          rw [hcongr, ← Finset.sum_filter]
          have hfilt : hB_fin.toFinset.filter (fun j ↦ j ∉ D) = hBD_fin.toFinset := by
            ext j
            simp [mem_sdiff]
          rw [hfilt, Finset.sum_const, ← ncard_eq_toFinset_card (B \ D) hBD_fin, nsmul_eq_mul]
        rw [huB, hsum_eq] at hrec
        have hD_ne0 : (D.ncard : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr ((ncard_pos (toFinite D)).mpr hD).ne'
        have hadd_card : ((B \ D).ncard : ℝ) + (D.ncard : ℝ) = (B.ncard : ℝ) := by
          exact_mod_cast ncard_sdiff_add_ncard_of_subset hDB
        have hrhs : 1 + ((B \ D).ncard : ℝ) * (1 / (D.ncard : ℝ)) =
            (B.ncard : ℝ) * (1 / (D.ncard : ℝ)) := by
          field_simp [hD_ne0]
          linarith
        rw [hrhs] at hrec
        exact mul_left_cancel₀ hB_ne0 hrec
      · rw [if_neg hDB]
        have huB : unanimity D B = 0 := if_neg hDB
        have hsum0 : (∑ᶠ j ∈ B, (if D ⊆ B \ {j} then 1 / (D.ncard : ℝ) else 0)) = 0 := by
          refine finsum_mem_eq_zero_of_forall_eq_zero fun j _ ↦ ?_
          have hnot : ¬ (D ⊆ B \ {j}) := fun h ↦ hDB (h.trans sdiff_subset)
          exact if_neg hnot
        rw [huB, hsum0, add_zero] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left hB_ne0

private lemma potential_lqProceeds {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) (A : Set V) :
    potential (lqProceeds G η) A =
      ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ A}, projectValue G η D / (D.ncard : ℝ) := by
  classical
  have hall : {D : Set V | D.Nonempty}.Finite := toFinite _
  have hdom : {D : Set V | D.Nonempty ∧ D ⊆ A}.Finite := toFinite _
  have hv_lin : lqProceeds G η =
      fun S ↦ ∑ D ∈ hall.toFinset, projectValue G η D * unanimity D S := by
    ext S
    rw [lqProceeds_eq_projects G hη hρ S]
    have hS_dom : {D : Set V | D.Nonempty ∧ D ⊆ S}.Finite := toFinite _
    rw [finsum_mem_eq_finite_toFinset_sum _ hS_dom]
    simp only [unanimity, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext D
    simp
  rw [hv_lin, potential_finset_linear]
  have hcongr : (∑ D ∈ hall.toFinset, projectValue G η D * potential (unanimity D) A) =
      ∑ D ∈ hall.toFinset, if D ⊆ A then projectValue G η D / (D.ncard : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    rw [potential_unanimity (hall.mem_toFinset.mp hD) A]
    split_ifs <;> ring
  rw [hcongr, ← Finset.sum_filter, finsum_mem_eq_finite_toFinset_sum _ hdom]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext D
  simp

private lemma shapleyShare_lqProceeds_eq_projects {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {S : Set V} {i : V} (hi : i ∈ S) :
    shapleyShare (lqProceeds G η) S i =
      ∑ᶠ D ∈ {D : Set V | D ⊆ S ∧ i ∈ D}, projectValue G η D / (D.ncard : ℝ) := by
  classical
  have hv0 : lqProceeds G η ∅ = 0 := by simp [lqProceeds]
  rw [potential_identity (lqProceeds G η) hv0 S i hi,
    potential_lqProceeds G hη hρ S, potential_lqProceeds G hη hρ (S \ {i})]
  let domS : Set (Set V) := {D : Set V | D.Nonempty ∧ D ⊆ S}
  let domOut : Set (Set V) := {D : Set V | D.Nonempty ∧ D ⊆ S \ {i}}
  let domIn : Set (Set V) := {D : Set V | D ⊆ S ∧ i ∈ D}
  have hunion : domS = domIn ∪ domOut := by
    ext D
    change (D.Nonempty ∧ D ⊆ S) ↔ D ∈ domIn ∪ domOut
    simp only [mem_union, domIn, domOut]
    refine ⟨fun ⟨hne, hDS⟩ ↦ ?_, ?_⟩
    · by_cases hiD : i ∈ D
      · exact Or.inl ⟨hDS, hiD⟩
      · exact Or.inr ⟨hne, fun x hxD ↦ ⟨hDS hxD, fun hxi ↦ hiD (hxi ▸ hxD)⟩⟩
    · rintro (⟨hDS, hiD⟩ | ⟨hne, hDSi⟩)
      · exact ⟨⟨i, hiD⟩, hDS⟩
      · exact ⟨hne, hDSi.trans sdiff_subset⟩
  have hdisj : Disjoint domIn domOut :=
    Set.disjoint_left.mpr fun D hIn hOut ↦ (hOut.2 hIn.2).2 rfl
  change (∑ᶠ D ∈ domS, projectValue G η D / (D.ncard : ℝ)) -
      (∑ᶠ D ∈ domOut, projectValue G η D / (D.ncard : ℝ)) =
    ∑ᶠ D ∈ domIn, projectValue G η D / (D.ncard : ℝ)
  rw [hunion, finsum_mem_union hdisj (toFinite domIn) (toFinite domOut), add_sub_cancel_right]

private lemma shapleyShare_lqProceeds_eq_walks {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) {S : Set V} {i : V} (hi : i ∈ S) :
    shapleyShare (lqProceeds G η) S i =
      ∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | (∀ t, w t ∈ S) ∧ i ∈ range w},
        walkValue G η k w / ((range w).ncard : ℝ) := by
  cases nonempty_fintype V
  classical
  let dom : Set (Set V) := {D : Set V | D ⊆ S ∧ i ∈ D}
  have hdom : dom.Finite := toFinite dom
  rw [shapleyShare_lqProceeds_eq_projects G hη hρ hi, finsum_mem_eq_finite_toFinset_sum _ hdom]
  have hterm : ∀ D ∈ hdom.toFinset,
      projectValue G η D / (D.ncard : ℝ) =
        ∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D},
          walkValue G η k w / ((range w).ncard : ℝ) := by
    intro D _
    rw [projectValue, ← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    have hfib : {w : Fin (k + 1) → V | range w = D}.Finite := toFinite _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfib, finsum_mem_eq_finite_toFinset_sum _ hfib,
      finset_sum_div]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hrw : range w = D := hfib.mem_toFinset.mp hw
    rw [hrw]
  rw [Finset.sum_congr rfl hterm]
  have hsum_D : ∀ D ∈ hdom.toFinset,
      Summable (fun k : ℕ ↦ ∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D},
        walkValue G η k w / ((range w).ncard : ℝ)) := by
    intro D _
    refine summable_of_le_walkValue G hη hρ
      (fun k w ↦ div_nonneg (walkValue_nonneg G hη k w) (Nat.cast_nonneg _)) (fun k w ↦ ?_) _
    have h1 : (1 : ℝ) ≤ ((range w).ncard : ℝ) := by
      exact_mod_cast ((ncard_pos (toFinite (range w))).mpr ⟨w 0, 0, rfl⟩)
    exact div_le_self (walkValue_nonneg G hη k w) h1
  rw [← Summable.tsum_finsetSum hsum_D]
  refine tsum_congr fun k ↦ ?_
  let fib : Set V → Set (Fin (k + 1) → V) := fun D ↦ {w : Fin (k + 1) → V | range w = D}
  have hunion : {w : Fin (k + 1) → V | (∀ t, w t ∈ S) ∧ i ∈ range w} = ⋃ D ∈ dom, fib D := by
    ext w
    change ((∀ t, w t ∈ S) ∧ i ∈ range w) ↔ w ∈ ⋃ D ∈ dom, fib D
    simp only [mem_iUnion, dom, fib]
    refine ⟨fun ⟨hwS, hiw⟩ ↦ ⟨range w, ⟨range_subset_iff.mpr hwS, hiw⟩, rfl⟩, ?_⟩
    rintro ⟨D, ⟨hDS, hiD⟩, rfl⟩
    exact ⟨fun t ↦ hDS ⟨t, rfl⟩, hiD⟩
  have hdisj : dom.PairwiseDisjoint fib := by
    intro D₁ _ D₂ _ hne
    exact Set.disjoint_left.mpr fun w h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hunion, finsum_mem_biUnion hdisj hdom (fun D _ ↦ toFinite (fib D)),
    finsum_mem_eq_finite_toFinset_sum _ hdom]

theorem prop_walks_and_projects {V : Type*} [Finite V] (G : Network V) (η : ℝ)
    (hη : 0 ≤ η) (hρ : η * spectralRadius G < 1) :
    let v := lqProceeds G η
    IsProceedsFn v ∧ IsSupermodular v ∧
      (∀ i : V, projectValue G η {i} = 1 / 2 ∧ v {i} = 1 / 2) ∧
      (∀ D : Set V, D.Nonempty → 0 ≤ projectValue G η D) ∧
      (∀ S : Set V,
        v S = (∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | ∀ t, w t ∈ S}, walkValue G η k w) ∧
        v S = ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ S}, projectValue G η D) ∧
      (∀ (S : Set V) (i : V), i ∈ S →
        shapleyShare v S i =
          ∑ᶠ D ∈ {D : Set V | D ⊆ S ∧ i ∈ D}, projectValue G η D / (D.ncard : ℝ)) ∧
      potential v univ =
        (∑ᶠ D ∈ {D : Set V | D.Nonempty}, projectValue G η D / (D.ncard : ℝ)) ∧
      (∀ (S : Set V) (i : V), i ∈ S →
        lqNashEarnings G η S i =
          (∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | ∀ t, w t ∈ S},
            walkValue G η k w * ((walkOccupancy k w i : ℝ) / ((k : ℝ) + 1))) ∧
        shapleyShare v S i =
          (∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | (∀ t, w t ∈ S) ∧ i ∈ range w},
            walkValue G η k w / ((range w).ncard : ℝ))) := by
  classical
  dsimp only
  let v := lqProceeds G η
  have hproc : IsProceedsFn v := by
    refine ⟨by simp [v, lqProceeds], fun S ↦ ?_⟩
    exact div_nonneg (finsum_mem_nonneg' (toFinite S) fun i _ ↦ sq_nonneg _) (by positivity)
  have hsup : IsSupermodular v := by
    intro S T
    have hall : {D : Set V | D.Nonempty}.Finite := toFinite _
    have hexp : ∀ X : Set V,
        v X = ∑ D ∈ hall.toFinset, projectValue G η D * unanimity D X := by
      intro X
      change lqProceeds G η X = _
      rw [lqProceeds_eq_projects G hη hρ X]
      have hX_dom : {D : Set V | D.Nonempty ∧ D ⊆ X}.Finite := toFinite _
      rw [finsum_mem_eq_finite_toFinset_sum _ hX_dom]
      simp only [unanimity, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext D
      simp
    simp_rw [hexp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    have hD_nn : 0 ≤ projectValue G η D := projectValue_nonneg G hη D
    have hu := unanimity_supermodular D S T
    have hmul := mul_le_mul_of_nonneg_left hu hD_nn
    linarith
  have hsolo : ∀ i : V, projectValue G η {i} = 1 / 2 ∧ v {i} = 1 / 2 := by
    intro i
    have hp := projectValue_singleton G η i
    refine ⟨hp, ?_⟩
    change lqProceeds G η {i} = 1 / 2
    rw [lqProceeds_eq_projects G hη hρ {i}]
    have hdom_sing : {D : Set V | D.Nonempty ∧ D ⊆ {i}} = {{i}} := by
      ext D
      change (D.Nonempty ∧ D ⊆ {i}) ↔ D = {i}
      refine ⟨fun ⟨⟨x, hxD⟩, hsub⟩ ↦ ?_, ?_⟩
      · ext y
        refine ⟨fun hy ↦ hsub hy, fun hy ↦ ?_⟩
        rw [mem_singleton_iff.mp hy, ← mem_singleton_iff.mp (hsub hxD)]
        exact hxD
      · rintro rfl
        exact ⟨singleton_nonempty i, Subset.rfl⟩
    rw [hdom_sing, finsum_mem_singleton, hp]
  have hpot_univ : potential v univ =
      ∑ᶠ D ∈ {D : Set V | D.Nonempty}, projectValue G η D / (D.ncard : ℝ) := by
    change potential (lqProceeds G η) univ = _
    rw [potential_lqProceeds G hη hρ univ]
    have hdom_eq : {D : Set V | D.Nonempty ∧ D ⊆ univ} = {D : Set V | D.Nonempty} := by
      ext D
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, subset_univ D⟩⟩
    rw [hdom_eq]
  exact ⟨hproc, hsup, hsolo, fun D _ ↦ projectValue_nonneg G hη D,
    fun S ↦ ⟨lqProceeds_eq_walks G hη hρ S, lqProceeds_eq_projects G hη hρ S⟩,
    fun _ _ hi ↦ shapleyShare_lqProceeds_eq_projects G hη hρ hi,
    hpot_univ,
    fun S i hi ↦ ⟨lqNashEarnings_eq_occupancy G hη hρ S i,
      shapleyShare_lqProceeds_eq_walks G hη hρ hi⟩⟩

/-! ## 4. Optimal Norms on Connected Networks (`prop_connected_networks`) -/

private lemma eq_of_le_of_finsum_ge {V : Type*} [Finite V] {T : Set V} {f g : V → ℝ}
    (hle : ∀ i ∈ T, f i ≤ g i) (hsum : (∑ᶠ i ∈ T, g i) ≤ ∑ᶠ i ∈ T, f i) :
    ∀ i ∈ T, f i = g i := by
  intro i hiT
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i hiT) hne
  have hT : T.Finite := toFinite T
  rw [finsum_mem_eq_finite_toFinset_sum g hT, finsum_mem_eq_finite_toFinset_sum f hT] at hsum
  have hstrict : (∑ j ∈ hT.toFinset, f j) < ∑ j ∈ hT.toFinset, g j :=
    Finset.sum_lt_sum (fun j hj ↦ hle j (hT.mem_toFinset.mp hj)) ⟨i, hT.mem_toFinset.mpr hiT, hlt⟩
  exact hstrict.not_ge hsum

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

private lemma isConnectedSubnetwork_singleton {V : Type*} (G : Network V) (i : V) :
    IsConnectedSubnetwork G {i} := by
  refine ⟨singleton_nonempty i, fun x hx y hy ↦ ?_⟩
  rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]

private lemma exists_crossing_edge {V : Type*} {G : Network V} {B T : Set V}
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

private inductive ReachIn {V : Type*} (G : Network V) (X : Set V) (x : V) : ℕ → V → Prop
  | zero : ReachIn G X x 0 x
  | succ {n : ℕ} {y z : V} :
      ReachIn G X x n y → netAdj G X y z → ReachIn G X x (n + 1) z

private lemma reachIn_iff_reflTransGen {V : Type*} {G : Network V} {X : Set V} {x y : V} :
    (∃ n : ℕ, ReachIn G X x n y) ↔ Relation.ReflTransGen (netAdj G X) x y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, h⟩
    induction h with
    | zero => exact .refl
    | succ _ hyz ih => exact ih.tail hyz
  · intro h
    induction h with
    | refl => exact ⟨0, .zero⟩
    | tail _ hyz ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .succ hn hyz⟩

private lemma exists_connected_sdiff_singleton {V : Type*} [Finite V] {G : Network V}
    {A B : Set V} (hA : IsConnectedSubnetwork G A) (hB : IsConnectedSubnetwork G B)
    (hAB : A ⊆ B) (hBA : (B \ A).Nonempty) :
    ∃ j ∈ B \ A, IsConnectedSubnetwork G (B \ {j}) := by
  classical
  rcases hA.1 with ⟨a₀, ha₀A⟩
  have ha₀B : a₀ ∈ B := hAB ha₀A
  have hex : ∀ y ∈ B, ∃ n : ℕ, ReachIn G B a₀ n y :=
    fun y hyB ↦ reachIn_iff_reflTransGen.mpr (hB.2 a₀ ha₀B y hyB)
  let dist : V → ℕ := fun y ↦ if hyB : y ∈ B then Nat.find (hex y hyB) else 0
  have hdist_spec : ∀ y ∈ B, ReachIn G B a₀ (dist y) y := by
    intro y hyB
    simp only [dist, dif_pos hyB]
    exact Nat.find_spec (hex y hyB)
  have hdist_le : ∀ {y : V} (hyB : y ∈ B) {m : ℕ}, ReachIn G B a₀ m y → dist y ≤ m := by
    intro y hyB m hm
    simp only [dist, dif_pos hyB]
    exact Nat.find_min' (hex y hyB) hm
  obtain ⟨j, hjBA, hj_max⟩ := Set.exists_max_image (B \ A) dist (toFinite (B \ A)) hBA
  have hjA : j ∉ A := hjBA.2
  have ha₀_Bj : a₀ ∈ B \ {j} := ⟨ha₀B, fun hEq ↦ hjA (hEq ▸ ha₀A)⟩
  have hA_Bj : A ⊆ B \ {j} := fun x hxA ↦ ⟨hAB hxA, fun hEq ↦ hjA (hEq ▸ hxA)⟩
  have havoid : ∀ {n : ℕ} {y : V},
      ReachIn G B a₀ n y → n ≤ dist j → y ≠ j → ReachIn G (B \ {j}) a₀ n y := by
    intro n y hpath
    induction hpath with
    | zero =>
      intro _ _
      exact .zero
    | @succ m z w hprev hzw ih =>
      intro hm1 hwj
      have hzB : z ∈ B := hzw.1
      have hdz : dist z ≤ m := hdist_le hzB hprev
      have hlt : dist z < dist j := by omega
      have hzj : z ≠ j := fun hEq ↦ by subst hEq; exact lt_irrefl _ hlt
      exact .succ (ih (by omega) hzj) ⟨⟨hzB, hzj⟩, ⟨hzw.2.1, hwj⟩, hzw.2.2⟩
  have hreach : ∀ y ∈ B \ {j}, Relation.ReflTransGen (netAdj G (B \ {j})) a₀ y := by
    intro y hy
    by_cases hyA : y ∈ A
    · exact reflTransGen_netAdj_mono hA_Bj (hA.2 a₀ ha₀A y hyA)
    · have hdy : dist y ≤ dist j := hj_max y ⟨hy.1, hyA⟩
      exact reachIn_iff_reflTransGen.mp ⟨dist y, havoid (hdist_spec y hy.1) hdy hy.2⟩
  refine ⟨j, hjBA, ⟨a₀, ha₀_Bj⟩, fun x hx y hy ↦ ?_⟩
  exact (reflTransGen_netAdj_symm (hreach x hx)).trans (hreach y hy)

private lemma projectValue_pair_pos {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1) {i j : V} (hg : 0 < G.g i j) :
    0 < projectValue G η {i, j} := by
  cases nonempty_fintype V
  classical
  let w₀ : Fin 2 → V := fun t ↦ if t = 0 then i else j
  have hrange : range w₀ = {i, j} := by
    ext x
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      by_cases ht : t = 0 <;> simp [w₀, ht]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [w₀]⟩
      · exact ⟨1, by simp [w₀]⟩
  have hw₀_pos : 0 < walkValue G η 1 w₀ := by
    have hval : walkValue G η 1 w₀ = η * G.g i j := by
      simp only [walkValue, walkWeight, pow_one, Fin.prod_univ_one]
      have h0 : w₀ ((0 : Fin 1).castSucc) = i := rfl
      have h1 : w₀ ((0 : Fin 1).succ) = j := by simp [w₀]
      rw [h0, h1]
      ring
    rw [hval]
    exact mul_pos hη hg
  have hfib : {w : Fin 2 → V | range w = {i, j}}.Finite := toFinite _
  have hle_slice : walkValue G η 1 w₀ ≤
      ∑ᶠ w ∈ {w : Fin 2 → V | range w = {i, j}}, walkValue G η 1 w := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfib]
    exact Finset.single_le_sum (fun w _ ↦ walkValue_nonneg G hη.le 1 w)
      (hfib.mem_toFinset.mpr hrange)
  have hle_proj : (∑ᶠ w ∈ {w : Fin 2 → V | range w = {i, j}}, walkValue G η 1 w) ≤
      projectValue G η {i, j} :=
    Summable.le_tsum (summable_project_slice G hη.le hρ {i, j}) 1 fun k _ ↦
      finsum_mem_nonneg' (toFinite _) fun w _ ↦ walkValue_nonneg G hη.le k w
  exact hw₀_pos.trans_le (hle_slice.trans hle_proj)

private lemma strict_cut_shapley_gt_proceeds {V : Type*} [Finite V] (G : Network V) {η : ℝ}
    (hη : 0 < η) (hρ : η * spectralRadius G < 1) {B T : Set V}
    (hB : IsConnectedSubnetwork G B) (hT_ne : T.Nonempty) (hTB : T ⊆ B)
    (hBT : (B \ T).Nonempty) :
    lqProceeds G η T < ∑ᶠ i ∈ T, shapleyShare (lqProceeds G η) B i := by
  classical
  let v := lqProceeds G η
  have hT_fin : T.Finite := toFinite T
  have hdomB : {D : Set V | D.Nonempty ∧ D ⊆ B}.Finite := toFinite _
  have hdomT : {D : Set V | D.Nonempty ∧ D ⊆ T}.Finite := toFinite _
  have hvT : v T =
      ∑ D ∈ hdomB.toFinset, if D ⊆ T then projectValue G η D else 0 := by
    change lqProceeds G η T = _
    rw [lqProceeds_eq_projects G hη.le hρ T, finsum_mem_eq_finite_toFinset_sum _ hdomT,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext D
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨fun ⟨hne, hDT⟩ ↦ ⟨⟨hne, hDT.trans hTB⟩, hDT⟩, fun ⟨⟨hne, _⟩, hDT⟩ ↦ ⟨hne, hDT⟩⟩
  have hshap_sum : (∑ᶠ i ∈ T, shapleyShare v B i) =
      ∑ D ∈ hdomB.toFinset, ((T ∩ D).ncard : ℝ) * (projectValue G η D / (D.ncard : ℝ)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hT_fin]
    have hterm : ∀ i ∈ hT_fin.toFinset,
        shapleyShare v B i =
          ∑ D ∈ hdomB.toFinset, if i ∈ D then projectValue G η D / (D.ncard : ℝ) else 0 := by
      intro i hi
      have hiB : i ∈ B := hTB (hT_fin.mem_toFinset.mp hi)
      change shapleyShare (lqProceeds G η) B i = _
      rw [shapleyShare_lqProceeds_eq_projects G hη.le hρ hiB]
      have hdom_i : {D : Set V | D ⊆ B ∧ i ∈ D}.Finite := toFinite _
      rw [finsum_mem_eq_finite_toFinset_sum _ hdom_i, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext D
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
      exact ⟨fun ⟨hDB, hiD⟩ ↦ ⟨⟨⟨i, hiD⟩, hDB⟩, hiD⟩, fun ⟨⟨_, hDB⟩, hiD⟩ ↦ ⟨hDB, hiD⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [← Finset.sum_filter]
    have hTD : (T ∩ D).Finite := toFinite (T ∩ D)
    have hfilt : hT_fin.toFinset.filter (fun i ↦ i ∈ D) = hTD.toFinset := by
      ext i
      simp
    rw [hfilt, Finset.sum_const, ← ncard_eq_toFinset_card (T ∩ D) hTD, nsmul_eq_mul]
  obtain ⟨i₀, hi₀T, j₀, hj₀BT, hg_pos⟩ := exists_crossing_edge hB hT_ne hTB hBT
  let D₀ : Set V := {i₀, j₀}
  have hD₀_mem : D₀ ∈ hdomB.toFinset := by
    rw [hdomB.mem_toFinset]
    refine ⟨⟨i₀, by simp [D₀]⟩, ?_⟩
    rintro x (rfl | hx)
    · exact hTB hi₀T
    · rw [mem_singleton_iff.mp hx]
      exact hj₀BT.1
  change v T < ∑ᶠ i ∈ T, shapleyShare v B i
  rw [hvT, hshap_sum]
  refine Finset.sum_lt_sum (fun D hD ↦ ?_) ⟨D₀, hD₀_mem, ?_⟩
  · have hD_ne : D.Nonempty := (hdomB.mem_toFinset.mp hD).1
    by_cases hDT : D ⊆ T
    · rw [if_pos hDT, inter_eq_right.mpr hDT]
      have hD_ne0 : (D.ncard : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((ncard_pos (toFinite D)).mpr hD_ne).ne'
      exact le_of_eq (by field_simp [hD_ne0])
    · rw [if_neg hDT]
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (projectValue_nonneg G hη.le D) (Nat.cast_nonneg _))
  · have hnot_sub : ¬ (D₀ ⊆ T) := fun h ↦ hj₀BT.2 (h (by simp [D₀]))
    rw [if_neg hnot_sub]
    have hTD₀_pos : (0 : ℝ) < ((T ∩ D₀).ncard : ℝ) :=
      Nat.cast_pos.mpr ((ncard_pos (toFinite (T ∩ D₀))).mpr ⟨i₀, hi₀T, by simp [D₀]⟩)
    have hD₀_pos : (0 : ℝ) < (D₀.ncard : ℝ) :=
      Nat.cast_pos.mpr ((ncard_pos (toFinite D₀)).mpr ⟨i₀, by simp [D₀]⟩)
    exact mul_pos hTD₀_pos (div_pos (projectValue_pair_pos G hη hρ hg_pos) hD₀_pos)

private def netComp {V : Type*} (G : Network V) (B : Set V) (i : V) : Set V :=
  {x : V | x ∈ B ∧ Relation.ReflTransGen (netAdj G B) i x}

private lemma isConnectedSubnetwork_netComp {V : Type*} (G : Network V) {B : Set V} {i : V}
    (hiB : i ∈ B) : IsConnectedSubnetwork G (netComp G B i) := by
  let K := netComp G B i
  have hiK : i ∈ K := ⟨hiB, .refl⟩
  have hlift : ∀ {x : V}, Relation.ReflTransGen (netAdj G B) i x →
      Relation.ReflTransGen (netAdj G K) i x := by
    intro x h
    induction h with
    | refl => exact .refl
    | @tail z y hiz hzy ih =>
      have hzK : z ∈ K := ⟨hzy.1, hiz⟩
      have hyK : y ∈ K := ⟨hzy.2.1, hiz.tail hzy⟩
      exact ih.tail ⟨hzK, hyK, hzy.2.2⟩
  refine ⟨⟨i, hiK⟩, fun x hx y hy ↦ ?_⟩
  exact (reflTransGen_netAdj_symm (hlift hx.2)).trans (hlift hy.2)

private lemma subset_netComp_of_connected {V : Type*} {G : Network V} {B S : Set V}
    {i j : V} (hjK : j ∈ netComp G B i) (hS : IsConnectedSubnetwork G S) (hSB : S ⊆ B)
    (hjS : j ∈ S) : S ⊆ netComp G B i := by
  intro x hxS
  have hjx : Relation.ReflTransGen (netAdj G B) j x :=
    reflTransGen_netAdj_mono hSB (hS.2 j hjS x hxS)
  exact ⟨hSB hxS, hjK.2.trans hjx⟩

private lemma projectValue_eq_zero_of_not_subset_netComp {V : Type*} (G : Network V) (η : ℝ)
    {B D : Set V} {i j : V} (hjK : j ∈ netComp G B i) (hDB : D ⊆ B) (hjD : j ∈ D)
    (hnot : ¬ (D ⊆ netComp G B i)) :
    projectValue G η D = 0 := by
  rw [projectValue]
  have hslice : ∀ k : ℕ, (∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D}, walkValue G η k w) = 0 := by
    intro k
    refine finsum_mem_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    have hrw : range w = D := hw
    by_contra hne0
    have hprod_ne : (∏ t : Fin k, G.g (w t.castSucc) (w t.succ)) ≠ 0 := by
      intro hp0
      apply hne0
      simp [walkValue, walkWeight, hp0]
    have hstep_pos : ∀ t : Fin k, 0 < G.g (w t.castSucc) (w t.succ) := by
      intro t
      have hne := (Finset.prod_ne_zero_iff.mp hprod_ne) t (Finset.mem_univ t)
      exact lt_of_le_of_ne (G.nonneg _ _) (Ne.symm hne)
    have hwB : ∀ s : Fin (k + 1), w s ∈ B := fun s ↦ hDB (hrw ▸ ⟨s, rfl⟩)
    have hw_reach : ∀ (m : ℕ) (hm : m < k + 1),
        Relation.ReflTransGen (netAdj G B) (w 0) (w ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact .refl
      | succ m ih =>
        intro hm1
        let t : Fin k := ⟨m, by omega⟩
        have hprev := ih (by omega)
        have hedge : netAdj G B (w t.castSucc) (w t.succ) :=
          ⟨hwB t.castSucc, hwB t.succ, hstep_pos t⟩
        exact hprev.tail hedge
    have h0_to : ∀ s : Fin (k + 1), Relation.ReflTransGen (netAdj G B) (w 0) (w s) :=
      fun s ↦ hw_reach s.1 s.2
    rcases (hrw ▸ hjD : j ∈ range w) with ⟨s₀, hs₀⟩
    have hj_to_0 : Relation.ReflTransGen (netAdj G B) j (w 0) := by
      rw [← hs₀]
      exact reflTransGen_netAdj_symm (h0_to s₀)
    refine hnot fun x hxD ↦ ?_
    rcases (hrw ▸ hxD : x ∈ range w) with ⟨s, rfl⟩
    exact ⟨hwB s, hjK.2.trans (hj_to_0.trans (h0_to s))⟩
  simp_rw [hslice, tsum_zero]

theorem prop_connected_networks {V : Type*} [Finite V] (G : Network V) (η : ℝ) (r : V → ℝ)
    (hconn : IsConnectedSubnetwork G univ) (hη : 0 < η) (hρ : η * spectralRadius G < 1)
    (hr : ∀ i : V, 0 ≤ r i ∧ r i < 1 / 2) :
    let v := lqProceeds G η
    let w := surplusFn v r
    let u := availableSurplus w
    (∀ norm : DivisionNorm w,
      IsCoordinating norm → resilience norm = potential u univ →
        ∀ A : Set V, IsConnectedSubnetwork G A →
          A ∈ norm.menu ∧ ∀ i ∈ A, r i + norm.pay A i = shapleyShare v A i) ∧
    (∃ connNorm : DivisionNorm w,
      connNorm.menu = {A : Set V | IsConnectedSubnetwork G A} ∧
      (∀ A ∈ connNorm.menu, ∀ i ∈ A, r i + connNorm.pay A i = shapleyShare v A i) ∧
      IsCoordinating connNorm ∧ resilience connNorm = potential u univ) := by
  classical
  dsimp only
  set v := lqProceeds G η
  set w := surplusFn v r
  set u := availableSurplus w
  obtain ⟨hv, hv_sup, hsolo, -, -, hshap_proj, -, -⟩ := prop_walks_and_projects G η hη.le hρ
  have hw0 : w ∅ = 0 := surplusFn_zero hv.1 r
  have hw_sup : IsSupermodular w := surplusFn_supermodular hv_sup r
  have hw_solo_pos : ∀ i : V, 0 < w {i} := by
    intro i
    have hvi : v {i} = 1 / 2 := (hsolo i).2
    simp only [w, surplusFn, finsum_mem_singleton, hvi]
    linarith [(hr i).2]
  have hw_mono : IsMonotoneGame w :=
    isMonotoneGame_of_supermodular hw0 hw_sup fun i ↦ (hw_solo_pos i).le
  have hu_eq_w : u = w := funext (availableSurplus_eq_self_of_mono hw_mono)
  have hu0 : u ∅ = 0 := availableSurplus_zero hw0
  have hu_sup : IsSupermodular u := availableSurplus_supermodular hw_sup
  have hshap_u_eq : ∀ {S : Set V} {i : V}, i ∈ S →
      shapleyShare u S i = shapleyShare v S i - r i := by
    intro S i hiS
    rw [hu_eq_w]
    change shapleyShare (fun T ↦ v T - ∑ᶠ j ∈ T, r j) S i = _
    rw [shapleyShare_sub, shapleyShare_finsum_mem r hiS]
  have hshap_u_pos : ∀ {S : Set V} {i : V}, i ∈ S → 0 < shapleyShare u S i := by
    intro S i hiS
    exact shapleyShare_availableSurplus_pos hw0
      (isStrictRecord_of_supermodular hw0 hw_sup hw_solo_pos ⟨i, hiS⟩) hiS
  have hpot_u_pos : ∀ {B : Set V}, B.Nonempty → 0 < potential u B := by
    rintro B ⟨i, hiB⟩
    have hid := potential_identity u hu0 B i hiB
    have hnn := potential_nonneg (availableSurplus_nonneg hw0) (B \ {i})
    linarith [hshap_u_pos hiB]
  have hcost_le : ∀ (norm : DivisionNorm w), IsCoordinating norm →
      ∀ B : Set V, deterrenceCost norm B ≤ potential u B :=
    (thm_outside_options v r hv hv_sup fun i ↦ (hr i).1).2.1
  refine ⟨?_, ?_⟩
  · intro norm hcoord hres
    have hstep : ∀ {B : Set V}, IsConnectedSubnetwork G B →
        deterrenceCost norm B = potential u B →
        B ∈ norm.menu ∧
          (∀ i ∈ B, r i + norm.pay B i = shapleyShare v B i) ∧
          (∀ j ∈ B, deterrenceCost norm (B \ {j}) = potential u (B \ {j})) := by
      intro B hB_conn hB_eq
      have hB_pos : 0 < deterrenceCost norm B := hB_eq.symm ▸ hpot_u_pos hB_conn.1
      have hne_perm : (permittedInPool norm B).Nonempty := by
        by_contra hno
        have hempty : permittedInPool norm B = ∅ := not_nonempty_iff_eq_empty.mp hno
        rw [deterrenceCost_eq_zero_of_empty norm B hempty] at hB_pos
        exact lt_irrefl _ hB_pos
      rcases hcoord B hne_perm with ⟨T, hT_perm, hT_top⟩
      have hT_ne : T.Nonempty := norm.nonempty_of_mem T hT_perm.1
      have hphi_le_q : ∀ i ∈ T, shapleyShare u B i ≤ bestOffer norm B i := by
        intro i hiT
        have hiB : i ∈ B := hT_perm.2 hiT
        have hi_act : i ∈ activeMembers norm B := ⟨T, hT_perm, hiT⟩
        have hdp := deterrenceCost_le_bestOffer_add norm B hi_act
        have hsub := hcost_le norm hcoord (B \ {i})
        have hid := potential_identity u hu0 B i hiB
        linarith
      have hq_sum : (∑ᶠ i ∈ T, bestOffer norm B i) = w T := by
        rw [← norm.pay_sum T hT_perm.1]
        exact finsum_mem_congr rfl fun i hiT ↦ (hT_top i hiT).symm
      have hcore_u : w T ≤ ∑ᶠ i ∈ T, shapleyShare u B i := by
        have hc := shapleyShare_core hu0 hu_sup hT_perm.2
        rwa [← hu_eq_w]
      have hsum_le : (∑ᶠ i ∈ T, bestOffer norm B i) ≤ ∑ᶠ i ∈ T, shapleyShare u B i :=
        hq_sum.symm ▸ hcore_u
      have hphi_eq_q : ∀ i ∈ T, shapleyShare u B i = bestOffer norm B i :=
        eq_of_le_of_finsum_ge hphi_le_q hsum_le
      have hsub_cost : ∀ i ∈ T, deterrenceCost norm (B \ {i}) = potential u (B \ {i}) := by
        intro i hiT
        have hiB : i ∈ B := hT_perm.2 hiT
        have hi_act : i ∈ activeMembers norm B := ⟨T, hT_perm, hiT⟩
        have hdp := deterrenceCost_le_bestOffer_add norm B hi_act
        have hsub := hcost_le norm hcoord (B \ {i})
        have hid := potential_identity u hu0 B i hiB
        have hqi := hphi_eq_q i hiT
        linarith
      have hvT_eq : v T = ∑ᶠ i ∈ T, shapleyShare v B i := by
        have hwT_eq : w T = ∑ᶠ i ∈ T, shapleyShare u B i := by
          rw [← hq_sum]
          exact finsum_mem_congr rfl fun i hiT ↦ (hphi_eq_q i hiT).symm
        have hu_congr : (∑ᶠ i ∈ T, shapleyShare u B i) =
            (∑ᶠ i ∈ T, shapleyShare v B i) - ∑ᶠ i ∈ T, r i := by
          rw [← finsum_mem_sub_distrib _ _ (toFinite T)]
          exact finsum_mem_congr rfl fun i hiT ↦ hshap_u_eq (hT_perm.2 hiT)
        simp only [w, surplusFn] at hwT_eq
        linarith
      have hTB_eq : T = B := by
        by_contra hne_TB
        have hBT_ne : (B \ T).Nonempty :=
          exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hT_perm.2, hne_TB⟩)
        have hlt := strict_cut_shapley_gt_proceeds G hη hρ hB_conn hT_ne hT_perm.2 hBT_ne
        exact hlt.ne hvT_eq
      subst hTB_eq
      refine ⟨hT_perm.1, fun i hiT ↦ ?_, hsub_cost⟩
      rw [hT_top i hiT, ← hphi_eq_q i hiT, hshap_u_eq hiT]
      ring
    intro A hA_conn
    suffices hdown : ∀ n : ℕ, ∀ B : Set V, (B \ A).ncard = n → A ⊆ B →
        IsConnectedSubnetwork G B → deterrenceCost norm B = potential u B →
        A ∈ norm.menu ∧ ∀ i ∈ A, r i + norm.pay A i = shapleyShare v A i from
      hdown (univ \ A).ncard univ rfl (subset_univ A) hconn hres
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B hcard hAB hB_conn hB_cost
      obtain ⟨hB_menu, hB_pay, hB_sub⟩ := hstep hB_conn hB_cost
      by_cases hBA_empty : B \ A = ∅
      · have hBA : B = A := Subset.antisymm (sdiff_eq_empty.mp hBA_empty) hAB
        subst hBA
        exact ⟨hB_menu, hB_pay⟩
      · have hBA_ne : (B \ A).Nonempty := nonempty_iff_ne_empty.mpr hBA_empty
        obtain ⟨j, hjBA, hBj_conn⟩ := exists_connected_sdiff_singleton hA_conn hB_conn hAB hBA_ne
        have hABj : A ⊆ B \ {j} := fun x hxA ↦ ⟨hAB hxA, fun hEq ↦ hjBA.2 (hEq ▸ hxA)⟩
        have hsdiff_eq : (B \ {j}) \ A = (B \ A) \ {j} := by
          ext x
          simp only [mem_sdiff, mem_singleton_iff]
          tauto
        have hlt : ((B \ {j}) \ A).ncard < n := by
          rw [hsdiff_eq]
          exact hcard ▸ ncard_sdiff_singleton_lt_of_mem hjBA
        exact ih _ hlt (B \ {j}) rfl hABj hBj_conn (hB_sub j hjBA.1)
  · let connNorm : DivisionNorm w :=
      { menu := {A : Set V | IsConnectedSubnetwork G A}
        pay := fun A i ↦ shapleyShare u A i
        nonempty_of_mem := fun _ hA ↦ hA.1
        pay_pos := fun _ _ _ hi ↦ hshap_u_pos hi
        pay_sum := fun A _ ↦ by
          rw [shapleyShare_sum hu0 A, hu_eq_w] }
    have hcomp_share : ∀ {B : Set V} {i : V} (hiB : i ∈ B),
        ∀ j ∈ netComp G B i, shapleyShare u (netComp G B i) j = shapleyShare u B j := by
      intro B i _ j hjK
      let K := netComp G B i
      have hKB : K ⊆ B := fun _ hx ↦ hx.1
      have hjB : j ∈ B := hjK.1
      have hv_eq : shapleyShare v K j = shapleyShare v B j := by
        rw [hshap_proj K j hjK, hshap_proj B j hjB]
        have hdomK : {D : Set V | D ⊆ K ∧ j ∈ D}.Finite := toFinite _
        have hdomB : {D : Set V | D ⊆ B ∧ j ∈ D}.Finite := toFinite _
        rw [finsum_mem_eq_finite_toFinset_sum _ hdomK, finsum_mem_eq_finite_toFinset_sum _ hdomB]
        refine Finset.sum_subset (fun D hD ↦ ?_) (fun D hDB hDK ↦ ?_)
        · rw [hdomK.mem_toFinset] at hD
          exact hdomB.mem_toFinset.mpr ⟨hD.1.trans hKB, hD.2⟩
        · rw [hdomB.mem_toFinset] at hDB
          have hnot : ¬ (D ⊆ K) := fun hsub ↦ hDK (hdomK.mem_toFinset.mpr ⟨hsub, hDB.2⟩)
          rw [projectValue_eq_zero_of_not_subset_netComp G η hjK hDB.1 hDB.2 hnot, zero_div]
      rw [hshap_u_eq hjK, hshap_u_eq hjB, hv_eq]
    have htop_comp : ∀ {B : Set V} {i : V} (hiB : i ∈ B),
        IsTopTeam connNorm B (netComp G B i) ∧
          bestOffer connNorm B i = shapleyShare u B i := by
      intro B i hiB
      let K := netComp G B i
      have hK_conn : IsConnectedSubnetwork G K := isConnectedSubnetwork_netComp G hiB
      have hKB : K ⊆ B := fun _ hx ↦ hx.1
      have hK_perm : K ∈ permittedInPool connNorm B := ⟨hK_conn, hKB⟩
      have hiK : i ∈ K := ⟨hiB, .refl⟩
      have htop : ∀ j ∈ K, connNorm.pay K j = bestOffer connNorm B j := by
        intro j hjK
        refine le_antisymm (pay_le_bestOffer connNorm hK_perm hjK) ?_
        have hj_act : j ∈ activeMembers connNorm B := ⟨K, hK_perm, hjK⟩
        rcases (bestOffer_isGreatest connNorm B hj_act).1 with ⟨S, ⟨hS_conn, hSB⟩, hjS, hq⟩
        have hSK : S ⊆ K := subset_netComp_of_connected hjK hS_conn hSB hjS
        rw [hq]
        exact shapleyShare_popMono hu0 hu_sup hSK hjS
      refine ⟨⟨hK_perm, htop⟩, ?_⟩
      rw [← htop i hiK]
      exact hcomp_share hiB i hiK
    have hcoord_conn : IsCoordinating connNorm := by
      intro B hne
      rcases hne with ⟨S, hS_conn, hSB⟩
      rcases hS_conn.1 with ⟨i, hiS⟩
      exact ⟨netComp G B i, (htop_comp (hSB hiS)).1⟩
    have hcost_conn : ∀ A : Set V, deterrenceCost connNorm A = potential u A := by
      intro A
      suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n →
          deterrenceCost connNorm B = potential u B from
        h A.ncard A rfl
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro B hcard
        rcases B.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀B⟩
        · have hempty : permittedInPool connNorm ∅ = ∅ := by
            ext S
            simp only [permittedInPool, mem_empty_iff_false, iff_false]
            rintro ⟨hS_conn, hS0⟩
            rcases hS_conn.1 with ⟨x, hx⟩
            exact notMem_empty x (hS0 hx)
          rw [deterrenceCost_eq_zero_of_empty connNorm ∅ hempty, potential_empty]
        · have hsing_perm : ({i₀} : Set V) ∈ permittedInPool connNorm B :=
            ⟨isConnectedSubnetwork_singleton G i₀, singleton_subset_iff.mpr hi₀B⟩
          rcases (thm_removal_dp connNorm hcoord_conn B ⟨{i₀}, hsing_perm⟩).1 with
            ⟨i, hi_act, hdp_eq⟩
          have hiB : i ∈ B := by
            rcases hi_act with ⟨S, hS, hiS⟩
            exact hS.2 hiS
          have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
          have hqi : bestOffer connNorm B i = shapleyShare u B i := (htop_comp hiB).2
          have hid := potential_identity u hu0 B i hiB
          have hih := ih _ hlt (B \ {i}) rfl
          linarith
    refine ⟨connNorm, rfl, fun A _ i hiA ↦ ?_, hcoord_conn, hcost_conn univ⟩
    change r i + shapleyShare u A i = shapleyShare v A i
    rw [hshap_u_eq hiA]
    ring

end Deterrence
