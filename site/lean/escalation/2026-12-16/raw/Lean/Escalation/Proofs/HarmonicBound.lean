/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.QuantileFoundation
import Escalation.Proofs.SufficientConditions
import Escalation.Proofs.SymmetricEquilibrium
import Escalation.Proofs.SymmetricPeace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Harmonic Quantile Bounds and Global Information Monotonicity

Provides the analytical engine for Theorem 2 (`\ref{thm:global-peace}`), Corollary 1
(`\ref{cor:noinfo}`, `main.tex`, Appendix C), Proposition OD.1 (`\ref{cor:asym-exposure}`), and
Proposition OE.2 (`\ref{cor:noinfo-general}`, `online.tex`, Online Appendices OD & OE):

1. **Truncated lower mean & geometric-rank log-concavity:** `truncatedMean`, `geomRank`,
   mean-preserving-spread comparison (`truncatedMean_le_of_mps`,
   `exists_truncatedMean_lt_of_nontrivial`), and log-concavity in rank-hazard coordinates under
   `HasConvexBaselineExposure` (`sqrt_truncatedMean_mul_le`).
2. **Abstract rank-matching harmonic bound:** `IsRankMatchedPair` and the effective harmonic
   quantile construction $\tilde\nu$, yielding `rankMatched_exposure_dcx_ordering` and the
   shape-free any-information bound `rankMatched_anyInfoBeatsNone`.
3. **Degenerate-baseline & immediate-concession bounds:** `baseline_exposure_le_and_lt_phi_zero`,
   `peaceProb_lt_one`, and narrow uniform baseline approximations (`exists_uniform_mps_approx`,
   `tendsto_uniform_peaceProb_narrow`).
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ## 1. Truncated Lower Mean, Geometric-Mean Rank, and Log-Concavity -/

/-- Truncated lower mean $M_F(u) = \int_0^u F^{-1}(s)\,ds$ (`main.tex`, Appendices B & C). -/
def truncatedMean (F : RegularValueDist) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, F.quantileFn s

/-- Geometric-mean rank $u \odot w = 1 - \sqrt{(1 - u)(1 - w)}$ (`main.tex`, Appendix C). -/
def geomRank (u w : ℝ) : ℝ :=
  1 - Real.sqrt ((1 - u) * (1 - w))

/-- `truncatedMean F 0 = 0`. -/
@[simp]
theorem truncatedMean_zero (F : RegularValueDist) : truncatedMean F 0 = 0 :=
  intervalIntegral.integral_same

/-- `truncatedMean F 1 = F.mean`. -/
theorem truncatedMean_one (F : RegularValueDist) : truncatedMean F 1 = F.mean :=
  F.mean_eq_integral_quantileFn.symm

/-- `geomRank u w` lies in `[0, 1]` whenever `u, w ∈ [0, 1]`. -/
theorem geomRank_mem_Icc {u w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    geomRank u w ∈ Icc (0 : ℝ) 1 := by
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  have hprod_le : (1 - u) * (1 - w) ≤ 1 := by nlinarith [hu.1, hw.1]
  have hsqrt_nn : 0 ≤ Real.sqrt ((1 - u) * (1 - w)) := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt ((1 - u) * (1 - w)) ≤ 1 :=
    Real.sqrt_le_one.mpr hprod_le
  exact ⟨by dsimp [geomRank]; linarith, by dsimp [geomRank]; linarith⟩

/-- `geomRank u w` lies in `(0, 1)` whenever `u, w ∈ [0, 1)` and at least one is positive; in
particular whenever `u, w ∈ (0, 1)`. -/
theorem geomRank_mem_Ioo {u w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    geomRank u w ∈ Ioo (0 : ℝ) 1 := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  have hprod_lt : (1 - u) * (1 - w) < 1 := by nlinarith [hu.1, hw.1]
  have hsqrt_pos : 0 < Real.sqrt ((1 - u) * (1 - w)) := Real.sqrt_pos.mpr (mul_pos h1u h1w)
  have hsqrt_lt : Real.sqrt ((1 - u) * (1 - w)) < 1 :=
    (Real.sqrt_lt_sqrt (mul_nonneg h1u.le h1w.le) hprod_lt).trans_eq Real.sqrt_one
  exact ⟨by dsimp [geomRank]; linarith, by dsimp [geomRank]; linarith⟩

/-- Cauchy–Schwarz rank inequality $\sqrt{u w} \le u \odot w$ for $u, w \in [0, 1]$. -/
theorem sqrt_mul_le_geomRank {u w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (u * w) ≤ geomRank u w := by
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  let a := Real.sqrt (u * w)
  let b := Real.sqrt ((1 - u) * (1 - w))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab_sq : (a + b) ^ 2 ≤ 1 := by
    have ha2 : a ^ 2 = u * w := Real.sq_sqrt (mul_nonneg hu.1 hw.1)
    have hb2 : b ^ 2 = (1 - u) * (1 - w) := Real.sq_sqrt (mul_nonneg h1u h1w)
    have hab : a * b = Real.sqrt ((u * (1 - w)) * (w * (1 - u))) := by
      dsimp only [a, b]
      rw [← Real.sqrt_mul (mul_nonneg hu.1 hw.1)]
      exact congrArg Real.sqrt (by ring)
    have hamgm : 2 * (a * b) ≤ u * (1 - w) + w * (1 - u) := by
      rw [hab]
      let p := Real.sqrt (u * (1 - w))
      let q := Real.sqrt (w * (1 - u))
      have hp2 : p ^ 2 = u * (1 - w) := Real.sq_sqrt (mul_nonneg hu.1 h1w)
      have hq2 : q ^ 2 = w * (1 - u) := Real.sq_sqrt (mul_nonneg hw.1 h1u)
      have hpq : Real.sqrt ((u * (1 - w)) * (w * (1 - u))) = p * q :=
        Real.sqrt_mul (mul_nonneg hu.1 h1w) (w * (1 - u))
      rw [hpq]
      nlinarith [sq_nonneg (p - q)]
    nlinarith
  have hab_le : a + b ≤ 1 := by
    nlinarith [sq_nonneg (a + b + 1)]
  dsimp only [geomRank]
  linarith

/-- `truncatedMean F` is continuous on `[0, 1]`. -/
theorem continuousOn_truncatedMean (F : RegularValueDist) :
    ContinuousOn (truncatedMean F) (Icc (0 : ℝ) 1) := by
  have hp := intervalIntegral.continuousOn_primitive_interval'
    (F.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at hp

/-- `truncatedMean F` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_truncatedMean (F : RegularValueDist) :
    StrictMonoOn (truncatedMean F) (Icc (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (F.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ hu₁)
    (F.intervalIntegrable_quantileFn hu₁ hu₂)
  let m := (u₁ + u₂) / 2
  have hm_mem : m ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith [hu₁.1],
    by dsimp [m]; linarith [hu₂.2]⟩
  have hm_Ioo : m ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [m]; linarith [hu₁.1],
    by dsimp [m]; linarith [hu₂.2]⟩
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (F.intervalIntegrable_quantileFn hu₁ hm_mem)
    (F.intervalIntegrable_quantileFn hm_mem hu₂)
  have hnn1 : 0 ≤ ∫ s in u₁..m, F.quantileFn s := by
    rw [intervalIntegral.integral_of_le (by dsimp [m]; linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    exact F.θMin_nonneg.trans
      (F.quantileFn_mem_halfOpenSupport ⟨hu₁.1.trans hs.1.le, hs.2.trans hm_Ioo.2⟩).1
  have hqm_pos : 0 < F.quantileFn m :=
    F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hm_Ioo).1
  have hmu₂ : m < u₂ := by dsimp [m]; linarith
  have hpos2 : (u₂ - m) * F.quantileFn m ≤ ∫ s in m..u₂, F.quantileFn s := by
    have hconst : ∫ _ in m..u₂, F.quantileFn m = (u₂ - m) * F.quantileFn m := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst, intervalIntegral.integral_of_le hmu₂.le, intervalIntegral.integral_of_le hmu₂.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (F.integrableOn_quantileFn.mono_set (Ioo_subset_Ioo hm_Ioo.1.le hu₂.2))
      measurableSet_Ioo fun s hs ↦ ?_
    exact F.strictMonoOn_quantileFn.monotoneOn ⟨hm_Ioo.1.le, hm_Ioo.2⟩
      ⟨(hm_Ioo.1.trans hs.1).le, hs.2.trans_le hu₂.2⟩ hs.1.le
  have hpos_prod : 0 < (u₂ - m) * F.quantileFn m := mul_pos (sub_pos.mpr hmu₂) hqm_pos
  change truncatedMean F u₁ < truncatedMean F u₂
  unfold truncatedMean
  linarith

/-- `truncatedMean F u ≥ 0` for `u ∈ [0, 1]`. -/
theorem truncatedMean_nonneg (F : RegularValueDist) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ truncatedMean F u := by
  rw [← truncatedMean_zero F]
  exact (strictMonoOn_truncatedMean F).monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1

/-- `truncatedMean F u > 0` for `u ∈ (0, 1]`. -/
theorem truncatedMean_pos_of_pos (F : RegularValueDist) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 < truncatedMean F u := by
  rw [← truncatedMean_zero F]
  exact strictMonoOn_truncatedMean F ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu1⟩ hu0

/-- On `(0, 1)`, `truncatedMean F` has derivative `F.quantileFn u`. -/
theorem hasDerivAt_truncatedMean (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (truncatedMean F) (F.quantileFn u) u := by
  have hcont_on : ContinuousOn F.quantileFn (Ioo (0 : ℝ) 1) :=
    F.continuousOn_quantileFn.mono Ioo_subset_Ico_self
  exact intervalIntegral.integral_hasDerivAt_right
    (F.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.le⟩)
    (hcont_on.stronglyMeasurableAtFilter isOpen_Ioo u hu)
    (hcont_on.continuousAt (isOpen_Ioo.mem_nhds hu))

/-- Strict Lorenz upper bound $M_F(u) < u\,\mu_F$ for every interior rank $u \in (0, 1)$. -/
theorem truncatedMean_lt_mul_mean (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    truncatedMean F u < u * F.mean := by
  let m := u / 2
  have hm_mem : m ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith [hu.1],
    by dsimp [m]; linarith [hu.2]⟩
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let I₁ := ∫ s in (0 : ℝ)..u, F.quantileFn s
  let I₂ := ∫ s in u..(1 : ℝ), F.quantileFn s
  have hsum : I₁ + I₂ = F.mean := by
    rw [F.mean_eq_integral_quantileFn]
    exact intervalIntegral.integral_add_adjacent_intervals
      (F.intervalIntegrable_quantileFn h0_mem hu_mem)
      (F.intervalIntegrable_quantileFn hu_mem h1_mem)
  have hI₁_split := intervalIntegral.integral_add_adjacent_intervals
    (F.intervalIntegrable_quantileFn h0_mem hm_mem)
    (F.intervalIntegrable_quantileFn hm_mem hu_mem)
  have hpart1 : ∫ s in (0 : ℝ)..m, F.quantileFn s ≤ m * F.quantileFn m := by
    have hconst : ∫ _ in (0 : ℝ)..m, F.quantileFn m = m * F.quantileFn m := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hconst, intervalIntegral.integral_of_le hm_mem.1,
      intervalIntegral.integral_of_le hm_mem.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (F.integrableOn_quantileFn.mono_set (Ioo_subset_Ioo_right hm_mem.2))
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun s hs ↦ ?_
    exact F.strictMonoOn_quantileFn.monotoneOn ⟨hs.1.le, hs.2.trans (by dsimp [m]; linarith [hu.2])⟩
      ⟨hm_mem.1, by dsimp [m]; linarith [hu.2]⟩ hs.2.le
  have hmu : m ≤ u := by dsimp [m]; linarith [hu.1]
  have hpart2 : ∫ s in m..u, F.quantileFn s ≤ (u - m) * F.quantileFn u := by
    have hconst : ∫ _ in m..u, F.quantileFn u = (u - m) * F.quantileFn u := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst, intervalIntegral.integral_of_le hmu, intervalIntegral.integral_of_le hmu,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (F.integrableOn_quantileFn.mono_set (Ioo_subset_Ioo hm_mem.1 hu.2.le))
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun s hs ↦ ?_
    exact F.strictMonoOn_quantileFn.monotoneOn ⟨hm_mem.1.trans hs.1.le, hs.2.trans hu.2⟩
      ⟨hu.1.le, hu.2⟩ hs.2.le
  have hqm_lt : F.quantileFn m < F.quantileFn u :=
    F.strictMonoOn_quantileFn ⟨hm_mem.1, by dsimp [m]; linarith [hu.2]⟩ ⟨hu.1.le, hu.2⟩
      (by dsimp [m]; linarith [hu.1])
  have hI₁_lt : I₁ < u * F.quantileFn u := by
    have hm_pos : 0 < m := by dsimp [m]; linarith [hu.1]
    have hmul_lt : m * F.quantileFn m < m * F.quantileFn u :=
      mul_lt_mul_of_pos_left hqm_lt hm_pos
    have h_eq : m * F.quantileFn u + (u - m) * F.quantileFn u = u * F.quantileFn u := by ring
    dsimp only [I₁] at hI₁_split ⊢
    linarith
  have hI₂_ge : (1 - u) * F.quantileFn u ≤ I₂ := by
    dsimp only [I₂]
    have hconst : ∫ _ in u..(1 : ℝ), F.quantileFn u = (1 - u) * F.quantileFn u := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst, intervalIntegral.integral_of_le hu.2.le, intervalIntegral.integral_of_le hu.2.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (F.integrableOn_quantileFn.mono_set (Ioo_subset_Ioo_left hu.1.le))
      measurableSet_Ioo fun s hs ↦ ?_
    exact F.strictMonoOn_quantileFn.monotoneOn ⟨hu.1.le, hu.2⟩ ⟨(hu.1.trans hs.1).le, hs.2⟩ hs.1.le
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have h1 : (1 - u) * I₁ < (1 - u) * (u * F.quantileFn u) :=
    mul_lt_mul_of_pos_left hI₁_lt h1u_pos
  have h2 : u * ((1 - u) * F.quantileFn u) ≤ u * I₂ :=
    mul_le_mul_of_nonneg_left hI₂_ge hu.1.le
  change I₁ < u * F.mean
  nlinarith

/-- Weak Lorenz upper bound $M_F(u) \le u\,\mu_F$ on `[0, 1]`. -/
theorem truncatedMean_le_mul_mean (F : RegularValueDist) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    truncatedMean F u ≤ u * F.mean := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp
  rcases hu.2.eq_or_lt with rfl | hu1
  · simp [truncatedMean_one]
  exact (truncatedMean_lt_mul_mean F ⟨hu0, hu1⟩).le

/-- Mean-preserving spreads lower the truncated lower mean at every rank `u ∈ [0, 1]`. -/
theorem truncatedMean_le_of_mps (F₀ F₁ : RegularValueDist)
    (hmps : IsMeanPreservingSpread F₀.μ F₁.μ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    truncatedMean F₁ u ≤ truncatedMean F₀ u := by
  have hcum := (convexOrder_quantile_characterization F₀.measure_compl_Ici_zero
    F₁.measure_compl_Ici_zero F₀.integrable_id F₁.integrable_id hmps).2 u hu
  change ∫ v in (0 : ℝ)..u, (F₁.quantileFn v - F₀.quantileFn v) ≤ 0 at hcum
  rw [intervalIntegral.integral_sub
    (F₁.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ hu)
    (F₀.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ hu)] at hcum
  unfold truncatedMean
  linarith

/-- Nontrivial mean-preserving spreads strictly lower the truncated lower mean at some interior rank
`u ∈ (0, 1)`. -/
theorem exists_truncatedMean_lt_of_nontrivial (F₀ F₁ : RegularValueDist)
    (hmps : IsMeanPreservingSpread F₀.μ F₁.μ) (hnt : IsNontrivialComparison F₀.μ F₁.μ) :
    ∃ u ∈ Ioo (0 : ℝ) 1, truncatedMean F₁ u < truncatedMean F₀ u := by
  obtain ⟨u, hu, hneg⟩ := exists_strict_neg_cumul_of_nontrivial F₀.measure_compl_Ici_zero
    F₁.measure_compl_Ici_zero F₀.integrable_id F₁.integrable_id hmps hnt
  change ∫ v in (0 : ℝ)..u, (F₁.quantileFn v - F₀.quantileFn v) < 0 at hneg
  rw [intervalIntegral.integral_sub
    (F₁.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.le⟩)
    (F₀.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.le⟩)] at hneg
  exact ⟨u, hu, by unfold truncatedMean; linarith⟩

/-- If `F₁.quantileFn` and `F₂.quantileFn` do not agree on `(0, 1)`, then at least one of `F₁, F₂`
differs nontrivially from `F₀`. -/
theorem nontrivial_or_of_not_eqOn_quantileFn (F₀ F₁ F₂ : RegularValueDist)
    (hne : ¬ EqOn F₁.quantileFn F₂.quantileFn (Ioo (0 : ℝ) 1)) :
    IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ := by
  have hopen_pos : ∀ A B : RegularValueDist,
      ¬ EqOn A.quantileFn B.quantileFn (Ioo (0 : ℝ) 1) → IsNontrivialComparison A.μ B.μ := by
    intro A B hAB
    rw [EqOn] at hAB
    push Not at hAB
    obtain ⟨u, hu, hqu⟩ := hAB
    have hcA := (A.continuousOn_quantileFn.mono Ioo_subset_Ico_self).continuousAt
      (isOpen_Ioo.mem_nhds hu)
    have hcB := (B.continuousOn_quantileFn.mono Ioo_subset_Ico_self).continuousAt
      (isOpen_Ioo.mem_nhds hu)
    have hnhds : {w : ℝ | A.quantileFn w - B.quantileFn w ≠ 0} ∈ 𝓝 u :=
      (hcA.sub hcB).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hqu))
    obtain ⟨l, r, hlr, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hu) hnhds)
    have hvol : 0 < volume (Ioo l r) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlr.1.trans hlr.2))
    exact lt_of_lt_of_le hvol (measure_mono fun w hw ↦ ⟨(hsub hw).1, sub_ne_zero.mp (hsub hw).2⟩)
  by_contra hnor
  push Not at hnor
  have heq₁ : EqOn F₀.quantileFn F₁.quantileFn (Ioo (0 : ℝ) 1) := by
    by_contra h₁; exact hnor.1 (hopen_pos F₀ F₁ h₁)
  have heq₂ : EqOn F₀.quantileFn F₂.quantileFn (Ioo (0 : ℝ) 1) := by
    by_contra h₂; exact hnor.2 (hopen_pos F₀ F₂ h₂)
  exact hne (heq₁.symm.trans heq₂)

private def lowerMomentFn (F : RegularValueDist) (x : ℝ) : ℝ :=
  ∫ y in F.θMin..x, y * F.f y

private theorem intervalIntegrable_mul_f (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.halfOpenSupport) :
    IntervalIntegrable (fun y ↦ y * F.f y) volume F.θMin x := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
  have hsub : Ioo F.θMin x ⊆ F.interiorInterval := fun y hy ↦
    ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2.le).trans_lt hx.2⟩
  have hcont : ContinuousOn (fun y ↦ y * F.f y) (Ioo F.θMin x) :=
    (continuousOn_id.mul F.f_continuousOn).mono hsub
  refine ((F.integrableOn_f.mono_set hsub).const_mul x).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy_int := hsub hy
  have hy_nn : 0 ≤ y := F.θMin_nonneg.trans hy.1.le
  have hf_nn : 0 ≤ F.f y := (F.f_pos y hy_int.1 hy_int.2).le
  rw [Real.norm_of_nonneg (mul_nonneg hy_nn hf_nn)]
  exact mul_le_mul_of_nonneg_right hy.2.le hf_nn

private theorem truncatedMean_eq_lowerMomentFn (F : RegularValueDist) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    truncatedMean F u = lowerMomentFn F (F.quantileFn u) := by
  let x := F.quantileFn u
  have hx_int : x ∈ F.interiorInterval := F.quantileFn_mem_interiorInterval hu
  let h : ℝ → ℝ := (Iic x).indicator id
  have hh_int : Integrable h F.μ := F.integrable_id.indicator measurableSet_Iic
  have hlhs : ∫ y, h y ∂F.μ = truncatedMean F u := by
    have hq := integral_eq_integral_quantile F.measure_compl_Ici_θMin hh_int
    change ∫ y, h y ∂F.μ = ∫ s in (0 : ℝ)..1, h (F.quantileFn s) at hq
    rw [hq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn (fun s ↦ h (F.quantileFn s))
        ((Ioc 0 u).indicator F.quantileFn) (Ioo (0 : ℝ) 1) := by
      intro s hs
      have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hiff : F.quantileFn s ≤ x ↔ s ≤ u :=
        F.strictMonoOn_quantileFn.le_iff_le hs_Ico hu_Ico
      by_cases hsu : s ≤ u
      · have hmem : s ∈ Ioc 0 u := ⟨hs.1, hsu⟩
        simp [h, indicator_of_mem (mem_Iic.mpr (hiff.mpr hsu)), indicator_of_mem hmem]
      · have hnmem : s ∉ Ioc 0 u := fun hm ↦ hsu hm.2
        have hnq : F.quantileFn s ∉ Iic x := fun hm ↦ hsu (hiff.mp hm)
        simp [h, indicator_of_notMem hnq, indicator_of_notMem hnmem]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioc]
    have hinter : Ioo (0 : ℝ) 1 ∩ Ioc 0 u = Ioc 0 u :=
      inter_eq_right.mpr fun s hs ↦ ⟨hs.1, hs.2.trans_lt hu.2⟩
    rw [hinter, ← intervalIntegral.integral_of_le hu.1.le, truncatedMean]
  have hrhs : ∫ y, h y ∂F.μ = lowerMomentFn F x := by
    rw [F.integral_eq_integral_f h]
    have hcongr : ∀ y, h y * F.f y = (Iic x).indicator (fun y ↦ y * F.f y) y := by
      intro y; by_cases hy : y ≤ x <;> simp [h, hy]
    simp_rw [hcongr]
    rw [setIntegral_indicator measurableSet_Iic]
    have hsubI : Ioo F.θMin x ⊆ F.interiorInterval := fun y hy ↦
      ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2.le).trans_lt hx_int.2⟩
    have hset : (F.interiorInterval ∩ Iic x : Set ℝ) =ᵐ[volume] (Ioo F.θMin x : Set ℝ) := by
      have h1 : Ioo F.θMin x ⊆ F.interiorInterval ∩ Iic x := fun y hy ↦ ⟨hsubI hy, hy.2.le⟩
      have h2 : F.interiorInterval ∩ Iic x ⊆ Ioc F.θMin x := fun y hy ↦ ⟨hy.1.1, hy.2⟩
      exact EventuallyLE.antisymm ((LE.le.eventuallyLE h2).trans Ioo_ae_eq_Ioc.symm.le)
        (LE.le.eventuallyLE h1)
    rw [Measure.restrict_congr_set hset, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx_int.1.le, lowerMomentFn]
  exact hlhs.symm.trans hrhs

private theorem lowerMomentFn_pos (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.interiorInterval) :
    0 < lowerMomentFn F x := by
  have hu : F.cdfFn x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, F.cdfFn_lt_one hx.2⟩
    rw [← F.cdfFn_of_le_θMin le_rfl]
    exact F.strictMonoOn_cdfFn ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  have hq := F.quantileFn_cdfFn ⟨hx.1.le, hx.2.le⟩
  have htm := truncatedMean_eq_lowerMomentFn F hu
  rw [hq] at htm
  rw [← htm]
  exact truncatedMean_pos_of_pos F hu.1 hu.2.le

private theorem hasDerivAt_lowerMomentFn (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.interiorInterval) :
    HasDerivAt (lowerMomentFn F) (x * F.f x) x := by
  have hnhds := F.isOpen_interiorInterval.mem_nhds hx
  have hcont_on : ContinuousOn (fun y ↦ y * F.f y) F.interiorInterval :=
    continuousOn_id.mul F.f_continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_mul_f F ⟨hx.1.le, hx.2⟩)
    ⟨F.interiorInterval, hnhds,
      hcont_on.aestronglyMeasurable F.isOpen_interiorInterval.measurableSet⟩
    (hcont_on.continuousAt hnhds)

private theorem lowerMomentFn_add_mul_survivalFn (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.interiorInterval) :
    lowerMomentFn F x + x * F.survivalFn x = F.θMin + ∫ y in F.θMin..x, F.survivalFn y := by
  have hcont : ContinuousOn (fun y ↦ y * F.survivalFn y) (Icc F.θMin x) :=
    (continuous_id.mul F.continuous_survivalFn).continuousOn
  have hderiv : ∀ y ∈ Ioo F.θMin x,
      HasDerivAt (fun z ↦ z * F.survivalFn z) (F.survivalFn y - y * F.f y) y := by
    intro y hy
    have hy_int : y ∈ F.interiorInterval :=
      ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2.le).trans_lt hx.2⟩
    have hdS : HasDerivAt F.survivalFn (-F.f y) y := (F.hasDerivAt_cdfFn hy_int).const_sub 1
    exact ((hasDerivAt_id' y).mul hdS).congr_deriv (by ring)
  have hint_S : IntervalIntegrable F.survivalFn volume F.θMin x :=
    F.continuous_survivalFn.intervalIntegrable F.θMin x
  have hint_yf : IntervalIntegrable (fun y ↦ y * F.f y) volume F.θMin x :=
    intervalIntegrable_mul_f F ⟨hx.1.le, hx.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le hcont hderiv
    (hint_S.sub hint_yf)
  have hS_min : F.survivalFn F.θMin = 1 := by
    rw [RegularValueDist.survivalFn, survival, ← RegularValueDist.cdfFn,
      F.cdfFn_of_le_θMin le_rfl, sub_zero]
  rw [intervalIntegral.integral_sub hint_S hint_yf, hS_min, mul_one] at hftc
  change (∫ y in F.θMin..x, F.survivalFn y) - lowerMomentFn F x =
    x * F.survivalFn x - F.θMin at hftc
  linarith

private theorem antitoneOn_momentHazardRatio (F₀ : RegularValueDist)
    (hshape : HasConvexBaselineExposure F₀) :
    AntitoneOn (fun x ↦ x * F₀.survivalFn x / lowerMomentFn F₀ x) F₀.interiorInterval := by
  let r : ℝ → ℝ := fun x ↦ x * F₀.survivalFn x / lowerMomentFn F₀ x
  have hr_deriv : ∀ x ∈ F₀.interiorInterval, HasDerivAt r
      (((F₀.survivalFn x - x * F₀.f x) * lowerMomentFn F₀ x -
        x * F₀.survivalFn x * (x * F₀.f x)) / (lowerMomentFn F₀ x) ^ 2) x := by
    intro x hx
    have hdS : HasDerivAt F₀.survivalFn (-F₀.f x) x := (F₀.hasDerivAt_cdfFn hx).const_sub 1
    have hd_num : HasDerivAt (fun y ↦ y * F₀.survivalFn y) (F₀.survivalFn x - x * F₀.f x) x :=
      ((hasDerivAt_id' x).mul hdS).congr_deriv (by ring)
    exact hd_num.div (hasDerivAt_lowerMomentFn F₀ hx) (lowerMomentFn_pos F₀ hx).ne'
  have hr_diff : DifferentiableOn ℝ r F₀.interiorInterval :=
    fun x hx ↦ (hr_deriv x hx).differentiableAt.differentiableWithinAt
  have hint_eq : interior F₀.interiorInterval = F₀.interiorInterval :=
    F₀.isOpen_interiorInterval.interior_eq
  refine antitoneOn_of_deriv_nonpos F₀.convex_interiorInterval hr_diff.continuousOn
    (by rwa [hint_eq]) fun x hx ↦ ?_
  rw [hint_eq] at hx
  rw [(hr_deriv x hx).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hSx_pos : 0 < F₀.survivalFn x := F₀.survivalFn_pos hx.2
  have hfx_eq : F₀.f x = F₀.hazardRate x * F₀.survivalFn x := by
    unfold RegularValueDist.hazardRate
    exact (div_mul_cancel₀ _ hSx_pos.ne').symm
  have hnum_eq : (F₀.survivalFn x - x * F₀.f x) * lowerMomentFn F₀ x -
      x * F₀.survivalFn x * (x * F₀.f x) =
      F₀.survivalFn x * (lowerMomentFn F₀ x -
        x * F₀.hazardRate x * (lowerMomentFn F₀ x + x * F₀.survivalFn x)) := by
    rw [hfx_eq]; ring
  rw [hnum_eq]
  refine mul_nonpos_of_nonneg_of_nonpos hSx_pos.le ?_
  rw [lowerMomentFn_add_mul_survivalFn F₀ hx]
  have hint_S : IntervalIntegrable F₀.survivalFn volume F₀.θMin x :=
    F₀.continuous_survivalFn.intervalIntegrable F₀.θMin x
  have hint_yf : IntervalIntegrable (fun y ↦ y * F₀.f y) volume F₀.θMin x :=
    intervalIntegrable_mul_f F₀ ⟨hx.1.le, hx.2⟩
  have hrew : lowerMomentFn F₀ x -
      x * F₀.hazardRate x * (F₀.θMin + ∫ y in F₀.θMin..x, F₀.survivalFn y) =
      -(F₀.θMin * (x * F₀.hazardRate x)) +
        ∫ y in F₀.θMin..x, (y * F₀.f y - x * F₀.hazardRate x * F₀.survivalFn y) := by
    rw [intervalIntegral.integral_sub hint_yf (hint_S.const_mul (x * F₀.hazardRate x)),
      intervalIntegral.integral_const_mul]
    change lowerMomentFn F₀ x - _ = -_ + (lowerMomentFn F₀ x - _)
    ring
  rw [hrew]
  have hterm1 : -(F₀.θMin * (x * F₀.hazardRate x)) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg F₀.θMin_nonneg
      (mul_nonneg (F₀.θMin_nonneg.trans hx.1.le) (F₀.hazardRate_pos hx).le))
  have hterm2 : ∫ y in F₀.θMin..x, (y * F₀.f y - x * F₀.hazardRate x * F₀.survivalFn y) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun y hy ↦ ?_
    have hy_int : y ∈ F₀.interiorInterval :=
      ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2.le).trans_lt hx.2⟩
    have hSy_pos : 0 < F₀.survivalFn y := F₀.survivalFn_pos hy_int.2
    have hfy_eq : y * F₀.f y = y * F₀.hazardRate y * F₀.survivalFn y := by
      unfold RegularValueDist.hazardRate
      rw [mul_assoc, div_mul_cancel₀ _ hSy_pos.ne']
    rw [hfy_eq]
    have hle := hshape hy_int hx hy.2.le
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hle hSy_pos.le)
  linarith

/-- **Log-concavity of the truncated lower mean in rank-hazard coordinates** under
`HasConvexBaselineExposure` (`main.tex`, Appendix C):
$\sqrt{M_0(u) M_0(w)} \le M_0(u \odot w)$ for all $u, w \in [0, 1]$. -/
theorem sqrt_truncatedMean_mul_le (F₀ : RegularValueDist)
    (hshape : HasConvexBaselineExposure F₀) {u w : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (truncatedMean F₀ u * truncatedMean F₀ w) ≤ truncatedMean F₀ (geomRank u w) := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp [truncatedMean_nonneg F₀ (geomRank_mem_Icc ⟨le_rfl, zero_le_one⟩ hw)]
  rcases hw.1.eq_or_lt with rfl | hw0
  · simp [truncatedMean_nonneg F₀ (geomRank_mem_Icc hu ⟨le_rfl, zero_le_one⟩)]
  rcases hu.2.eq_or_lt with rfl | hu1
  · have hg1 : geomRank 1 w = 1 := by simp [geomRank]
    rw [hg1]
    have hle : truncatedMean F₀ w ≤ truncatedMean F₀ 1 :=
      (strictMonoOn_truncatedMean F₀).monotoneOn hw ⟨zero_le_one, le_rfl⟩ hw.2
    have hnn1 : 0 ≤ truncatedMean F₀ 1 := truncatedMean_nonneg F₀ ⟨zero_le_one, le_rfl⟩
    calc Real.sqrt (truncatedMean F₀ 1 * truncatedMean F₀ w)
        ≤ Real.sqrt (truncatedMean F₀ 1 * truncatedMean F₀ 1) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hnn1)
      _ = truncatedMean F₀ 1 := Real.sqrt_mul_self hnn1
  rcases hw.2.eq_or_lt with rfl | hw1
  · have hg1 : geomRank u 1 = 1 := by simp [geomRank]
    rw [hg1]
    have hle : truncatedMean F₀ u ≤ truncatedMean F₀ 1 :=
      (strictMonoOn_truncatedMean F₀).monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2
    have hnn1 : 0 ≤ truncatedMean F₀ 1 := truncatedMean_nonneg F₀ ⟨zero_le_one, le_rfl⟩
    calc Real.sqrt (truncatedMean F₀ u * truncatedMean F₀ 1)
        ≤ Real.sqrt (truncatedMean F₀ 1 * truncatedMean F₀ 1) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle hnn1)
      _ = truncatedMean F₀ 1 := Real.sqrt_mul_self hnn1
  -- Interior case: u, w ∈ Ioo 0 1
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
  have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨hw0, hw1⟩
  let uOfT : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have huOfT_mem : ∀ t > (0 : ℝ), uOfT t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    exact ⟨by dsimp [uOfT]; linarith, by dsimp [uOfT]; linarith⟩
  let g : ℝ → ℝ := fun t ↦ Real.log (truncatedMean F₀ (uOfT t))
  let r : ℝ → ℝ := fun x ↦ x * F₀.survivalFn x / lowerMomentFn F₀ x
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g (r (F₀.quantileFn (uOfT t))) t := by
    intro t ht
    have hu_t := huOfT_mem t ht
    have hdu : HasDerivAt uOfT (Real.exp (-t)) t :=
      ((hasDerivAt_neg t).exp.const_sub 1).congr_deriv (by ring)
    have hdm := (hasDerivAt_truncatedMean F₀ hu_t).comp t hdu
    have hpos := truncatedMean_pos_of_pos F₀ hu_t.1 hu_t.2.le
    have hdlog := hdm.log hpos.ne'
    dsimp only [Function.comp_apply] at hdlog
    have hval : F₀.quantileFn (uOfT t) * Real.exp (-t) / truncatedMean F₀ (uOfT t) =
        r (F₀.quantileFn (uOfT t)) := by
      have hSu : F₀.survivalFn (F₀.quantileFn (uOfT t)) = Real.exp (-t) := by
        rw [RegularValueDist.survivalFn, survival, ← RegularValueDist.cdfFn,
          F₀.cdfFn_quantileFn ⟨hu_t.1.le, hu_t.2⟩]
        dsimp [uOfT]
        ring
      rw [truncatedMean_eq_lowerMomentFn F₀ hu_t]
      dsimp [r]
      rw [hSu]
    rwa [hval] at hdlog
  have hg_diff : DifferentiableOn ℝ g (Ioi (0 : ℝ)) :=
    fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
  have hg'_anti : AntitoneOn (deriv g) (Ioi (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ hle
    rw [(hg_deriv t₁ ht₁).deriv, (hg_deriv t₂ ht₂).deriv]
    have hu₁ := huOfT_mem t₁ ht₁
    have hu₂ := huOfT_mem t₂ ht₂
    have hu_le : uOfT t₁ ≤ uOfT t₂ :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hle)) 1
    have hq_le : F₀.quantileFn (uOfT t₁) ≤ F₀.quantileFn (uOfT t₂) :=
      F₀.strictMonoOn_quantileFn.monotoneOn ⟨hu₁.1.le, hu₁.2⟩ ⟨hu₂.1.le, hu₂.2⟩ hu_le
    exact antitoneOn_momentHazardRatio F₀ hshape
      (F₀.quantileFn_mem_interiorInterval hu₁)
      (F₀.quantileFn_mem_interiorInterval hu₂) hq_le
  have hint_Ioi : interior (Ioi (0 : ℝ)) = Ioi (0 : ℝ) := isOpen_Ioi.interior_eq
  have hg_conc : ConcaveOn ℝ (Ioi (0 : ℝ)) g :=
    (by rwa [hint_Ioi] : AntitoneOn (deriv g) (interior (Ioi (0 : ℝ)))).concaveOn_of_deriv
      (convex_Ioi 0) hg_diff.continuousOn (by rwa [hint_Ioi])
  let t₁ := -Real.log (1 - u)
  let t₂ := -Real.log (1 - w)
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  have h1w_pos : 0 < 1 - w := sub_pos.mpr hw1
  have ht₁ : t₁ ∈ Ioi (0 : ℝ) :=
    mem_Ioi.mpr (neg_pos.mpr (Real.log_neg h1u_pos (by linarith)))
  have ht₂ : t₂ ∈ Ioi (0 : ℝ) :=
    mem_Ioi.mpr (neg_pos.mpr (Real.log_neg h1w_pos (by linarith)))
  have hmid := hg_conc.2 ht₁ ht₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have huOfT_t₁ : uOfT t₁ = u := by
    dsimp [uOfT, t₁]
    rw [neg_neg, Real.exp_log h1u_pos]
    ring
  have huOfT_t₂ : uOfT t₂ = w := by
    dsimp [uOfT, t₂]
    rw [neg_neg, Real.exp_log h1w_pos]
    ring
  have huOfT_mid : uOfT (1 / 2 * t₁ + 1 / 2 * t₂) = geomRank u w := by
    dsimp [uOfT, geomRank, t₁, t₂]
    congr 1
    have hlog_prod : -(1 / 2 * -Real.log (1 - u) + 1 / 2 * -Real.log (1 - w)) =
        Real.log ((1 - u) * (1 - w)) * (1 / 2) := by
      rw [Real.log_mul h1u_pos.ne' h1w_pos.ne']
      ring
    rw [hlog_prod, ← Real.rpow_def_of_pos (mul_pos h1u_pos h1w_pos),
      Real.sqrt_eq_rpow]
  have hMu_pos : 0 < truncatedMean F₀ u := truncatedMean_pos_of_pos F₀ hu0 hu1.le
  have hMw_pos : 0 < truncatedMean F₀ w := truncatedMean_pos_of_pos F₀ hw0 hw1.le
  have hMg_pos : 0 < truncatedMean F₀ (geomRank u w) := by
    have hg_mem := geomRank_mem_Ioo hu_Ioo hw_Ioo
    exact truncatedMean_pos_of_pos F₀ hg_mem.1 hg_mem.2.le
  dsimp only [g] at hmid
  rw [huOfT_t₁, huOfT_t₂, huOfT_mid] at hmid
  have hlhs_log : 1 / 2 * Real.log (truncatedMean F₀ u) + 1 / 2 * Real.log (truncatedMean F₀ w) =
      Real.log (Real.sqrt (truncatedMean F₀ u * truncatedMean F₀ w)) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (mul_pos hMu_pos hMw_pos),
      Real.log_mul hMu_pos.ne' hMw_pos.ne']
    ring
  rw [hlhs_log] at hmid
  exact (Real.log_le_log_iff (Real.sqrt_pos.mpr (mul_pos hMu_pos hMw_pos)) hMg_pos).mp hmid

/-! ## 2. Abstract Rank-Matching Harmonic Bound and Exposure Ordering -/

/-- Abstract rank-matching hypotheses for an asymmetric equilibrium pair `(b₁, b₂)` with matched
rank bijection `v_k : [u₀, 1] → [v₀, 1]` (`main.tex`, Appendices A & C). -/
structure IsRankMatchedPair (F₁ F₂ : RegularValueDist) (u₀ v₀ : ℝ)
    (v_k b₁ b₂ : ℝ → ℝ) : Prop where
  /-- Party 1's lowest escalating rank lies in `[0, 1)`. -/
  u₀_mem : u₀ ∈ Ico (0 : ℝ) 1
  /-- Party 2's lowest escalating rank lies in `[0, 1)`. -/
  v₀_mem : v₀ ∈ Ico (0 : ℝ) 1
  /-- At most one party has a mass of immediate concessions (`u₀ * v₀ = 0`). -/
  mul_lowest_eq_zero : u₀ * v₀ = 0
  /-- Continuity of the matched-rank map on `[u₀, 1]`. -/
  continuousOn_match : ContinuousOn v_k (Icc u₀ 1)
  /-- Strict monotonicity of the matched-rank map on `[u₀, 1]`. -/
  strictMonoOn_match : StrictMonoOn v_k (Icc u₀ 1)
  /-- Lower endpoint matching `v_k u₀ = v₀`. -/
  match_lowest : v_k u₀ = v₀
  /-- Upper endpoint matching `v_k 1 = 1`. -/
  match_one : v_k 1 = 1
  /-- Interior rank-matching ODE on `(u₀, 1)`. -/
  hasDerivAt_match : ∀ u ∈ Ioo u₀ 1,
    HasDerivAt v_k (F₂.quantileFn (v_k u) * (1 - v_k u) / (F₁.quantileFn u * (1 - u))) u
  /-- Party 1's exposure vanishes on `[0, u₀]`. -/
  b₁_eq_zero : ∀ u ∈ Icc 0 u₀, b₁ u = 0
  /-- Party 2's exposure vanishes on `[0, v₀]`. -/
  b₂_eq_zero : ∀ w ∈ Icc 0 v₀, b₂ w = 0
  /-- Continuity of party 1's rank exposure on `[0, 1)`. -/
  continuousOn_b₁ : ContinuousOn b₁ (Ico 0 1)
  /-- Continuity of party 2's rank exposure on `[0, 1)`. -/
  continuousOn_b₂ : ContinuousOn b₂ (Ico 0 1)
  /-- Strict monotonicity of party 1's rank exposure on `[u₀, 1)`. -/
  strictMonoOn_b₁ : StrictMonoOn b₁ (Ico u₀ 1)
  /-- Strict monotonicity of party 2's rank exposure on `[v₀, 1)`. -/
  strictMonoOn_b₂ : StrictMonoOn b₂ (Ico v₀ 1)
  /-- Matched interior ranks share planned exposure and satisfy `b₁'(u) = Q₂(v_k(u)) / (1 - u)`. -/
  match_exposure_and_deriv : ∀ u ∈ Ioo u₀ 1,
    b₁ u = b₂ (v_k u) ∧ HasDerivAt b₁ (F₂.quantileFn (v_k u) / (1 - u)) u

/-- Clamps an interior rank-matching map `v : (u₀, 1) → (v₀, 1)` to `[u₀, 1]` by sending
`(-∞, u₀]` to `v₀` and `[1, ∞)` to `1`. -/
def clampedRankMatch (u₀ v₀ : ℝ) (v : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ u₀ then v₀ else if 1 ≤ u then 1 else v u

/-- Constructs `IsRankMatchedPair` from an interior rank-matching map `v` on `(u₀, 1)` with
one-sided endpoint limits `v(u₀⁺) = v₀` and `v(1⁻) = 1`. -/
theorem isRankMatchedPair_clamped_of_Ioo {F₁ F₂ : RegularValueDist} {u₀ v₀ : ℝ}
    {v b₁ b₂ : ℝ → ℝ}
    (hu₀ : u₀ ∈ Ico (0 : ℝ) 1) (hv₀ : v₀ ∈ Ico (0 : ℝ) 1) (hmul : u₀ * v₀ = 0)
    (hv_mem : ∀ u ∈ Ioo u₀ 1, v u ∈ Ioo v₀ 1)
    (hv_left : Tendsto v (𝓝[>] u₀) (𝓝 v₀)) (hv_right : Tendsto v (𝓝[<] 1) (𝓝 1))
    (hv_deriv : ∀ u ∈ Ioo u₀ 1,
      HasDerivAt v (F₂.quantileFn (v u) * (1 - v u) / (F₁.quantileFn u * (1 - u))) u)
    (hb₁_zero : ∀ u ∈ Icc 0 u₀, b₁ u = 0) (hb₂_zero : ∀ w ∈ Icc 0 v₀, b₂ w = 0)
    (hb₁_cont : ContinuousOn b₁ (Ico 0 1)) (hb₂_cont : ContinuousOn b₂ (Ico 0 1))
    (hb₁_mono : StrictMonoOn b₁ (Ico u₀ 1)) (hb₂_mono : StrictMonoOn b₂ (Ico v₀ 1))
    (hmatch : ∀ u ∈ Ioo u₀ 1,
      b₁ u = b₂ (v u) ∧ HasDerivAt b₁ (F₂.quantileFn (v u) / (1 - u)) u) :
    IsRankMatchedPair F₁ F₂ u₀ v₀ (clampedRankMatch u₀ v₀ v) b₁ b₂ := by
  let vc := clampedRankMatch u₀ v₀ v
  have hvc_u₀ : vc u₀ = v₀ := by simp [vc, clampedRankMatch]
  have hvc_1 : vc 1 = 1 := by simp [vc, clampedRankMatch, not_le_of_gt hu₀.2]
  have hvc_eq : ∀ u ∈ Ioo u₀ 1, vc u = v u := fun u hu ↦ by
    simp [vc, clampedRankMatch, not_le_of_gt hu.1, not_le_of_gt hu.2]
  have hv_cont_Ioo : ContinuousOn v (Ioo u₀ 1) :=
    fun u hu ↦ (hv_deriv u hu).continuousAt.continuousWithinAt
  have hv_mono_Ioo : StrictMonoOn v (Ioo u₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo u₀ 1) hv_cont_Ioo fun u hu ↦ ?_
    rw [isOpen_Ioo.interior_eq] at hu
    rw [(hv_deriv u hu).deriv]
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans_lt hu.1, hu.2⟩
    have hvu_Ioo : v u ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.1.trans_lt (hv_mem u hu).1, (hv_mem u hu).2⟩
    have hq₁_pos : 0 < F₁.quantileFn u :=
      F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu_Ioo).1
    have hq₂_pos : 0 < F₂.quantileFn (v u) :=
      F₂.θMin_nonneg.trans_lt (F₂.quantileFn_mem_interiorInterval hvu_Ioo).1
    exact div_pos (mul_pos hq₂_pos (sub_pos.mpr hvu_Ioo.2))
      (mul_pos hq₁_pos (sub_pos.mpr hu_Ioo.2))
  have hvc_deriv : ∀ u ∈ Ioo u₀ 1,
      HasDerivAt vc (F₂.quantileFn (vc u) * (1 - vc u) / (F₁.quantileFn u * (1 - u))) u := by
    intro u hu
    rw [hvc_eq u hu]
    refine (hv_deriv u hu).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw using hvc_eq w hw
  have hvc_cont : ContinuousOn vc (Icc u₀ 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu_gt
    · rw [ContinuousWithinAt, hvc_u₀, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hv_left ε hε
      refine ⟨min δ (1 - u₀), lt_min hδ (sub_pos.mpr hu₀.2), fun w hw hdist ↦ ?_⟩
      rcases hw.1.eq_or_lt with rfl | hw_gt
      · simpa [hvc_u₀] using hε
      · have hw_lt1 : w < 1 := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_gt)] at hdist
          linarith [lt_of_lt_of_le hdist (min_le_right δ (1 - u₀))]
        rw [hvc_eq w ⟨hw_gt, hw_lt1⟩]
        exact hball hw_gt (lt_of_lt_of_le hdist (min_le_left δ (1 - u₀)))
    rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [ContinuousWithinAt, hvc_1]
      rw [Metric.tendsto_nhdsWithin_nhds] at hv_right ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hv_right ε hε
      refine ⟨min δ (1 - u₀), lt_min hδ (sub_pos.mpr hu₀.2), fun w hw hdist ↦ ?_⟩
      rcases hw.2.eq_or_lt with rfl | hw_lt
      · simpa [hvc_1] using hε
      · have hw_gt : u₀ < w := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hw_lt)] at hdist
          linarith [lt_of_lt_of_le hdist (min_le_right δ (1 - u₀))]
        rw [hvc_eq w ⟨hw_gt, hw_lt⟩]
        exact hball hw_lt (lt_of_lt_of_le hdist (min_le_left δ (1 - u₀)))
    · have hu_Ioo : u ∈ Ioo u₀ 1 := ⟨hu_gt, hu_lt⟩
      exact (hvc_deriv u hu_Ioo).continuousAt.continuousWithinAt
  have hvc_mono : StrictMonoOn vc (Icc u₀ 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    rcases hu₁.1.eq_or_lt with rfl | hu₁_gt
    · rw [hvc_u₀]
      rcases hu₂.2.eq_or_lt with rfl | hu₂_lt
      · rw [hvc_1]; exact hv₀.2
      · rw [hvc_eq u₂ ⟨hlt, hu₂_lt⟩]; exact (hv_mem u₂ ⟨hlt, hu₂_lt⟩).1
    · rcases hu₂.2.eq_or_lt with rfl | hu₂_lt
      · rw [hvc_eq u₁ ⟨hu₁_gt, hlt⟩, hvc_1]; exact (hv_mem u₁ ⟨hu₁_gt, hlt⟩).2
      · rw [hvc_eq u₁ ⟨hu₁_gt, hlt.trans hu₂_lt⟩, hvc_eq u₂ ⟨hu₁_gt.trans hlt, hu₂_lt⟩]
        exact hv_mono_Ioo ⟨hu₁_gt, hlt.trans hu₂_lt⟩ ⟨hu₁_gt.trans hlt, hu₂_lt⟩ hlt
  refine ⟨hu₀, hv₀, hmul, hvc_cont, hvc_mono, hvc_u₀, hvc_1, hvc_deriv, hb₁_zero, hb₂_zero,
    hb₁_cont, hb₂_cont, hb₁_mono, hb₂_mono, fun u hu ↦ ?_⟩
  dsimp only [vc] at hvc_eq
  rw [hvc_eq u hu]
  exact hmatch u hu

private def unitSqMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))

private instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private instance : IsProbabilityMeasure unitSqMeasure :=
  Measure.prod.instIsProbabilityMeasure _ _

private theorem integrable_and_integral_min_unitSq {g : ℝ → ℝ} (hg : Measurable g)
    (hg_int : IntegrableOn (fun u ↦ (1 - u) * g u) (Ioo (0 : ℝ) 1) volume) :
    Integrable (fun p : ℝ × ℝ ↦ g (min p.1 p.2)) unitSqMeasure ∧
      (∫ p : ℝ × ℝ, g (min p.1 p.2) ∂unitSqMeasure) =
        2 * ∫ u in (0 : ℝ)..1, (1 - u) * g u := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) 1)
  let S₁ : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let S₂ : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  let f₁ : ℝ × ℝ → ℝ := S₁.indicator (fun p ↦ g p.1)
  let f₂ : ℝ × ℝ → ℝ := S₂.indicator (fun p ↦ g p.2)
  have hf₁_meas : Measurable f₁ := (hg.comp measurable_fst).indicator hS₁
  have hf₂_meas : Measurable f₂ := (hg.comp measurable_snd).indicator hS₂
  have hdecomp : (fun p : ℝ × ℝ ↦ g (min p.1 p.2)) = fun p ↦ f₁ p + f₂ p := by
    ext p
    by_cases hle : p.1 ≤ p.2
    · rw [min_eq_left hle]; simp [f₁, f₂, S₁, S₂, hle, not_lt.mpr hle]
    · have hlt : p.2 < p.1 := lt_of_not_ge hle
      rw [min_eq_right hlt.le]; simp [f₁, f₂, S₁, S₂, hle, hlt]
  have hIci_meas : ∀ u ∈ Ioo (0 : ℝ) 1, μ₁ (Ici u) = ENNReal.ofReal (1 - u) := by
    intro u hu
    rw [Measure.restrict_apply measurableSet_Ici]
    have hinter : Ici u ∩ Ioo (0 : ℝ) 1 = Ico u 1 := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu.1.trans_le h.1, h.2⟩⟩
    rw [hinter, Real.volume_Ico]
  have hIoi_meas : ∀ u ∈ Ioo (0 : ℝ) 1, μ₁ (Ioi u) = ENNReal.ofReal (1 - u) := by
    intro u hu
    rw [Measure.restrict_apply measurableSet_Ioi]
    have hinter : Ioi u ∩ Ioo (0 : ℝ) 1 = Ioo u 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu.1.trans h.1, h.2⟩⟩
    rw [hinter, Real.volume_Ioo]
  have hf₁_int : Integrable f₁ unitSqMeasure := by
    refine ⟨hf₁_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, unitSqMeasure, lintegral_prod _ hf₁_meas.enorm.aemeasurable]
    have hae : (fun u₁ ↦ ∫⁻ u₂, ‖f₁ (u₁, u₂)‖ₑ ∂μ₁) =ᵐ[μ₁] fun u₁ ↦ ‖(1 - u₁) * g u₁‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
      have hind : (fun u₂ ↦ ‖f₁ (u₁, u₂)‖ₑ) =
          (Ici u₁).indicator (fun _ ↦ ENNReal.ofReal |g u₁|) := by
        ext u₂; by_cases h : u₁ ≤ u₂ <;> simp [f₁, S₁, h, Real.enorm_eq_ofReal_abs]
      rw [hind, lintegral_indicator_const measurableSet_Ici, hIci_meas u₁ hu₁,
        ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, Real.enorm_eq_ofReal_abs, abs_mul,
        abs_of_pos (sub_pos.mpr hu₁.2)]
    rw [lintegral_congr_ae hae]
    exact hg_int.2
  have hf₂_int : Integrable f₂ unitSqMeasure := by
    refine ⟨hf₂_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, unitSqMeasure,
      lintegral_prod_symm _ hf₂_meas.enorm.aemeasurable]
    have hae : (fun u₂ ↦ ∫⁻ u₁, ‖f₂ (u₁, u₂)‖ₑ ∂μ₁) =ᵐ[μ₁] fun u₂ ↦ ‖(1 - u₂) * g u₂‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₂ hu₂
      have hind : (fun u₁ ↦ ‖f₂ (u₁, u₂)‖ₑ) =
          (Ioi u₂).indicator (fun _ ↦ ENNReal.ofReal |g u₂|) := by
        ext u₁; by_cases h : u₂ < u₁ <;> simp [f₂, S₂, h, Real.enorm_eq_ofReal_abs]
      rw [hind, lintegral_indicator_const measurableSet_Ioi, hIoi_meas u₂ hu₂,
        ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, Real.enorm_eq_ofReal_abs, abs_mul,
        abs_of_pos (sub_pos.mpr hu₂.2)]
    rw [lintegral_congr_ae hae]
    exact hg_int.2
  have hf₁_val : ∫ p, f₁ p ∂unitSqMeasure = ∫ u in (0 : ℝ)..1, (1 - u) * g u := by
    rw [unitSqMeasure, integral_prod _ hf₁_int]
    have hae : (fun u₁ ↦ ∫ u₂, f₁ (u₁, u₂) ∂μ₁) =ᵐ[μ₁] fun u₁ ↦ (1 - u₁) * g u₁ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
      have hind : (fun u₂ ↦ f₁ (u₁, u₂)) = (Ici u₁).indicator (fun _ ↦ g u₁) := by
        ext u₂; by_cases h : u₁ ≤ u₂ <;> simp [f₁, S₁, h]
      rw [hind, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, measureReal_def,
        hIci_meas u₁ hu₁, ENNReal.toReal_ofReal (sub_nonneg.mpr hu₁.2.le)]
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hf₂_val : ∫ p, f₂ p ∂unitSqMeasure = ∫ u in (0 : ℝ)..1, (1 - u) * g u := by
    rw [unitSqMeasure, integral_prod_symm _ hf₂_int]
    have hae : (fun u₂ ↦ ∫ u₁, f₂ (u₁, u₂) ∂μ₁) =ᵐ[μ₁] fun u₂ ↦ (1 - u₂) * g u₂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₂ hu₂
      have hind : (fun u₁ ↦ f₂ (u₁, u₂)) = (Ioi u₂).indicator (fun _ ↦ g u₂) := by
        ext u₁; by_cases h : u₂ < u₁ <;> simp [f₂, S₂, h]
      rw [hind, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, measureReal_def,
        hIoi_meas u₂ hu₂, ENNReal.toReal_ofReal (sub_nonneg.mpr hu₂.2.le)]
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  refine ⟨hdecomp ▸ hf₁_int.add hf₂_int, ?_⟩
  rw [hdecomp, integral_add hf₁_int hf₂_int, hf₁_val, hf₂_val, two_mul]

private theorem ae_mem_unitSq :
    ∀ᵐ p ∂unitSqMeasure, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply_self, Real.volume_Ioo]; norm_num
  have hp : unitSqMeasure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [unitSqMeasure, Measure.prod_prod, h1, mul_one]
  rw [ae_iff]
  change unitSqMeasure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ = 0
  rw [measure_compl (measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _),
    measure_univ, hp, tsub_self]

/-- Core harmonic-quantile construction for any `IsRankMatchedPair`: produces a measurable,
nonnegative, `(0, 1)`-integrable effective quantile function `ν` such that
1. `∫_0^{\bar w(u)} ν(s)\,ds ≤ \sqrt{M_{F₁}(u) M_{F₂}(v_k(u))}` for all `u ∈ [u₀, 1)` (and `= 0`
   on `[0, w₀]` where `w₀ = geomRank u₀ v₀`),
2. `v_k` maps `[u₀, 1]` bijectively onto `[v₀, 1]` and `wBar u = geomRank u (v_k u)` maps
   `[u₀, 1]` bijectively onto `[w₀, 1]`,
3. `(min (b₁ p.1) (b₂ p.2))` under `Unif(0, 1) × Unif(0, 1)` has the exact same distribution as
   `quantileExposure ν (min q.1 q.2)`. -/
private theorem exists_harmonicQuantile_of_rankMatched
    {F₁ F₂ : RegularValueDist} {u₀ v₀ : ℝ} {v_k b₁ b₂ : ℝ → ℝ}
    (hm : IsRankMatchedPair F₁ F₂ u₀ v₀ v_k b₁ b₂) :
    ∃ ν : ℝ → ℝ,
      Measurable ν ∧
      (∀ w ∈ Ioo (0 : ℝ) 1, 0 ≤ ν w) ∧
      IntegrableOn ν (Ioo (0 : ℝ) 1) volume ∧
      (∀ w ∈ Icc (0 : ℝ) (geomRank u₀ v₀), ∫ s in (0 : ℝ)..w, ν s = 0) ∧
      (∀ u ∈ Ico u₀ 1,
        ∫ s in (0 : ℝ)..geomRank u (v_k u), ν s ≤
          Real.sqrt (truncatedMean F₁ u * truncatedMean F₂ (v_k u))) ∧
      (∀ w ∈ Ioo (geomRank u₀ v₀) 1,
        ∃ u ∈ Ioo u₀ 1, geomRank u (v_k u) = w) ∧
      (∀ Φ : ℝ → ℝ, Measurable Φ →
        IntegrableOn (fun w ↦ (1 - w) * Φ (quantileExposure ν w)) (Ioo (0 : ℝ) 1) volume →
          Integrable (fun p : ℝ × ℝ ↦ Φ (min (b₁ p.1) (b₂ p.2))) unitSqMeasure ∧
            ∫ p : ℝ × ℝ, Φ (min (b₁ p.1) (b₂ p.2)) ∂unitSqMeasure =
              2 * ∫ w in (0 : ℝ)..1, (1 - w) * Φ (quantileExposure ν w)) ∧
      (∫ s in (0 : ℝ)..1, (1 - s) * ν s =
        ∫ u in Ioo u₀ 1, (1 - v_k u) * F₂.quantileFn (v_k u)) ∧
      IntegrableOn (fun u ↦ (1 - v_k u) * F₂.quantileFn (v_k u)) (Ioo u₀ 1) volume := by
  classical
  let w₀ := geomRank u₀ v₀
  have hu₀_Icc : u₀ ∈ Icc (0 : ℝ) 1 := ⟨hm.u₀_mem.1, hm.u₀_mem.2.le⟩
  have hv₀_Icc : v₀ ∈ Icc (0 : ℝ) 1 := ⟨hm.v₀_mem.1, hm.v₀_mem.2.le⟩
  have hw₀_mem : w₀ ∈ Ico (0 : ℝ) 1 := by
    refine ⟨(geomRank_mem_Icc hu₀_Icc hv₀_Icc).1, ?_⟩
    have hpos : 0 < Real.sqrt ((1 - u₀) * (1 - v₀)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hm.u₀_mem.2) (sub_pos.mpr hm.v₀_mem.2))
    dsimp [w₀, geomRank]
    linarith
  have hvk_maps : MapsTo v_k (Icc u₀ 1) (Icc v₀ 1) := fun u hu ↦ by
    rw [← hm.match_lowest, ← hm.match_one]
    exact ⟨hm.strictMonoOn_match.monotoneOn ⟨le_rfl, hm.u₀_mem.2.le⟩ hu hu.1,
      hm.strictMonoOn_match.monotoneOn hu ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
  have hvk_Ioo : ∀ u ∈ Ioo u₀ 1, v_k u ∈ Ioo v₀ 1 := fun u hu ↦ by
    rw [← hm.match_lowest, ← hm.match_one]
    exact ⟨hm.strictMonoOn_match ⟨le_rfl, hm.u₀_mem.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1,
      hm.strictMonoOn_match ⟨hu.1.le, hu.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
  let wBar : ℝ → ℝ := fun u ↦ geomRank u (v_k u)
  have hwBar_u₀ : wBar u₀ = w₀ := by simp [wBar, w₀, hm.match_lowest]
  have hwBar_1 : wBar 1 = 1 := by simp [wBar, geomRank, hm.match_one]
  have hwBar_cont : ContinuousOn wBar (Icc u₀ 1) :=
    continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).mul
        (continuousOn_const.sub hm.continuousOn_match)))
  have hwBar_mono : StrictMonoOn wBar (Icc u₀ 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁_lt1 : u₁ < 1 := hlt.trans_le hu₂.2
    have hv_lt : v_k u₁ < v_k u₂ := hm.strictMonoOn_match hu₁ hu₂ hlt
    have hv₂_le1 : v_k u₂ ≤ 1 := (hvk_maps hu₂).2
    have h1u₁ : 0 < 1 - u₁ := sub_pos.mpr hu₁_lt1
    have h1u₂ : 0 ≤ 1 - u₂ := sub_nonneg.mpr hu₂.2
    have h1v₂ : 0 ≤ 1 - v_k u₂ := sub_nonneg.mpr hv₂_le1
    have hprod_lt : (1 - u₂) * (1 - v_k u₂) < (1 - u₁) * (1 - v_k u₁) :=
      calc (1 - u₂) * (1 - v_k u₂)
          ≤ (1 - u₁) * (1 - v_k u₂) := mul_le_mul_of_nonneg_right (by linarith) h1v₂
        _ < (1 - u₁) * (1 - v_k u₁) := mul_lt_mul_of_pos_left (by linarith) h1u₁
    have hsqrt_lt := Real.sqrt_lt_sqrt (mul_nonneg h1u₂ h1v₂) hprod_lt
    dsimp [wBar, geomRank]
    linarith
  have hwBar_maps : MapsTo wBar (Icc u₀ 1) (Icc w₀ 1) := fun u hu ↦ by
    rw [← hwBar_u₀, ← hwBar_1]
    exact ⟨hwBar_mono.monotoneOn ⟨le_rfl, hm.u₀_mem.2.le⟩ hu hu.1,
      hwBar_mono.monotoneOn hu ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
  have hwBar_surj : ∀ w ∈ Icc w₀ 1, ∃ u ∈ Icc u₀ 1, wBar u = w := by
    intro w hw
    have hivt := intermediate_value_Icc hm.u₀_mem.2.le hwBar_cont
    rw [hwBar_u₀, hwBar_1] at hivt
    obtain ⟨u, hu, hwu⟩ := hivt hw
    exact ⟨u, hu, hwu⟩
  let eW : Icc u₀ 1 ≃o Icc w₀ 1 :=
    { toFun := fun u ↦ ⟨wBar u.1, hwBar_maps u.2⟩
      invFun := fun w ↦ ⟨Classical.choose (hwBar_surj w.1 w.2),
        (Classical.choose_spec (hwBar_surj w.1 w.2)).1⟩
      left_inv := fun u ↦ Subtype.ext (hwBar_mono.injOn
        (Classical.choose_spec (hwBar_surj (wBar u.1) (hwBar_maps u.2))).1 u.2
        (Classical.choose_spec (hwBar_surj (wBar u.1) (hwBar_maps u.2))).2)
      right_inv := fun w ↦ Subtype.ext (Classical.choose_spec (hwBar_surj w.1 w.2)).2
      map_rel_iff' := fun {x y} ↦ hwBar_mono.le_iff_le x.2 y.2 }
  let uOfW : ℝ → ℝ := fun w ↦ if hw : w ∈ Icc w₀ 1 then (eW.symm ⟨w, hw⟩).1 else u₀
  have huOfW_left : ∀ u ∈ Icc u₀ 1, uOfW (wBar u) = u := fun u hu ↦ by
    have hmem : wBar u ∈ Icc w₀ 1 := hwBar_maps hu
    simp only [uOfW, dif_pos hmem]
    exact congrArg Subtype.val (eW.left_inv ⟨u, hu⟩)
  have huOfW_right : ∀ w ∈ Icc w₀ 1, wBar (uOfW w) = w := fun w hw ↦ by
    simp only [uOfW, dif_pos hw]
    exact congrArg Subtype.val (eW.right_inv ⟨w, hw⟩)
  have huOfW_cont : ContinuousOn uOfW (Icc w₀ 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc w₀ 1).domRestrict uOfW = fun w : Icc w₀ 1 ↦ (eW.symm w).1 := by
      ext w; exact dif_pos w.2
    rw [heq]
    exact continuous_subtype_val.comp eW.symm.continuous
  have huOfW_mono : StrictMonoOn uOfW (Icc w₀ 1) := by
    intro w₁ hw₁ w₂ hw₂ hlt
    simp only [uOfW, dif_pos hw₁, dif_pos hw₂]
    exact eW.symm.strictMono hlt
  have huOfW_Ioo : ∀ w ∈ Ioo w₀ 1, uOfW w ∈ Ioo u₀ 1 := fun w hw ↦ by
    have hw_Icc : w ∈ Icc w₀ 1 := ⟨hw.1.le, hw.2.le⟩
    have h1 : uOfW w₀ = u₀ := by rw [← hwBar_u₀]; exact huOfW_left u₀ ⟨le_rfl, hm.u₀_mem.2.le⟩
    have h2 : uOfW 1 = 1 := by
      conv_lhs => rw [← hwBar_1]
      exact huOfW_left 1 ⟨hm.u₀_mem.2.le, le_rfl⟩
    rw [← h1, ← h2]
    exact ⟨huOfW_mono ⟨le_rfl, hw₀_mem.2.le⟩ hw_Icc hw.1,
      huOfW_mono hw_Icc ⟨hw₀_mem.2.le, le_rfl⟩ hw.2⟩
  -- Derivative of wBar on Ioo u₀ 1
  let wBarDeriv : ℝ → ℝ := fun u ↦
    (1 - wBar u) * (F₁.quantileFn u + F₂.quantileFn (v_k u)) / (2 * F₁.quantileFn u * (1 - u))
  have hwBar_deriv : ∀ u ∈ Ioo u₀ 1, HasDerivAt wBar (wBarDeriv u) u := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu.1, hu.2⟩
    have hv_Ioo : v_k u ∈ Ioo (0 : ℝ) 1 :=
      ⟨hm.v₀_mem.1.trans_lt (hvk_Ioo u hu).1, (hvk_Ioo u hu).2⟩
    have h1u : 0 < 1 - u := sub_pos.mpr hu_Ioo.2
    have h1v : 0 < 1 - v_k u := sub_pos.mpr hv_Ioo.2
    have hq₁ : 0 < F₁.quantileFn u :=
      F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu_Ioo).1
    have hd1 : HasDerivAt (fun r ↦ 1 - r) (-1) u := (hasDerivAt_id' u).const_sub 1
    have hd2 : HasDerivAt (fun r ↦ 1 - v_k r)
        (-(F₂.quantileFn (v_k u) * (1 - v_k u) / (F₁.quantileFn u * (1 - u)))) u :=
      ((hm.hasDerivAt_match u hu).const_sub 1).congr_deriv (by ring)
    have hd_prod : HasDerivAt (fun r ↦ (1 - r) * (1 - v_k r))
        ((-1) * (1 - v_k u) +
          (1 - u) * -(F₂.quantileFn (v_k u) * (1 - v_k u) / (F₁.quantileFn u * (1 - u)))) u :=
      hd1.mul hd2
    have hprod_pos : 0 < (1 - u) * (1 - v_k u) := mul_pos h1u h1v
    have hd_sqrt := (hd_prod.sqrt hprod_pos.ne').const_sub 1
    refine hd_sqrt.congr_deriv ?_
    let S := Real.sqrt ((1 - u) * (1 - v_k u))
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hprod_pos
    have hS_sq : S ^ 2 = (1 - u) * (1 - v_k u) := Real.sq_sqrt hprod_pos.le
    have h1w : 1 - wBar u = S := by dsimp [wBar, geomRank, S]; ring
    dsimp only [wBarDeriv]
    rw [h1w]
    change -(((-1) * (1 - v_k u) +
        (1 - u) * -(F₂.quantileFn (v_k u) * (1 - v_k u) / (F₁.quantileFn u * (1 - u)))) /
        (2 * S)) =
      S * (F₁.quantileFn u + F₂.quantileFn (v_k u)) / (2 * F₁.quantileFn u * (1 - u))
    have hne1 : 2 * S ≠ 0 := (mul_pos zero_lt_two hS_pos).ne'
    have hne2 : 2 * F₁.quantileFn u * (1 - u) ≠ 0 :=
      (mul_pos (mul_pos zero_lt_two hq₁) h1u).ne'
    have hne3 : F₁.quantileFn u * (1 - u) ≠ 0 := (mul_pos hq₁ h1u).ne'
    rw [← neg_div, div_eq_div_iff hne1 hne2]
    calc -((-1) * (1 - v_k u) +
            (1 - u) * -(F₂.quantileFn (v_k u) * (1 - v_k u) / (F₁.quantileFn u * (1 - u)))) *
            (2 * F₁.quantileFn u * (1 - u))
        = 2 * ((1 - u) * (1 - v_k u)) * (F₁.quantileFn u + F₂.quantileFn (v_k u)) := by
            field_simp [hne3]; ring
      _ = 2 * S ^ 2 * (F₁.quantileFn u + F₂.quantileFn (v_k u)) := by rw [hS_sq]
      _ = S * (F₁.quantileFn u + F₂.quantileFn (v_k u)) * (2 * S) := by ring
  -- Harmonic effective quantile function ν
  let rawNu : ℝ → ℝ := fun w ↦
    2 * F₁.quantileFn (uOfW w) * F₂.quantileFn (v_k (uOfW w)) /
      (F₁.quantileFn (uOfW w) + F₂.quantileFn (v_k (uOfW w)))
  let ν : ℝ → ℝ := (Ioo w₀ 1).piecewise rawNu (fun _ ↦ 0)
  have hraw_cont : ContinuousOn rawNu (Ioo w₀ 1) := by
    have hc_u : ContinuousOn uOfW (Ioo w₀ 1) := huOfW_cont.mono Ioo_subset_Icc_self
    have hc_v : ContinuousOn (fun w ↦ v_k (uOfW w)) (Ioo w₀ 1) :=
      hm.continuousOn_match.comp hc_u fun w hw ↦
        ⟨(huOfW_Ioo w hw).1.le, (huOfW_Ioo w hw).2.le⟩
    have hc_q₁ : ContinuousOn (fun w ↦ F₁.quantileFn (uOfW w)) (Ioo w₀ 1) :=
      F₁.continuousOn_quantileFn.comp hc_u fun w hw ↦
        ⟨hm.u₀_mem.1.trans (huOfW_Ioo w hw).1.le, (huOfW_Ioo w hw).2⟩
    have hc_q₂ : ContinuousOn (fun w ↦ F₂.quantileFn (v_k (uOfW w))) (Ioo w₀ 1) :=
      F₂.continuousOn_quantileFn.comp hc_v fun w hw ↦
        ⟨hm.v₀_mem.1.trans (hvk_Ioo _ (huOfW_Ioo w hw)).1.le, (hvk_Ioo _ (huOfW_Ioo w hw)).2⟩
    refine (((continuousOn_const.mul hc_q₁).mul hc_q₂).div (hc_q₁.add hc_q₂) fun w hw ↦ ?_)
    have hu := huOfW_Ioo w hw
    have hu_Ioo : uOfW w ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu.1, hu.2⟩
    have hv_Ioo : v_k (uOfW w) ∈ Ioo (0 : ℝ) 1 :=
      ⟨hm.v₀_mem.1.trans_lt (hvk_Ioo _ hu).1, (hvk_Ioo _ hu).2⟩
    exact (add_pos
      (F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu_Ioo).1)
      (F₂.θMin_nonneg.trans_lt (F₂.quantileFn_mem_interiorInterval hv_Ioo).1)).ne'
  have hν_cont_Ioo : ContinuousOn ν (Ioo w₀ 1) :=
    hraw_cont.congr fun w hw ↦ piecewise_eq_of_mem _ _ _ hw
  have hν_meas : Measurable ν :=
    hraw_cont.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hν_nn_all : ∀ w : ℝ, 0 ≤ ν w := by
    intro w
    by_cases hw : w ∈ Ioo w₀ 1
    · simp only [ν, piecewise_eq_of_mem _ _ _ hw, rawNu]
      have hu := huOfW_Ioo w hw
      have hu_Ioo : uOfW w ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu.1, hu.2⟩
      have hv_Ioo : v_k (uOfW w) ∈ Ioo (0 : ℝ) 1 :=
        ⟨hm.v₀_mem.1.trans_lt (hvk_Ioo _ hu).1, (hvk_Ioo _ hu).2⟩
      have hq₁ := F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu_Ioo).1
      have hq₂ := F₂.θMin_nonneg.trans_lt (F₂.quantileFn_mem_interiorInterval hv_Ioo).1
      positivity
    · simp [ν, piecewise_eq_of_notMem _ _ _ hw]
  -- Local boundedness of ν on [0, w₁] for every w₁ ∈ [0, 1)
  have hν_loc_bdd : ∀ w₁ ∈ Ico (0 : ℝ) 1, ∃ B ≥ 0, ∀ s ∈ Icc (0 : ℝ) w₁, ν s ≤ B := by
    intro w₁ hw₁
    by_cases hw₁_le : w₁ ≤ w₀
    · refine ⟨0, le_rfl, fun s hs ↦ ?_⟩
      have hnot : s ∉ Ioo w₀ 1 := fun hm' ↦ not_lt_of_ge (hs.2.trans hw₁_le) hm'.1
      simp [ν, piecewise_eq_of_notMem _ _ _ hnot]
    · push Not at hw₁_le
      have hw₁_Ioo : w₁ ∈ Ioo w₀ 1 := ⟨hw₁_le, hw₁.2⟩
      let u₁ := uOfW w₁
      have hu₁ : u₁ ∈ Ioo u₀ 1 := huOfW_Ioo w₁ hw₁_Ioo
      have hu₁_Ioo : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu₁.1, hu₁.2⟩
      have hq₁_u₁ : 0 < F₁.quantileFn u₁ :=
        F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu₁_Ioo).1
      refine ⟨2 * F₁.quantileFn u₁, by positivity, fun s hs ↦ ?_⟩
      by_cases hs_mem : s ∈ Ioo w₀ 1
      · simp only [ν, piecewise_eq_of_mem _ _ _ hs_mem, rawNu]
        have hu_s := huOfW_Ioo s hs_mem
        have hu_s_Ioo : uOfW s ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu_s.1, hu_s.2⟩
        have hv_s_Ioo : v_k (uOfW s) ∈ Ioo (0 : ℝ) 1 :=
          ⟨hm.v₀_mem.1.trans_lt (hvk_Ioo _ hu_s).1, (hvk_Ioo _ hu_s).2⟩
        have hq₁_s := F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu_s_Ioo).1
        have hq₂_s := F₂.θMin_nonneg.trans_lt (F₂.quantileFn_mem_interiorInterval hv_s_Ioo).1
        have hu_le : uOfW s ≤ u₁ :=
          huOfW_mono.monotoneOn ⟨hs_mem.1.le, hs_mem.2.le⟩ ⟨hw₁_le.le, hw₁.2.le⟩ hs.2
        have hq₁_le : F₁.quantileFn (uOfW s) ≤ F₁.quantileFn u₁ :=
          F₁.strictMonoOn_quantileFn.monotoneOn ⟨hu_s_Ioo.1.le, hu_s_Ioo.2⟩
            ⟨hu₁_Ioo.1.le, hu₁_Ioo.2⟩ hu_le
        calc 2 * F₁.quantileFn (uOfW s) * F₂.quantileFn (v_k (uOfW s)) /
              (F₁.quantileFn (uOfW s) + F₂.quantileFn (v_k (uOfW s)))
            ≤ 2 * F₁.quantileFn (uOfW s) *
                (F₁.quantileFn (uOfW s) + F₂.quantileFn (v_k (uOfW s))) /
                (F₁.quantileFn (uOfW s) + F₂.quantileFn (v_k (uOfW s))) := by
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              nlinarith
          _ = 2 * F₁.quantileFn (uOfW s) := mul_div_cancel_right₀ _ (by linarith)
          _ ≤ 2 * F₁.quantileFn u₁ := by linarith
      · simp [ν, piecewise_eq_of_notMem _ _ _ hs_mem, hq₁_u₁.le]
  have hν_iv : ∀ w₁ ∈ Ico (0 : ℝ) 1, IntervalIntegrable ν volume 0 w₁ ∧
      IntervalIntegrable (fun s ↦ ν s / (1 - s)) volume 0 w₁ := by
    intro w₁ hw₁
    obtain ⟨B, hB, hBs⟩ := hν_loc_bdd w₁ hw₁
    have h1w₁ : 0 < 1 - w₁ := sub_pos.mpr hw₁.2
    have hiv1 : IntervalIntegrable ν volume 0 w₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hw₁.1]
      refine (integrableOn_const (C := B)
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        hν_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (hν_nn_all s)]
      exact hBs s ⟨hs.1.le, hs.2⟩
    have hiv2 : IntervalIntegrable (fun s ↦ ν s / (1 - s)) volume 0 w₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hw₁.1]
      refine (integrableOn_const (C := B / (1 - w₁))
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        (hν_meas.div (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h1s : 0 < 1 - s := by linarith [hs.2, hw₁.2]
      rw [Real.norm_of_nonneg (div_nonneg (hν_nn_all s) h1s.le)]
      exact (div_le_div_of_nonneg_right (hBs s ⟨hs.1.le, hs.2⟩) h1s.le).trans
        (div_le_div_of_nonneg_left hB h1w₁ (by linarith [hs.2]))
    exact ⟨hiv1, hiv2⟩
  -- Vanishing on [0, w₀]
  have hν_cum_zero : ∀ w ∈ Icc (0 : ℝ) w₀, ∫ s in (0 : ℝ)..w, ν s = 0 := by
    intro w hw
    rw [intervalIntegral.integral_of_le hw.1, integral_Ioc_eq_integral_Ioo]
    have h0 : EqOn ν (fun _ ↦ 0) (Ioo 0 w) := fun s hs ↦ by
      have hnot : s ∉ Ioo w₀ 1 := fun hm' ↦ not_lt_of_ge (hs.2.le.trans hw.2) hm'.1
      exact piecewise_eq_of_notMem _ _ _ hnot
    simp [setIntegral_congr_fun measurableSet_Ioo h0]
  have hZ_zero : ∀ w ∈ Icc (0 : ℝ) w₀, quantileExposure ν w = 0 := by
    intro w hw
    rw [quantileExposure, intervalIntegral.integral_of_le hw.1, integral_Ioc_eq_integral_Ioo]
    have h0 : EqOn (fun s ↦ ν s / (1 - s)) (fun _ ↦ 0) (Ioo 0 w) := fun s hs ↦ by
      have hnot : s ∉ Ioo w₀ 1 := fun hm' ↦ not_lt_of_ge (hs.2.le.trans hw.2) hm'.1
      simp [ν, piecewise_eq_of_notMem _ _ _ hnot]
    simp [setIntegral_congr_fun measurableSet_Ioo h0]
  -- Continuity and interior derivatives of primitive and quantileExposure of ν
  have hprim_cont : ContinuousOn (fun w ↦ ∫ s in (0 : ℝ)..w, ν s) (Ico (0 : ℝ) 1) := by
    intro w hw
    let w₁ := (w + 1) / 2
    have hw_lt : w < w₁ := by dsimp [w₁]; linarith [hw.2]
    have hw₁ : w₁ ∈ Ico (0 : ℝ) 1 :=
      ⟨by dsimp [w₁]; linarith [hw.1, hw.2], by dsimp [w₁]; linarith [hw.2]⟩
    have hc₁ := intervalIntegral.continuousOn_primitive_interval' (hν_iv w₁ hw₁).1 left_mem_uIcc
    rw [uIcc_of_le hw₁.1] at hc₁
    refine (hc₁ w ⟨hw.1, hw_lt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio w₁, isOpen_Iio, hw_lt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
  have hZ_cont : ContinuousOn (quantileExposure ν) (Ico (0 : ℝ) 1) := by
    intro w hw
    let w₁ := (w + 1) / 2
    have hw_lt : w < w₁ := by dsimp [w₁]; linarith [hw.2]
    have hw₁ : w₁ ∈ Ico (0 : ℝ) 1 :=
      ⟨by dsimp [w₁]; linarith [hw.1, hw.2], by dsimp [w₁]; linarith [hw.2]⟩
    have hc₁ := intervalIntegral.continuousOn_primitive_interval' (hν_iv w₁ hw₁).2 left_mem_uIcc
    rw [uIcc_of_le hw₁.1] at hc₁
    refine (hc₁ w ⟨hw.1, hw_lt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio w₁, isOpen_Iio, hw_lt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
  have hprim_deriv : ∀ w ∈ Ioo w₀ 1, HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, ν s) (ν w) w := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw₀_mem.1.trans hw.1.le, hw.2⟩
    exact intervalIntegral.integral_hasDerivAt_right (hν_iv w hw_Ico).1
      (hν_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo w hw)
      (hν_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hw))
  have hZ_deriv : ∀ w ∈ Ioo w₀ 1, HasDerivAt (quantileExposure ν) (ν w / (1 - w)) w := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw₀_mem.1.trans hw.1.le, hw.2⟩
    have hc_div : ContinuousOn (fun s ↦ ν s / (1 - s)) (Ioo w₀ 1) :=
      hν_cont_Ioo.div (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ (sub_pos.mpr hs.2).ne'
    exact intervalIntegral.integral_hasDerivAt_right (hν_iv w hw_Ico).2
      (hc_div.stronglyMeasurableAtFilter isOpen_Ioo w hw)
      (hc_div.continuousAt (isOpen_Ioo.mem_nhds hw))
  -- Exposure identity: quantileExposure ν (wBar u) = b₁ u on [u₀, 1)
  have hZ_wBar_eq : ∀ u ∈ Ico u₀ 1, quantileExposure ν (wBar u) = b₁ u := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu_gt
    · rw [hwBar_u₀, hZ_zero w₀ ⟨hw₀_mem.1, le_rfl⟩, hm.b₁_eq_zero u₀ ⟨hm.u₀_mem.1, le_rfl⟩]
    · let D : ℝ → ℝ := fun r ↦ quantileExposure ν (wBar r) - b₁ r
      have hD_cont : ContinuousOn D (Icc u₀ u) := by
        refine (hZ_cont.comp (hwBar_cont.mono (Icc_subset_Icc_right hu.2.le)) fun r hr ↦ ?_).sub
          (hm.continuousOn_b₁.mono fun r hr ↦ ⟨hm.u₀_mem.1.trans hr.1, hr.2.trans_lt hu.2⟩)
        have hmem := hwBar_maps ⟨hr.1, hr.2.trans hu.2.le⟩
        have hlt1 : wBar r < 1 := by
          rw [← hwBar_1]
          exact hwBar_mono ⟨hr.1, hr.2.trans hu.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩
            (hr.2.trans_lt hu.2)
        exact ⟨hw₀_mem.1.trans hmem.1, hlt1⟩
      have hD_deriv : ∀ r ∈ Ioo u₀ u, HasDerivAt D 0 r := by
        intro r hr
        have hr_Ioo : r ∈ Ioo u₀ 1 := ⟨hr.1, hr.2.trans hu.2⟩
        have hw_r : wBar r ∈ Ioo w₀ 1 := by
          rw [← hwBar_u₀, ← hwBar_1]
          exact ⟨hwBar_mono ⟨le_rfl, hm.u₀_mem.2.le⟩ ⟨hr.1.le, hr_Ioo.2.le⟩ hr.1,
            hwBar_mono ⟨hr.1.le, hr_Ioo.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hr_Ioo.2⟩
        have hdZ := (hZ_deriv (wBar r) hw_r).comp r (hwBar_deriv r hr_Ioo)
        have hval : ν (wBar r) / (1 - wBar r) * wBarDeriv r =
            F₂.quantileFn (v_k r) / (1 - r) := by
          have hu_eq : uOfW (wBar r) = r := huOfW_left r ⟨hr.1.le, hr_Ioo.2.le⟩
          have hr_01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hr.1, hr_Ioo.2⟩
          have hvr_01 : v_k r ∈ Ioo (0 : ℝ) 1 :=
            ⟨hm.v₀_mem.1.trans_lt (hvk_Ioo r hr_Ioo).1, (hvk_Ioo r hr_Ioo).2⟩
          have hq₁ := F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hr_01).1
          have hq₂ := F₂.θMin_nonneg.trans_lt (F₂.quantileFn_mem_interiorInterval hvr_01).1
          have h1w : 1 - wBar r ≠ 0 := (sub_pos.mpr hw_r.2).ne'
          have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_01.2).ne'
          have hsum_ne : F₁.quantileFn r + F₂.quantileFn (v_k r) ≠ 0 := (add_pos hq₁ hq₂).ne'
          simp only [ν, piecewise_eq_of_mem _ _ _ hw_r, rawNu, hu_eq, wBarDeriv]
          field_simp [h1w, h1r, hq₁.ne', hsum_ne]
        rw [hval] at hdZ
        have hd_diff : HasDerivAt D
            (F₂.quantileFn (v_k r) / (1 - r) - F₂.quantileFn (v_k r) / (1 - r)) r :=
          hdZ.sub (hm.match_exposure_and_deriv r hr_Ioo).2
        exact hd_diff.congr_deriv (sub_self _)
      have hD_u₀ : D u₀ = 0 := by
        dsimp [D]
        rw [hwBar_u₀, hZ_zero w₀ ⟨hw₀_mem.1, le_rfl⟩, hm.b₁_eq_zero u₀ ⟨hm.u₀_mem.1, le_rfl⟩,
          sub_zero]
      have hmono : MonotoneOn D (Icc u₀ u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc u₀ u) hD_cont ?_ ?_
        · intro r hr; rw [interior_Icc] at hr
          exact (hD_deriv r hr).differentiableAt.differentiableWithinAt
        · intro r hr; rw [interior_Icc] at hr; rw [(hD_deriv r hr).deriv]
      have hanti : AntitoneOn D (Icc u₀ u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u₀ u) hD_cont ?_ ?_
        · intro r hr; rw [interior_Icc] at hr
          exact (hD_deriv r hr).differentiableAt.differentiableWithinAt
        · intro r hr; rw [interior_Icc] at hr; rw [(hD_deriv r hr).deriv]
      have hDu : D u = 0 := le_antisymm
        ((hanti ⟨le_rfl, hu_gt.le⟩ ⟨hu_gt.le, le_rfl⟩ hu_gt.le).trans_eq hD_u₀)
        (hD_u₀.symm.trans_le (hmono ⟨le_rfl, hu_gt.le⟩ ⟨hu_gt.le, le_rfl⟩ hu_gt.le))
      exact sub_eq_zero.mp hDu
  -- AM-GM cumulative bound on [u₀, 1)
  have hν_cum_le : ∀ u ∈ Ico u₀ 1,
      ∫ s in (0 : ℝ)..wBar u, ν s ≤
        Real.sqrt (truncatedMean F₁ u * truncatedMean F₂ (v_k u)) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu_gt
    · rw [hwBar_u₀, hν_cum_zero w₀ ⟨hw₀_mem.1, le_rfl⟩]
      exact Real.sqrt_nonneg _
    · have hu_Ioo : u ∈ Ioo u₀ 1 := ⟨hu_gt, hu.2⟩
      have hv_u := hvk_Ioo u hu_Ioo
      let Δ₁ := truncatedMean F₁ u - truncatedMean F₁ u₀
      let Δ₂ := truncatedMean F₂ (v_k u) - truncatedMean F₂ v₀
      have hΔ₁_pos : 0 < Δ₁ := sub_pos.mpr
        (strictMonoOn_truncatedMean F₁ hu₀_Icc ⟨hm.u₀_mem.1.trans hu_gt.le, hu.2.le⟩ hu_gt)
      have hΔ₂_pos : 0 < Δ₂ := sub_pos.mpr
        (strictMonoOn_truncatedMean F₂ hv₀_Icc ⟨hm.v₀_mem.1.trans hv_u.1.le, hv_u.2.le⟩ hv_u.1)
      let c := Real.sqrt (Δ₂ / Δ₁)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hΔ₂_pos hΔ₁_pos)
      let Φc : ℝ → ℝ := fun r ↦
        c * (truncatedMean F₁ r - truncatedMean F₁ u₀) +
          c⁻¹ * (truncatedMean F₂ (v_k r) - truncatedMean F₂ v₀) -
          2 * ∫ s in (0 : ℝ)..wBar r, ν s
      have hΦc_cont : ContinuousOn Φc (Icc u₀ u) := by
        have hc1 : ContinuousOn (fun r ↦ truncatedMean F₁ r - truncatedMean F₁ u₀) (Icc u₀ u) :=
          ((continuousOn_truncatedMean F₁).mono
            (fun r hr ↦ ⟨hm.u₀_mem.1.trans hr.1, hr.2.trans hu.2.le⟩)).sub continuousOn_const
        have hc2 : ContinuousOn (fun r ↦ truncatedMean F₂ (v_k r) - truncatedMean F₂ v₀)
            (Icc u₀ u) :=
          ((continuousOn_truncatedMean F₂).comp
            (hm.continuousOn_match.mono (Icc_subset_Icc_right hu.2.le))
            fun r hr ↦ ⟨hm.v₀_mem.1.trans (hvk_maps ⟨hr.1, hr.2.trans hu.2.le⟩).1,
              (hvk_maps ⟨hr.1, hr.2.trans hu.2.le⟩).2⟩).sub continuousOn_const
        have hc3 : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..wBar r, ν s) (Icc u₀ u) := by
          refine hprim_cont.comp (hwBar_cont.mono (Icc_subset_Icc_right hu.2.le)) fun r hr ↦ ?_
          have hmem := hwBar_maps ⟨hr.1, hr.2.trans hu.2.le⟩
          have hlt1 : wBar r < 1 := by
            rw [← hwBar_1]
            exact hwBar_mono ⟨hr.1, hr.2.trans hu.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩
              (hr.2.trans_lt hu.2)
          exact ⟨hw₀_mem.1.trans hmem.1, hlt1⟩
        exact ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).sub
          (continuousOn_const.mul hc3)
      have hΦc_deriv : ∀ r ∈ Ioo u₀ u, ∃ d ≥ 0, HasDerivAt Φc d r := by
        intro r hr
        have hr_Ioo : r ∈ Ioo u₀ 1 := ⟨hr.1, hr.2.trans hu.2⟩
        have hr_01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hr.1, hr_Ioo.2⟩
        have hvr := hvk_Ioo r hr_Ioo
        have hvr_01 : v_k r ∈ Ioo (0 : ℝ) 1 := ⟨hm.v₀_mem.1.trans_lt hvr.1, hvr.2⟩
        have hw_r : wBar r ∈ Ioo w₀ 1 := by
          rw [← hwBar_u₀, ← hwBar_1]
          exact ⟨hwBar_mono ⟨le_rfl, hm.u₀_mem.2.le⟩ ⟨hr.1.le, hr_Ioo.2.le⟩ hr.1,
            hwBar_mono ⟨hr.1.le, hr_Ioo.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hr_Ioo.2⟩
        let vr' := F₂.quantileFn (v_k r) * (1 - v_k r) / (F₁.quantileFn r * (1 - r))
        let A := F₁.quantileFn r
        let B := F₂.quantileFn (v_k r) * vr'
        have hA_pos : 0 < A :=
          F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hr_01).1
        have hq₂_pos : 0 < F₂.quantileFn (v_k r) :=
          F₂.θMin_nonneg.trans_lt (F₂.quantileFn_mem_interiorInterval hvr_01).1
        have hvr'_pos : 0 < vr' :=
          div_pos (mul_pos hq₂_pos (sub_pos.mpr hvr_01.2))
            (mul_pos hA_pos (sub_pos.mpr hr_01.2))
        have hB_pos : 0 < B := mul_pos hq₂_pos hvr'_pos
        have hd1 : HasDerivAt (fun z ↦ truncatedMean F₁ z - truncatedMean F₁ u₀) A r :=
          ((hasDerivAt_truncatedMean F₁ hr_01).sub_const _).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun z ↦ truncatedMean F₂ (v_k z) - truncatedMean F₂ v₀) B r :=
          (((hasDerivAt_truncatedMean F₂ hvr_01).comp r
            (hm.hasDerivAt_match r hr_Ioo)).sub_const _).congr_deriv (by ring)
        have hd3 := (hprim_deriv (wBar r) hw_r).comp r (hwBar_deriv r hr_Ioo)
        have hprod_eq : ν (wBar r) * wBarDeriv r = Real.sqrt (A * B) := by
          have hu_eq : uOfW (wBar r) = r := huOfW_left r ⟨hr.1.le, hr_Ioo.2.le⟩
          have h1r : 0 < 1 - r := sub_pos.mpr hr_01.2
          have h1w : 0 < 1 - wBar r := sub_pos.mpr hw_r.2
          have hq₁_ne : F₁.quantileFn r ≠ 0 := hA_pos.ne'
          have hsum_ne : F₁.quantileFn r + F₂.quantileFn (v_k r) ≠ 0 := (add_pos hA_pos hq₂_pos).ne'
          have hsimp : ν (wBar r) * wBarDeriv r =
              F₂.quantileFn (v_k r) * (1 - wBar r) / (1 - r) := by
            simp only [ν, piecewise_eq_of_mem _ _ _ hw_r, rawNu, hu_eq, wBarDeriv]
            field_simp [h1r.ne', hq₁_ne, hsum_ne]
          rw [hsimp]
          have h1w_sq : (1 - wBar r) ^ 2 = (1 - r) * (1 - v_k r) := by
            have h1w_def : 1 - wBar r = Real.sqrt ((1 - r) * (1 - v_k r)) := by
              dsimp [wBar, geomRank]; ring
            rw [h1w_def]
            exact Real.sq_sqrt (mul_nonneg h1r.le (sub_pos.mpr hvr_01.2).le)
          have hlhs_nn : 0 ≤ F₂.quantileFn (v_k r) * (1 - wBar r) / (1 - r) :=
            div_nonneg (mul_nonneg hq₂_pos.le h1w.le) h1r.le
          have hsq_eq : (F₂.quantileFn (v_k r) * (1 - wBar r) / (1 - r)) ^ 2 = A * B := by
            dsimp only [A, B, vr']
            rw [div_pow, mul_pow, h1w_sq]
            field_simp [hq₁_ne, h1r.ne']
          rw [← hsq_eq, Real.sqrt_sq hlhs_nn]
        rw [hprod_eq] at hd3
        refine ⟨c * A + c⁻¹ * B - 2 * Real.sqrt (A * B), ?_,
          ((hd1.const_mul c).add (hd2.const_mul c⁻¹)).sub (hd3.const_mul 2)⟩
        let p := Real.sqrt (c * A)
        let q := Real.sqrt (c⁻¹ * B)
        have hp2 : p ^ 2 = c * A := Real.sq_sqrt (mul_pos hc_pos hA_pos).le
        have hq2 : q ^ 2 = c⁻¹ * B := Real.sq_sqrt (mul_pos (inv_pos.mpr hc_pos) hB_pos).le
        have hpq : p * q = Real.sqrt (A * B) := by
          dsimp [p, q]
          rw [← Real.sqrt_mul (mul_pos hc_pos hA_pos).le]
          refine congrArg Real.sqrt ?_
          field_simp [hc_pos.ne']
        nlinarith [sq_nonneg (p - q)]
      have hΦc_mono : MonotoneOn Φc (Icc u₀ u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc u₀ u) hΦc_cont ?_ ?_
        · intro r hr; rw [interior_Icc] at hr
          obtain ⟨_, _, hd⟩ := hΦc_deriv r hr
          exact hd.differentiableAt.differentiableWithinAt
        · intro r hr; rw [interior_Icc] at hr
          obtain ⟨d, hd_nn, hd⟩ := hΦc_deriv r hr
          rw [hd.deriv]; exact hd_nn
      have hΦc_u₀ : Φc u₀ = 0 := by
        dsimp [Φc]
        rw [hm.match_lowest, hwBar_u₀, hν_cum_zero w₀ ⟨hw₀_mem.1, le_rfl⟩]
        ring
      have hΦc_u_nn : 0 ≤ Φc u :=
        hΦc_u₀.symm.trans_le (hΦc_mono ⟨le_rfl, hu_gt.le⟩ ⟨hu_gt.le, le_rfl⟩ hu_gt.le)
      have hc_val : c * Δ₁ + c⁻¹ * Δ₂ = 2 * Real.sqrt (Δ₁ * Δ₂) := by
        have hc2 : c ^ 2 = Δ₂ / Δ₁ := Real.sq_sqrt (div_pos hΔ₂_pos hΔ₁_pos).le
        have h1 : (c * Δ₁ + c⁻¹ * Δ₂) ^ 2 = (2 * Real.sqrt (Δ₁ * Δ₂)) ^ 2 := by
          have hsq12 : (Real.sqrt (Δ₁ * Δ₂)) ^ 2 = Δ₁ * Δ₂ :=
            Real.sq_sqrt (mul_pos hΔ₁_pos hΔ₂_pos).le
          calc (c * Δ₁ + c⁻¹ * Δ₂) ^ 2
              = c ^ 2 * Δ₁ ^ 2 + 2 * (c * c⁻¹) * Δ₁ * Δ₂ + (c ^ 2)⁻¹ * Δ₂ ^ 2 := by ring
            _ = (Δ₂ / Δ₁) * Δ₁ ^ 2 + 2 * 1 * Δ₁ * Δ₂ + (Δ₂ / Δ₁)⁻¹ * Δ₂ ^ 2 := by
                rw [hc2, mul_inv_cancel₀ hc_pos.ne']
            _ = 4 * (Δ₁ * Δ₂) := by field_simp [hΔ₁_pos.ne', hΔ₂_pos.ne']; ring
            _ = (2 * Real.sqrt (Δ₁ * Δ₂)) ^ 2 := by rw [mul_pow, hsq12]; ring
        have hlhs_pos : 0 ≤ c * Δ₁ + c⁻¹ * Δ₂ := by positivity
        have hrhs_pos : 0 ≤ 2 * Real.sqrt (Δ₁ * Δ₂) := by positivity
        nlinarith [sq_nonneg (c * Δ₁ + c⁻¹ * Δ₂ + 2 * Real.sqrt (Δ₁ * Δ₂))]
      have hle_diff : ∫ s in (0 : ℝ)..wBar u, ν s ≤ Real.sqrt (Δ₁ * Δ₂) := by
        dsimp [Φc] at hΦc_u_nn
        change 0 ≤ c * Δ₁ + c⁻¹ * Δ₂ - 2 * ∫ s in (0 : ℝ)..wBar u, ν s at hΦc_u_nn
        linarith
      have hM₁_u₀ : 0 ≤ truncatedMean F₁ u₀ := truncatedMean_nonneg F₁ hu₀_Icc
      have hM₂_v₀ : 0 ≤ truncatedMean F₂ v₀ := truncatedMean_nonneg F₂ hv₀_Icc
      refine hle_diff.trans (Real.sqrt_le_sqrt ?_)
      dsimp [Δ₁, Δ₂]
      exact mul_le_mul (by linarith) (by linarith) hΔ₂_pos.le
        (truncatedMean_nonneg F₁ ⟨hm.u₀_mem.1.trans hu_gt.le, hu.2.le⟩)
  -- Integrability of ν on Ioo 0 1 via monotone convergence of truncations
  have hν_int : IntegrableOn ν (Ioo (0 : ℝ) 1) volume := by
    refine ⟨hν_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let M := Real.sqrt (F₁.mean * F₂.mean)
    have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
    have hcum_bdd : ∀ w ∈ Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) w, ν s ≤ M := by
      intro w hw
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.1.le]
      by_cases hw_le : w ≤ w₀
      · rw [hν_cum_zero w ⟨hw.1.le, hw_le⟩]; exact hM_nn
      · push Not at hw_le
        let u := uOfW w
        have hu : u ∈ Ioo u₀ 1 := huOfW_Ioo w ⟨hw_le, hw.2⟩
        have hwu : wBar u = w := huOfW_right w ⟨hw_le.le, hw.2.le⟩
        rw [← hwu]
        refine (hν_cum_le u ⟨hu.1.le, hu.2⟩).trans (Real.sqrt_le_sqrt ?_)
        have h1 : truncatedMean F₁ u ≤ F₁.mean := by
          rw [← truncatedMean_one F₁]
          exact (strictMonoOn_truncatedMean F₁).monotoneOn
            ⟨hm.u₀_mem.1.trans hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.2.le
        have h2 : truncatedMean F₂ (v_k u) ≤ F₂.mean := by
          rw [← truncatedMean_one F₂]
          exact (strictMonoOn_truncatedMean F₂).monotoneOn
            ⟨hm.v₀_mem.1.trans (hvk_Ioo u hu).1.le, (hvk_Ioo u hu).2.le⟩
            ⟨zero_le_one, le_rfl⟩ (hvk_Ioo u hu).2.le
        exact mul_le_mul h1 h2
          (truncatedMean_nonneg F₂ ⟨hm.v₀_mem.1.trans (hvk_Ioo u hu).1.le, (hvk_Ioo u hu).2.le⟩)
          F₁.mean_nonneg
    let wn : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hwn_mem : ∀ n : ℕ, wn n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one ( zero_lt_one.trans hden )
      have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
      exact ⟨by dsimp [wn]; linarith, by dsimp [wn]; linarith⟩
    have hwn_mono : Monotone wn := fun m n hmn ↦ by
      dsimp [wn]
      refine sub_le_sub_left (one_div_le_one_div_of_le ?_ ?_) 1
      · linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      · linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]
    let gn : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
      (Ioo (0 : ℝ) (wn n)).indicator (fun x ↦ ENNReal.ofReal (ν x)) s
    have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
      (ENNReal.measurable_ofReal.comp hν_meas).indicator measurableSet_Ioo
    have hgn_mono : Monotone gn := fun m n hmn s ↦ by
      by_cases hs : s ∈ Ioo (0 : ℝ) (wn m)
      · dsimp only [gn]
        rw [indicator_of_mem hs, indicator_of_mem (Ioo_subset_Ioo_right (hwn_mono hmn) hs)]
      · dsimp only [gn]
        rw [indicator_of_notMem hs]
        exact zero_le
    have hsup_eq : ∀ s ∈ Ioo (0 : ℝ) 1, (⨆ n, gn n s) = ‖ν s‖ₑ := by
      intro s hs
      rw [Real.enorm_eq_ofReal (hν_nn_all s)]
      refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ s) ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - s))
      refine le_trans ?_ (le_iSup (fun n ↦ gn n s) N)
      have hs_lt : s < wn N := by
        have h1s : 0 < 1 - s := sub_pos.mpr hs.2
        have hN' : 1 / (1 - s) < (N : ℝ) + 2 := by linarith
        have hdiv : 1 / ((N : ℝ) + 2) < 1 - s :=
          (one_div_lt (by linarith) h1s).mpr (by simpa [one_div] using hN')
        dsimp [wn]; linarith
      simp [gn, indicator_of_mem (show s ∈ Ioo (0 : ℝ) (wn N) from ⟨hs.1, hs_lt⟩)]
    have hl_eq : ∫⁻ s in Ioo (0 : ℝ) 1, ‖ν s‖ₑ = ∫⁻ s in Ioo (0 : ℝ) 1, ⨆ n, gn n s :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hsup_eq s hs).symm
    rw [hl_eq, lintegral_iSup hgn_meas hgn_mono]
    have hle_M : (⨆ n, ∫⁻ s in Ioo (0 : ℝ) 1, gn n s) ≤ ENNReal.ofReal M := by
      refine iSup_le fun n ↦ ?_
      have hwn := hwn_mem n
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right hwn.2.le)]
      have hint_n : IntegrableOn ν (Ioo (0 : ℝ) (wn n)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hwn.1.le).mp
          (hν_iv (wn n) ⟨hwn.1.le, hwn.2⟩).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        (Eventually.of_forall fun s ↦ hν_nn_all s)]
      exact ENNReal.ofReal_le_ofReal (hcum_bdd (wn n) hwn)
    exact lt_of_le_of_lt hle_M ENNReal.ofReal_lt_top
  -- Strict monotonicity of quantileExposure ν on [w₀, 1) via b₁
  have hZ_strict : StrictMonoOn (quantileExposure ν) (Ico w₀ 1) := by
    intro w₁ hw₁ w₂ hw₂ hlt
    have hw₁_Icc : w₁ ∈ Icc w₀ 1 := ⟨hw₁.1, hw₁.2.le⟩
    have hw₂_Icc : w₂ ∈ Icc w₀ 1 := ⟨hw₂.1, hw₂.2.le⟩
    have hu₁_lt : uOfW w₁ < uOfW w₂ := huOfW_mono hw₁_Icc hw₂_Icc hlt
    have hu₁_Ico : uOfW w₁ ∈ Ico u₀ 1 := by
      rcases hw₁.1.eq_or_lt with rfl | hw₁_gt
      · rw [← hwBar_u₀, huOfW_left u₀ ⟨le_rfl, hm.u₀_mem.2.le⟩]; exact ⟨le_rfl, hm.u₀_mem.2⟩
      · exact ⟨(huOfW_Ioo w₁ ⟨hw₁_gt, hw₁.2⟩).1.le, (huOfW_Ioo w₁ ⟨hw₁_gt, hw₁.2⟩).2⟩
    have hu₂_Ico : uOfW w₂ ∈ Ico u₀ 1 :=
      ⟨(huOfW_Ioo w₂ ⟨hw₁.1.trans_lt hlt, hw₂.2⟩).1.le,
        (huOfW_Ioo w₂ ⟨hw₁.1.trans_lt hlt, hw₂.2⟩).2⟩
    have hb_lt := hm.strictMonoOn_b₁ hu₁_Ico hu₂_Ico hu₁_lt
    rwa [← hZ_wBar_eq (uOfW w₁) hu₁_Ico, ← hZ_wBar_eq (uOfW w₂) hu₂_Ico,
      huOfW_right w₁ hw₁_Icc, huOfW_right w₂ hw₂_Icc] at hb_lt
  -- Distributional identity via equality of pushforward probability measures on ℝ
  let b₁c : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise b₁ (fun _ ↦ 0)
  let b₂c : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise b₂ (fun _ ↦ 0)
  let Zc : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise (quantileExposure ν) (fun _ ↦ 0)
  have hb₁c_meas : Measurable b₁c :=
    hm.continuousOn_b₁.measurable_piecewise continuousOn_const measurableSet_Ico
  have hb₂c_meas : Measurable b₂c :=
    hm.continuousOn_b₂.measurable_piecewise continuousOn_const measurableSet_Ico
  have hZc_meas : Measurable Zc :=
    hZ_cont.measurable_piecewise continuousOn_const measurableSet_Ico
  have hb₁c_eq : ∀ u ∈ Ico (0 : ℝ) 1, b₁c u = b₁ u :=
    fun _ hu ↦ piecewise_eq_of_mem _ _ _ hu
  have hb₂c_eq : ∀ v ∈ Ico (0 : ℝ) 1, b₂c v = b₂ v :=
    fun _ hv ↦ piecewise_eq_of_mem _ _ _ hv
  have hZc_eq : ∀ w ∈ Ico (0 : ℝ) 1, Zc w = quantileExposure ν w :=
    fun _ hw ↦ piecewise_eq_of_mem _ _ _ hw
  let X : ℝ × ℝ → ℝ := fun p ↦ min (b₁c p.1) (b₂c p.2)
  let Y : ℝ × ℝ → ℝ := fun q ↦ min (Zc q.1) (Zc q.2)
  have hX_meas : Measurable X := (hb₁c_meas.comp measurable_fst).min (hb₂c_meas.comp measurable_snd)
  have hY_meas : Measurable Y := (hZc_meas.comp measurable_fst).min (hZc_meas.comp measurable_snd)
  have hb₁_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ b₁ u := by
    intro u hu
    rcases le_or_gt u u₀ with hle | hgt
    · rw [hm.b₁_eq_zero u ⟨hu.1, hle⟩]
    · rw [← hm.b₁_eq_zero u₀ ⟨hm.u₀_mem.1, le_rfl⟩]
      exact hm.strictMonoOn_b₁.monotoneOn ⟨le_rfl, hm.u₀_mem.2⟩ ⟨hgt.le, hu.2⟩ hgt.le
  have hb₂_nn : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ b₂ v := by
    intro v hv
    rcases le_or_gt v v₀ with hle | hgt
    · rw [hm.b₂_eq_zero v ⟨hv.1, hle⟩]
    · rw [← hm.b₂_eq_zero v₀ ⟨hm.v₀_mem.1, le_rfl⟩]
      exact hm.strictMonoOn_b₂.monotoneOn ⟨le_rfl, hm.v₀_mem.2⟩ ⟨hgt.le, hv.2⟩ hgt.le
  have hZ_nn : ∀ w ∈ Ico (0 : ℝ) 1, 0 ≤ quantileExposure ν w := by
    intro w hw
    rcases le_or_gt w w₀ with hle | hgt
    · rw [hZ_zero w ⟨hw.1, hle⟩]
    · rw [← hZ_zero w₀ ⟨hw₀_mem.1, le_rfl⟩]
      exact hZ_strict.monotoneOn ⟨le_rfl, hw₀_mem.2⟩ ⟨hgt.le, hw.2⟩ hgt.le
  have hmap_eq : unitSqMeasure.map X = unitSqMeasure.map Y := by
    have : IsProbabilityMeasure (unitSqMeasure.map X) :=
      Measure.isProbabilityMeasure_map hX_meas.aemeasurable
    have : IsProbabilityMeasure (unitSqMeasure.map Y) :=
      Measure.isProbabilityMeasure_map hY_meas.aemeasurable
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    have hIoi_eq : unitSqMeasure (X ⁻¹' Ioi t) = unitSqMeasure (Y ⁻¹' Ioi t) := by
      let μ₁ := volume.restrict (Ioo (0 : ℝ) 1)
      have hprodX : X ⁻¹' Ioi t = (b₁c ⁻¹' Ioi t) ×ˢ (b₂c ⁻¹' Ioi t) := by
        ext p; simp [X]
      have hprodY : Y ⁻¹' Ioi t = (Zc ⁻¹' Ioi t) ×ˢ (Zc ⁻¹' Ioi t) := by
        ext q; simp [Y]
      rw [hprodX, hprodY, unitSqMeasure, Measure.prod_prod, Measure.prod_prod]
      rcases lt_or_ge t 0 with ht_neg | ht_nn
      · have h1 : μ₁ (b₁c ⁻¹' Ioi t) = 1 := by
          rw [Measure.restrict_apply (hb₁c_meas measurableSet_Ioi)]
          have heq : b₁c ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
            ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, and_iff_right_iff_imp]
            intro hu
            rw [hb₁c_eq u ⟨hu.1.le, hu.2⟩]
            exact ht_neg.trans_le (hb₁_nn u ⟨hu.1.le, hu.2⟩)
          rw [heq, Real.volume_Ioo]; norm_num
        have h2 : μ₁ (b₂c ⁻¹' Ioi t) = 1 := by
          rw [Measure.restrict_apply (hb₂c_meas measurableSet_Ioi)]
          have heq : b₂c ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
            ext v; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, and_iff_right_iff_imp]
            intro hv
            rw [hb₂c_eq v ⟨hv.1.le, hv.2⟩]
            exact ht_neg.trans_le (hb₂_nn v ⟨hv.1.le, hv.2⟩)
          rw [heq, Real.volume_Ioo]; norm_num
        have h3 : μ₁ (Zc ⁻¹' Ioi t) = 1 := by
          rw [Measure.restrict_apply (hZc_meas measurableSet_Ioi)]
          have heq : Zc ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
            ext w; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, and_iff_right_iff_imp]
            intro hw
            rw [hZc_eq w ⟨hw.1.le, hw.2⟩]
            exact ht_neg.trans_le (hZ_nn w ⟨hw.1.le, hw.2⟩)
          rw [heq, Real.volume_Ioo]; norm_num
        rw [h1, h2, h3]
      · by_cases hex : ∃ u₁ ∈ Ico u₀ 1, t < b₁ u₁
        · obtain ⟨u₁, hu₁, htu₁⟩ := hex
          have hu₀_le_u₁ : u₀ ≤ u₁ := hu₁.1
          have hivt := intermediate_value_Icc hu₀_le_u₁
            (hm.continuousOn_b₁.mono fun r hr ↦ ⟨hm.u₀_mem.1.trans hr.1, hr.2.trans_lt hu₁.2⟩)
          have ht_mem : t ∈ Icc (b₁ u₀) (b₁ u₁) := by
            rw [hm.b₁_eq_zero u₀ ⟨hm.u₀_mem.1, le_rfl⟩]
            exact ⟨ht_nn, htu₁.le⟩
          obtain ⟨ut, hut_Icc, hbut⟩ := hivt ht_mem
          have hut : ut ∈ Ico u₀ 1 := ⟨hut_Icc.1, hut_Icc.2.trans_lt hu₁.2⟩
          let vt := v_k ut
          let wt := wBar ut
          have hvt : vt ∈ Ico v₀ 1 := by
            refine ⟨(hvk_maps ⟨hut.1, hut.2.le⟩).1, ?_⟩
            rw [← hm.match_one]
            exact hm.strictMonoOn_match ⟨hut.1, hut.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hut.2
          have hwt : wt ∈ Ico w₀ 1 := by
            refine ⟨(hwBar_maps ⟨hut.1, hut.2.le⟩).1, ?_⟩
            rw [← hwBar_1]
            exact hwBar_mono ⟨hut.1, hut.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hut.2
          have hb₂_vt : b₂ vt = t := by
            rcases hut.1.eq_or_lt with rfl | hut_gt
            · dsimp [vt] at *
              rw [hm.match_lowest, hm.b₂_eq_zero v₀ ⟨hm.v₀_mem.1, le_rfl⟩]
              rw [hm.b₁_eq_zero u₀ ⟨hm.u₀_mem.1, le_rfl⟩] at hbut
              exact hbut
            · rw [← (hm.match_exposure_and_deriv ut ⟨hut_gt, hut.2⟩).1, hbut]
          have hZ_wt : quantileExposure ν wt = t := by
            rw [hZ_wBar_eq ut hut, hbut]
          have hset1 : b₁c ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo ut 1 := by
            ext u
            simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
            refine ⟨fun ⟨hgt, hu⟩ ↦ ⟨?_, hu.2⟩, fun hu ↦ ?_⟩
            · rw [hb₁c_eq u ⟨hu.1.le, hu.2⟩] at hgt
              by_contra hle; push Not at hle
              rcases le_or_gt u u₀ with hu_le | hu_gt
              · rw [hm.b₁_eq_zero u ⟨hu.1.le, hu_le⟩] at hgt; linarith
              · have hbu_le := hm.strictMonoOn_b₁.monotoneOn ⟨hu_gt.le, hu.2⟩ hut hle
                linarith
            · have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨(hm.u₀_mem.1.trans hut.1).trans_lt hu.1, hu.2⟩
              refine ⟨?_, hu_01⟩
              rw [hb₁c_eq u ⟨hu_01.1.le, hu_01.2⟩, ← hbut]
              exact hm.strictMonoOn_b₁ hut ⟨hut.1.trans hu.1.le, hu.2⟩ hu.1
          have hset2 : b₂c ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo vt 1 := by
            ext v
            simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
            refine ⟨fun ⟨hgt, hv⟩ ↦ ⟨?_, hv.2⟩, fun hv ↦ ?_⟩
            · rw [hb₂c_eq v ⟨hv.1.le, hv.2⟩] at hgt
              by_contra hle; push Not at hle
              rcases le_or_gt v v₀ with hv_le | hv_gt
              · rw [hm.b₂_eq_zero v ⟨hv.1.le, hv_le⟩] at hgt; linarith
              · have hbv_le := hm.strictMonoOn_b₂.monotoneOn ⟨hv_gt.le, hv.2⟩ hvt hle
                linarith
            · have hv_01 : v ∈ Ioo (0 : ℝ) 1 := ⟨(hm.v₀_mem.1.trans hvt.1).trans_lt hv.1, hv.2⟩
              refine ⟨?_, hv_01⟩
              rw [hb₂c_eq v ⟨hv_01.1.le, hv_01.2⟩, ← hb₂_vt]
              exact hm.strictMonoOn_b₂ hvt ⟨hvt.1.trans hv.1.le, hv.2⟩ hv.1
          have hset3 : Zc ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo wt 1 := by
            ext w
            simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
            refine ⟨fun ⟨hgt, hw⟩ ↦ ⟨?_, hw.2⟩, fun hw ↦ ?_⟩
            · rw [hZc_eq w ⟨hw.1.le, hw.2⟩] at hgt
              by_contra hle; push Not at hle
              rcases le_or_gt w w₀ with hw_le | hw_gt
              · rw [hZ_zero w ⟨hw.1.le, hw_le⟩] at hgt; linarith
              · have hZw_le := hZ_strict.monotoneOn ⟨hw_gt.le, hw.2⟩ hwt hle
                linarith
            · have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨(hw₀_mem.1.trans hwt.1).trans_lt hw.1, hw.2⟩
              refine ⟨?_, hw_01⟩
              rw [hZc_eq w ⟨hw_01.1.le, hw_01.2⟩, ← hZ_wt]
              exact hZ_strict hwt ⟨hwt.1.trans hw.1.le, hw.2⟩ hw.1
          rw [Measure.restrict_apply (hb₁c_meas measurableSet_Ioi), hset1,
            Measure.restrict_apply (hb₂c_meas measurableSet_Ioi), hset2,
            Measure.restrict_apply (hZc_meas measurableSet_Ioi), hset3,
            Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo,
            ← ENNReal.ofReal_mul (sub_nonneg.mpr hut.2.le),
            ← ENNReal.ofReal_mul (sub_nonneg.mpr hwt.2.le)]
          congr 1
          have h1wt : 1 - wt = Real.sqrt ((1 - ut) * (1 - vt)) := by
            dsimp [wt, wBar, geomRank, vt]; ring
          rw [h1wt, ← sq,
            Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hut.2.le) (sub_nonneg.mpr hvt.2.le))]
        · push Not at hex
          have h1 : μ₁ (b₁c ⁻¹' Ioi t) = 0 := by
            rw [Measure.restrict_apply (hb₁c_meas measurableSet_Ioi)]
            have hempty : b₁c ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = ∅ := by
              ext u
              simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, mem_empty_iff_false,
                iff_false, not_and]
              intro hgt hu0 hu1
              rw [hb₁c_eq u ⟨hu0.le, hu1⟩] at hgt
              rcases le_or_gt u u₀ with hle | hgt_u₀
              · rw [hm.b₁_eq_zero u ⟨hu0.le, hle⟩] at hgt; linarith
              · exact not_le_of_gt hgt (hex u ⟨hgt_u₀.le, hu1⟩)
            simp [hempty]
          have h3 : μ₁ (Zc ⁻¹' Ioi t) = 0 := by
            rw [Measure.restrict_apply (hZc_meas measurableSet_Ioi)]
            have hempty : Zc ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = ∅ := by
              ext w
              simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, mem_empty_iff_false,
                iff_false, not_and]
              intro hgt hw0 hw1
              rw [hZc_eq w ⟨hw0.le, hw1⟩] at hgt
              rcases le_or_gt w w₀ with hle | hgt_w₀
              · rw [hZ_zero w ⟨hw0.le, hle⟩] at hgt; linarith
              · let u := uOfW w
                have hu := huOfW_Ioo w ⟨hgt_w₀, hw1⟩
                have hZw : quantileExposure ν w = b₁ u := by
                  rw [← huOfW_right w ⟨hgt_w₀.le, hw1.le⟩]
                  exact hZ_wBar_eq u ⟨hu.1.le, hu.2⟩
                rw [hZw] at hgt
                exact not_le_of_gt hgt (hex u ⟨hu.1.le, hu.2⟩)
            simp [hempty]
          rw [h1, h3, zero_mul, zero_mul]
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi,
      Measure.map_apply hX_meas measurableSet_Ioi,
      Measure.map_apply hY_meas measurableSet_Ioi, hIoi_eq]
  have hmean_jac : (∫ s in (0 : ℝ)..1, (1 - s) * ν s =
        ∫ u in Ioo u₀ 1, (1 - v_k u) * F₂.quantileFn (v_k u)) ∧
      IntegrableOn (fun u ↦ (1 - v_k u) * F₂.quantileFn (v_k u)) (Ioo u₀ 1) volume := by
    have hg_int_01 : IntegrableOn (fun s ↦ (1 - s) * ν s) (Ioo (0 : ℝ) 1) volume := by
      refine hν_int.mono'
        ((measurable_const.sub measurable_id).mul hν_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
      rw [Real.norm_of_nonneg (mul_nonneg h1s (hν_nn_all s))]
      exact mul_le_of_le_one_left (hν_nn_all s) (by linarith [hs.1])
    have hwBar_img : wBar '' Ioo u₀ 1 = Ioo w₀ 1 := by
      ext w
      simp only [mem_image, mem_Ioo]
      refine ⟨fun ⟨u, hu, hwu⟩ ↦ ?_,
        fun hw ↦ ⟨uOfW w, huOfW_Ioo w hw, huOfW_right w ⟨hw.1.le, hw.2.le⟩⟩⟩
      subst hwu
      rw [← hwBar_u₀, ← hwBar_1]
      exact ⟨hwBar_mono ⟨le_rfl, hm.u₀_mem.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1,
        hwBar_mono ⟨hu.1.le, hu.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
    have hwBar_dw : ∀ u ∈ Ioo u₀ 1, HasDerivWithinAt wBar (wBarDeriv u) (Ioo u₀ 1) u :=
      fun u hu ↦ (hwBar_deriv u hu).hasDerivWithinAt
    have hwBar_inj : InjOn wBar (Ioo u₀ 1) := (hwBar_mono.mono Ioo_subset_Icc_self).injOn
    have hjac_congr : EqOn (fun u ↦ |wBarDeriv u| • ((1 - wBar u) * ν (wBar u)))
        (fun u ↦ (1 - v_k u) * F₂.quantileFn (v_k u)) (Ioo u₀ 1) := by
      intro u hu
      have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu.1, hu.2⟩
      have hvu_01 : v_k u ∈ Ioo (0 : ℝ) 1 :=
        ⟨hm.v₀_mem.1.trans_lt (hvk_Ioo u hu).1, (hvk_Ioo u hu).2⟩
      have hw_u : wBar u ∈ Ioo w₀ 1 := by
        rw [← hwBar_img]; exact mem_image_of_mem wBar hu
      have hu_eq : uOfW (wBar u) = u := huOfW_left u ⟨hu.1.le, hu.2.le⟩
      have hq₁ : 0 < F₁.quantileFn u :=
        F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu_01).1
      have hq₂ : 0 < F₂.quantileFn (v_k u) :=
        F₂.θMin_nonneg.trans_lt (F₂.quantileFn_mem_interiorInterval hvu_01).1
      have h1u : 0 < 1 - u := sub_pos.mpr hu_01.2
      have h1v : 0 < 1 - v_k u := sub_pos.mpr hvu_01.2
      have h1w : 0 < 1 - wBar u := sub_pos.mpr hw_u.2
      have hw'_pos : 0 < wBarDeriv u := by dsimp [wBarDeriv]; positivity
      have h1w_sq : (1 - wBar u) ^ 2 = (1 - u) * (1 - v_k u) := by
        have hdef : 1 - wBar u = Real.sqrt ((1 - u) * (1 - v_k u)) := by
          dsimp [wBar, geomRank]; ring
        rw [hdef]
        exact Real.sq_sqrt (mul_pos h1u h1v).le
      simp only [smul_eq_mul, abs_of_pos hw'_pos, ν, piecewise_eq_of_mem _ _ _ hw_u, rawNu,
        hu_eq, wBarDeriv]
      have hsum_ne : F₁.quantileFn u + F₂.quantileFn (v_k u) ≠ 0 := (add_pos hq₁ hq₂).ne'
      calc (1 - wBar u) * (F₁.quantileFn u + F₂.quantileFn (v_k u)) /
              (2 * F₁.quantileFn u * (1 - u)) *
              ((1 - wBar u) * (2 * F₁.quantileFn u * F₂.quantileFn (v_k u) /
                (F₁.quantileFn u + F₂.quantileFn (v_k u))))
          = (1 - wBar u) ^ 2 * F₂.quantileFn (v_k u) / (1 - u) := by
              field_simp [h1u.ne', hq₁.ne', hsum_ne]
        _ = (1 - v_k u) * F₂.quantileFn (v_k u) := by
              rw [h1w_sq]; field_simp [h1u.ne']
    have hg_int_img : IntegrableOn (fun s ↦ (1 - s) * ν s) (wBar '' Ioo u₀ 1) volume := by
      rw [hwBar_img]; exact hg_int_01.mono_set (Ioo_subset_Ioo_left hw₀_mem.1)
    have hint_rhs : IntegrableOn (fun u ↦ (1 - v_k u) * F₂.quantileFn (v_k u))
        (Ioo u₀ 1) volume :=
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hwBar_dw hwBar_inj
        (fun s ↦ (1 - s) * ν s)).mp hg_int_img).congr_fun hjac_congr measurableSet_Ioo
    refine ⟨?_, hint_rhs⟩
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hind_congr : EqOn (fun s ↦ (1 - s) * ν s)
        ((Ioo w₀ 1).indicator (fun s ↦ (1 - s) * ν s)) (Ioo (0 : ℝ) 1) := by
      intro s _
      by_cases hs : s ∈ Ioo w₀ 1
      · simp [hs]
      · simp [hs, ν]
    rw [setIntegral_congr_fun measurableSet_Ioo hind_congr,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left hw₀_mem.1), ← hwBar_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hwBar_dw hwBar_inj
        (fun s ↦ (1 - s) * ν s)]
    exact setIntegral_congr_fun measurableSet_Ioo hjac_congr
  refine ⟨ν, hν_meas, fun w _ ↦ hν_nn_all w, hν_int, hν_cum_zero, hν_cum_le,
    fun w hw ↦ ⟨uOfW w, huOfW_Ioo w hw, huOfW_right w ⟨hw.1.le, hw.2.le⟩⟩, ?_,
    hmean_jac.1, hmean_jac.2⟩
  intro Φ hΦ hint_Φ
  let g : ℝ → ℝ := fun w ↦ Φ (Zc w)
  have hg_meas : Measurable g := hΦ.comp hZc_meas
  have hg_int : IntegrableOn (fun w ↦ (1 - w) * g w) (Ioo (0 : ℝ) 1) volume := by
    refine hint_Φ.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    dsimp only [g, Zc]
    rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hw.1.le, hw.2⟩]
  obtain ⟨hg_prod_int, hg_prod_val⟩ := integrable_and_integral_min_unitSq hg_meas hg_int
  have hY_ae : (Φ ∘ Y) =ᵐ[unitSqMeasure] fun q ↦ g (min q.1 q.2) := by
    filter_upwards [ae_mem_unitSq] with q hq
    have hq1 : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2⟩
    have hq2 : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2⟩
    have hZ_mono_all : MonotoneOn (quantileExposure ν) (Ico (0 : ℝ) 1) := by
      intro a ha b hb hab
      rcases le_or_gt b w₀ with hbw₀ | hbw₀
      · rw [hZ_zero a ⟨ha.1, hab.trans hbw₀⟩, hZ_zero b ⟨hb.1, hbw₀⟩]
      · rcases le_or_gt a w₀ with haw₀ | haw₀
        · rw [hZ_zero a ⟨ha.1, haw₀⟩]; exact hZ_nn b hb
        · exact hZ_strict.monotoneOn ⟨haw₀.le, ha.2⟩ ⟨hbw₀.le, hb.2⟩ hab
    have hmin_Z : min (Zc q.1) (Zc q.2) = Zc (min q.1 q.2) := by
      have hmin_q : min q.1 q.2 ∈ Ico (0 : ℝ) 1 :=
        ⟨le_min hq1.1 hq2.1, (min_le_left _ _).trans_lt hq1.2⟩
      simp only [Zc, piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hq1,
        piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hq2,
        piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hmin_q]
      by_cases hle : q.1 ≤ q.2
      · rw [min_eq_left hle, min_eq_left (hZ_mono_all hq1 hq2 hle)]
      · have hle' : q.2 ≤ q.1 := le_of_not_ge hle
        rw [min_eq_right hle', min_eq_right (hZ_mono_all hq2 hq1 hle')]
    change Φ (min (Zc q.1) (Zc q.2)) = Φ (Zc (min q.1 q.2))
    rw [hmin_Z]
  have hY_int : Integrable (Φ ∘ Y) unitSqMeasure := hg_prod_int.congr hY_ae.symm
  have hΦ_map_Y : Integrable Φ (unitSqMeasure.map Y) :=
    (integrable_map_measure hΦ.aestronglyMeasurable hY_meas.aemeasurable).mpr hY_int
  have hΦ_map_X : Integrable Φ (unitSqMeasure.map X) := hmap_eq ▸ hΦ_map_Y
  have hX_int : Integrable (Φ ∘ X) unitSqMeasure :=
    (integrable_map_measure hΦ.aestronglyMeasurable hX_meas.aemeasurable).mp hΦ_map_X
  have hX_ae : (fun p : ℝ × ℝ ↦ Φ (min (b₁ p.1) (b₂ p.2))) =ᵐ[unitSqMeasure] (Φ ∘ X) := by
    filter_upwards [ae_mem_unitSq] with p hp
    have hp1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.1.le, hp.1.2⟩
    have hp2 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp.2.1.le, hp.2.2⟩
    dsimp only [Function.comp_apply, X, b₁c, b₂c]
    rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hp1,
      piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hp2]
  refine ⟨hX_int.congr hX_ae.symm, ?_⟩
  have h_int_eq : ∫ p, (Φ ∘ X) p ∂unitSqMeasure = ∫ q, (Φ ∘ Y) q ∂unitSqMeasure := by
    dsimp only [Function.comp_apply]
    rw [← integral_map hX_meas.aemeasurable hΦ_map_X.aestronglyMeasurable, hmap_eq,
      integral_map hY_meas.aemeasurable hΦ_map_Y.aestronglyMeasurable]
  have hrhs_g : 2 * ∫ w in (0 : ℝ)..1, (1 - w) * g w =
      2 * ∫ w in (0 : ℝ)..1, (1 - w) * Φ (quantileExposure ν w) := by
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
      dsimp only [g, Zc]
      rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hw.1.le, hw.2⟩]
  rw [integral_congr_ae hX_ae, h_int_eq, integral_congr_ae hY_ae, hg_prod_val, hrhs_g]

/-- **Abstract Rank-Matching Decreasing-Convex Exposure Ordering** (`main.tex`, Appendix C, Proof of
Theorem 2; `online.tex`, Online Appendix OD, Proof of Proposition OD.1): for any baseline `F₀`
satisfying `HasConvexBaselineExposure F₀`, any mean-preserving spreads `F₁, F₂` of `F₀`, and any
rank-matched pair `(b₁, b₂)` for `(F₁, F₂)`, every $C^1$ antitone convex function `Φ` has higher
expected value on `min (b₁ U₁) (b₂ U₂)` than on the symmetric baseline planned exposure `Z_{F₀}`,
strictly so under nontrivial comparison when `Φ' < 0` everywhere. -/
theorem rankMatched_exposure_dcx_ordering
    (F₀ F₁ F₂ : RegularValueDist)
    (hshape : HasConvexBaselineExposure F₀)
    (hmps₁ : IsMeanPreservingSpread F₀.μ F₁.μ)
    (hmps₂ : IsMeanPreservingSpread F₀.μ F₂.μ)
    {u₀ v₀ : ℝ} {v_k b₁ b₂ : ℝ → ℝ}
    (hm : IsRankMatchedPair F₁ F₂ u₀ v₀ v_k b₁ b₂)
    {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ 1 Φ) (hΦdec : Antitone Φ) (hΦcx : ConvexOn ℝ univ Φ) :
    Integrable (fun p : ℝ × ℝ ↦ Φ (min (b₁ p.1) (b₂ p.2)))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ∧
      (2 * ∫ w in (0 : ℝ)..1, (1 - w) * Φ (quantileExposure F₀.quantileFn w) ≤
        ∫ p : ℝ × ℝ, Φ (min (b₁ p.1) (b₂ p.2))
          ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) ∧
      ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
        (∀ z : ℝ, deriv Φ z < 0) →
        2 * ∫ w in (0 : ℝ)..1, (1 - w) * Φ (quantileExposure F₀.quantileFn w) <
          ∫ p : ℝ × ℝ, Φ (min (b₁ p.1) (b₂ p.2))
            ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) := by
  obtain ⟨ν, hν_meas, hν_nn, hν_int, hν_zero, hν_le, hν_surj, hν_dist, _, _⟩ :=
    exists_harmonicQuantile_of_rankMatched hm
  let w₀ := geomRank u₀ v₀
  have hu₀_Icc : u₀ ∈ Icc (0 : ℝ) 1 := ⟨hm.u₀_mem.1, hm.u₀_mem.2.le⟩
  have hv₀_Icc : v₀ ∈ Icc (0 : ℝ) 1 := ⟨hm.v₀_mem.1, hm.v₀_mem.2.le⟩
  have hw₀_mem : w₀ ∈ Ico (0 : ℝ) 1 := by
    refine ⟨(geomRank_mem_Icc hu₀_Icc hv₀_Icc).1, ?_⟩
    have hpos : 0 < Real.sqrt ((1 - u₀) * (1 - v₀)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hm.u₀_mem.2) (sub_pos.mpr hm.v₀_mem.2))
    dsimp [w₀, geomRank]; linarith
  have hvk_Ioo : ∀ u ∈ Ioo u₀ 1, v_k u ∈ Ioo v₀ 1 := fun u hu ↦ by
    rw [← hm.match_lowest, ← hm.match_one]
    exact ⟨hm.strictMonoOn_match ⟨le_rfl, hm.u₀_mem.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1,
      hm.strictMonoOn_match ⟨hu.1.le, hu.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
  have hQ₀_meas : Measurable F₀.quantileFn := by
    let f₁ := (Ico (0 : ℝ) 1).piecewise F₀.quantileFn (fun _ ↦ 0)
    have hf₁ : Measurable f₁ :=
      F₀.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico
    let f₂ : ℝ → ℝ := fun u ↦
      if u ≤ 0 then sInf (Measure.support F₀.μ) else if u = 1 then F₀.quantileFn 1 else sInf ∅
    have hf₂ : Measurable f₂ :=
      Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
    have heq : F₀.quantileFn = fun u ↦ if u ∈ Ico (0 : ℝ) 1 then f₁ u else f₂ u := by
      ext u
      by_cases hu : u ∈ Ico (0 : ℝ) 1
      · simp [f₁, hu]
      · simp only [hu, ↓reduceIte, f₂]
        by_cases h0 : u ≤ 0
        · simp [RegularValueDist.quantileFn, quantile, h0]
        · simp only [h0, ↓reduceIte]
          by_cases h1 : u = 1
          · simp [h1]
          · have hgt1 : 1 < u := lt_of_le_of_ne
              (not_lt.mp fun hlt ↦ hu ⟨(not_le.mp h0).le, hlt⟩) (Ne.symm h1)
            have hempty : {x : ℝ | u ≤ ProbabilityTheory.cdf F₀.μ x} = ∅ := by
              ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
              exact (ProbabilityTheory.cdf_le_one F₀.μ x).trans_lt hgt1
            simp [RegularValueDist.quantileFn, quantile, h0, h1, hempty]
    rw [heq]; exact Measurable.ite measurableSet_Ico hf₁ hf₂
  have hQ₀_nn : ∀ w ∈ Ioo (0 : ℝ) 1, 0 ≤ F₀.quantileFn w := fun w hw ↦
    F₀.θMin_nonneg.trans (F₀.quantileFn_mem_halfOpenSupport ⟨hw.1.le, hw.2⟩).1
  have hcum_Ico : ∀ w ∈ Ico (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, ν s ≤ truncatedMean F₀ w := by
    intro w hw
    rcases le_or_gt w w₀ with hle | hgt
    · rw [hν_zero w ⟨hw.1, hle⟩]
      exact truncatedMean_nonneg F₀ ⟨hw.1, hw.2.le⟩
    · obtain ⟨u, hu, rfl⟩ := hν_surj w ⟨hgt, hw.2⟩
      have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans hu.1.le, hu.2.le⟩
      have hv_Icc : v_k u ∈ Icc (0 : ℝ) 1 :=
        ⟨hm.v₀_mem.1.trans (hvk_Ioo u hu).1.le, (hvk_Ioo u hu).2.le⟩
      calc ∫ s in (0 : ℝ)..geomRank u (v_k u), ν s
          ≤ Real.sqrt (truncatedMean F₁ u * truncatedMean F₂ (v_k u)) :=
            hν_le u ⟨hu.1.le, hu.2⟩
        _ ≤ Real.sqrt (truncatedMean F₀ u * truncatedMean F₀ (v_k u)) :=
            Real.sqrt_le_sqrt (mul_le_mul
              (truncatedMean_le_of_mps F₀ F₁ hmps₁ hu_Icc)
              (truncatedMean_le_of_mps F₀ F₂ hmps₂ hv_Icc)
              (truncatedMean_nonneg F₂ hv_Icc)
              (truncatedMean_nonneg F₀ hu_Icc))
        _ ≤ truncatedMean F₀ (geomRank u (v_k u)) :=
            sqrt_truncatedMean_mul_le F₀ hshape hu_Icc hv_Icc
  have hν_iv01 : ∀ w ∈ Icc (0 : ℝ) 1, IntervalIntegrable ν volume 0 w := fun w hw ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1).mpr
      (hν_int.mono_set (Ioo_subset_Ioo_right hw.2))
  have hcum : ∀ w ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - F₀.quantileFn s) ≤ 0 := by
    have hdiff_iv : IntervalIntegrable (fun s ↦ ν s - F₀.quantileFn s) volume 0 1 :=
      (hν_iv01 1 ⟨zero_le_one, le_rfl⟩).sub
        (F₀.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    have hdiff_cont : ContinuousOn (fun w ↦ ∫ s in (0 : ℝ)..w, (ν s - F₀.quantileFn s))
        (Icc (0 : ℝ) 1) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' hdiff_iv left_mem_uIcc
      rwa [uIcc_of_le zero_le_one] at hp
    have hIco : ∀ w ∈ Ico (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - F₀.quantileFn s) ≤ 0 := by
      intro w hw
      rw [intervalIntegral.integral_sub (hν_iv01 w ⟨hw.1, hw.2.le⟩)
        (F₀.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨hw.1, hw.2.le⟩)]
      exact sub_nonpos.mpr (hcum_Ico w hw)
    intro w hw
    rcases hw.2.eq_or_lt with rfl | hlt
    · let yn : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      have hyn_Ico : ∀ n : ℕ, yn n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
        have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (zero_lt_one.trans hden)
        have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
        exact ⟨by dsimp [yn]; linarith, by dsimp [yn]; linarith⟩
      have hyn_lim : Tendsto yn atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
        rw [tendsto_nhdsWithin_iff, Metric.tendsto_atTop]
        refine ⟨fun ε hε ↦ ?_, Eventually.of_forall fun n ↦ ⟨(hyn_Ico n).1, (hyn_Ico n).2.le⟩⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hN_lt : 1 / ε < (n : ℝ) + 2 :=
          hN.trans_le (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
        have hlt_ε : 1 / ((n : ℝ) + 2) < ε :=
          (one_div_lt hden hε).mpr (by simpa [one_div] using hN_lt)
        rw [Real.dist_eq]
        dsimp [yn]
        rw [show 1 - 1 / ((n : ℝ) + 2) - 1 = -(1 / ((n : ℝ) + 2)) by ring, abs_neg,
          abs_of_pos (div_pos zero_lt_one hden)]
        exact hlt_ε
      have htend := (hdiff_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hyn_lim
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hIco (yn n) (hyn_Ico n))
    · exact hIco w ⟨hw.1, hlt⟩
  obtain ⟨_, hint_Φν, hle_q, hlt_q⟩ := quantilePath_le_and_lt
    hQ₀_meas hν_meas hQ₀_nn hν_nn F₀.integrableOn_quantileFn hν_int hcum hΦc hΦdec hΦcx
  have hΦ_meas : Measurable Φ := (hΦc.differentiable one_ne_zero).continuous.measurable
  obtain ⟨hint_prod, heq_prod⟩ := hν_dist Φ hΦ_meas hint_Φν
  dsimp only [unitSqMeasure] at hint_prod heq_prod
  refine ⟨hint_prod, by rw [heq_prod]; exact hle_q, fun hnt hΦ'_neg ↦ ?_⟩
  rw [heq_prod]
  refine hlt_q ?_ hΦ'_neg
  rcases hw₀_mem.1.eq_or_lt with hw₀_eq | hw₀_pos
  · -- w₀ = 0 forces u₀ = 0 and v₀ = 0
    have hu₀_zero : u₀ = 0 ∧ v₀ = 0 := by
      have h1 : Real.sqrt ((1 - u₀) * (1 - v₀)) = 1 := by
        dsimp [w₀, geomRank] at hw₀_eq; linarith
      have hsq : (1 - u₀) * (1 - v₀) = 1 := by
        have h := congrArg (· ^ 2) h1
        rwa [Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hm.u₀_mem.2.le)
          (sub_nonneg.mpr hm.v₀_mem.2.le)), one_pow] at h
      have hexp : 1 - u₀ - v₀ + u₀ * v₀ = 1 := by linarith
      rw [hm.mul_lowest_eq_zero] at hexp
      exact ⟨by linarith [hm.u₀_mem.1, hm.v₀_mem.1], by linarith [hm.u₀_mem.1, hm.v₀_mem.1]⟩
    rcases hnt with hnt₁ | hnt₂
    · obtain ⟨u_star, hu_star, hM₁_lt⟩ := exists_truncatedMean_lt_of_nontrivial F₀ F₁ hmps₁ hnt₁
      have hu_star_u₀ : u_star ∈ Ioo u₀ 1 := by rwa [hu₀_zero.1]
      let v_star := v_k u_star
      have hv_star : v_star ∈ Ioo (0 : ℝ) 1 := by
        have h := hvk_Ioo u_star hu_star_u₀
        rwa [hu₀_zero.2] at h
      let w_star := geomRank u_star v_star
      have hw_star : w_star ∈ Ioo (0 : ℝ) 1 := geomRank_mem_Ioo hu_star hv_star
      refine ⟨w_star, hw_star, ?_⟩
      rw [intervalIntegral.integral_sub (hν_iv01 w_star ⟨hw_star.1.le, hw_star.2.le⟩)
        (F₀.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨hw_star.1.le, hw_star.2.le⟩),
        sub_lt_zero]
      have hM₂_le := truncatedMean_le_of_mps F₀ F₂ hmps₂ ⟨hv_star.1.le, hv_star.2.le⟩
      have hM₀v_pos := truncatedMean_pos_of_pos F₀ hv_star.1 hv_star.2.le
      have hprod_lt : truncatedMean F₁ u_star * truncatedMean F₂ v_star <
          truncatedMean F₀ u_star * truncatedMean F₀ v_star :=
        calc truncatedMean F₁ u_star * truncatedMean F₂ v_star
            ≤ truncatedMean F₁ u_star * truncatedMean F₀ v_star :=
              mul_le_mul_of_nonneg_left hM₂_le
                (truncatedMean_nonneg F₁ ⟨hu_star.1.le, hu_star.2.le⟩)
          _ < truncatedMean F₀ u_star * truncatedMean F₀ v_star :=
              mul_lt_mul_of_pos_right hM₁_lt hM₀v_pos
      calc ∫ s in (0 : ℝ)..w_star, ν s
          ≤ Real.sqrt (truncatedMean F₁ u_star * truncatedMean F₂ v_star) :=
            hν_le u_star ⟨hu_star_u₀.1.le, hu_star_u₀.2⟩
        _ < Real.sqrt (truncatedMean F₀ u_star * truncatedMean F₀ v_star) :=
            Real.sqrt_lt_sqrt (mul_nonneg (truncatedMean_nonneg F₁ ⟨hu_star.1.le, hu_star.2.le⟩)
              (truncatedMean_nonneg F₂ ⟨hv_star.1.le, hv_star.2.le⟩)) hprod_lt
        _ ≤ truncatedMean F₀ w_star :=
            sqrt_truncatedMean_mul_le F₀ hshape ⟨hu_star.1.le, hu_star.2.le⟩
              ⟨hv_star.1.le, hv_star.2.le⟩
    · obtain ⟨v_star, hv_star, hM₂_lt⟩ := exists_truncatedMean_lt_of_nontrivial F₀ F₂ hmps₂ hnt₂
      have hivt := intermediate_value_Icc hm.u₀_mem.2.le hm.continuousOn_match
      rw [hm.match_lowest, hm.match_one, hu₀_zero.1, hu₀_zero.2] at hivt
      obtain ⟨u_star, hu_star_Icc, hvu_eq⟩ := hivt ⟨hv_star.1.le, hv_star.2.le⟩
      have hu_star : u_star ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hu_star_Icc.1 ?_, lt_of_le_of_ne hu_star_Icc.2 ?_⟩
        · intro heq
          rw [← heq, ← hu₀_zero.1, hm.match_lowest, hu₀_zero.2] at hvu_eq
          linarith [hv_star.1]
        · intro heq
          rw [heq, hm.match_one] at hvu_eq
          linarith [hv_star.2]
      have hu_star_u₀ : u_star ∈ Ioo u₀ 1 := by rwa [hu₀_zero.1]
      let w_star := geomRank u_star (v_k u_star)
      have hw_star : w_star ∈ Ioo (0 : ℝ) 1 := by
        dsimp [w_star]; rw [hvu_eq]; exact geomRank_mem_Ioo hu_star hv_star
      refine ⟨w_star, hw_star, ?_⟩
      rw [intervalIntegral.integral_sub (hν_iv01 w_star ⟨hw_star.1.le, hw_star.2.le⟩)
        (F₀.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨hw_star.1.le, hw_star.2.le⟩),
        sub_lt_zero]
      have hM₁_le := truncatedMean_le_of_mps F₀ F₁ hmps₁ ⟨hu_star.1.le, hu_star.2.le⟩
      have hM₀u_pos := truncatedMean_pos_of_pos F₀ hu_star.1 hu_star.2.le
      have hprod_lt : truncatedMean F₁ u_star * truncatedMean F₂ (v_k u_star) <
          truncatedMean F₀ u_star * truncatedMean F₀ (v_k u_star) := by
        rw [hvu_eq]
        calc truncatedMean F₁ u_star * truncatedMean F₂ v_star
            ≤ truncatedMean F₀ u_star * truncatedMean F₂ v_star :=
              mul_le_mul_of_nonneg_right hM₁_le
                (truncatedMean_nonneg F₂ ⟨hv_star.1.le, hv_star.2.le⟩)
          _ < truncatedMean F₀ u_star * truncatedMean F₀ v_star :=
              mul_lt_mul_of_pos_left hM₂_lt hM₀u_pos
      calc ∫ s in (0 : ℝ)..w_star, ν s
          ≤ Real.sqrt (truncatedMean F₁ u_star * truncatedMean F₂ (v_k u_star)) :=
            hν_le u_star ⟨hu_star_u₀.1.le, hu_star_u₀.2⟩
        _ < Real.sqrt (truncatedMean F₀ u_star * truncatedMean F₀ (v_k u_star)) :=
            Real.sqrt_lt_sqrt (mul_nonneg (truncatedMean_nonneg F₁ ⟨hu_star.1.le, hu_star.2.le⟩)
              (by rw [hvu_eq]; exact truncatedMean_nonneg F₂ ⟨hv_star.1.le, hv_star.2.le⟩))
              hprod_lt
        _ ≤ truncatedMean F₀ w_star := by
            dsimp [w_star]
            exact sqrt_truncatedMean_mul_le F₀ hshape ⟨hu_star.1.le, hu_star.2.le⟩
              (by rw [hvu_eq]; exact ⟨hv_star.1.le, hv_star.2.le⟩)
  · -- w₀ > 0 gives an immediate strict gap at w₀ ∈ Ioo 0 1
    refine ⟨w₀, ⟨hw₀_pos, hw₀_mem.2⟩, ?_⟩
    rw [intervalIntegral.integral_sub (hν_iv01 w₀ ⟨hw₀_pos.le, hw₀_mem.2.le⟩)
      (F₀.intervalIntegrable_quantileFn ⟨le_rfl, zero_le_one⟩ ⟨hw₀_pos.le, hw₀_mem.2.le⟩),
      hν_zero w₀ ⟨hw₀_pos.le, le_rfl⟩, zero_sub, neg_lt_zero]
    exact truncatedMean_pos_of_pos F₀ hw₀_pos hw₀_mem.2.le

private theorem expNeg_test_props :
    ContDiff ℝ 1 (fun z : ℝ ↦ Real.exp (-z)) ∧
      Antitone (fun z : ℝ ↦ Real.exp (-z)) ∧
      ConvexOn ℝ univ (fun z : ℝ ↦ Real.exp (-z)) ∧
      (∀ z : ℝ, deriv (fun w : ℝ ↦ Real.exp (-w)) z < 0) := by
  refine ⟨Real.contDiff_exp.comp contDiff_neg,
    fun x y hxy ↦ Real.exp_le_exp.mpr (neg_le_neg hxy), ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [show -(p * x + q * y) = p * (-x) + q * (-y) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) hp hq hpq
  · intro z
    have hd : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-z)) z :=
      ((hasDerivAt_neg z).exp).congr_deriv (by ring)
    rw [hd.deriv]
    linarith [Real.exp_pos (-z)]

private theorem const_quantile_peace_integral {m : ℝ} (hm : 0 ≤ m) :
    2 * ∫ w in (0 : ℝ)..1, (1 - w) * Real.exp (-quantileExposure (fun _ ↦ m) w) =
      2 / (2 + m) := by
  have hcongr : ∫ w in (0 : ℝ)..1, (1 - w) * Real.exp (-quantileExposure (fun _ ↦ m) w) =
      ∫ w in (0 : ℝ)..1, (1 - w) ^ (1 + m) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have h1w : 0 < 1 - w := sub_pos.mpr hw.2
    have hZ : quantileExposure (fun _ ↦ m) w = -m * Real.log (1 - w) := by
      have hd : ∀ v ∈ uIcc (0 : ℝ) w,
          HasDerivAt (fun y ↦ -m * Real.log (1 - y)) (m / (1 - v)) v := by
        intro v hv
        rw [uIcc_of_le hw.1.le] at hv
        have hv1 : 0 < 1 - v := by linarith [hv.2, hw.2]
        exact ((((hasDerivAt_id' v).const_sub 1).log hv1.ne').const_mul (-m)).congr_deriv (by ring)
      have hcont : ContinuousOn (fun v ↦ m / (1 - v)) (uIcc (0 : ℝ) w) := by
        rw [uIcc_of_le hw.1.le]
        exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun v hv ↦ (by linarith [hv.2, hw.2] : (0 : ℝ) < 1 - v).ne'
      rw [quantileExposure, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        hcont.intervalIntegrable]
      simp
    rw [hZ, show -(-m * Real.log (1 - w)) = Real.log (1 - w) * m by ring,
      ← Real.rpow_def_of_pos h1w m]
    have hpow := Real.rpow_add h1w 1 m
    rw [Real.rpow_one] at hpow
    exact hpow.symm
  have hr2 : (2 : ℝ) + m ≠ 0 := by linarith
  have hd : ∀ w ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ -(1 - y) ^ (2 + m) / (2 + m)) ((1 - w) ^ (1 + m)) w := by
    intro w _
    have h1 : HasDerivAt (fun y ↦ 1 - y) (-1) w := (hasDerivAt_id' w).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (2 + m)) ((2 + m) * (1 - w) ^ (2 + m - 1)) (1 - w) :=
      Real.hasDerivAt_rpow_const (Or.inr (by linarith))
    refine ((h2.comp w h1).neg.div_const (2 + m)).congr_deriv ?_
    rw [show (2 : ℝ) + m - 1 = 1 + m by ring]
    field_simp [hr2]
  have hcont : Continuous (fun w : ℝ ↦ (1 - w) ^ (1 + m)) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1),
    sub_zero, sub_self, Real.one_rpow, Real.zero_rpow hr2]
  ring

/-- **Shape-Free Any-Information-Beats-None Harmonic Bound** (`main.tex`, Appendix C, Proof of
Corollary 1; `online.tex`, Online Appendix OE, Proof of Proposition OE.2): for ANY
`F₁, F₂ : RegularValueDist` (with no shape assumption and possibly distinct means) and ANY
rank-matched pair `(b₁, b₂)` for `(F₁, F₂)`,
$$\frac{2}{2 + \sqrt{\mu_1 \mu_2}} <
  \int_{(0, 1)^2} \exp\bigl(-\min(b_1(p_1), b_2(p_2))\bigr)\,dp.$$ -/
theorem rankMatched_anyInfoBeatsNone
    (F₁ F₂ : RegularValueDist) {u₀ v₀ : ℝ} {v_k b₁ b₂ : ℝ → ℝ}
    (hm : IsRankMatchedPair F₁ F₂ u₀ v₀ v_k b₁ b₂) :
    2 / (2 + Real.sqrt (F₁.mean * F₂.mean)) <
      ∫ p : ℝ × ℝ, Real.exp (-min (b₁ p.1) (b₂ p.2))
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  obtain ⟨ν, hν_meas, hν_nn, hν_int, hν_zero, hν_le, hν_surj, hν_dist, _, _⟩ :=
    exists_harmonicQuantile_of_rankMatched hm
  let m := Real.sqrt (F₁.mean * F₂.mean)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (mul_pos F₁.mean_pos F₂.mean_pos)
  let w₀ := geomRank u₀ v₀
  have hvk_Ioo : ∀ u ∈ Ioo u₀ 1, v_k u ∈ Ioo v₀ 1 := fun u hu ↦ by
    rw [← hm.match_lowest, ← hm.match_one]
    exact ⟨hm.strictMonoOn_match ⟨le_rfl, hm.u₀_mem.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1,
      hm.strictMonoOn_match ⟨hu.1.le, hu.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
  have hν_iv01 : ∀ w ∈ Icc (0 : ℝ) 1, IntervalIntegrable ν volume 0 w := fun w hw ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1).mpr
      (hν_int.mono_set (Ioo_subset_Ioo_right hw.2))
  have hstrict_on_Ioo : ∀ u ∈ Ioo u₀ 1,
      ∫ s in (0 : ℝ)..geomRank u (v_k u), ν s < m * geomRank u (v_k u) := by
    intro u hu
    have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu.1, hu.2⟩
    have hv_01 : v_k u ∈ Ioo (0 : ℝ) 1 :=
      ⟨hm.v₀_mem.1.trans_lt (hvk_Ioo u hu).1, (hvk_Ioo u hu).2⟩
    have hM₁_lt := truncatedMean_lt_mul_mean F₁ hu_01
    have hM₂_lt := truncatedMean_lt_mul_mean F₂ hv_01
    have hprod_lt : truncatedMean F₁ u * truncatedMean F₂ (v_k u) <
        (F₁.mean * F₂.mean) * (u * v_k u) := by
      have hmul : truncatedMean F₁ u * truncatedMean F₂ (v_k u) <
          (u * F₁.mean) * (v_k u * F₂.mean) :=
        mul_lt_mul'' hM₁_lt hM₂_lt (truncatedMean_nonneg F₁ ⟨hu_01.1.le, hu_01.2.le⟩)
          (truncatedMean_nonneg F₂ ⟨hv_01.1.le, hv_01.2.le⟩)
      linarith
    calc ∫ s in (0 : ℝ)..geomRank u (v_k u), ν s
        ≤ Real.sqrt (truncatedMean F₁ u * truncatedMean F₂ (v_k u)) := hν_le u ⟨hu.1.le, hu.2⟩
      _ < Real.sqrt ((F₁.mean * F₂.mean) * (u * v_k u)) :=
          Real.sqrt_lt_sqrt (mul_nonneg (truncatedMean_nonneg F₁ ⟨hu_01.1.le, hu_01.2.le⟩)
            (truncatedMean_nonneg F₂ ⟨hv_01.1.le, hv_01.2.le⟩)) hprod_lt
      _ = m * Real.sqrt (u * v_k u) :=
          Real.sqrt_mul (mul_nonneg F₁.mean_nonneg F₂.mean_nonneg) _
      _ ≤ m * geomRank u (v_k u) :=
          mul_le_mul_of_nonneg_left
            (sqrt_mul_le_geomRank ⟨hu_01.1.le, hu_01.2.le⟩ ⟨hv_01.1.le, hv_01.2.le⟩) hm_pos.le
  have hcum_Ico : ∀ w ∈ Ico (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - m) ≤ 0 := by
    intro w hw
    rw [intervalIntegral.integral_sub (hν_iv01 w ⟨hw.1, hw.2.le⟩) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm w m, sub_nonpos]
    rcases le_or_gt w w₀ with hle | hgt
    · rw [hν_zero w ⟨hw.1, hle⟩]; exact mul_nonneg hm_pos.le hw.1
    · obtain ⟨u, hu, rfl⟩ := hν_surj w ⟨hgt, hw.2⟩
      exact (hstrict_on_Ioo u hu).le
  have hcum : ∀ w ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - m) ≤ 0 := by
    have hdiff_iv : IntervalIntegrable (fun s ↦ ν s - m) volume 0 1 :=
      (hν_iv01 1 ⟨zero_le_one, le_rfl⟩).sub intervalIntegrable_const
    have hdiff_cont : ContinuousOn (fun w ↦ ∫ s in (0 : ℝ)..w, (ν s - m)) (Icc (0 : ℝ) 1) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' hdiff_iv left_mem_uIcc
      rwa [uIcc_of_le zero_le_one] at hp
    intro w hw
    rcases hw.2.eq_or_lt with rfl | hlt
    · let yn : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      have hyn_Ico : ∀ n : ℕ, yn n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
        have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (zero_lt_one.trans hden)
        have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
        exact ⟨by dsimp [yn]; linarith, by dsimp [yn]; linarith⟩
      have hyn_lim : Tendsto yn atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
        rw [tendsto_nhdsWithin_iff, Metric.tendsto_atTop]
        refine ⟨fun ε hε ↦ ?_, Eventually.of_forall fun n ↦ ⟨(hyn_Ico n).1, (hyn_Ico n).2.le⟩⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hN_lt : 1 / ε < (n : ℝ) + 2 :=
          hN.trans_le (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
        have hlt_ε : 1 / ((n : ℝ) + 2) < ε :=
          (one_div_lt hden hε).mpr (by simpa [one_div] using hN_lt)
        rw [Real.dist_eq]
        dsimp [yn]
        rw [show 1 - 1 / ((n : ℝ) + 2) - 1 = -(1 / ((n : ℝ) + 2)) by ring, abs_neg,
          abs_of_pos (div_pos zero_lt_one hden)]
        exact hlt_ε
      exact le_of_tendsto ((hdiff_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hyn_lim)
        (Eventually.of_forall fun n ↦ hcum_Ico (yn n) (hyn_Ico n))
    · exact hcum_Ico w ⟨hw.1, hlt⟩
  let Φ : ℝ → ℝ := fun z ↦ Real.exp (-z)
  obtain ⟨hΦc, hΦdec, hΦcx, hΦ'_neg⟩ := expNeg_test_props
  have hm_int : IntegrableOn (fun _ : ℝ ↦ m) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  obtain ⟨_, hint_Φν, _, hlt_q⟩ := quantilePath_le_and_lt
    measurable_const hν_meas (fun _ _ ↦ hm_pos.le) hν_nn hm_int hν_int hcum hΦc hΦdec hΦcx
  have hΦ_meas : Measurable Φ := (Real.continuous_exp.comp continuous_neg).measurable
  obtain ⟨_, heq_prod⟩ := hν_dist Φ hΦ_meas hint_Φν
  dsimp only [unitSqMeasure] at heq_prod
  let u_mid := (u₀ + 1) / 2
  have hu_mid : u_mid ∈ Ioo u₀ 1 :=
    ⟨by dsimp [u_mid]; linarith [hm.u₀_mem.2], by dsimp [u_mid]; linarith [hm.u₀_mem.2]⟩
  let w_mid := geomRank u_mid (v_k u_mid)
  have hw_mid : w_mid ∈ Ioo (0 : ℝ) 1 :=
    geomRank_mem_Ioo ⟨hm.u₀_mem.1.trans_lt hu_mid.1, hu_mid.2⟩
      ⟨hm.v₀_mem.1.trans_lt (hvk_Ioo u_mid hu_mid).1, (hvk_Ioo u_mid hu_mid).2⟩
  have hstrict_mid : ∫ s in (0 : ℝ)..w_mid, (ν s - m) < 0 := by
    rw [intervalIntegral.integral_sub (hν_iv01 w_mid ⟨hw_mid.1.le, hw_mid.2.le⟩)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_comm w_mid m, sub_lt_zero]
    exact hstrict_on_Ioo u_mid hu_mid
  have hlt := hlt_q ⟨w_mid, hw_mid, hstrict_mid⟩ hΦ'_neg
  rwa [const_quantile_peace_integral hm_pos.le, ← heq_prod] at hlt

private theorem measurable_quantileFn_of_dist (F : RegularValueDist) : Measurable F.quantileFn := by
  let f₁ := (Ico (0 : ℝ) 1).piecewise F.quantileFn (fun _ ↦ 0)
  have hf₁ : Measurable f₁ :=
    F.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico
  let f₂ : ℝ → ℝ := fun u ↦
    if u ≤ 0 then sInf (Measure.support F.μ) else if u = 1 then F.quantileFn 1 else sInf ∅
  have hf₂ : Measurable f₂ :=
    Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
  have heq : F.quantileFn = fun u ↦ if u ∈ Ico (0 : ℝ) 1 then f₁ u else f₂ u := by
    ext u
    by_cases hu : u ∈ Ico (0 : ℝ) 1
    · simp [f₁, hu]
    · simp only [hu, ↓reduceIte, f₂]
      by_cases h0 : u ≤ 0
      · simp [RegularValueDist.quantileFn, quantile, h0]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : u = 1
        · simp [h1]
        · have hgt1 : 1 < u := lt_of_le_of_ne
            (not_lt.mp fun hlt ↦ hu ⟨(not_le.mp h0).le, hlt⟩) (Ne.symm h1)
          have hempty : {x : ℝ | u ≤ ProbabilityTheory.cdf F.μ x} = ∅ := by
            ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact (ProbabilityTheory.cdf_le_one F.μ x).trans_lt hgt1
          simp [RegularValueDist.quantileFn, quantile, h0, h1, hempty]
  rw [heq]; exact Measurable.ite measurableSet_Ico hf₁ hf₂

private theorem integrableOn_and_integral_one_sub_mul_quantileExposure
    {ν : ℝ → ℝ} (hν_meas : Measurable ν)
    (hν_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ ν s)
    (hν_int : IntegrableOn ν (Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (fun u ↦ (1 - u) * quantileExposure ν u) (Ioo (0 : ℝ) 1) volume ∧
      2 * ∫ u in (0 : ℝ)..1, (1 - u) * quantileExposure ν u =
        ∫ s in (0 : ℝ)..1, (1 - s) * ν s := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) 1)
  have h1s_int : IntegrableOn (fun s ↦ (1 - s) * ν s) (Ioo (0 : ℝ) 1) volume := by
    refine hν_int.mono' ((measurable_const.sub measurable_id).mul hν_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
    rw [Real.norm_of_nonneg (mul_nonneg h1s (hν_nn s hs))]
    exact mul_le_of_le_one_left (hν_nn s hs) (by linarith [hs.1])
  have hiv : ∀ u ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun s ↦ ν s / (1 - s)) volume 0 u := by
    intro u hu
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1]
    have hsub : Ioo 0 u ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hu.2.le
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    refine (((hν_int.mono_set hsub).norm).const_mul (1 / (1 - u))).mono'
      (hν_meas.div (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1s : 0 < 1 - s := by linarith [hs.2, hu.2]
    rw [Real.norm_of_nonneg (div_nonneg (hν_nn s (hsub hs)) h1s.le),
      Real.norm_of_nonneg (hν_nn s (hsub hs))]
    calc ν s / (1 - s) ≤ ν s / (1 - u) :=
          div_le_div_of_nonneg_left (hν_nn s (hsub hs)) h1u (by linarith [hs.2])
      _ = 1 / (1 - u) * ν s := by ring
  have hZ_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ quantileExposure ν u := by
    intro u hu
    rw [quantileExposure, intervalIntegral.integral_of_le hu.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (hν_nn s ⟨hs.1, hs.2.trans hu.2⟩) (by linarith [hs.2, hu.2])
  have hZ_cont : ContinuousOn (quantileExposure ν) (Ico (0 : ℝ) 1) := by
    intro u hu
    let u₁ := (u + 1) / 2
    have hu_lt : u < u₁ := by dsimp [u₁]; linarith [hu.2]
    have hu₁ : u₁ ∈ Ico (0 : ℝ) 1 :=
      ⟨by dsimp [u₁]; linarith [hu.1, hu.2], by dsimp [u₁]; linarith [hu.2]⟩
    have hc₁ := intervalIntegral.continuousOn_primitive_interval' (hiv u₁ hu₁) left_mem_uIcc
    rw [uIcc_of_le hu₁.1] at hc₁
    refine (hc₁ u ⟨hu.1, hu_lt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio u₁, isOpen_Iio, hu_lt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
  let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p ↦ ENNReal.ofReal ((1 - p.1) * (ν p.2 / (1 - p.2))))
  have hK_meas : Measurable K :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_fst).mul
      ((hν_meas.comp measurable_snd).div (measurable_const.sub measurable_snd)))).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hslice_u : (fun u ↦ ENNReal.ofReal ((1 - u) * quantileExposure ν u)) =ᵐ[μ₁]
      fun u ↦ ∫⁻ s, K (u, s) ∂μ₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have hint_u : IntegrableOn (fun s ↦ ν s / (1 - s)) (Ioo 0 u) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mp (hiv u ⟨hu.1.le, hu.2⟩)
    have hnn_int : 0 ≤ᵐ[volume.restrict (Ioo 0 u)] fun s ↦ (1 - u) * (ν s / (1 - s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg h1u (div_nonneg (hν_nn s ⟨hs.1, hs.2.trans hu.2⟩) (by linarith [hs.2, hu.2]))
    rw [quantileExposure, intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint_u.const_mul (1 - u)) hnn_int]
    have hsub : Iio u ∩ Ioo (0 : ℝ) 1 = Ioo 0 u := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    have hcongr : ∀ s ∈ Ioo (0 : ℝ) 1, K (u, s) =
        (Iio u).indicator (fun s ↦ ENNReal.ofReal ((1 - u) * (ν s / (1 - s)))) s := by
      intro s _; by_cases hsu : s < u <;> simp [K, hsu]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hsub]
  have hslice_s : (fun s ↦ ∫⁻ u, K (u, s) ∂μ₁) =ᵐ[μ₁]
      fun s ↦ ENNReal.ofReal ((1 / 2) * ((1 - s) * ν s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hsub : Ioi s ∩ Ioo (0 : ℝ) 1 = Ioo s 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩
    have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1, K (u, s) =
        (Ioi s).indicator (fun u ↦ ENNReal.ofReal ((1 - u) * (ν s / (1 - s)))) u := by
      intro u _; by_cases hsu : s < u <;> simp [K, hsu]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hsub]
    have hint_u : IntegrableOn (fun u ↦ (1 - u) * (ν s / (1 - s))) (Ioo s 1) volume :=
      (((continuous_const.sub continuous_id).mul continuous_const).continuousOn
        |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hnn_u : 0 ≤ᵐ[volume.restrict (Ioo s 1)] fun u ↦ (1 - u) * (ν s / (1 - s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (sub_nonneg.mpr hu.2.le) (div_nonneg (hν_nn s hs) h1s.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_mul_const]
    have hlin : ∫ u in s..1, (1 - u) = (1 - s) ^ 2 / 2 := by
      have hd : ∀ u ∈ uIcc s 1, HasDerivAt (fun w ↦ -(1 - w) ^ 2 / 2) (1 - u) u := fun u _ ↦ by
        refine ((((hasDerivAt_id' u).const_sub 1).pow 2).neg.div_const 2).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable s 1)]
      ring
    rw [hlin]
    congr 1
    field_simp [h1s.ne']
  have htonelli : ∫⁻ u, ENNReal.ofReal ((1 - u) * quantileExposure ν u) ∂μ₁ =
      ENNReal.ofReal ((1 / 2) * ∫ s in Ioo (0 : ℝ) 1, (1 - s) * ν s) := by
    have hnn_rhs : 0 ≤ᵐ[μ₁] fun s ↦ (1 / 2) * ((1 - s) * ν s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hs.2.le) (hν_nn s hs))
    rw [lintegral_congr_ae hslice_u, ← lintegral_prod _ hK_meas.aemeasurable,
      lintegral_prod_symm _ hK_meas.aemeasurable, lintegral_congr_ae hslice_s,
      ← ofReal_integral_eq_lintegral_ofReal (h1s_int.const_mul (1 / 2)) hnn_rhs,
      integral_const_mul]
  have hint_lhs : IntegrableOn (fun u ↦ (1 - u) * quantileExposure ν u) (Ioo (0 : ℝ) 1) volume := by
    have hc : ContinuousOn (fun u ↦ (1 - u) * quantileExposure ν u) (Ioo (0 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).mul (hZ_cont.mono Ioo_subset_Ico_self)
    refine ⟨hc.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hae_enorm : (fun u ↦ ‖(1 - u) * quantileExposure ν u‖ₑ) =ᵐ[μ₁]
        fun u ↦ ENNReal.ofReal ((1 - u) * quantileExposure ν u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact Real.enorm_eq_ofReal (mul_nonneg (sub_nonneg.mpr hu.2.le) (hZ_nn u ⟨hu.1.le, hu.2⟩))
    rw [lintegral_congr_ae hae_enorm, htonelli]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_lhs, ?_⟩
  have hnn_lhs : 0 ≤ᵐ[μ₁] fun u ↦ (1 - u) * quantileExposure ν u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (sub_nonneg.mpr hu.2.le) (hZ_nn u ⟨hu.1.le, hu.2⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs] at htonelli
  have hlhs_nn : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, (1 - u) * quantileExposure ν u :=
    setIntegral_nonneg_of_ae_restrict hnn_lhs
  have hrhs_nn : 0 ≤ (1 / 2) * ∫ s in Ioo (0 : ℝ) 1, (1 - s) * ν s :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (sub_nonneg.mpr hs.2.le) (hν_nn s hs))
  have heq_real : ∫ u in Ioo (0 : ℝ) 1, (1 - u) * quantileExposure ν u =
      (1 / 2) * ∫ s in Ioo (0 : ℝ) 1, (1 - s) * ν s := by
    have h := congrArg ENNReal.toReal htonelli
    rwa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] at h
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, heq_real]
  ring

private theorem integral_truncatedMean_eq (F : RegularValueDist) :
    ∫ u in (0 : ℝ)..1, truncatedMean F u = ∫ s in (0 : ℝ)..1, (1 - s) * F.quantileFn s := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) 1)
  let q := (Ico (0 : ℝ) 1).piecewise F.quantileFn (fun _ ↦ 0)
  have hq_meas : Measurable q :=
    F.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico
  have hq_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F.quantileFn s := fun s hs ↦
    F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport ⟨hs.1.le, hs.2⟩).1
  have h1s_int : IntegrableOn (fun s ↦ (1 - s) * F.quantileFn s) (Ioo (0 : ℝ) 1) volume := by
    refine F.integrableOn_quantileFn.mono'
      ((measurable_const.sub measurable_id).mul
        (measurable_quantileFn_of_dist F)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) (hq_nn s hs))]
    exact mul_le_of_le_one_left (hq_nn s hs) (by linarith [hs.1])
  let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ ENNReal.ofReal (q p.2))
  have hK_meas : Measurable K :=
    (ENNReal.measurable_ofReal.comp (hq_meas.comp measurable_snd)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hslice_u : (fun u ↦ ENNReal.ofReal (truncatedMean F u)) =ᵐ[μ₁]
      fun u ↦ ∫⁻ s, K (u, s) ∂μ₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hint_u : IntegrableOn F.quantileFn (Ioo (0 : ℝ) u) volume :=
      F.integrableOn_quantileFn.mono_set (Ioo_subset_Ioo_right hu.2.le)
    have hnn_u : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) u)] F.quantileFn := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hq_nn s ⟨hs.1, hs.2.trans hu.2⟩
    rw [truncatedMean, intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hint_u hnn_u]
    have hsub : Iio u ∩ Ioo (0 : ℝ) 1 = Ioo 0 u := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    have hcongr : ∀ s ∈ Ioo (0 : ℝ) 1, K (u, s) =
        (Iio u).indicator (fun s ↦ ENNReal.ofReal (F.quantileFn s)) s := by
      intro s hs
      have hqs : q s = F.quantileFn s := piecewise_eq_of_mem _ _ _ ⟨hs.1.le, hs.2⟩
      by_cases hsu : s < u <;> simp [K, hsu, hqs]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hsub]
  have hslice_s : (fun s ↦ ∫⁻ u, K (u, s) ∂μ₁) =ᵐ[μ₁]
      fun s ↦ ENNReal.ofReal ((1 - s) * F.quantileFn s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hqs : q s = F.quantileFn s := piecewise_eq_of_mem _ _ _ ⟨hs.1.le, hs.2⟩
    have hsub : Ioi s ∩ Ioo (0 : ℝ) 1 = Ioo s 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩
    have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1, K (u, s) =
        (Ioi s).indicator (fun _ ↦ ENNReal.ofReal (F.quantileFn s)) u := by
      intro u _; by_cases hsu : s < u <;> simp [K, hsu, hqs]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_indicator_const measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi, hsub,
      Real.volume_Ioo, ← ENNReal.ofReal_mul (hq_nn s hs), mul_comm]
  have htm_int : IntegrableOn (truncatedMean F) (Ioo (0 : ℝ) 1) volume :=
    (continuousOn_truncatedMean F).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have htm_nn : 0 ≤ᵐ[μ₁] truncatedMean F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact truncatedMean_nonneg F ⟨hu.1.le, hu.2.le⟩
  have h1s_nn : 0 ≤ᵐ[μ₁] fun s ↦ (1 - s) * F.quantileFn s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (sub_nonneg.mpr hs.2.le) (hq_nn s hs)
  have htonelli : ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1, truncatedMean F u) =
      ENNReal.ofReal (∫ s in Ioo (0 : ℝ) 1, (1 - s) * F.quantileFn s) := by
    rw [ofReal_integral_eq_lintegral_ofReal htm_int htm_nn, lintegral_congr_ae hslice_u,
      ← lintegral_prod _ hK_meas.aemeasurable, lintegral_prod_symm _ hK_meas.aemeasurable,
      lintegral_congr_ae hslice_s, ← ofReal_integral_eq_lintegral_ofReal h1s_int h1s_nn]
  have heq_real : ∫ u in Ioo (0 : ℝ) 1, truncatedMean F u =
      ∫ s in Ioo (0 : ℝ) 1, (1 - s) * F.quantileFn s := by
    have h := congrArg ENNReal.toReal htonelli
    rwa [ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict htm_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict h1s_nn)] at h
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, heq_real]

private theorem integral_truncatedMean_lt_of_nontrivial (F₀ F₁ : RegularValueDist)
    (hmps : IsMeanPreservingSpread F₀.μ F₁.μ) (hnt : IsNontrivialComparison F₀.μ F₁.μ) :
    ∫ u in (0 : ℝ)..1, truncatedMean F₁ u < ∫ u in (0 : ℝ)..1, truncatedMean F₀ u := by
  obtain ⟨u_star, hu_star, hlt_star⟩ := exists_truncatedMean_lt_of_nontrivial F₀ F₁ hmps hnt
  let Δ : ℝ → ℝ := fun u ↦ truncatedMean F₀ u - truncatedMean F₁ u
  have hΔ_cont : ContinuousOn Δ (Icc (0 : ℝ) 1) :=
    (continuousOn_truncatedMean F₀).sub (continuousOn_truncatedMean F₁)
  have hΔ_int : IntegrableOn Δ (Ioo (0 : ℝ) 1) volume :=
    hΔ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hΔ_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] Δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact sub_nonneg.mpr (truncatedMean_le_of_mps F₀ F₁ hmps ⟨hu.1.le, hu.2.le⟩)
  have hΔ_pos_star : 0 < Δ u_star := sub_pos.mpr hlt_star
  have hnhds : {u : ℝ | 0 < Δ u} ∈ 𝓝 u_star :=
    ((hΔ_cont.mono Ioo_subset_Icc_self).continuousAt
      (isOpen_Ioo.mem_nhds hu_star)).preimage_mem_nhds
      ((isOpen_lt continuous_const continuous_id).mem_nhds hΔ_pos_star)
  obtain ⟨l, r, hlr, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hu_star) hnhds)
  have hpos_int : 0 < ∫ u in Ioo (0 : ℝ) 1, Δ u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hΔ_nn hΔ_int]
    have hvol : 0 < volume (Ioo l r) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlr.1.trans hlr.2))
    exact lt_of_lt_of_le hvol (measure_mono fun u hu ↦ ⟨(hsub hu).2.ne', (hsub hu).1⟩)
  have hiv₀ : IntervalIntegrable (truncatedMean F₀) volume 0 1 :=
    (continuousOn_truncatedMean F₀).intervalIntegrable_of_Icc zero_le_one
  have hiv₁ : IntervalIntegrable (truncatedMean F₁) volume 0 1 :=
    (continuousOn_truncatedMean F₁).intervalIntegrable_of_Icc zero_le_one
  have hsub_eq :
      (∫ u in (0 : ℝ)..1, truncatedMean F₀ u) - ∫ u in (0 : ℝ)..1, truncatedMean F₁ u =
        ∫ u in Ioo (0 : ℝ) 1, Δ u := by
    rw [← intervalIntegral.integral_sub hiv₀ hiv₁, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  linarith

/-- Symmetric baseline planned exposure $Z_{F_0}$ is integrable with strictly positive expectation
equal to $\int_0^1 (1 - u) F_0^{-1}(u)\,du$ (`online.tex`, Online Appendix OD, Proof of
Proposition OD.1(i)). -/
theorem baseline_mean_exposure_pos (F₀ : RegularValueDist) :
    Integrable (firstConcessionExposure F₀) (F₀.μ.prod F₀.μ) ∧
      0 < ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ) ∧
      ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ) =
        ∫ u in (0 : ℝ)..1, (1 - u) * F₀.quantileFn u := by
  have hbdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |z| ≤ C + D * z :=
    ⟨0, 1, fun z hz ↦ by rw [abs_of_nonneg hz]; ring_nf; exact le_rfl⟩
  obtain ⟨hint₀, hexp₀⟩ := firstConcessionExposure_expectation_eq F₀ (Φ := id) measurable_id hbdd
  dsimp only [id_eq] at hint₀ hexp₀
  have hnn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F₀.quantileFn s := fun s hs ↦
    F₀.θMin_nonneg.trans (F₀.quantileFn_mem_halfOpenSupport ⟨hs.1.le, hs.2⟩).1
  have hval : ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ) =
      ∫ u in (0 : ℝ)..1, (1 - u) * F₀.quantileFn u := by
    rw [hexp₀]
    exact (integrableOn_and_integral_one_sub_mul_quantileExposure
      (measurable_quantileFn_of_dist F₀) hnn F₀.integrableOn_quantileFn).2
  have hpos : 0 < ∫ u in (0 : ℝ)..1, truncatedMean F₀ u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuousOn_truncatedMean F₀).intervalIntegrable_of_Icc zero_le_one)
      (fun u hu ↦ truncatedMean_pos_of_pos F₀ hu.1 hu.2.le) zero_lt_one
  refine ⟨hint₀, ?_, hval⟩
  rw [hval, ← integral_truncatedMean_eq F₀]
  exact hpos

/-- **Shape-Free Expected Exposure Reduction** (`online.tex`, Online Appendix OD, Proof of
Proposition OD.1(i)): without `HasConvexBaselineExposure F₀`, for any mean-preserving spreads
`F₁, F₂` of `F₀` and any rank-matched pair `(b₁, b₂)` for `(F₁, F₂)`, `min (b₁ U₁) (b₂ U₂)` is
integrable with expectation at most $\mathbb E[Z_{F_0}]$, strictly so whenever `F₁` or `F₂`
differs nontrivially from `F₀`. -/
theorem rankMatched_mean_exposure_le
    (F₀ F₁ F₂ : RegularValueDist)
    (hmps₁ : IsMeanPreservingSpread F₀.μ F₁.μ)
    (hmps₂ : IsMeanPreservingSpread F₀.μ F₂.μ)
    {u₀ v₀ : ℝ} {v_k b₁ b₂ : ℝ → ℝ}
    (hm : IsRankMatchedPair F₁ F₂ u₀ v₀ v_k b₁ b₂) :
    Integrable (fun p : ℝ × ℝ ↦ min (b₁ p.1) (b₂ p.2))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ∧
      (∫ p : ℝ × ℝ, min (b₁ p.1) (b₂ p.2)
          ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ≤
        ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)) ∧
      ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
        ∫ p : ℝ × ℝ, min (b₁ p.1) (b₂ p.2)
            ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) <
          ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)) := by
  obtain ⟨ν, hν_meas, hν_nn, hν_int, _, _, _, hν_dist, hν_mean_eq, hvk_q₂_int⟩ :=
    exists_harmonicQuantile_of_rankMatched hm
  obtain ⟨hint_νZ, hexp_νZ⟩ :=
    integrableOn_and_integral_one_sub_mul_quantileExposure hν_meas hν_nn hν_int
  obtain ⟨hint_prod, heq_prod⟩ := hν_dist id measurable_id hint_νZ
  dsimp only [unitSqMeasure, id_eq] at hint_prod heq_prod
  have hprod_eq : ∫ p : ℝ × ℝ, min (b₁ p.1) (b₂ p.2)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) =
      ∫ u in Ioo u₀ 1, (1 - v_k u) * F₂.quantileFn (v_k u) := by
    rw [heq_prod, hexp_νZ, hν_mean_eq]
  let f₁ : ℝ → ℝ := fun u ↦ (1 - u) * F₁.quantileFn u
  let f₂ : ℝ → ℝ := fun v ↦ (1 - v) * F₂.quantileFn v
  let A₀ : ℝ := ∫ u in (0 : ℝ)..1, (1 - u) * F₀.quantileFn u
  let A₁ : ℝ := ∫ u in (0 : ℝ)..1, f₁ u
  let A₂ : ℝ := ∫ v in (0 : ℝ)..1, f₂ v
  have hA₀_eq_tm : A₀ = ∫ u in (0 : ℝ)..1, truncatedMean F₀ u := (integral_truncatedMean_eq F₀).symm
  have hA₁_eq_tm : A₁ = ∫ u in (0 : ℝ)..1, truncatedMean F₁ u := (integral_truncatedMean_eq F₁).symm
  have hA₂_eq_tm : A₂ = ∫ u in (0 : ℝ)..1, truncatedMean F₂ u := (integral_truncatedMean_eq F₂).symm
  obtain ⟨_, hZ₀_pos, hZ₀_val⟩ := baseline_mean_exposure_pos F₀
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; rwa [← hZ₀_val]
  have hA₁_pos : 0 < A₁ := by
    rw [hA₁_eq_tm]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuousOn_truncatedMean F₁).intervalIntegrable_of_Icc zero_le_one)
      (fun u hu ↦ truncatedMean_pos_of_pos F₁ hu.1 hu.2.le) zero_lt_one
  have hA₂_pos : 0 < A₂ := by
    rw [hA₂_eq_tm]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuousOn_truncatedMean F₂).intervalIntegrable_of_Icc zero_le_one)
      (fun u hu ↦ truncatedMean_pos_of_pos F₂ hu.1 hu.2.le) zero_lt_one
  have hf₁_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f₁ u := fun u hu ↦
    mul_nonneg (sub_nonneg.mpr hu.2.le)
      (F₁.θMin_nonneg.trans (F₁.quantileFn_mem_halfOpenSupport ⟨hu.1.le, hu.2⟩).1)
  have hf₂_nn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ f₂ v := fun v hv ↦
    mul_nonneg (sub_nonneg.mpr hv.2.le)
      (F₂.θMin_nonneg.trans (F₂.quantileFn_mem_halfOpenSupport ⟨hv.1.le, hv.2⟩).1)
  have hf₁_int01 : IntegrableOn f₁ (Ioo (0 : ℝ) 1) volume := by
    refine F₁.integrableOn_quantileFn.mono'
      ((measurable_const.sub measurable_id).mul
        (measurable_quantileFn_of_dist F₁)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hq_nn : 0 ≤ F₁.quantileFn u :=
      F₁.θMin_nonneg.trans (F₁.quantileFn_mem_halfOpenSupport ⟨hu.1.le, hu.2⟩).1
    rw [Real.norm_of_nonneg (hf₁_nn u hu)]
    exact mul_le_of_le_one_left hq_nn (by linarith [hu.1])
  have hf₂_int01 : IntegrableOn f₂ (Ioo (0 : ℝ) 1) volume := by
    refine F₂.integrableOn_quantileFn.mono'
      ((measurable_const.sub measurable_id).mul
        (measurable_quantileFn_of_dist F₂)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hq_nn : 0 ≤ F₂.quantileFn v :=
      F₂.θMin_nonneg.trans (F₂.quantileFn_mem_halfOpenSupport ⟨hv.1.le, hv.2⟩).1
    rw [Real.norm_of_nonneg (hf₂_nn v hv)]
    exact mul_le_of_le_one_left hq_nn (by linarith [hv.1])
  have hvk_img : v_k '' Ioo u₀ 1 = Ioo v₀ 1 := by
    ext v
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨u, hu, hvu⟩ ↦ ?_, fun hv ↦ ?_⟩
    · subst hvu
      rw [← hm.match_lowest, ← hm.match_one]
      exact ⟨hm.strictMonoOn_match ⟨le_rfl, hm.u₀_mem.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1,
        hm.strictMonoOn_match ⟨hu.1.le, hu.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
    · have hivt := intermediate_value_Icc hm.u₀_mem.2.le hm.continuousOn_match
      rw [hm.match_lowest, hm.match_one] at hivt
      obtain ⟨u, hu_Icc, hvu⟩ := hivt ⟨hv.1.le, hv.2.le⟩
      refine ⟨u, ⟨lt_of_le_of_ne hu_Icc.1 ?_, lt_of_le_of_ne hu_Icc.2 ?_⟩, hvu⟩
      · rintro rfl; rw [hm.match_lowest] at hvu; linarith [hv.1]
      · rintro rfl; rw [hm.match_one] at hvu; linarith [hv.2]
  let vk' : ℝ → ℝ := fun u ↦ F₂.quantileFn (v_k u) * (1 - v_k u) / (F₁.quantileFn u * (1 - u))
  have hvk_dw : ∀ u ∈ Ioo u₀ 1, HasDerivWithinAt v_k (vk' u) (Ioo u₀ 1) u :=
    fun u hu ↦ (hm.hasDerivAt_match u hu).hasDerivWithinAt
  have hvk_inj : InjOn v_k (Ioo u₀ 1) := (hm.strictMonoOn_match.mono Ioo_subset_Icc_self).injOn
  have hvk'_pos : ∀ u ∈ Ioo u₀ 1, 0 < vk' u := by
    intro u hu
    have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu.1, hu.2⟩
    have hvu : v_k u ∈ Ioo v₀ 1 := by rw [← hvk_img]; exact mem_image_of_mem v_k hu
    have hvu_01 : v_k u ∈ Ioo (0 : ℝ) 1 := ⟨hm.v₀_mem.1.trans_lt hvu.1, hvu.2⟩
    have hq₁ := F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu_01).1
    have hq₂ := F₂.θMin_nonneg.trans_lt (F₂.quantileFn_mem_interiorInterval hvu_01).1
    have h1u : 0 < 1 - u := sub_pos.mpr hu_01.2
    have h1v : 0 < 1 - v_k u := sub_pos.mpr hvu_01.2
    dsimp [vk']
    positivity
  have hjac₂_congr : EqOn (fun u ↦ |vk' u| • f₂ (v_k u))
      (fun u ↦ f₂ (v_k u) * vk' u) (Ioo u₀ 1) := by
    intro u hu
    simp only [smul_eq_mul, abs_of_pos (hvk'_pos u hu), mul_comm]
  have hf₂_img_int : IntegrableOn f₂ (v_k '' Ioo u₀ 1) volume := by
    rw [hvk_img]; exact hf₂_int01.mono_set (Ioo_subset_Ioo_left hm.v₀_mem.1)
  have hg₂_int : IntegrableOn (fun u ↦ f₂ (v_k u) * vk' u) (Ioo u₀ 1) volume :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hvk_dw hvk_inj
      f₂).mp hf₂_img_int).congr_fun hjac₂_congr measurableSet_Ioo
  have hg₂_le_A₂ : ∫ u in Ioo u₀ 1, f₂ (v_k u) * vk' u ≤ A₂ := by
    have heq_img : ∫ u in Ioo u₀ 1, f₂ (v_k u) * vk' u = ∫ v in Ioo v₀ 1, f₂ v := by
      rw [← hvk_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hvk_dw hvk_inj f₂]
      exact (setIntegral_congr_fun measurableSet_Ioo hjac₂_congr).symm
    rw [heq_img]
    have hA₂_oo : A₂ = ∫ v in Ioo (0 : ℝ) 1, f₂ v := by
      dsimp [A₂]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [hA₂_oo]
    exact setIntegral_mono_set hf₂_int01
      (ae_restrict_mem measurableSet_Ioo |>.mono fun v hv ↦ hf₂_nn v hv)
      (Ioo_subset_Ioo_left hm.v₀_mem.1).eventuallyLE
  have hf₁_le_A₁ : ∫ u in Ioo u₀ 1, f₁ u ≤ A₁ := by
    have hA₁_oo : A₁ = ∫ u in Ioo (0 : ℝ) 1, f₁ u := by
      dsimp [A₁]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [hA₁_oo]
    exact setIntegral_mono_set hf₁_int01
      (ae_restrict_mem measurableSet_Ioo |>.mono fun u hu ↦ hf₁_nn u hu)
      (Ioo_subset_Ioo_left hm.u₀_mem.1).eventuallyLE
  let c := Real.sqrt (A₂ / A₁)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hA₂_pos hA₁_pos)
  have hle_sqrt : ∫ u in Ioo u₀ 1, (1 - v_k u) * F₂.quantileFn (v_k u) ≤
      Real.sqrt (A₁ * A₂) := by
    have hrhs_int : IntegrableOn
        (fun u ↦ (1 / 2) * (c * f₁ u + c⁻¹ * (f₂ (v_k u) * vk' u))) (Ioo u₀ 1) volume :=
      (((hf₁_int01.mono_set (Ioo_subset_Ioo_left hm.u₀_mem.1)).const_mul c).add
        (hg₂_int.const_mul c⁻¹)).const_mul (1 / 2)
    have hpt : ∀ u ∈ Ioo u₀ 1, (1 - v_k u) * F₂.quantileFn (v_k u) ≤
        (1 / 2) * (c * f₁ u + c⁻¹ * (f₂ (v_k u) * vk' u)) := by
      intro u hu
      have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans_lt hu.1, hu.2⟩
      have hvu : v_k u ∈ Ioo v₀ 1 := by rw [← hvk_img]; exact mem_image_of_mem v_k hu
      have hvu_01 : v_k u ∈ Ioo (0 : ℝ) 1 := ⟨hm.v₀_mem.1.trans_lt hvu.1, hvu.2⟩
      have hq₁ := F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval hu_01).1
      have h1u : 0 < 1 - u := sub_pos.mpr hu_01.2
      let X := c * f₁ u
      let Y := c⁻¹ * (f₂ (v_k u) * vk' u)
      have hX_nn : 0 ≤ X := mul_nonneg hc_pos.le (hf₁_nn u hu_01)
      have hY_nn : 0 ≤ Y :=
        mul_nonneg (inv_pos.mpr hc_pos).le (mul_nonneg (hf₂_nn (v_k u) hvu_01) (hvk'_pos u hu).le)
      let p := Real.sqrt X
      let q := Real.sqrt Y
      have hp2 : p ^ 2 = X := Real.sq_sqrt hX_nn
      have hq2 : q ^ 2 = Y := Real.sq_sqrt hY_nn
      have hXY : X * Y = (f₂ (v_k u)) ^ 2 := by
        dsimp [X, Y, f₁, f₂, vk']
        field_simp [hc_pos.ne', hq₁.ne', h1u.ne']
      have hpq : p * q = f₂ (v_k u) := by
        dsimp [p, q]
        rw [← Real.sqrt_mul hX_nn, hXY, Real.sqrt_sq (hf₂_nn (v_k u) hvu_01)]
      change f₂ (v_k u) ≤ (1 / 2) * (X + Y)
      nlinarith [sq_nonneg (p - q)]
    have hmono := setIntegral_mono_on hvk_q₂_int hrhs_int measurableSet_Ioo hpt
    rw [integral_const_mul, integral_add
      ((hf₁_int01.mono_set (Ioo_subset_Ioo_left hm.u₀_mem.1)).const_mul c)
      (hg₂_int.const_mul c⁻¹), integral_const_mul, integral_const_mul] at hmono
    have hc_val : (1 / 2) * (c * A₁ + c⁻¹ * A₂) = Real.sqrt (A₁ * A₂) := by
      have hc2 : c ^ 2 = A₂ / A₁ := Real.sq_sqrt (div_pos hA₂_pos hA₁_pos).le
      have hsq12 : (Real.sqrt (A₁ * A₂)) ^ 2 = A₁ * A₂ :=
        Real.sq_sqrt (mul_pos hA₁_pos hA₂_pos).le
      have hsq : (c * A₁ + c⁻¹ * A₂) ^ 2 = (2 * Real.sqrt (A₁ * A₂)) ^ 2 := by
        calc (c * A₁ + c⁻¹ * A₂) ^ 2
            = c ^ 2 * A₁ ^ 2 + 2 * (c * c⁻¹) * A₁ * A₂ + (c ^ 2)⁻¹ * A₂ ^ 2 := by ring
          _ = (A₂ / A₁) * A₁ ^ 2 + 2 * 1 * A₁ * A₂ + (A₂ / A₁)⁻¹ * A₂ ^ 2 := by
              rw [hc2, mul_inv_cancel₀ hc_pos.ne']
          _ = 4 * (A₁ * A₂) := by field_simp [hA₁_pos.ne', hA₂_pos.ne']; ring
          _ = (2 * Real.sqrt (A₁ * A₂)) ^ 2 := by rw [mul_pow, hsq12]; ring
      have hlhs_nn : 0 ≤ c * A₁ + c⁻¹ * A₂ := by positivity
      have hrhs_nn : 0 ≤ 2 * Real.sqrt (A₁ * A₂) := by positivity
      nlinarith [sq_nonneg (c * A₁ + c⁻¹ * A₂ + 2 * Real.sqrt (A₁ * A₂))]
    have hstep : (1 / 2) *
        ((c * ∫ u in Ioo u₀ 1, f₁ u) + c⁻¹ * ∫ u in Ioo u₀ 1, f₂ (v_k u) * vk' u) ≤
        (1 / 2) * (c * A₁ + c⁻¹ * A₂) := by
      have h1 : c * ∫ u in Ioo u₀ 1, f₁ u ≤ c * A₁ :=
        mul_le_mul_of_nonneg_left hf₁_le_A₁ hc_pos.le
      have h2 : c⁻¹ * ∫ u in Ioo u₀ 1, f₂ (v_k u) * vk' u ≤ c⁻¹ * A₂ :=
        mul_le_mul_of_nonneg_left hg₂_le_A₂ (inv_pos.mpr hc_pos).le
      linarith
    exact hmono.trans (hstep.trans_eq hc_val)
  have hA₁_le : A₁ ≤ A₀ := by
    rw [hA₁_eq_tm, hA₀_eq_tm]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_truncatedMean F₁).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_truncatedMean F₀).intervalIntegrable_of_Icc zero_le_one)
      fun u hu ↦ truncatedMean_le_of_mps F₀ F₁ hmps₁ hu
  have hA₂_le : A₂ ≤ A₀ := by
    rw [hA₂_eq_tm, hA₀_eq_tm]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_truncatedMean F₂).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_truncatedMean F₀).intervalIntegrable_of_Icc zero_le_one)
      fun u hu ↦ truncatedMean_le_of_mps F₀ F₂ hmps₂ hu
  refine ⟨hint_prod, ?_, fun hnt ↦ ?_⟩
  · rw [hprod_eq, hZ₀_val]
    calc ∫ u in Ioo u₀ 1, (1 - v_k u) * F₂.quantileFn (v_k u)
        ≤ Real.sqrt (A₁ * A₂) := hle_sqrt
      _ ≤ Real.sqrt (A₀ * A₀) := Real.sqrt_le_sqrt (mul_le_mul hA₁_le hA₂_le hA₂_pos.le hA₀_pos.le)
      _ = A₀ := Real.sqrt_mul_self hA₀_pos.le
  · rw [hprod_eq, hZ₀_val]
    have hprod_lt : A₁ * A₂ < A₀ * A₀ := by
      rcases hnt with hnt₁ | hnt₂
      · have hA₁_lt : A₁ < A₀ := by
          rw [hA₁_eq_tm, hA₀_eq_tm]
          exact integral_truncatedMean_lt_of_nontrivial F₀ F₁ hmps₁ hnt₁
        calc A₁ * A₂ ≤ A₁ * A₀ := mul_le_mul_of_nonneg_left hA₂_le hA₁_pos.le
          _ < A₀ * A₀ := mul_lt_mul_of_pos_right hA₁_lt hA₀_pos
      · have hA₂_lt : A₂ < A₀ := by
          rw [hA₂_eq_tm, hA₀_eq_tm]
          exact integral_truncatedMean_lt_of_nontrivial F₀ F₂ hmps₂ hnt₂
        calc A₁ * A₂ ≤ A₀ * A₂ := mul_le_mul_of_nonneg_right hA₁_le hA₂_pos.le
          _ < A₀ * A₀ := mul_lt_mul_of_pos_left hA₂_lt hA₀_pos
    calc ∫ u in Ioo u₀ 1, (1 - v_k u) * F₂.quantileFn (v_k u)
        ≤ Real.sqrt (A₁ * A₂) := hle_sqrt
      _ < Real.sqrt (A₀ * A₀) := Real.sqrt_lt_sqrt (mul_pos hA₁_pos hA₂_pos).le hprod_lt
      _ = A₀ := Real.sqrt_mul_self hA₀_pos.le

/-- Pushforward bridge from `Unif(0, 1) × Unif(0, 1)` to `F₁.μ × F₂.μ` via `(F₁.cdfFn, F₂.cdfFn)`
for any rank-exposure pair `(b₁, b₂)` continuous on `[0, 1)`. -/
theorem integrable_and_integral_min_cdfFn_eq (F₁ F₂ : RegularValueDist)
    {b₁ b₂ : ℝ → ℝ} (hb₁ : ContinuousOn b₁ (Ico (0 : ℝ) 1))
    (hb₂ : ContinuousOn b₂ (Ico (0 : ℝ) 1))
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (hint : Integrable (fun p : ℝ × ℝ ↦ Φ (min (b₁ p.1) (b₂ p.2)))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) :
    Integrable (fun θ : ℝ × ℝ ↦ Φ (min (b₁ (F₁.cdfFn θ.1)) (b₂ (F₂.cdfFn θ.2))))
        (F₁.μ.prod F₂.μ) ∧
      ∫ θ : ℝ × ℝ, Φ (min (b₁ (F₁.cdfFn θ.1)) (b₂ (F₂.cdfFn θ.2))) ∂(F₁.μ.prod F₂.μ) =
        ∫ p : ℝ × ℝ, Φ (min (b₁ p.1) (b₂ p.2))
          ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  classical
  let μ₁ := volume.restrict (Ioo (0 : ℝ) 1)
  let q₁ := (Ico (0 : ℝ) 1).piecewise F₁.quantileFn (fun _ ↦ 0)
  let q₂ := (Ico (0 : ℝ) 1).piecewise F₂.quantileFn (fun _ ↦ 0)
  have hq₁_meas : Measurable q₁ :=
    F₁.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico
  have hq₂_meas : Measurable q₂ :=
    F₂.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico
  have hmap₁ : μ₁.map q₁ = F₁.μ := by
    have hae : q₁ =ᵐ[μ₁] F₁.quantileFn := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hu.1.le, hu.2⟩
    rw [Measure.map_congr hae]
    exact map_quantile_eq F₁.measure_compl_Ici_θMin
  have hmap₂ : μ₁.map q₂ = F₂.μ := by
    have hae : q₂ =ᵐ[μ₁] F₂.quantileFn := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hv.1.le, hv.2⟩
    rw [Measure.map_congr hae]
    exact map_quantile_eq F₂.measure_compl_Ici_θMin
  have hmap_prod : unitSqMeasure.map (Prod.map q₁ q₂) = F₁.μ.prod F₂.μ := by
    rw [unitSqMeasure, ← Measure.map_prod_map μ₁ μ₁ hq₁_meas hq₂_meas, hmap₁, hmap₂]
  let b₁c := (Ico (0 : ℝ) 1).piecewise b₁ (fun _ ↦ 0)
  let b₂c := (Ico (0 : ℝ) 1).piecewise b₂ (fun _ ↦ 0)
  have hb₁c_meas : Measurable b₁c :=
    hb₁.measurable_piecewise continuousOn_const measurableSet_Ico
  have hb₂c_meas : Measurable b₂c :=
    hb₂.measurable_piecewise continuousOn_const measurableSet_Ico
  let H : ℝ × ℝ → ℝ := fun θ ↦ Φ (min (b₁c (F₁.cdfFn θ.1)) (b₂c (F₂.cdfFn θ.2)))
  have hH_meas : Measurable H :=
    hΦ.comp (((hb₁c_meas.comp F₁.continuous_cdfFn.measurable).comp measurable_fst).min
      ((hb₂c_meas.comp F₂.continuous_cdfFn.measurable).comp measurable_snd))
  have hae_θ : ∀ᵐ θ ∂(F₁.μ.prod F₂.μ),
      θ.1 ∈ F₁.interiorInterval ∧ θ.2 ∈ F₂.interiorInterval := by
    have hm₁ := F₁.isOpen_interiorInterval.measurableSet
    have hm₂ := F₂.isOpen_interiorInterval.measurableSet
    have h1 : F₁.μ F₁.interiorInterval = 1 := by
      have h := measure_add_measure_compl hm₁ (μ := F₁.μ)
      rw [F₁.measure_compl_interiorInterval, add_zero, measure_univ] at h
      exact h
    have h2 : F₂.μ F₂.interiorInterval = 1 := by
      have h := measure_add_measure_compl hm₂ (μ := F₂.μ)
      rw [F₂.measure_compl_interiorInterval, add_zero, measure_univ] at h
      exact h
    have hp : (F₁.μ.prod F₂.μ) (F₁.interiorInterval ×ˢ F₂.interiorInterval) = 1 := by
      rw [Measure.prod_prod, h1, h2, mul_one]
    rw [ae_iff]
    change (F₁.μ.prod F₂.μ) (F₁.interiorInterval ×ˢ F₂.interiorInterval)ᶜ = 0
    rw [measure_compl (hm₁.prod hm₂) (measure_ne_top _ _), measure_univ, hp, tsub_self]
  have hH_ae : (fun θ : ℝ × ℝ ↦ Φ (min (b₁ (F₁.cdfFn θ.1)) (b₂ (F₂.cdfFn θ.2)))) =ᵐ[F₁.μ.prod F₂.μ]
      H := by
    filter_upwards [hae_θ] with θ hθ
    have hc₁ : F₁.cdfFn θ.1 ∈ Ico (0 : ℝ) 1 := ⟨cdf_nonneg F₁.μ θ.1, F₁.cdfFn_lt_one hθ.1.2⟩
    have hc₂ : F₂.cdfFn θ.2 ∈ Ico (0 : ℝ) 1 := ⟨cdf_nonneg F₂.μ θ.2, F₂.cdfFn_lt_one hθ.2.2⟩
    dsimp only [H, b₁c, b₂c]
    rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hc₁,
      piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hc₂]
  have hcomp_ae : (fun p ↦ H (Prod.map q₁ q₂ p)) =ᵐ[unitSqMeasure]
      fun p : ℝ × ℝ ↦ Φ (min (b₁ p.1) (b₂ p.2)) := by
    filter_upwards [ae_mem_unitSq] with p hp
    have hp1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.1.le, hp.1.2⟩
    have hp2 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp.2.1.le, hp.2.2⟩
    change Φ (min (b₁c (F₁.cdfFn (q₁ p.1))) (b₂c (F₂.cdfFn (q₂ p.2)))) =
      Φ (min (b₁ p.1) (b₂ p.2))
    simp only [q₁, q₂, piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hp1,
      piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hp2,
      F₁.cdfFn_quantileFn hp1, F₂.cdfFn_quantileFn hp2, b₁c, b₂c]
  have hH_int_map : Integrable H (unitSqMeasure.map (Prod.map q₁ q₂)) := by
    rw [integrable_map_measure hH_meas.aestronglyMeasurable
      (hq₁_meas.prodMap hq₂_meas).aemeasurable]
    exact hint.congr hcomp_ae.symm
  rw [hmap_prod] at hH_int_map
  refine ⟨hH_int_map.congr hH_ae.symm, ?_⟩
  rw [integral_congr_ae hH_ae, ← hmap_prod,
    integral_map (hq₁_meas.prodMap hq₂_meas).aemeasurable
      (by rw [hmap_prod]; exact hH_meas.aestronglyMeasurable)]
  exact integral_congr_ae hcomp_ae

/-- Technology-neutrality & rank-coordinate reduction for `strategyPeaceProb` on any pair of
extended strategies induced via `G.invHazardClock` by nonnegative continuous rank exposures
`b₁, b₂` on `[0, 1)` (in particular covering `shiftedPeaceProb G F₁ F₂ k` and
`asymPeaceProb G F₁ F₂`). -/
theorem strategyPeaceProb_toExtendedStrategy_invHazardClock_eq
    (G : EscalationTech) (F₁ F₂ : RegularValueDist) {b₁ b₂ : ℝ → ℝ}
    (hb₁_cont : ContinuousOn b₁ (Ico (0 : ℝ) 1))
    (hb₂_cont : ContinuousOn b₂ (Ico (0 : ℝ) 1))
    (hb₁_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ b₁ u)
    (hb₂_nn : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ b₂ v) :
    strategyPeaceProb G F₁.μ F₂.μ
      (toExtendedStrategy F₁ (fun x ↦ G.invHazardClock (b₁ (F₁.cdfFn x))))
      (toExtendedStrategy F₂ (fun y ↦ G.invHazardClock (b₂ (F₂.cdfFn y)))) =
      ∫ p : ℝ × ℝ, Real.exp (-min (b₁ p.1) (b₂ p.2))
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  classical
  have hmeas_ext : ∀ (F : RegularValueDist) (b : ℝ → ℝ),
      ContinuousOn b (Ico (0 : ℝ) 1) → (∀ w ∈ Ico (0 : ℝ) 1, 0 ≤ b w) →
      Measurable (toExtendedStrategy F (fun x ↦ G.invHazardClock (b (F.cdfFn x)))) := by
    intro F b hb_c hb_n
    let τ : ℝ → ℝ := fun x ↦ G.invHazardClock (b (F.cdfFn x))
    have hτ_cont : ContinuousOn τ F.halfOpenSupport := by
      refine G.continuousOn_invHazardClock.comp
        (hb_c.comp F.continuous_cdfFn.continuousOn
          fun x hx ↦ ⟨cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩)
        fun x hx ↦ hb_n (F.cdfFn x) ⟨cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩
    have hm_ho : MeasurableSet F.halfOpenSupport :=
      measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    let mid : ℝ → ℝ≥0∞ := F.halfOpenSupport.piecewise
      (fun x ↦ ENNReal.ofReal (τ x)) (fun _ ↦ ⊤)
    have hmid : Measurable mid :=
      (ENNReal.continuous_ofReal.comp_continuousOn hτ_cont).measurable_piecewise
        continuousOn_const hm_ho
    have heq : toExtendedStrategy F τ = fun x ↦ if x < F.θMin then 0 else mid x := by
      ext x
      by_cases h1 : x < F.θMin
      · simp [toExtendedStrategy, h1]
      · have h1' : F.θMin ≤ x := not_lt.mp h1
        by_cases h2 : ENNReal.ofReal x < F.θMax
        · have hx_ho : x ∈ F.halfOpenSupport := ⟨h1', h2⟩
          simp [toExtendedStrategy, h1, h2, mid,
            piecewise_eq_of_mem F.halfOpenSupport _ _ hx_ho]
        · have hnot : x ∉ F.halfOpenSupport := fun hm ↦ h2 hm.2
          simp [toExtendedStrategy, h1, h2, mid,
            piecewise_eq_of_notMem F.halfOpenSupport _ _ hnot]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hmid
  let σ₁ := toExtendedStrategy F₁ (fun x ↦ G.invHazardClock (b₁ (F₁.cdfFn x)))
  let σ₂ := toExtendedStrategy F₂ (fun y ↦ G.invHazardClock (b₂ (F₂.cdfFn y)))
  have hσ₁ := hmeas_ext F₁ b₁ hb₁_cont hb₁_nn
  have hσ₂ := hmeas_ext F₂ b₂ hb₂_cont hb₂_nn
  rw [strategyPeaceProb_eq_integral_extSurvivalFn G F₁.μ F₂.μ hσ₁ hσ₂]
  have hae_θ : ∀ᵐ θ ∂(F₁.μ.prod F₂.μ),
      θ.1 ∈ F₁.interiorInterval ∧ θ.2 ∈ F₂.interiorInterval := by
    have hm₁ := F₁.isOpen_interiorInterval.measurableSet
    have hm₂ := F₂.isOpen_interiorInterval.measurableSet
    have h1 : F₁.μ F₁.interiorInterval = 1 := by
      have h := measure_add_measure_compl hm₁ (μ := F₁.μ)
      rw [F₁.measure_compl_interiorInterval, add_zero, measure_univ] at h; exact h
    have h2 : F₂.μ F₂.interiorInterval = 1 := by
      have h := measure_add_measure_compl hm₂ (μ := F₂.μ)
      rw [F₂.measure_compl_interiorInterval, add_zero, measure_univ] at h; exact h
    have hp : (F₁.μ.prod F₂.μ) (F₁.interiorInterval ×ˢ F₂.interiorInterval) = 1 := by
      rw [Measure.prod_prod, h1, h2, mul_one]
    rw [ae_iff]
    change (F₁.μ.prod F₂.μ) (F₁.interiorInterval ×ˢ F₂.interiorInterval)ᶜ = 0
    rw [measure_compl (hm₁.prod hm₂) (measure_ne_top _ _), measure_univ, hp, tsub_self]
  have hcongr : (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₁ θ.1) (σ₂ θ.2))) =ᵐ[F₁.μ.prod F₂.μ]
      fun θ ↦ Real.exp (-min (b₁ (F₁.cdfFn θ.1)) (b₂ (F₂.cdfFn θ.2))) := by
    filter_upwards [hae_θ] with θ hθ
    have hc₁ : F₁.cdfFn θ.1 ∈ Ico (0 : ℝ) 1 := ⟨cdf_nonneg F₁.μ θ.1, F₁.cdfFn_lt_one hθ.1.2⟩
    have hc₂ : F₂.cdfFn θ.2 ∈ Ico (0 : ℝ) 1 := ⟨cdf_nonneg F₂.μ θ.2, F₂.cdfFn_lt_one hθ.2.2⟩
    have hb₁_θ := hb₁_nn _ hc₁
    have hb₂_θ := hb₂_nn _ hc₂
    have hσ₁_eq : σ₁ θ.1 = ENNReal.ofReal (G.invHazardClock (b₁ (F₁.cdfFn θ.1))) := by
      simp [σ₁, toExtendedStrategy, not_lt.mpr hθ.1.1.le, hθ.1.2]
    have hσ₂_eq : σ₂ θ.2 = ENNReal.ofReal (G.invHazardClock (b₂ (F₂.cdfFn θ.2))) := by
      simp [σ₂, toExtendedStrategy, not_lt.mpr hθ.2.1.le, hθ.2.2]
    rw [hσ₁_eq, hσ₂_eq]
    have hmin_eq : min (ENNReal.ofReal (G.invHazardClock (b₁ (F₁.cdfFn θ.1))))
        (ENNReal.ofReal (G.invHazardClock (b₂ (F₂.cdfFn θ.2)))) =
        ENNReal.ofReal (G.invHazardClock (min (b₁ (F₁.cdfFn θ.1)) (b₂ (F₂.cdfFn θ.2)))) := by
      by_cases hle : b₁ (F₁.cdfFn θ.1) ≤ b₂ (F₂.cdfFn θ.2)
      · have hmon := G.strictMonoOn_invHazardClock.monotoneOn hb₁_θ hb₂_θ hle
        rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hmon)]
      · have hle' : b₂ (F₂.cdfFn θ.2) ≤ b₁ (F₁.cdfFn θ.1) := le_of_not_ge hle
        have hmon := G.strictMonoOn_invHazardClock.monotoneOn hb₂_θ hb₁_θ hle'
        rw [min_eq_right hle', min_eq_right (ENNReal.ofReal_le_ofReal hmon)]
    have hmin_nn : 0 ≤ min (b₁ (F₁.cdfFn θ.1)) (b₂ (F₂.cdfFn θ.2)) := le_min hb₁_θ hb₂_θ
    rw [hmin_eq, EscalationTech.extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (G.invHazardClock_nonneg hmin_nn),
      G.survivalFn_invHazardClock hmin_nn]
  have hint_unitSq : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-min (b₁ p.1) (b₂ p.2)))
      unitSqMeasure := by
    let b₁c := (Ico (0 : ℝ) 1).piecewise b₁ (fun _ ↦ 0)
    let b₂c := (Ico (0 : ℝ) 1).piecewise b₂ (fun _ ↦ 0)
    have hm1 : Measurable b₁c :=
      hb₁_cont.measurable_piecewise continuousOn_const measurableSet_Ico
    have hm2 : Measurable b₂c :=
      hb₂_cont.measurable_piecewise continuousOn_const measurableSet_Ico
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-min (b₁c p.1) (b₂c p.2))) :=
      Real.continuous_exp.measurable.comp
        (((hm1.comp measurable_fst).min (hm2.comp measurable_snd)).neg)
    have hint_c : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-min (b₁c p.1) (b₂c p.2)))
        unitSqMeasure := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
      filter_upwards [ae_mem_unitSq] with p hp
      have hp1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.1.le, hp.1.2⟩
      have hp2 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp.2.1.le, hp.2.2⟩
      simp only [b₁c, b₂c, piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hp1,
        piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hp2]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min (hb₁_nn _ hp1) (hb₂_nn _ hp2)))
    refine hint_c.congr ?_
    filter_upwards [ae_mem_unitSq] with p hp
    dsimp only [b₁c, b₂c]
    rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.1.1.le, hp.1.2⟩,
      piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.2.1.le, hp.2.2⟩]
  rw [integral_congr_ae hcongr,
    (integrable_and_integral_min_cdfFn_eq F₁ F₂ hb₁_cont hb₂_cont
      (Φ := fun z : ℝ ↦ Real.exp (-z))
      (Real.continuous_exp.comp continuous_neg).measurable hint_unitSq).2]

/-! ## 3. Immediate-Concession Baseline Bounds and Narrow Uniform Approximations -/

/-- For any baseline `F₀` and any $C^1$ antitone convex `Φ`, `Φ (firstConcessionExposure F₀ θ)` is
integrable on `F₀.μ × F₀.μ` with expectation `≤ Φ 0`, and `< Φ 0` whenever `Φ' < 0` everywhere
(`online.tex`, Online Appendix OD, Proof of Proposition OD.1, Case (a)). -/
theorem baseline_exposure_le_and_lt_phi_zero (F₀ : RegularValueDist)
    {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ 1 Φ) (hΦdec : Antitone Φ) (hΦcx : ConvexOn ℝ univ Φ) :
    Integrable (fun θ ↦ Φ (firstConcessionExposure F₀ θ)) (F₀.μ.prod F₀.μ) ∧
      (∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) ≤ Φ 0) ∧
      ((∀ z : ℝ, deriv Φ z < 0) →
        ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) < Φ 0) := by
  have hdiff : Differentiable ℝ Φ := hΦc.differentiable one_ne_zero
  have hdcont : Continuous (deriv Φ) := hΦc.continuous_deriv le_rfl
  have hdmono : Monotone (deriv Φ) :=
    monotoneOn_univ.mp (hΦcx.monotoneOn_deriv fun x _ ↦ hdiff x)
  have hdnonpos : ∀ z : ℝ, deriv Φ z ≤ 0 := fun _ ↦ hΦdec.deriv_nonpos
  have hΦ_bdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C + D * z := by
    refine ⟨|Φ 0|, -deriv Φ 0, fun z hz ↦ ?_⟩
    have hftc : ∫ t in (0 : ℝ)..z, deriv Φ t = Φ z - Φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hdiff t).hasDerivAt) (hdcont.intervalIntegrable 0 z)
    have hnorm : ‖∫ t in (0 : ℝ)..z, deriv Φ t‖ ≤ (-deriv Φ 0) * |z - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le hz] at ht
      rw [Real.norm_eq_abs, abs_of_nonpos (hdnonpos t)]
      exact neg_le_neg (hdmono ht.1.le)
    rw [hftc, Real.norm_eq_abs, sub_zero, abs_of_nonneg hz] at hnorm
    linarith [abs_sub_abs_le_abs_sub (Φ z) (Φ 0)]
  obtain ⟨hint₀, hexp₀⟩ := firstConcessionExposure_expectation_eq F₀ hdiff.continuous.measurable
    hΦ_bdd
  have hQ₀_meas : Measurable F₀.quantileFn := by
    let f₁ := (Ico (0 : ℝ) 1).piecewise F₀.quantileFn (fun _ ↦ 0)
    have hf₁ : Measurable f₁ :=
      F₀.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico
    let f₂ : ℝ → ℝ := fun u ↦
      if u ≤ 0 then sInf (Measure.support F₀.μ) else if u = 1 then F₀.quantileFn 1 else sInf ∅
    have hf₂ : Measurable f₂ :=
      Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
    have heq : F₀.quantileFn = fun u ↦ if u ∈ Ico (0 : ℝ) 1 then f₁ u else f₂ u := by
      ext u
      by_cases hu : u ∈ Ico (0 : ℝ) 1
      · simp [f₁, hu]
      · simp only [hu, ↓reduceIte, f₂]
        by_cases h0 : u ≤ 0
        · simp [RegularValueDist.quantileFn, quantile, h0]
        · simp only [h0, ↓reduceIte]
          by_cases h1 : u = 1
          · simp [h1]
          · have hgt1 : 1 < u := lt_of_le_of_ne
              (not_lt.mp fun hlt ↦ hu ⟨(not_le.mp h0).le, hlt⟩) (Ne.symm h1)
            have hempty : {x : ℝ | u ≤ ProbabilityTheory.cdf F₀.μ x} = ∅ := by
              ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
              exact (ProbabilityTheory.cdf_le_one F₀.μ x).trans_lt hgt1
            simp [RegularValueDist.quantileFn, quantile, h0, h1, hempty]
    rw [heq]; exact Measurable.ite measurableSet_Ico hf₁ hf₂
  have hQ₀_nn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ F₀.quantileFn v := fun v hv ↦
    F₀.θMin_nonneg.trans (F₀.quantileFn_mem_halfOpenSupport ⟨hv.1.le, hv.2⟩).1
  have hzero_int : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hcum : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, (0 - F₀.quantileFn v) ≤ 0 := by
    intro u hu
    simp only [zero_sub, intervalIntegral.integral_neg, Left.neg_nonpos_iff]
    exact truncatedMean_nonneg F₀ hu
  obtain ⟨_, _, hle_q, hlt_q⟩ := quantilePath_le_and_lt
    hQ₀_meas measurable_const hQ₀_nn (fun _ _ ↦ le_rfl) F₀.integrableOn_quantileFn hzero_int
    hcum hΦc hΦdec hΦcx
  have hrhs_zero : 2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (fun _ ↦ 0) u) = Φ 0 := by
    have hZ0 : ∀ u : ℝ, quantileExposure (fun _ ↦ 0) u = 0 := fun u ↦ by
      simp [quantileExposure]
    simp_rw [hZ0, intervalIntegral.integral_mul_const]
    have hlin : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun w ↦ -(1 - w) ^ 2 / 2) (1 - u) u := by
        intro u _
        have h1 : HasDerivAt (fun w ↦ 1 - w) (-1) u := (hasDerivAt_id' u).const_sub 1
        refine ((h1.pow 2).neg.div_const 2).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      ring
    rw [hlin]
    ring
  rw [hrhs_zero] at hle_q hlt_q
  refine ⟨hint₀, by rw [hexp₀]; exact hle_q, fun hΦ'_neg ↦ ?_⟩
  rw [hexp₀]
  refine hlt_q ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩ hΦ'_neg
  simp only [zero_sub, intervalIntegral.integral_neg, neg_lt_zero]
  exact truncatedMean_pos_of_pos F₀ (by norm_num) (by norm_num)

/-- For every escalation technology `G` and posterior-value distribution `F`, the selected
symmetric equilibrium probability of peace is strictly less than $1$ (`main.tex`, Appendix C). -/
theorem peaceProb_lt_one (G : EscalationTech) (F : RegularValueDist) :
    peaceProb G F < 1 := by
  let Φ : ℝ → ℝ := fun z ↦ Real.exp (-z)
  obtain ⟨hΦc, hΦdec, hΦcx, hΦ'_neg⟩ := expNeg_test_props
  have hlt := (baseline_exposure_le_and_lt_phi_zero F hΦc hΦdec hΦcx).2.2 hΦ'_neg
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  have hΦ_bdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C + D * z := by
    refine ⟨1, 0, fun z hz ↦ ?_⟩
    simp only [Φ, zero_mul, add_zero, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hp : peaceProb G F = ∫ θ, Φ (firstConcessionExposure F θ) ∂(F.μ.prod F.μ) := by
    rw [peaceProb_eq_quantilePeaceProb G F]
    exact (firstConcessionExposure_expectation_eq F (Φ := Φ)
      (Real.continuous_exp.comp continuous_neg).measurable hΦ_bdd).2.symm
  rw [hp, ← hΦ0]
  exact hlt

/-- Existence of a uniform `RegularValueDist` on `[μ₀ - ε, μ₀ + ε]` (`0 < ε ≤ μ₀`) with mean
`μ₀` satisfying `HasConvexBaselineExposure`. -/
theorem exists_uniform_mps_approx {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ μ₀) :
    ∃ F₀ : RegularValueDist,
      IsUniformDist F₀ (μ₀ - ε) (μ₀ + ε) ∧ F₀.mean = μ₀ ∧ HasConvexBaselineExposure F₀ := by
  have _ := hμ₀
  obtain ⟨F₀, hU⟩ := exists_isUniformDist (by linarith : 0 ≤ μ₀ - ε)
    (by linarith : μ₀ - ε < μ₀ + ε)
  refine ⟨F₀, hU, ?_, hU.hasConvexBaselineExposure⟩
  rw [hU.mean_eq]
  ring

/-- As the half-width `ε → 0⁺`, the symmetric peace probability of `Uniform[μ₀ - ε, μ₀ + ε]`
tends to the degenerate-value peace benchmark `2 / (2 + μ₀)`. -/
theorem tendsto_uniform_peaceProb_narrow {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (G : EscalationTech)
    (F_fam : ℝ → RegularValueDist)
    (hU : ∀ ε ∈ Ioc (0 : ℝ) μ₀, IsUniformDist (F_fam ε) (μ₀ - ε) (μ₀ + ε)) :
    Tendsto (fun ε ↦ peaceProb G (F_fam ε)) (𝓝[>] (0 : ℝ)) (𝓝 (2 / (2 + μ₀))) := by
  have h_low : Tendsto (fun ε : ℝ ↦ 2 / (2 + (μ₀ + ε))) (𝓝[>] (0 : ℝ)) (𝓝 (2 / (2 + μ₀))) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ 2 / (2 + (μ₀ + ε))) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.add continuousAt_id))
        (by linarith)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h_high : Tendsto (fun ε : ℝ ↦ 2 / (2 + (μ₀ - ε))) (𝓝[>] (0 : ℝ)) (𝓝 (2 / (2 + μ₀))) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ 2 / (2 + (μ₀ - ε))) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.sub continuousAt_id))
        (by linarith)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT hμ₀] with ε hε
    have hUε := hU ε hε
    rw [peaceProb_eq_quantilePeaceProb G (F_fam ε),
      ← const_quantile_peace_integral (by linarith [hμ₀, hε.1] : 0 ≤ μ₀ + ε),
      quantilePeaceProb, quantilePeaceFunctional]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hint_const : IntegrableOn
        (fun u ↦ (1 - u) * Real.exp (-quantileExposure (fun _ ↦ μ₀ + ε) u))
        (Ioo (0 : ℝ) 1) volume := by
      have hc : ContinuousOn
          (fun u ↦ (1 - u) * Real.exp (-quantileExposure (fun _ ↦ μ₀ + ε) u)) (Ioo (0 : ℝ) 1) := by
        refine (continuousOn_const.sub continuousOn_id).mul
          (Real.continuous_exp.comp_continuousOn ?_)
        have hZeq : EqOn (fun u ↦ -quantileExposure (fun _ ↦ μ₀ + ε) u)
            (fun u ↦ (μ₀ + ε) * Real.log (1 - u)) (Ioo (0 : ℝ) 1) := by
          intro u hu
          have hd : ∀ v ∈ uIcc (0 : ℝ) u,
              HasDerivAt (fun y ↦ -(μ₀ + ε) * Real.log (1 - y)) ((μ₀ + ε) / (1 - v)) v := by
            intro v hv
            rw [uIcc_of_le hu.1.le] at hv
            have hv1 : 0 < 1 - v := by linarith [hv.2, hu.2]
            exact ((((hasDerivAt_id' v).const_sub 1).log hv1.ne').const_mul
              (-(μ₀ + ε))).congr_deriv (by ring)
          have hcont : ContinuousOn (fun v ↦ (μ₀ + ε) / (1 - v)) (uIcc (0 : ℝ) u) := by
            rw [uIcc_of_le hu.1.le]
            exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
              fun v hv ↦ (by linarith [hv.2, hu.2] : (0 : ℝ) < 1 - v).ne'
          dsimp only
          rw [quantileExposure, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            hcont.intervalIntegrable]
          simp; ring
        exact (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
          fun u hu ↦ (sub_pos.mpr hu.2).ne')).congr hZeq
      refine Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hZnn : 0 ≤ quantileExposure (fun _ ↦ μ₀ + ε) u := by
        rw [quantileExposure]
        exact intervalIntegral.integral_nonneg hu.1.le fun v hv ↦
          div_nonneg (by linarith [hμ₀, hε.1]) (by linarith [hv.2, hu.2])
      rw [Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hu.2).le (Real.exp_pos _).le)]
      calc (1 - u) * Real.exp (-quantileExposure (fun _ ↦ μ₀ + ε) u)
          ≤ 1 * 1 := mul_le_mul (by linarith [hu.1])
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hZnn)) (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hint_F : IntegrableOn
        (fun u ↦ (1 - u) * quantileSurvival (quantile (F_fam ε).μ) u) (Ioo (0 : ℝ) 1) volume := by
      have hc : ContinuousOn
          (fun u ↦ (1 - u) * quantileSurvival (F_fam ε).quantileFn u) (Ioo (0 : ℝ) 1) :=
        (continuousOn_const.sub continuousOn_id).mul
          (Real.continuous_exp.comp_continuousOn
            ((continuousOn_quantileExposure (F_fam ε)).mono Ioo_subset_Ico_self).neg)
      refine Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hZnn := quantileExposure_nonneg (F_fam ε) ⟨hu.1.le, hu.2⟩
      change ‖(1 - u) * Real.exp (-quantileExposure (F_fam ε).quantileFn u)‖ ≤ 1
      rw [Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hu.2).le (Real.exp_pos _).le)]
      calc (1 - u) * Real.exp (-quantileExposure (F_fam ε).quantileFn u)
          ≤ 1 * 1 := mul_le_mul (by linarith [hu.1])
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hZnn)) (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    refine setIntegral_mono_on hint_const hint_F measurableSet_Ioo fun u hu ↦ ?_
    dsimp only [quantileSurvival]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (sub_pos.mpr hu.2).le
    change quantileExposure (F_fam ε).quantileFn u ≤ quantileExposure (fun _ ↦ μ₀ + ε) u
    rw [quantileExposure, quantileExposure]
    have hiv1 : IntervalIntegrable (fun v ↦ (F_fam ε).quantileFn v / (1 - v)) volume 0 u := by
      have hc : ContinuousOn (fun v ↦ (F_fam ε).quantileFn v / (1 - v)) (Icc 0 u) :=
        ((F_fam ε).continuousOn_quantileFn.mono fun v hv ↦ ⟨hv.1, hv.2.trans_lt hu.2⟩).div
          (continuousOn_const.sub continuousOn_id) fun v hv ↦ (by linarith [hv.2, hu.2])
      exact hc.intervalIntegrable_of_Icc hu.1.le
    have hiv2 : IntervalIntegrable (fun v ↦ (μ₀ + ε) / (1 - v)) volume 0 u := by
      have hc : ContinuousOn (fun v ↦ (μ₀ + ε) / (1 - v)) (Icc 0 u) :=
        continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun v hv ↦ (by linarith [hv.2, hu.2])
      exact hc.intervalIntegrable_of_Icc hu.1.le
    refine intervalIntegral.integral_mono_on hu.1.le hiv1 hiv2 fun v hv ↦ ?_
    have h1v : 0 < 1 - v := by linarith [hv.2, hu.2]
    refine div_le_div_of_nonneg_right ?_ h1v.le
    change (F_fam ε).quantileFn v ≤ μ₀ + ε
    rw [hUε.quantileFn_eq ⟨hv.1, hv.2.trans hu.2.le⟩]
    nlinarith [hv.2, hu.2, hε.1]
  · filter_upwards [Ioc_mem_nhdsGT hμ₀] with ε hε
    have hUε := hU ε hε
    rw [peaceProb_eq_quantilePeaceProb G (F_fam ε),
      ← const_quantile_peace_integral (by linarith [hε.2] : 0 ≤ μ₀ - ε),
      quantilePeaceProb, quantilePeaceFunctional]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hint_const : IntegrableOn
        (fun u ↦ (1 - u) * Real.exp (-quantileExposure (fun _ ↦ μ₀ - ε) u))
        (Ioo (0 : ℝ) 1) volume := by
      have hc : ContinuousOn
          (fun u ↦ (1 - u) * Real.exp (-quantileExposure (fun _ ↦ μ₀ - ε) u)) (Ioo (0 : ℝ) 1) := by
        refine (continuousOn_const.sub continuousOn_id).mul
          (Real.continuous_exp.comp_continuousOn ?_)
        have hZeq : EqOn (fun u ↦ -quantileExposure (fun _ ↦ μ₀ - ε) u)
            (fun u ↦ (μ₀ - ε) * Real.log (1 - u)) (Ioo (0 : ℝ) 1) := by
          intro u hu
          have hd : ∀ v ∈ uIcc (0 : ℝ) u,
              HasDerivAt (fun y ↦ -(μ₀ - ε) * Real.log (1 - y)) ((μ₀ - ε) / (1 - v)) v := by
            intro v hv
            rw [uIcc_of_le hu.1.le] at hv
            have hv1 : 0 < 1 - v := by linarith [hv.2, hu.2]
            exact ((((hasDerivAt_id' v).const_sub 1).log hv1.ne').const_mul
              (-(μ₀ - ε))).congr_deriv (by ring)
          have hcont : ContinuousOn (fun v ↦ (μ₀ - ε) / (1 - v)) (uIcc (0 : ℝ) u) := by
            rw [uIcc_of_le hu.1.le]
            exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
              fun v hv ↦ (by linarith [hv.2, hu.2] : (0 : ℝ) < 1 - v).ne'
          dsimp only
          rw [quantileExposure, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            hcont.intervalIntegrable]
          simp; ring
        exact (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
          fun u hu ↦ (sub_pos.mpr hu.2).ne')).congr hZeq
      refine Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hZnn : 0 ≤ quantileExposure (fun _ ↦ μ₀ - ε) u := by
        rw [quantileExposure]
        exact intervalIntegral.integral_nonneg hu.1.le fun v hv ↦
          div_nonneg (by linarith [hε.2]) (by linarith [hv.2, hu.2])
      rw [Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hu.2).le (Real.exp_pos _).le)]
      calc (1 - u) * Real.exp (-quantileExposure (fun _ ↦ μ₀ - ε) u)
          ≤ 1 * 1 := mul_le_mul (by linarith [hu.1])
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hZnn)) (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hint_F : IntegrableOn
        (fun u ↦ (1 - u) * quantileSurvival (quantile (F_fam ε).μ) u) (Ioo (0 : ℝ) 1) volume := by
      have hc : ContinuousOn
          (fun u ↦ (1 - u) * quantileSurvival (F_fam ε).quantileFn u) (Ioo (0 : ℝ) 1) :=
        (continuousOn_const.sub continuousOn_id).mul
          (Real.continuous_exp.comp_continuousOn
            ((continuousOn_quantileExposure (F_fam ε)).mono Ioo_subset_Ico_self).neg)
      refine Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hZnn := quantileExposure_nonneg (F_fam ε) ⟨hu.1.le, hu.2⟩
      change ‖(1 - u) * Real.exp (-quantileExposure (F_fam ε).quantileFn u)‖ ≤ 1
      rw [Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hu.2).le (Real.exp_pos _).le)]
      calc (1 - u) * Real.exp (-quantileExposure (F_fam ε).quantileFn u)
          ≤ 1 * 1 := mul_le_mul (by linarith [hu.1])
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hZnn)) (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    refine setIntegral_mono_on hint_F hint_const measurableSet_Ioo fun u hu ↦ ?_
    dsimp only [quantileSurvival]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (sub_pos.mpr hu.2).le
    change quantileExposure (fun _ ↦ μ₀ - ε) u ≤ quantileExposure (F_fam ε).quantileFn u
    rw [quantileExposure, quantileExposure]
    have hiv1 : IntervalIntegrable (fun v ↦ (μ₀ - ε) / (1 - v)) volume 0 u := by
      have hc : ContinuousOn (fun v ↦ (μ₀ - ε) / (1 - v)) (Icc 0 u) :=
        continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun v hv ↦ (by linarith [hv.2, hu.2])
      exact hc.intervalIntegrable_of_Icc hu.1.le
    have hiv2 : IntervalIntegrable (fun v ↦ (F_fam ε).quantileFn v / (1 - v)) volume 0 u := by
      have hc : ContinuousOn (fun v ↦ (F_fam ε).quantileFn v / (1 - v)) (Icc 0 u) :=
        ((F_fam ε).continuousOn_quantileFn.mono fun v hv ↦ ⟨hv.1, hv.2.trans_lt hu.2⟩).div
          (continuousOn_const.sub continuousOn_id) fun v hv ↦ (by linarith [hv.2, hu.2])
      exact hc.intervalIntegrable_of_Icc hu.1.le
    refine intervalIntegral.integral_mono_on hu.1.le hiv1 hiv2 fun v hv ↦ ?_
    have h1v : 0 < 1 - v := by linarith [hv.2, hu.2]
    refine div_le_div_of_nonneg_right ?_ h1v.le
    change μ₀ - ε ≤ (F_fam ε).quantileFn v
    rw [hUε.quantileFn_eq ⟨hv.1, hv.2.trans hu.2.le⟩]
    nlinarith [hv.1, hε.1]

end

end Escalation

