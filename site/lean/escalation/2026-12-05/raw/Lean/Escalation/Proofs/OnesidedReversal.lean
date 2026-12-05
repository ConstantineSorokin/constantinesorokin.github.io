/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.AsymPeaceFormula
import Escalation.Proofs.GlobalPeace
import Escalation.Proofs.Stakes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.WithDensity

/-!
# Reversal of One-Sided Information Improvements Away from Symmetry

Proves **Theorem 3(ii)** (`thmLocalOnesidedPartTwo`, `\ref{onesided}(ii)`, `main.tex`, Section 2.3
& Appendix D): constructs an explicit Blackwell-ordered family of private signals on a
common uniform prior benefit distribution $\mu_{\mathrm{prior}} = \mathrm{Uniform}[0, 1]$ and
locates an asymmetric starting point at which arbitrarily small Blackwell-more-informative
one-sided spreads strictly lower the selected equilibrium probability of peace across all
escalation technologies $G$.
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

/-! ### 1. Coarse Polynomial Signal Density, CDF, and Regular Family `F_fam` -/

private def h_poly (x : ℝ) : ℝ :=
  max 0 (162 * (x - 1 / 3) * (2 / 3 - x))

private def H_poly (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then 0
  else if 2 / 3 ≤ x then 1
  else 3 * (3 * (x - 1 / 3)) ^ 2 - 2 * (3 * (x - 1 / 3)) ^ 3

private lemma continuous_h_poly : Continuous h_poly := by
  unfold h_poly
  fun_prop

private lemma h_poly_nonneg (x : ℝ) : 0 ≤ h_poly x :=
  le_max_left 0 _

private lemma h_poly_le (x : ℝ) : h_poly x ≤ 9 / 2 := by
  refine max_le (by norm_num) ?_
  have hsq : 0 ≤ 162 * (x - 1 / 2) ^ 2 := by positivity
  linarith [show 162 * (x - 1 / 3) * (2 / 3 - x) = 9 / 2 - 162 * (x - 1 / 2) ^ 2 by ring]

private lemma h_poly_of_le {x : ℝ} (hx : x ≤ 1 / 3) : h_poly x = 0 :=
  max_eq_left (by nlinarith)

private lemma h_poly_of_ge {x : ℝ} (hx : 2 / 3 ≤ x) : h_poly x = 0 :=
  max_eq_left (by nlinarith)

private lemma h_poly_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    h_poly x = 162 * (x - 1 / 3) * (2 / 3 - x) :=
  max_eq_right (by nlinarith [hx.1, hx.2])

private lemma abs_one_sub_h_poly_le (x : ℝ) : |1 - h_poly x| ≤ 7 / 2 :=
  abs_le.mpr ⟨by linarith [h_poly_le x], by linarith [h_poly_nonneg x]⟩

private lemma H_poly_of_le {x : ℝ} (hx : x ≤ 1 / 3) : H_poly x = 0 := by
  rw [H_poly, if_pos hx]

private lemma H_poly_of_ge {x : ℝ} (hx : 2 / 3 ≤ x) : H_poly x = 1 := by
  rw [H_poly, if_neg (by linarith), if_pos hx]

private lemma H_poly_half : H_poly (1 / 2) = 1 / 2 := by
  unfold H_poly
  norm_num

private lemma H_poly_mem_Icc (x : ℝ) : H_poly x ∈ Icc (0 : ℝ) 1 := by
  unfold H_poly
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1 h2
    set w := 3 * (x - 1 / 3)
    have hw0 : 0 ≤ w := by dsimp [w]; linarith
    have hw1 : w ≤ 1 := by dsimp [w]; linarith
    refine ⟨?_, ?_⟩
    · have hfac : 3 * w ^ 2 - 2 * w ^ 3 = w ^ 2 * (3 - 2 * w) := by ring
      rw [hfac]
      exact mul_nonneg (sq_nonneg w) (by linarith)
    · have hfac : 1 - (3 * w ^ 2 - 2 * w ^ 3) = (1 - w) ^ 2 * (1 + 2 * w) := by ring
      nlinarith [sq_nonneg (1 - w)]

private lemma hasDerivAt_H_poly_cubic (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 3 * (3 * (y - 1 / 3)) ^ 2 - 2 * (3 * (y - 1 / 3)) ^ 3)
      (162 * (x - 1 / 3) * (2 / 3 - x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 3 * (y - 1 / 3)) 3 x := by
    simpa using ((hasDerivAt_id x).sub_const (1 / 3 : ℝ)).const_mul 3
  have hd2 := (hlin.pow 2).const_mul 3
  have hd3 := (hlin.pow 3).const_mul 2
  refine (hd2.sub hd3).congr_deriv ?_
  ring

private lemma integral_zero_to_h_poly (x : ℝ) : ∫ y in (0 : ℝ)..x, h_poly y = H_poly x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable h_poly volume a b :=
    fun a b ↦ continuous_h_poly.intervalIntegrable a b
  have h0_13 : ∫ y in (0 : ℝ)..(1 / 3), h_poly y = 0 := by
    have hcongr : ∀ y ∈ uIcc (0 : ℝ) (1 / 3), h_poly y = 0 := by
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      exact h_poly_of_le hy.2
    rw [intervalIntegral.integral_congr hcongr]
    simp
  have h13_mid : ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3),
      ∫ y in (1 / 3 : ℝ)..z, h_poly y =
        3 * (3 * (z - 1 / 3)) ^ 2 - 2 * (3 * (z - 1 / 3)) ^ 3 := by
    intro z hz
    have hcongr : ∀ y ∈ uIcc (1 / 3 : ℝ) z,
        h_poly y = 162 * (y - 1 / 3) * (2 / 3 - y) := by
      intro y hy
      rw [uIcc_of_le hz.1] at hy
      exact h_poly_of_mem_Icc ⟨hy.1, hy.2.trans hz.2⟩
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_H_poly_cubic y)
        ((by fun_prop : Continuous fun y : ℝ ↦ 162 * (y - 1 / 3) * (2 / 3 - y)).intervalIntegrable
          _ _)]
    ring
  rcases le_or_gt x (1 / 3) with h1 | h1
  · rw [H_poly_of_le h1]
    have hcongr : ∀ y ∈ uIcc (0 : ℝ) x, h_poly y = 0 := by
      intro y hy
      exact h_poly_of_le (hy.2.trans (max_le (by norm_num) h1))
    rw [intervalIntegral.integral_congr hcongr]
    simp
  · rcases le_or_gt (2 / 3) x with h2 | h2
    · rw [H_poly_of_ge h2,
        ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 3)) (hint (1 / 3) x),
        ← intervalIntegral.integral_add_adjacent_intervals (hint (1 / 3) (2 / 3)) (hint (2 / 3) x),
        h0_13, h13_mid (2 / 3) ⟨by norm_num, le_rfl⟩]
      have h23_x : ∫ y in (2 / 3 : ℝ)..x, h_poly y = 0 := by
        have hcongr : ∀ y ∈ uIcc (2 / 3 : ℝ) x, h_poly y = 0 := by
          intro y hy
          rw [uIcc_of_le h2] at hy
          exact h_poly_of_ge hy.1
        rw [intervalIntegral.integral_congr hcongr]
        simp
      rw [h23_x]
      norm_num
    · have hnot1 : ¬ x ≤ 1 / 3 := not_le.mpr h1
      have hnot2 : ¬ 2 / 3 ≤ x := not_le.mpr h2
      rw [H_poly, if_neg hnot1, if_neg hnot2,
        ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 3)) (hint (1 / 3) x),
        h0_13, h13_mid x ⟨h1.le, h2.le⟩, zero_add]

private lemma hasDerivAt_H_poly (x : ℝ) : HasDerivAt H_poly (h_poly x) x := by
  have heq : H_poly = fun z : ℝ ↦ ∫ y in (0 : ℝ)..z, h_poly y :=
    funext fun z ↦ (integral_zero_to_h_poly z).symm
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_h_poly.intervalIntegrable 0 x)
    (continuous_h_poly.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_h_poly.continuousAt

private lemma continuous_H_poly : Continuous H_poly :=
  (show Differentiable ℝ H_poly from fun x ↦ (hasDerivAt_H_poly x).differentiableAt).continuous

private lemma integral_h_poly (a b : ℝ) : ∫ y in a..b, h_poly y = H_poly b - H_poly a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_H_poly x) (continuous_h_poly.intervalIntegrable a b)

private lemma integral_sub_half_mul_h_poly :
    ∫ x in (1 / 3 : ℝ)..(2 / 3), (x - 1 / 2) * h_poly x = 0 := by
  have hcongr : ∀ x ∈ uIcc (1 / 3 : ℝ) (2 / 3),
      (x - 1 / 2) * h_poly x = (9 / 2) * (x - 1 / 2) - 162 * (x - 1 / 2) ^ 3 := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    rw [h_poly_of_mem_Icc hx]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  let P : ℝ → ℝ := fun x ↦ (9 / 4) * (x - 1 / 2) ^ 2 - (81 / 2) * (x - 1 / 2) ^ 4
  have hderiv : ∀ x ∈ uIcc (1 / 3 : ℝ) (2 / 3),
      HasDerivAt P ((9 / 2) * (x - 1 / 2) - 162 * (x - 1 / 2) ^ 3) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    refine (((hlin.pow 2).const_mul (9 / 4)).sub ((hlin.pow 4).const_mul (81 / 2))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦
      (9 / 2) * (x - 1 / 2) - 162 * (x - 1 / 2) ^ 3).intervalIntegrable _ _)]
  dsimp [P]
  norm_num

private lemma abs_H_poly_sub_le_left {x : ℝ} (hx : 0 ≤ x) : |H_poly x - x| ≤ (7 / 2) * x := by
  have heq : H_poly x - x = ∫ y in (0 : ℝ)..x, (h_poly y - 1) := by
    rw [intervalIntegral.integral_sub (continuous_h_poly.intervalIntegrable 0 x)
      intervalIntegrable_const, integral_zero_to_h_poly, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [heq, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := x) (C := (7 / 2 : ℝ)) fun y _ ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_one_sub_h_poly_le y
  rw [sub_zero, abs_of_nonneg hx] at h
  exact h

private lemma abs_H_poly_sub_le_right {x : ℝ} (hx : x ≤ 1) :
    |H_poly x - x| ≤ (7 / 2) * (1 - x) := by
  have heq : H_poly x - x = -∫ y in x..(1 : ℝ), (h_poly y - 1) := by
    rw [intervalIntegral.integral_sub (continuous_h_poly.intervalIntegrable x 1)
      intervalIntegrable_const, integral_h_poly x 1, H_poly_of_ge (x := 1) (by norm_num),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [heq, abs_neg, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := (1 : ℝ)) (C := (7 / 2 : ℝ)) fun y _ ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_one_sub_h_poly_le y
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h
  exact h

private def f_fam (t x : ℝ) : ℝ :=
  (1 - t) + t * h_poly x

private lemma continuous_f_fam (t : ℝ) : Continuous (f_fam t) :=
  continuous_const.add (continuous_const.mul continuous_h_poly)

private lemma f_fam_pos {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : ℝ) : 0 < f_fam t x := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht.2
  have h2 : 0 ≤ t * h_poly x := mul_nonneg ht.1 (h_poly_nonneg x)
  unfold f_fam
  linarith

private lemma f_fam_ge_one_sub {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 1 - t ≤ f_fam t x := by
  unfold f_fam
  linarith [mul_nonneg ht (h_poly_nonneg x)]

private lemma f_fam_le {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : ℝ) : f_fam t x ≤ 9 / 2 := by
  unfold f_fam
  nlinarith [ht.1, ht.2, h_poly_le x]

private lemma integral_f_fam (t a b : ℝ) :
    ∫ x in a..b, f_fam t x = (1 - t) * (b - a) + t * (H_poly b - H_poly a) := by
  unfold f_fam
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_h_poly.intervalIntegrable a b).const_mul t),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_h_poly]
  ring

private lemma set_Ioo_zero_one_ennreal :
    {x : ℝ | (0 : ℝ) < x ∧ ENNReal.ofReal x < (1 : ℝ≥0∞)} = Ioo (0 : ℝ) 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
  intro _
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

private def F_fam_core (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : RegularValueDist where
  μ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (f_fam t x))
  θMin := 0
  θMax := 1
  f := f_fam t
  isProb := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : IntegrableOn (f_fam t) (Ioo 0 1) volume :=
      (continuous_f_fam t).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f_fam t :=
      Eventually.of_forall fun x ↦ (f_fam_pos ht x).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_f_fam,
      H_poly_of_le (x := 0) (by norm_num), H_poly_of_ge (x := 1) (by norm_num)]
    rw [show (1 - t) * (1 - 0) + t * (1 - 0) = (1 : ℝ) by ring, ENNReal.ofReal_one]
  θMin_nonneg := le_rfl
  θMin_lt_θMax := by simp
  integrable_id := by
    have hcompl : ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (f_fam t x))) (Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo.compl,
        Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self,
        Measure.restrict_empty, lintegral_zero_measure]
    have hfin : IsFiniteMeasure
        ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (f_fam t x))) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hint : IntegrableOn (f_fam t) (Ioo 0 1) volume :=
        (continuous_f_fam t).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f_fam t :=
        Eventually.of_forall fun x ↦ (f_fam_pos ht x).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_iff.mpr hcompl] with x hx
    rw [Real.norm_of_nonneg hx.1.le]
    exact hx.2.le
  μ_eq_withDensity := by rw [set_Ioo_zero_one_ennreal]
  f_continuousOn := (continuous_f_fam t).continuousOn
  f_pos := fun x _ _ ↦ f_fam_pos ht x

private def F_fam (t : ℝ) : RegularValueDist :=
  if ht : t ∈ Ico (0 : ℝ) 1 then F_fam_core t ht else uniformZeroOne

private lemma F_fam_θMin (t : ℝ) : (F_fam t).θMin = 0 := by
  unfold F_fam
  split_ifs <;> rfl

private lemma F_fam_θMax (t : ℝ) : (F_fam t).θMax = 1 := by
  unfold F_fam
  split_ifs <;> rfl

private lemma F_fam_interiorInterval (t : ℝ) : (F_fam t).interiorInterval = Ioo (0 : ℝ) 1 := by
  change {x : ℝ | (F_fam t).θMin < x ∧ ENNReal.ofReal x < (F_fam t).θMax} = Ioo (0 : ℝ) 1
  rw [F_fam_θMin, F_fam_θMax, set_Ioo_zero_one_ennreal]

private lemma F_fam_supportInterval (t : ℝ) : (F_fam t).supportInterval = Icc (0 : ℝ) 1 := by
  ext x
  simp only [RegularValueDist.supportInterval, F_fam_θMin, F_fam_θMax, mem_ofPred_eq, mem_Icc]
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx0, ?_⟩⟩
  · exact (ENNReal.ofReal_le_one.mp hx1)
  · exact ENNReal.ofReal_le_one.mpr hx1

private lemma F_fam_f_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : ℝ) :
    (F_fam t).f x = f_fam t x := by
  rw [F_fam, dif_pos ht]
  rfl

private lemma F_fam_μ_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (F_fam t).μ =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (f_fam t x)) := by
  rw [F_fam, dif_pos ht]
  rfl

private lemma F_fam_zero_μ : (F_fam 0).μ = uniformZeroOne.μ := by
  rw [F_fam_μ_eq ⟨le_rfl, zero_lt_one⟩]
  have hf0 : (fun x : ℝ ↦ ENNReal.ofReal (f_fam 0 x)) = fun _ ↦ 1 := by
    ext x
    simp [f_fam]
  rw [hf0]
  rfl

private lemma F_fam_cdfFn_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (F_fam t).cdfFn x = (1 - t) * x + t * H_poly x := by
  have hx_supp : x ∈ (F_fam t).supportInterval := by rwa [F_fam_supportInterval]
  rw [(F_fam t).cdfFn_eq_integral hx_supp, F_fam_θMin]
  have hcongr : ∀ y ∈ uIcc (0 : ℝ) x, (F_fam t).f y = f_fam t y :=
    fun y _ ↦ F_fam_f_eq ht y
  rw [intervalIntegral.integral_congr hcongr, integral_f_fam,
    H_poly_of_le (x := 0) (by norm_num)]
  ring

private lemma uniformZeroOne_supportInterval :
    uniformZeroOne.supportInterval = Icc (0 : ℝ) 1 := by
  simpa [F_fam, show ¬ ((-1 : ℝ) ∈ Ico (0 : ℝ) 1) by norm_num] using F_fam_supportInterval (-1)

private lemma uniformZeroOne_interiorInterval :
    uniformZeroOne.interiorInterval = Ioo (0 : ℝ) 1 := by
  simpa [F_fam, show ¬ ((-1 : ℝ) ∈ Ico (0 : ℝ) 1) by norm_num] using F_fam_interiorInterval (-1)

private lemma uniformZeroOne_cdfFn_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    uniformZeroOne.cdfFn x = x := by
  have hx_supp : x ∈ uniformZeroOne.supportInterval := by rwa [uniformZeroOne_supportInterval]
  rw [uniformZeroOne.cdfFn_eq_integral hx_supp]
  simp [uniformZeroOne]

private lemma uniformZeroOne_quantileFn_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    uniformZeroOne.quantileFn u = u := by
  have hu_supp : u ∈ uniformZeroOne.supportInterval := by rwa [uniformZeroOne_supportInterval]
  conv_lhs => rw [← uniformZeroOne_cdfFn_eq hu]
  exact uniformZeroOne.quantileFn_cdfFn hu_supp

private lemma F_fam_quantileFn_half {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (F_fam t).quantileFn (1 / 2) = 1 / 2 := by
  have hsupp : (1 / 2 : ℝ) ∈ (F_fam t).supportInterval := by
    rw [F_fam_supportInterval]; constructor <;> norm_num
  have hcdf : (F_fam t).cdfFn (1 / 2) = 1 / 2 := by
    rw [F_fam_cdfFn_eq ht ⟨by norm_num, by norm_num⟩, H_poly_half]
    ring
  conv_lhs => rw [← hcdf]
  exact (F_fam t).quantileFn_cdfFn hsupp

private lemma F_fam_quantileFn_mem_Icc {t : ℝ} (_ht : t ∈ Ico (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (F_fam t).quantileFn s ∈ Icc (0 : ℝ) 1 := by
  have htop : (F_fam t).θMax ≠ ⊤ := by rw [F_fam_θMax]; exact ENNReal.one_ne_top
  rcases hs.2.eq_or_lt with rfl | hlt
  · rw [(F_fam t).quantileFn_one_of_ne_top htop, F_fam_θMax, ENNReal.toReal_one]
    exact ⟨zero_le_one, le_rfl⟩
  · have hmem := (F_fam t).quantileFn_mem_halfOpenSupport ⟨hs.1, hlt⟩
    rw [RegularValueDist.halfOpenSupport, F_fam_θMin, F_fam_θMax] at hmem
    exact ⟨hmem.1, (ENNReal.ofReal_lt_one.mp hmem.2).le⟩

private lemma F_fam_cdfFn_quantileFn {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (F_fam t).cdfFn ((F_fam t).quantileFn s) = s := by
  rcases hs.2.eq_or_lt with rfl | hlt
  · have htop : (F_fam t).θMax ≠ ⊤ := by rw [F_fam_θMax]; exact ENNReal.one_ne_top
    rw [(F_fam t).quantileFn_one_of_ne_top htop, F_fam_θMax, ENNReal.toReal_one,
      F_fam_cdfFn_eq ht ⟨zero_le_one, le_rfl⟩, H_poly_of_ge (x := 1) (by norm_num)]
    ring
  · exact (F_fam t).cdfFn_quantileFn ⟨hs.1, hlt⟩

private lemma F_fam_quantileFn_bounds {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (2 / 9 : ℝ) * s ≤ (F_fam t).quantileFn s ∧
      (F_fam t).quantileFn s ≤ s / (1 - t) ∧
      (2 / 9 : ℝ) * (1 - s) ≤ 1 - (F_fam t).quantileFn s ∧
      1 - (F_fam t).quantileFn s ≤ (1 - s) / (1 - t) := by
  set x := (F_fam t).quantileFn s
  have hx : x ∈ Icc (0 : ℝ) 1 := F_fam_quantileFn_mem_Icc ht hs
  have hFx : (F_fam t).cdfFn x = s := F_fam_cdfFn_quantileFn ht hs
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hint : IntervalIntegrable (f_fam t) volume 0 1 :=
    (continuous_f_fam t).intervalIntegrable 0 1
  have hint_0x : IntervalIntegrable (f_fam t) volume 0 x :=
    (continuous_f_fam t).intervalIntegrable 0 x
  have hint_x1 : IntervalIntegrable (f_fam t) volume x 1 :=
    (continuous_f_fam t).intervalIntegrable x 1
  have hs_int : s = ∫ y in (0 : ℝ)..x, f_fam t y := by
    rw [← hFx, F_fam_cdfFn_eq ht hx, integral_f_fam, H_poly_of_le (x := 0) (by norm_num)]
    ring
  have h1s_int : 1 - s = ∫ y in x..(1 : ℝ), f_fam t y := by
    rw [← hFx, F_fam_cdfFn_eq ht hx, integral_f_fam, H_poly_of_ge (x := 1) (by norm_num)]
    ring
  have h_le_s : s ≤ (9 / 2) * x := by
    rw [hs_int]
    have hm := intervalIntegral.integral_mono_on hx.1 hint_0x intervalIntegrable_const
      fun y _ ↦ f_fam_le ht y
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have h_ge_s : (1 - t) * x ≤ s := by
    rw [hs_int]
    have hm := intervalIntegral.integral_mono_on hx.1 intervalIntegrable_const hint_0x
      fun y _ ↦ f_fam_ge_one_sub ht.1 y
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have h_le_1s : 1 - s ≤ (9 / 2) * (1 - x) := by
    rw [h1s_int]
    have hm := intervalIntegral.integral_mono_on hx.2 hint_x1 intervalIntegrable_const
      fun y _ ↦ f_fam_le ht y
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have h_ge_1s : (1 - t) * (1 - x) ≤ 1 - s := by
    rw [h1s_int]
    have hm := intervalIntegral.integral_mono_on hx.2 intervalIntegrable_const hint_x1
      fun y _ ↦ f_fam_ge_one_sub ht.1 y
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  refine ⟨by linarith, (le_div_iff₀ h1t).mpr (by linarith),
    by linarith, (le_div_iff₀ h1t).mpr (by linarith)⟩

private lemma F_fam_quantileFn_low {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ (1 - t) / 3) :
    (F_fam t).quantileFn s = s / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set x := s / (1 - t)
  have hx0 : 0 ≤ x := div_nonneg hs0 h1t.le
  have hx13 : x ≤ 1 / 3 := by
    dsimp [x]
    rw [div_le_iff₀ h1t]
    linarith
  have hx_supp : x ∈ (F_fam t).supportInterval := by
    rw [F_fam_supportInterval]
    exact ⟨hx0, by linarith⟩
  have hcdf : (F_fam t).cdfFn x = s := by
    rw [F_fam_cdfFn_eq ht ⟨hx0, by linarith⟩, H_poly_of_le hx13]
    dsimp [x]
    field_simp [h1t.ne']
    ring
  conv_lhs => rw [← hcdf]
  exact (F_fam t).quantileFn_cdfFn hx_supp

private lemma F_fam_quantileFn_high {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {s : ℝ}
    (hs0 : 1 - (1 - t) / 3 ≤ s) (hs1 : s ≤ 1) :
    (F_fam t).quantileFn s = 1 - (1 - s) / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set x := 1 - (1 - s) / (1 - t)
  have hx23 : 2 / 3 ≤ x := by
    dsimp [x]
    have hle : (1 - s) / (1 - t) ≤ 1 / 3 := by
      rw [div_le_iff₀ h1t]; linarith
    linarith
  have hx1 : x ≤ 1 := by
    dsimp [x]
    have hnn : 0 ≤ (1 - s) / (1 - t) := div_nonneg (sub_nonneg.mpr hs1) h1t.le
    linarith
  have hx_supp : x ∈ (F_fam t).supportInterval := by
    rw [F_fam_supportInterval]
    exact ⟨by linarith, hx1⟩
  have hcdf : (F_fam t).cdfFn x = s := by
    rw [F_fam_cdfFn_eq ht ⟨by linarith, hx1⟩, H_poly_of_ge hx23]
    dsimp [x]
    field_simp [h1t.ne']
    ring
  conv_lhs => rw [← hcdf]
  exact (F_fam t).quantileFn_cdfFn hx_supp

private lemma hasComparableUpperTails_F_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    HasComparableUpperTails (F_fam t) uniformZeroOne := by
  refine ⟨by rw [F_fam_θMax]; rfl, 2 / 3, ?_, ?_, ?_⟩
  · rw [F_fam_quantileFn_half ht, uniformZeroOne_quantileFn_eq ⟨by norm_num, by norm_num⟩]
    norm_num
  · rw [F_fam_θMax]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  · have hset : {x : ℝ | (2 / 3 : ℝ) < x ∧ ENNReal.ofReal x < (F_fam t).θMax} =
        Ioo (2 / 3 : ℝ) 1 := by
      ext x
      simp only [F_fam_θMax, mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
      intro _
      exact ⟨ENNReal.ofReal_lt_one.mp, ENNReal.ofReal_lt_one.mpr⟩
    rw [hset]
    let g : ℝ → ℝ := fun x ↦ |Real.log (1 - t)| / x ^ 2
    have hg_cont : ContinuousOn g (Icc (2 / 3 : ℝ) 1) :=
      continuousOn_const.div (continuousOn_pow 2) fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])
    have hg_int : IntegrableOn g (Ioo (2 / 3 : ℝ) 1) volume :=
      hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine hg_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hx_Icc : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
    have hS1 : (F_fam t).survivalFn x = (1 - t) * (1 - x) := by
      change 1 - (F_fam t).cdfFn x = _
      rw [F_fam_cdfFn_eq ht hx_Icc, H_poly_of_ge hx.1.le]
      ring
    have hS2 : uniformZeroOne.survivalFn x = 1 - x := by
      change 1 - uniformZeroOne.cdfFn x = _
      rw [uniformZeroOne_cdfFn_eq hx_Icc]
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    dsimp [g]
    rw [hS1, hS2, mul_div_cancel_right₀ (1 - t) h1x]

private lemma selected_and_tendsto_of_comparableUpperTails {F₁ F₂ : RegularValueDist}
    (htail : HasComparableUpperTails F₁ F₂) (G : EscalationTech) :
    IsAsymWildTypeSelectedProfile G F₁ F₂
      (asymSelectedPhysicalStrategy₁ G F₁ F₂)
      (asymSelectedPhysicalStrategy₂ G F₁ F₂) ∧
      (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
        (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) →
        Tendsto (fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (s₁ c) (s₂ c))
          (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F₁ F₂))) ∧
      asymPeaceProb G F₁ F₂ = asymPeaceProb expOneTech F₁ F₂ := by
  have hconv : HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn :=
    ((lemmaLimitMatching F₁ F₂).2.2.2.1 htail.1).mpr htail
  have hbr := (lemmaLimitMatching F₁ F₂).2.2.2.2.1 hconv
  have hsel := (hbr.2 G).2.2.2.2.2.2.1
  obtain ⟨c_seq₀, hc₀_mem, hc₀_lim⟩ : ∃ c_seq : ℕ → ℝ,
      (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto c_seq atTop (𝓝 1) := by
    refine ⟨fun n ↦ 1 - 1 / ((n : ℝ) + 2), fun n ↦ ?_, ?_⟩
    · have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (zero_lt_one.trans hden)
      have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
      exact ⟨by linarith, by linarith⟩
    · have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by dsimp; push_cast; ring
      simpa using tendsto_const_nhds.sub ht0
  have hc₀_lt : Tendsto c_seq₀ atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₀_lim, Eventually.of_forall fun n ↦ (hc₀_mem n).2⟩
  have hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn
      (matchingShift F₁.quantileFn F₂.quantileFn) :=
    ((lemmaLimitMatching F₁ F₂).1 c_seq₀ _ hc₀_mem hc₀_lim (hbr.1.comp hc₀_lt)).1
  have hdisG := lemmaDisasterFormula F₁ F₂ (matchingShift F₁.quantileFn F₂.quantileFn) hadm
    G expOneTech
  have hdisE := lemmaDisasterFormula F₁ F₂ (matchingShift F₁.quantileFn F₂.quantileFn) hadm
    expOneTech G
  have hshift_G : shiftedPeaceProb G F₁ F₂ (matchingShift F₁.quantileFn F₂.quantileFn) =
      asymPeaceProb G F₁ F₂ := hdisG.2.2.2.1 hconv rfl
  have hshift_E : shiftedPeaceProb expOneTech F₁ F₂ (matchingShift F₁.quantileFn F₂.quantileFn) =
      asymPeaceProb expOneTech F₁ F₂ := hdisE.2.2.2.1 hconv rfl
  have hneut : asymPeaceProb G F₁ F₂ = asymPeaceProb expOneTech F₁ F₂ := by
    rw [← hshift_G, ← hshift_E]
    exact hdisG.2.2.1
  refine ⟨hsel, fun s₁ s₂ hs ↦ ?_, hneut⟩
  rw [← hshift_G]
  refine tendsto_of_seq_tendsto fun c_seq hc_seq ↦ ?_
  have hc_Ioo : ∀ᶠ n in atTop, c_seq n ∈ Ioo (0 : ℝ) 1 :=
    hc_seq (Ioo_mem_nhdsLT zero_lt_one)
  rw [tendsto_nhdsWithin_iff] at hc_seq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc_Ioo
  let c' : ℕ → ℝ := fun n ↦ c_seq (n + N)
  have hc'_mem : ∀ n, c' n ∈ Ioo (0 : ℝ) 1 := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hc'_lim : Tendsto c' atTop (𝓝 1) := (tendsto_add_atTop_iff_nat N).mpr hc_seq.1
  have hc'_lt : Tendsto c' atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc'_lim, Eventually.of_forall fun n ↦ (hc'_mem n).2⟩
  have hseq := (((lemmaLimitMatching F₁ F₂).1 c' _ hc'_mem hc'_lim
    (hbr.1.comp hc'_lt)).2 G).2.2.2.2.2 s₁ s₂ hs
  exact (tendsto_add_atTop_iff_nat N).mp hseq.2.2.2

/-! ### 2. Conditional Kernel Density, Convex Order, and Nontrivial Comparison -/

private def w_lin (θ x : ℝ) : ℝ :=
  1 + 6 * (2 * θ - 1) * (x - 1 / 2)

private lemma continuous_w_lin_uncurry : Continuous (Function.uncurry w_lin) := by
  change Continuous fun p : ℝ × ℝ ↦ 1 + 6 * (2 * p.1 - 1) * (p.2 - 1 / 2)
  fun_prop

private lemma w_lin_nonneg {θ x : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    0 ≤ w_lin θ x := by
  unfold w_lin
  have h1 : |2 * θ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h2 : |6 * (x - 1 / 2)| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmul : |2 * θ - 1| * |6 * (x - 1 / 2)| ≤ 1 := by nlinarith [abs_nonneg (2 * θ - 1)]
  rw [← abs_mul] at hmul
  have hlow := (abs_le.mp hmul).1
  linarith

private lemma integral_w_lin_theta (x : ℝ) : ∫ θ in (0 : ℝ)..1, w_lin θ x = 1 := by
  let P : ℝ → ℝ := fun θ ↦ θ + 6 * (θ ^ 2 - θ) * (x - 1 / 2)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt P (w_lin θ x) θ := by
    intro θ _
    dsimp [P, w_lin]
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - y) (2 * θ - 1) θ := by
      simpa using (hasDerivAt_pow 2 θ).fun_sub (hasDerivAt_id θ)
    refine ((hasDerivAt_id θ).fun_add ((hd1.const_mul 6).mul_const (x - 1 / 2))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by unfold w_lin; fun_prop : Continuous fun θ ↦ w_lin θ x).intervalIntegrable 0 1)]
  dsimp [P]
  ring

private lemma integral_mul_w_lin_theta (x : ℝ) : ∫ θ in (0 : ℝ)..1, θ * w_lin θ x = x := by
  let P : ℝ → ℝ := fun θ ↦ θ ^ 2 / 2 + (4 * θ ^ 3 - 3 * θ ^ 2) * (x - 1 / 2)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt P (θ * w_lin θ x) θ := by
    intro θ _
    dsimp [P, w_lin]
    have hd0 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 : ℕ) * θ ^ (2 - 1) / 2) θ :=
      (hasDerivAt_pow 2 θ).div_const 2
    have hd1 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3 - 3 * y ^ 2)
        (4 * ((3 : ℕ) * θ ^ (3 - 1)) - 3 * ((2 : ℕ) * θ ^ (2 - 1))) θ :=
      ((hasDerivAt_pow 3 θ).const_mul 4).fun_sub ((hasDerivAt_pow 2 θ).const_mul 3)
    refine (hd0.fun_add (hd1.mul_const (x - 1 / 2))).congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by unfold w_lin; fun_prop : Continuous fun θ ↦ θ * w_lin θ x).intervalIntegrable 0 1)]
  dsimp [P]
  ring

private lemma integral_w_lin_mul_h_poly (θ : ℝ) :
    ∫ x in (1 / 3 : ℝ)..(2 / 3), w_lin θ x * h_poly x = 1 := by
  have heq : (fun x : ℝ ↦ w_lin θ x * h_poly x) =
      fun x ↦ h_poly x + (6 * (2 * θ - 1)) * ((x - 1 / 2) * h_poly x) := by
    ext x; unfold w_lin; ring
  have hi1 : IntervalIntegrable h_poly volume (1 / 3) (2 / 3) :=
    continuous_h_poly.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ (x - 1 / 2) * h_poly x) volume (1 / 3) (2 / 3) :=
    ((continuous_id.sub continuous_const).mul continuous_h_poly).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_add hi1 (hi2.const_mul _),
    integral_h_poly, H_poly_of_le (x := 1 / 3) (by norm_num),
    H_poly_of_ge (x := 2 / 3) (by norm_num),
    intervalIntegral.integral_const_mul, integral_sub_half_mul_h_poly]
  ring

private lemma convex_jensen_w_lin {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ univ ψ) (hψ_cont : Continuous ψ)
    {x : ℝ} (hx : x ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    ψ x ≤ ∫ θ in (0 : ℝ)..1, ψ θ * w_lin θ x := by
  let m₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν : Measure ℝ := m₀.withDensity (fun θ ↦ ENNReal.ofReal (w_lin θ x))
  have hw_cont : Continuous (fun θ ↦ w_lin θ x) := by unfold w_lin; fun_prop
  have hw_int : IntegrableOn (fun θ ↦ w_lin θ x) (Ioo 0 1) volume :=
    hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hw_nn : 0 ≤ᵐ[m₀] fun θ ↦ w_lin θ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ hx
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_w_lin_theta, ENNReal.ofReal_one]
  have hν_compl : ν (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioo.compl,
      Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hint_of_cont : ∀ g : ℝ → ℝ, Continuous g →
      Integrable g ν ∧ ∫ θ, g θ ∂ν = ∫ θ in (0 : ℝ)..1, g θ * w_lin θ x := by
    intro g hg
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) hg.continuousOn
    have hg_int : Integrable g ν := by
      refine Integrable.of_bound hg.measurable.aestronglyMeasurable B ?_
      filter_upwards [ae_iff.mpr hν_compl] with θ hθ
      exact hB θ ⟨hθ.1.le, hθ.2.le⟩
    have hf_meas : AEMeasurable (fun θ ↦ ENNReal.ofReal (w_lin θ x)) m₀ :=
      (ENNReal.continuous_ofReal.comp hw_cont).measurable.aemeasurable
    have hf_top : ∀ᵐ θ ∂m₀, ENNReal.ofReal (w_lin θ x) < ∞ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    refine ⟨hg_int, ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_top,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [smul_eq_mul, ENNReal.toReal_ofReal (w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ hx), mul_comm]
  obtain ⟨hid_int, hid_val⟩ := hint_of_cont id continuous_id
  obtain ⟨hψ_int, hψ_val⟩ := hint_of_cont ψ hψ_cont
  have hj := hψ.map_integral_le hψ_cont.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ trivial) hid_int hψ_int
  have hid_x : ∫ θ, θ ∂ν = x := by
    simpa [id] using hid_val.trans (integral_mul_w_lin_theta x)
  simpa [hid_x, hψ_val] using hj

private lemma isMeanPreservingSpread_F_fam {t' t : ℝ} (ht' : 0 ≤ t') (hle : t' ≤ t)
    (ht : t < 1) :
    IsMeanPreservingSpread (F_fam t).μ (F_fam t').μ := by
  have ht'_mem : t' ∈ Ico (0 : ℝ) 1 := ⟨ht', hle.trans_lt ht⟩
  have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨ht'.trans hle, ht⟩
  intro φ hφ
  have hφ_cont : Continuous φ := hφ.locallyLipschitz.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hφ_cont.continuousOn
  obtain ⟨z₀, _, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hφ_cont.continuousOn
  set m := φ z₀
  let ψ : ℝ → ℝ := fun z ↦ φ z - m
  have hψ_cx : ConvexOn ℝ univ ψ := hφ.add_const (-m)
  have hψ_cont : Continuous ψ := hφ_cont.sub continuous_const
  have hψ_nn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ ψ z := fun z hz ↦ sub_nonneg.mpr (hz₀_min hz)
  have hint_F : ∀ s ∈ Ico (0 : ℝ) 1, Integrable φ (F_fam s).μ ∧
      ∫ x, ψ x ∂(F_fam s).μ =
        (1 - s) * (∫ x in (0 : ℝ)..1, ψ x) + s * (∫ x in (0 : ℝ)..1, ψ x * h_poly x) := by
    intro s hs
    have hφ_int : Integrable φ (F_fam s).μ := by
      refine Integrable.of_bound hφ_cont.measurable.aestronglyMeasurable M ?_
      filter_upwards [ae_iff.mpr (F_fam s).measure_compl_interiorInterval] with x hx
      rw [F_fam_interiorInterval] at hx
      exact hM x ⟨hx.1.le, hx.2.le⟩
    refine ⟨hφ_int, ?_⟩
    rw [(F_fam s).integral_eq_integral_f ψ, F_fam_interiorInterval]
    have hcongr : EqOn (fun x ↦ ψ x * (F_fam s).f x)
        (fun x ↦ (1 - s) * ψ x + s * (ψ x * h_poly x)) (Ioo (0 : ℝ) 1) := by
      intro x _
      dsimp only
      rw [F_fam_f_eq hs, f_fam]
      ring
    have hmul_cont : Continuous (fun x ↦ ψ x * h_poly x) := hψ_cont.mul continuous_h_poly
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add
        ((hψ_cont.intervalIntegrable (μ := volume) 0 1).const_mul _)
        ((hmul_cont.intervalIntegrable (μ := volume) 0 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  obtain ⟨hφ_int_t, hψ_val_t⟩ := hint_F t ht_mem
  obtain ⟨hφ_int_t', hψ_val_t'⟩ := hint_F t' ht'_mem
  rw [upperExpectation_eq_coe_integral_of_integrable φ (F_fam t).μ hφ_int_t,
    upperExpectation_eq_coe_integral_of_integrable φ (F_fam t').μ hφ_int_t',
    EReal.coe_le_coe_iff]
  have hcoarse_le : ∫ x in (0 : ℝ)..1, ψ x * h_poly x ≤ ∫ θ in (0 : ℝ)..1, ψ θ := by
    have hmul_cont : Continuous (fun x ↦ ψ x * h_poly x) := hψ_cont.mul continuous_h_poly
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hmul_cont.intervalIntegrable (μ := volume) 0 (1 / 3))
      (hmul_cont.intervalIntegrable (μ := volume) (1 / 3) 1)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hmul_cont.intervalIntegrable (μ := volume) (1 / 3) (2 / 3))
      (hmul_cont.intervalIntegrable (μ := volume) (2 / 3) 1)
    have hz1 : ∫ x in (0 : ℝ)..(1 / 3), ψ x * h_poly x = 0 := by
      have hc1 : ∀ x ∈ uIcc (0 : ℝ) (1 / 3), ψ x * h_poly x = 0 := by
        intro x hx
        rw [uIcc_of_le (by norm_num)] at hx
        rw [h_poly_of_le hx.2, mul_zero]
      rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_zero]
    have hz2 : ∫ x in (2 / 3 : ℝ)..1, ψ x * h_poly x = 0 := by
      have hc2 : ∀ x ∈ uIcc (2 / 3 : ℝ) 1, ψ x * h_poly x = 0 := by
        intro x hx
        rw [uIcc_of_le (by norm_num)] at hx
        rw [h_poly_of_ge hx.1, mul_zero]
      rw [intervalIntegral.integral_congr hc2, intervalIntegral.integral_zero]
    rw [← hsplit1, ← hsplit2, hz1, hz2, zero_add, add_zero]
    let μ_x := volume.restrict (Ioo (1 / 3 : ℝ) (2 / 3))
    let μ_θ := volume.restrict (Ioo (0 : ℝ) 1)
    have hlhs : ENNReal.ofReal (∫ x in (1 / 3 : ℝ)..(2 / 3), ψ x * h_poly x) =
        ∫⁻ x, ENNReal.ofReal (ψ x) * ENNReal.ofReal (h_poly x) ∂μ_x := by
      have hint : IntegrableOn (fun x ↦ ψ x * h_poly x) (Ioo (1 / 3 : ℝ) (2 / 3)) volume :=
        ((hψ_cont.mul continuous_h_poly).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[μ_x] fun x ↦ ψ x * h_poly x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact mul_nonneg (hψ_nn x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (h_poly_nonneg x)
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint hnn]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      exact ENNReal.ofReal_mul (hψ_nn x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hrhs : ENNReal.ofReal (∫ θ in (0 : ℝ)..1, ψ θ) =
        ∫⁻ θ, ENNReal.ofReal (ψ θ) ∂μ_θ := by
      have hint : IntegrableOn ψ (Ioo (0 : ℝ) 1) volume :=
        hψ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[μ_θ] ψ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        exact hψ_nn θ ⟨hθ.1.le, hθ.2.le⟩
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint hnn]
    have hpt : ∀ x ∈ Ioo (1 / 3 : ℝ) (2 / 3),
        ENNReal.ofReal (ψ x) ≤
          ∫⁻ θ, ENNReal.ofReal (ψ θ) * ENNReal.ofReal (w_lin θ x) ∂μ_θ := by
      intro x hx
      have hj := convex_jensen_w_lin hψ_cx hψ_cont ⟨hx.1.le, hx.2.le⟩
      have hw_cont : Continuous (fun θ ↦ ψ θ * w_lin θ x) := by unfold w_lin; fun_prop
      have hint : IntegrableOn (fun θ ↦ ψ θ * w_lin θ x) (Ioo (0 : ℝ) 1) volume :=
        hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[μ_θ] fun θ ↦ ψ θ * w_lin θ x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        exact mul_nonneg (hψ_nn θ ⟨hθ.1.le, hθ.2.le⟩)
          (w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩)
      calc ENNReal.ofReal (ψ x)
        _ ≤ ENNReal.ofReal (∫ θ in (0 : ℝ)..1, ψ θ * w_lin θ x) := ENNReal.ofReal_le_ofReal hj
        _ = ∫⁻ θ, ENNReal.ofReal (ψ θ * w_lin θ x) ∂μ_θ := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
            ofReal_integral_eq_lintegral_ofReal hint hnn]
        _ = ∫⁻ θ, ENNReal.ofReal (ψ θ) * ENNReal.ofReal (w_lin θ x) ∂μ_θ :=
          setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦
            ENNReal.ofReal_mul (hψ_nn θ ⟨hθ.1.le, hθ.2.le⟩)
    have hlint_le : ENNReal.ofReal (∫ x in (1 / 3 : ℝ)..(2 / 3), ψ x * h_poly x) ≤
        ENNReal.ofReal (∫ θ in (0 : ℝ)..1, ψ θ) := by
      rw [hlhs, hrhs]
      calc ∫⁻ x, ENNReal.ofReal (ψ x) * ENNReal.ofReal (h_poly x) ∂μ_x
        _ ≤ ∫⁻ x, (∫⁻ θ, ENNReal.ofReal (ψ θ) * ENNReal.ofReal (w_lin θ x) ∂μ_θ) *
              ENNReal.ofReal (h_poly x) ∂μ_x :=
          setLIntegral_mono' measurableSet_Ioo fun x hx ↦ by gcongr; exact hpt x hx
        _ = ∫⁻ x, ∫⁻ θ, ENNReal.ofReal (ψ θ) *
              (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_θ ∂μ_x := by
          refine lintegral_congr fun x ↦ ?_
          have hm_θ : Measurable
              (fun θ : ℝ ↦ ENNReal.ofReal (ψ θ) * ENNReal.ofReal (w_lin θ x)) :=
            (ENNReal.measurable_ofReal.comp hψ_cont.measurable).mul
              (ENNReal.measurable_ofReal.comp
                (by unfold w_lin; fun_prop : Continuous fun θ ↦ w_lin θ x).measurable)
          rw [← lintegral_mul_const _ hm_θ]
          exact lintegral_congr fun θ ↦ mul_assoc _ _ _
        _ = ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (ψ θ) *
              (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x ∂μ_θ := by
          refine lintegral_lintegral_swap ?_
          have hm_p : Measurable fun p : ℝ × ℝ ↦
              ENNReal.ofReal (ψ p.2) *
                (ENNReal.ofReal (w_lin p.2 p.1) * ENNReal.ofReal (h_poly p.1)) :=
            (ENNReal.measurable_ofReal.comp (hψ_cont.comp continuous_snd).measurable).mul
              ((ENNReal.measurable_ofReal.comp
                (continuous_w_lin_uncurry.comp continuous_swap).measurable).mul
                (ENNReal.measurable_ofReal.comp (continuous_h_poly.comp continuous_fst).measurable))
          exact hm_p.aemeasurable
        _ = ∫⁻ θ, ENNReal.ofReal (ψ θ) ∂μ_θ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
          have hm_x : Measurable
              (fun x : ℝ ↦ ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) :=
            (ENNReal.measurable_ofReal.comp
              (by unfold w_lin; fun_prop : Continuous fun x ↦ w_lin θ x).measurable).mul
              (ENNReal.measurable_ofReal.comp continuous_h_poly.measurable)
          rw [lintegral_const_mul _ hm_x]
          have h1 : ∫⁻ x, ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x) ∂μ_x = 1 := by
            have hw_cont : Continuous (fun x ↦ w_lin θ x * h_poly x) := by
              unfold w_lin h_poly; fun_prop
            have hint : IntegrableOn (fun x ↦ w_lin θ x * h_poly x)
                (Ioo (1 / 3 : ℝ) (2 / 3)) volume :=
              hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
            have hnn : 0 ≤ᵐ[μ_x] fun x ↦ w_lin θ x * h_poly x := by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              exact mul_nonneg (w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩)
                (h_poly_nonneg x)
            have hcongr : ∫⁻ x, ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x) ∂μ_x =
                ∫⁻ x, ENNReal.ofReal (w_lin θ x * h_poly x) ∂μ_x :=
              setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
                (ENNReal.ofReal_mul
                  (w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩)).symm
            rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
              ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
              integral_w_lin_mul_h_poly, ENNReal.ofReal_one]
          rw [h1, mul_one]
    have hnn_rhs : 0 ≤ ∫ θ in (0 : ℝ)..1, ψ θ :=
      intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ hψ_nn θ hθ
    exact (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hlint_le
  have hψ_le : ∫ x, ψ x ∂(F_fam t).μ ≤ ∫ x, ψ x ∂(F_fam t').μ := by
    rw [hψ_val_t, hψ_val_t']
    nlinarith [sub_nonneg.mpr hle, hcoarse_le]
  dsimp only [ψ] at hψ_le
  rw [integral_sub hφ_int_t (integrable_const m), integral_sub hφ_int_t' (integrable_const m),
    integral_const, integral_const, probReal_univ, probReal_univ, one_smul] at hψ_le
  linarith

private lemma isNontrivialComparison_F_fam {t' t : ℝ} (ht' : 0 ≤ t') (hlt : t' < t)
    (ht : t < 1) :
    IsNontrivialComparison (F_fam t).μ (F_fam t').μ := by
  have ht'_mem : t' ∈ Ico (0 : ℝ) 1 := ⟨ht', hlt.trans ht⟩
  have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨ht'.trans hlt.le, ht⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have h1t' : 0 < 1 - t' := sub_pos.mpr (hlt.trans ht)
  let a := (1 - t) / 3
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hsub : Ioo (0 : ℝ) a ⊆
      {u ∈ Ioo (0 : ℝ) 1 | quantile (F_fam t).μ u ≠ quantile (F_fam t').μ u} := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by dsimp [a]; linarith)⟩
    have hqt : quantile (F_fam t).μ u = u / (1 - t) :=
      F_fam_quantileFn_low ht_mem hu.1.le hu.2.le
    have hqt' : quantile (F_fam t').μ u = u / (1 - t') :=
      F_fam_quantileFn_low ht'_mem hu.1.le (hu.2.le.trans (by dsimp [a]; linarith))
    refine ⟨hu_Ioo, ?_⟩
    rw [hqt, hqt']
    intro heq
    have hmul := (div_eq_div_iff h1t.ne' h1t'.ne').mp heq
    nlinarith [hu.1, hlt]
  have hvol : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) a) := by
    rw [Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr ha_pos
  exact hvol.trans_le (measure_mono hsub)

private lemma F_fam_μ_ne_uniformZeroOne {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (F_fam t).μ ≠ uniformZeroOne.μ := by
  intro heq
  have hcdf : ProbabilityTheory.cdf (F_fam t).μ (1 / 3) =
      ProbabilityTheory.cdf uniformZeroOne.μ (1 / 3) := by rw [heq]
  change (F_fam t).cdfFn (1 / 3) = uniformZeroOne.cdfFn (1 / 3) at hcdf
  rw [F_fam_cdfFn_eq ⟨ht.1.le, ht.2⟩ ⟨by norm_num, by norm_num⟩,
    H_poly_of_le le_rfl, uniformZeroOne_cdfFn_eq ⟨by norm_num, by norm_num⟩] at hcdf
  linarith [ht.1]

/-! ### 3. Explicit Signal Markov Kernels, Posterior Induction, and Blackwell Garbling -/

private lemma uniformZeroOne_μ_eq : uniformZeroOne.μ = volume.restrict (Ioo (0 : ℝ) 1) := by
  change (volume.restrict (Ioo (0 : ℝ) 1)).withDensity 1 = _
  exact withDensity_one

private def clamp01 (θ : ℝ) : ℝ :=
  max 0 (min 1 θ)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_mem_Icc (θ : ℝ) : clamp01 θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : clamp01 θ = θ := by
  rw [clamp01, min_eq_right hθ.2, max_eq_right hθ.1]

private def p_coarse (θ s : ℝ) : ℝ :=
  w_lin (clamp01 θ) (s - 2) * h_poly (s - 2)

private lemma continuous_p_coarse_uncurry : Continuous (Function.uncurry p_coarse) := by
  change Continuous fun p : ℝ × ℝ ↦ w_lin (clamp01 p.1) (p.2 - 2) * h_poly (p.2 - 2)
  exact (continuous_w_lin_uncurry.comp
    ((continuous_clamp01.comp continuous_fst).prodMk
      (continuous_snd.sub continuous_const))).mul
    (continuous_h_poly.comp (continuous_snd.sub continuous_const))

private lemma p_coarse_nonneg (θ s : ℝ) : 0 ≤ p_coarse θ s := by
  unfold p_coarse
  by_cases hs : s - 2 ∈ Icc (1 / 3 : ℝ) (2 / 3)
  · exact mul_nonneg (w_lin_nonneg (clamp01_mem_Icc θ) hs) (h_poly_nonneg _)
  · have hh0 : h_poly (s - 2) = 0 := by
      rcases le_or_gt (s - 2) (1 / 3) with hle | hgt
      · exact h_poly_of_le hle
      · have hge : 2 / 3 ≤ s - 2 := le_of_not_ge fun hlt ↦ hs ⟨hgt.le, hlt⟩
        exact h_poly_of_ge hge
    rw [hh0, mul_zero]

private lemma integral_p_coarse (θ : ℝ) : ∫ s in (7 / 3 : ℝ)..(8 / 3), p_coarse θ s = 1 := by
  unfold p_coarse
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun x ↦ w_lin (clamp01 θ) x * h_poly x) (2 : ℝ) (a := (7 / 3 : ℝ)) (b := (8 / 3 : ℝ))
  norm_num at hsub
  exact hsub.trans (integral_w_lin_mul_h_poly (clamp01 θ))

private def ν_coarse_ref : Measure ℝ :=
  volume.restrict (Ioo (7 / 3 : ℝ) (8 / 3))

private instance : IsFiniteMeasure ν_coarse_ref :=
  ⟨by rw [ν_coarse_ref, Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private def κ_coarse : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ ν_coarse_ref)
    (fun θ s ↦ ENNReal.ofReal (p_coarse θ s))

private lemma measurable_p_coarse_ennreal :
    Measurable (Function.uncurry fun θ s ↦ ENNReal.ofReal (p_coarse θ s)) :=
  (ENNReal.continuous_ofReal.comp continuous_p_coarse_uncurry).measurable

private lemma κ_coarse_apply (θ : ℝ) :
    κ_coarse θ = ν_coarse_ref.withDensity (fun s ↦ ENNReal.ofReal (p_coarse θ s)) := by
  rw [κ_coarse, Kernel.withDensity_apply _ measurable_p_coarse_ennreal, Kernel.const_apply]

private instance : IsMarkovKernel κ_coarse := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  rw [κ_coarse_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hp_cont : Continuous (p_coarse θ) :=
    continuous_p_coarse_uncurry.comp (continuous_const.prodMk continuous_id)
  have hint : IntegrableOn (p_coarse θ) (Ioo (7 / 3 : ℝ) (8 / 3)) volume :=
    hp_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[ν_coarse_ref] p_coarse θ :=
    Eventually.of_forall fun s ↦ p_coarse_nonneg θ s
  rw [ν_coarse_ref, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    integral_p_coarse, ENNReal.ofReal_one]

private lemma κ_coarse_compl_Ioo (θ : ℝ) :
    κ_coarse θ (Ioo (7 / 3 : ℝ) (8 / 3))ᶜ = 0 := by
  rw [κ_coarse_apply, ν_coarse_ref, withDensity_apply _ measurableSet_Ioo.compl,
    Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private def mixKernel (p q : ℝ≥0∞) (κ₁ κ₂ : Kernel ℝ ℝ) : Kernel ℝ ℝ where
  toFun a := p • κ₁ a + q • κ₂ a
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hs ↦
    (measurable_const.mul (κ₁.measurable_coe hs)).add
      (measurable_const.mul (κ₂.measurable_coe hs))

private lemma mixKernel_apply (p q : ℝ≥0∞) (κ₁ κ₂ : Kernel ℝ ℝ) (a : ℝ) :
    mixKernel p q κ₁ κ₂ a = p • κ₁ a + q • κ₂ a :=
  rfl

private lemma isMarkovKernel_mixKernel {p q : ℝ≥0∞} (hpq : p + q = 1)
    (κ₁ κ₂ : Kernel ℝ ℝ) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (mixKernel p q κ₁ κ₂) := by
  refine ⟨fun a ↦ ⟨?_⟩⟩
  rw [mixKernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one, hpq]

private def κ_fam (t : ℝ) : Kernel ℝ ℝ :=
  mixKernel (ENNReal.ofReal (1 - clamp01 t)) (ENNReal.ofReal (clamp01 t)) Kernel.id κ_coarse

private instance (t : ℝ) : IsMarkovKernel (κ_fam t) := by
  have hc := clamp01_mem_Icc t
  refine isMarkovKernel_mixKernel ?_ Kernel.id κ_coarse
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hc.2) hc.1, sub_add_cancel, ENNReal.ofReal_one]

private lemma κ_fam_apply_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    κ_fam t θ = ENNReal.ofReal (1 - t) • Measure.dirac θ + ENNReal.ofReal t • κ_coarse θ := by
  rw [κ_fam, mixKernel_apply, clamp01_of_mem_Icc ht, Kernel.id_apply]

private lemma isBlackwellMoreInformative_κ_fam {t' t : ℝ} (ht' : 0 ≤ t') (hlt : t' < t)
    (ht : t < 1) :
    IsBlackwellMoreInformative uniformZeroOne.μ (κ_fam t') (κ_fam t) := by
  have ht'_Icc : t' ∈ Icc (0 : ℝ) 1 := ⟨ht', (hlt.trans ht).le⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht'.trans hlt.le, ht.le⟩
  have h1t' : 0 < 1 - t' := sub_pos.mpr (hlt.trans ht)
  let α_m := (1 - t) / (1 - t')
  let β_m := (t - t') / (1 - t')
  have hα_nn : 0 ≤ α_m := div_nonneg (sub_pos.mpr ht).le h1t'.le
  have hβ_nn : 0 ≤ β_m := div_nonneg (sub_pos.mpr hlt).le h1t'.le
  have hαβ_sum : ENNReal.ofReal α_m + ENNReal.ofReal β_m = 1 := by
    rw [← ENNReal.ofReal_add hα_nn hβ_nn]
    have hsum : α_m + β_m = 1 := by
      dsimp [α_m, β_m]; field_simp [h1t'.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  let γ_low := mixKernel (ENNReal.ofReal α_m) (ENNReal.ofReal β_m) Kernel.id κ_coarse
  have : IsMarkovKernel γ_low := isMarkovKernel_mixKernel hαβ_sum Kernel.id κ_coarse
  let γ := Kernel.piecewise (s := Iio (3 / 2 : ℝ)) measurableSet_Iio γ_low Kernel.id
  refine ⟨inferInstance, inferInstance, γ, inferInstance, ?_⟩
  have hae : ∀ᵐ θ ∂uniformZeroOne.μ, θ ∈ Ioo (0 : ℝ) 1 := by
    rw [uniformZeroOne_μ_eq]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae] with θ hθ
  refine Measure.ext fun B hB ↦ ?_
  rw [Kernel.comp_apply' _ _ _ hB, κ_fam_apply_of_mem_Icc ht_Icc,
    κ_fam_apply_of_mem_Icc ht'_Icc]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    lintegral_add_measure, lintegral_smul_measure]
  have hdir : ∫⁻ s, γ s B ∂Measure.dirac θ =
      ENNReal.ofReal α_m * Measure.dirac θ B + ENNReal.ofReal β_m * κ_coarse θ B := by
    rw [lintegral_dirac' θ (γ.measurable_coe hB)]
    have hθ_lt : θ ∈ Iio (3 / 2 : ℝ) := by change θ < 3 / 2; linarith [hθ.2]
    dsimp only [γ]
    rw [Kernel.piecewise_apply', if_pos hθ_lt]
    simp [γ_low, mixKernel_apply, Kernel.id_apply, Measure.dirac_apply' _ hB]
  have hcoarse : ∫⁻ s, γ s B ∂κ_coarse θ = κ_coarse θ B := by
    have hae_s : ∀ᵐ s ∂κ_coarse θ, γ s B = B.indicator 1 s := by
      filter_upwards [ae_iff.mpr (κ_coarse_compl_Ioo θ)] with s hs
      have hnot : s ∉ Iio (3 / 2 : ℝ) := by
        intro hlt; change s < 3 / 2 at hlt; linarith [hs.1]
      dsimp only [γ]
      rw [Kernel.piecewise_apply', if_neg hnot, Kernel.id_apply, Measure.dirac_apply' _ hB]
    rw [lintegral_congr_ae hae_s, lintegral_indicator_one hB]
  rw [hdir, hcoarse, mul_add, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul h1t'.le, ← ENNReal.ofReal_mul h1t'.le]
  have h1 : (1 - t') * α_m = 1 - t := by dsimp [α_m]; field_simp [h1t'.ne']
  have h2 : (1 - t') * β_m = t - t' := by dsimp [β_m]; field_simp [h1t'.ne']
  rw [h1, h2, add_assoc, ← add_mul, ← ENNReal.ofReal_add (sub_pos.mpr hlt).le ht',
    sub_add_cancel]

private def m_post (s : ℝ) : ℝ :=
  if s < 3 / 2 then s else s - 2

private lemma measurable_m_post : Measurable m_post :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.sub measurable_const)

private lemma lintegral_shift_coarse (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioo (7 / 3 : ℝ) (8 / 3), g s) =
      ∫⁻ x in Ioo (1 / 3 : ℝ) (2 / 3), g (x + 2) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_right_eq_self ((Ioo (7 / 3 : ℝ) (8 / 3)).indicator g) 2]
  refine lintegral_congr fun x ↦ ?_
  have hmem : x + 2 ∈ Ioo (7 / 3 : ℝ) (8 / 3) ↔ x ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
    simp only [mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  by_cases hx : x ∈ Ioo (1 / 3 : ℝ) (2 / 3)
  · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]

private lemma map_m_post_κ_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (κ_fam t ∘ₘ uniformZeroOne.μ).map m_post = (F_fam t).μ := by
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply measurable_m_post hA,
    Measure.bind_apply (measurable_m_post hA) (κ_fam t).aemeasurable,
    uniformZeroOne_μ_eq, F_fam_μ_eq ht, withDensity_apply _ hA,
    Measure.restrict_restrict hA]
  let μ_θ := volume.restrict (Ioo (0 : ℝ) 1)
  have hcongr_θ : ∀ᵐ θ ∂μ_θ, κ_fam t θ (m_post ⁻¹' A) =
      ENNReal.ofReal (1 - t) * A.indicator 1 θ +
        ENNReal.ofReal t *
          ∫⁻ x in Ioo (1 / 3 : ℝ) (2 / 3),
            A.indicator 1 x *
              (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [κ_fam_apply_of_mem_Icc ht_Icc]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have hmθ : m_post θ = θ := if_pos (by linarith [hθ.2] : θ < 3 / 2)
    have hdir : Measure.dirac θ (m_post ⁻¹' A) = A.indicator 1 θ := by
      rw [Measure.dirac_apply' _ (measurable_m_post hA)]
      by_cases hθA : θ ∈ A <;> simp [hmθ, hθA]
    have hcoarse : κ_coarse θ (m_post ⁻¹' A) =
        ∫⁻ x in Ioo (1 / 3 : ℝ) (2 / 3),
          A.indicator 1 x * (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) := by
      rw [κ_coarse_apply, withDensity_apply _ (measurable_m_post hA), ν_coarse_ref,
        Measure.restrict_restrict (measurable_m_post hA)]
      have hrewrite : ∫⁻ s in m_post ⁻¹' A ∩ Ioo (7 / 3 : ℝ) (8 / 3),
          ENNReal.ofReal (p_coarse θ s) =
            ∫⁻ s in Ioo (7 / 3 : ℝ) (8 / 3),
              (m_post ⁻¹' A).indicator (fun s ↦ ENNReal.ofReal (p_coarse θ s)) s := by
        rw [lintegral_indicator (measurable_m_post hA),
          Measure.restrict_restrict (measurable_m_post hA), inter_comm]
      rw [hrewrite, lintegral_shift_coarse]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hms : m_post (x + 2) = x := by
        rw [m_post, if_neg (by linarith [hx.1] : ¬ x + 2 < 3 / 2)]
        ring
      have hp : ENNReal.ofReal (p_coarse θ (x + 2)) =
          ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x) := by
        rw [p_coarse, clamp01_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩, add_sub_cancel_right,
          ENNReal.ofReal_mul (w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩)]
      by_cases hxA : x ∈ A
      · have hpre : x + 2 ∈ m_post ⁻¹' A := by simp [hms, hxA]
        rw [indicator_of_mem hpre, indicator_of_mem hxA, Pi.one_apply, one_mul, hp]
      · have hpre : x + 2 ∉ m_post ⁻¹' A := by simp [hms, hxA]
        rw [indicator_of_notMem hpre, indicator_of_notMem hxA, zero_mul]
    rw [hdir, hcoarse]
  rw [lintegral_congr_ae hcongr_θ]
  let μ_x := volume.restrict (Ioo (1 / 3 : ℝ) (2 / 3))
  have hm1 : Measurable (fun θ : ℝ ↦ ENNReal.ofReal (1 - t) * A.indicator 1 θ) :=
    measurable_const.mul (measurable_one.indicator hA)
  have hm_joint : Measurable (Function.uncurry fun θ x : ℝ ↦
      A.indicator 1 x * (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x))) :=
    ((measurable_one.indicator hA).comp measurable_snd).mul
      ((ENNReal.measurable_ofReal.comp continuous_w_lin_uncurry.measurable).mul
        (ENNReal.measurable_ofReal.comp (continuous_h_poly.comp continuous_snd).measurable))
  have hm_intA : Measurable (fun θ : ℝ ↦ ∫⁻ x, A.indicator 1 x *
      (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x) :=
    hm_joint.lintegral_prod_right'
  rw [lintegral_add_left hm1, lintegral_const_mul _ (measurable_one.indicator hA),
    lintegral_const_mul _ hm_intA,
    lintegral_indicator_one hA, Measure.restrict_apply hA]
  have htonelli : ∫⁻ θ, ∫⁻ x, A.indicator 1 x *
        (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x ∂μ_θ =
      ∫⁻ x in A ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal (h_poly x) := by
    rw [lintegral_lintegral_swap hm_joint.aemeasurable]
    have hinner : ∀ x ∈ Ioo (1 / 3 : ℝ) (2 / 3),
        (∫⁻ θ, A.indicator 1 x *
          (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_θ) =
          A.indicator (fun y ↦ ENNReal.ofReal (h_poly y)) x := by
      intro x hx
      have h_ind : ∀ θ, A.indicator 1 x *
          (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) =
          (A.indicator 1 x * ENNReal.ofReal (h_poly x)) * ENNReal.ofReal (w_lin θ x) :=
        fun θ ↦ by ring
      simp_rw [h_ind]
      have hm_θw : Measurable (fun θ : ℝ ↦ ENNReal.ofReal (w_lin θ x)) :=
        ENNReal.measurable_ofReal.comp
          (by unfold w_lin; fun_prop : Continuous fun θ ↦ w_lin θ x).measurable
      rw [lintegral_const_mul _ hm_θw]
      have hw1 : ∫⁻ θ, ENNReal.ofReal (w_lin θ x) ∂μ_θ = 1 := by
        have hw_cont : Continuous (fun θ ↦ w_lin θ x) := by unfold w_lin; fun_prop
        have hint : IntegrableOn (fun θ ↦ w_lin θ x) (Ioo 0 1) volume :=
          hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hnn : 0 ≤ᵐ[μ_θ] fun θ ↦ w_lin θ x := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
          exact w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_w_lin_theta, ENNReal.ofReal_one]
      rw [hw1, mul_one]
      by_cases hxA : x ∈ A <;> simp [hxA]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner, lintegral_indicator hA,
      Measure.restrict_restrict hA]
    rw [← lintegral_indicator (hA.inter measurableSet_Ioo),
      ← lintegral_indicator (hA.inter measurableSet_Ioo)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx1 : x ∈ A ∩ Ioo (1 / 3 : ℝ) (2 / 3)
    · have hx2 : x ∈ A ∩ Ioo (0 : ℝ) 1 :=
        ⟨hx1.1, by linarith [hx1.2.1], by linarith [hx1.2.2]⟩
      rw [indicator_of_mem hx1, indicator_of_mem hx2]
    · rw [indicator_of_notMem hx1]
      by_cases hx2 : x ∈ A ∩ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hx2]
        have hh0 : h_poly x = 0 := by
          rcases le_or_gt x (1 / 3) with hle | hgt
          · exact h_poly_of_le hle
          · rcases le_or_gt (2 / 3) x with hge | hlt
            · exact h_poly_of_ge hge
            · exact False.elim (hx1 ⟨hx2.1, hgt, hlt⟩)
        simp [hh0]
      · rw [indicator_of_notMem hx2]
  have hm_h : Measurable (fun x : ℝ ↦ ENNReal.ofReal (h_poly x)) :=
    ENNReal.measurable_ofReal.comp continuous_h_poly.measurable
  rw [htonelli, ← setLIntegral_one (A ∩ Ioo (0 : ℝ) 1),
    ← lintegral_const_mul _ measurable_const,
    ← lintegral_const_mul _ hm_h,
    ← lintegral_add_left measurable_const]
  refine setLIntegral_congr_fun (hA.inter measurableSet_Ioo) fun x _ ↦ ?_
  rw [mul_one, ← ENNReal.ofReal_mul ht.1,
    ← ENNReal.ofReal_add (sub_pos.mpr ht.2).le (mul_nonneg ht.1 (h_poly_nonneg x)), f_fam]

private lemma inducesPosteriorValueDist_κ_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    InducesPosteriorValueDist uniformZeroOne.μ (κ_fam t) (F_fam t) := by
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  let ν := uniformZeroOne.μ ⊗ₘ κ_fam t
  have hint_fst : Integrable (fun p : ℝ × ℝ ↦ p.1) ν := by
    have hmap : Integrable (fun x : ℝ ↦ x) (ν.map Prod.fst) := by
      change Integrable (fun x : ℝ ↦ x) ν.fst
      rw [Measure.fst_compProd]
      exact uniformZeroOne.integrable_id
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hmap
  have hint_snd : Integrable (fun p : ℝ × ℝ ↦ m_post p.2) ν := by
    have hmap : Integrable (fun x : ℝ ↦ x) ((κ_fam t ∘ₘ uniformZeroOne.μ).map m_post) := by
      rw [map_m_post_κ_fam ht]
      exact (F_fam t).integrable_id
    have hm_int : Integrable m_post (κ_fam t ∘ₘ uniformZeroOne.μ) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable
        measurable_m_post.aemeasurable).mp hmap
    exact (Measure.integrable_compProd_snd_iff hm_int.aestronglyMeasurable).mpr hm_int
  refine ⟨inferInstance, m_post, measurable_m_post, hint_fst, hint_snd, ?_, map_m_post_κ_fam ht⟩
  intro B hB
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' B
  have hS : MeasurableSet S := measurable_snd hB
  have hae_pos : ∀ᵐ p ∂ν, 0 ≤ p.1 ∧ 0 ≤ m_post p.2 := by
    refine Measure.ae_compProd_of_ae_ae
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const (measurable_m_post.comp measurable_snd))) ?_
    rw [uniformZeroOne_μ_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [κ_fam_apply_of_mem_Icc ht_Icc, ae_iff]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero]
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · refine measure_mono_null (t := ({θ} : Set ℝ)ᶜ) (fun s hs ↦ ?_)
        (by rw [Measure.dirac_apply' θ (measurableSet_singleton θ).compl]; simp)
      intro hnot_compl
      have h_eq : s = θ := by simpa using hnot_compl
      have hmθ : m_post θ = θ := if_pos (by linarith [hθ.2] : θ < 3 / 2)
      exact hs ⟨hθ.1.le, by rw [h_eq, hmθ]; exact hθ.1.le⟩
    · refine measure_mono_null (fun s hs ↦ ?_) (κ_coarse_compl_Ioo θ)
      intro hs_in
      have hms : m_post s = s - 2 := if_neg (by linarith [hs_in.1] : ¬ s < 3 / 2)
      exact hs ⟨hθ.1.le, by rw [hms]; linarith [hs_in.1]⟩
  have hnn1 : 0 ≤ᵐ[ν.restrict S] fun p : ℝ × ℝ ↦ p.1 :=
    ae_restrict_of_ae (hae_pos.mono fun _ hp ↦ hp.1)
  have hnn2 : 0 ≤ᵐ[ν.restrict S] fun p : ℝ × ℝ ↦ m_post p.2 :=
    ae_restrict_of_ae (hae_pos.mono fun _ hp ↦ hp.2)
  rw [integral_eq_lintegral_of_nonneg_ae hnn1 hint_fst.integrableOn.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn2 hint_snd.integrableOn.aestronglyMeasurable]
  congr 1
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  dsimp only [ν]
  rw [Measure.lintegral_compProd
      (f := S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1))
      ((ENNReal.measurable_ofReal.comp measurable_fst).indicator hS),
    Measure.lintegral_compProd
      (f := S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (m_post p.2)))
      ((ENNReal.measurable_ofReal.comp (measurable_m_post.comp measurable_snd)).indicator hS),
    uniformZeroOne_μ_eq]
  let μ_θ := volume.restrict (Ioo (0 : ℝ) 1)
  let μ_x := volume.restrict (Ioo (1 / 3 : ℝ) (2 / 3))
  have hlhs : (∫⁻ θ, ∫⁻ s, S.indicator (fun p ↦ ENNReal.ofReal p.1) (θ, s) ∂κ_fam t θ ∂μ_θ) =
      ENNReal.ofReal (1 - t) * (∫⁻ θ, B.indicator (fun y ↦ ENNReal.ofReal y) θ ∂μ_θ) +
        ENNReal.ofReal t *
          ∫⁻ θ, ∫⁻ x, B.indicator 1 (x + 2) * ENNReal.ofReal θ *
            (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x ∂μ_θ := by
    have hcongr : ∀ᵐ θ ∂μ_θ,
        (∫⁻ s, S.indicator (fun p ↦ ENNReal.ofReal p.1) (θ, s) ∂κ_fam t θ) =
          ENNReal.ofReal (1 - t) * B.indicator (fun y ↦ ENNReal.ofReal y) θ +
            ENNReal.ofReal t *
              ∫⁻ x, B.indicator 1 (x + 2) * ENNReal.ofReal θ *
                (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hg_meas : Measurable (fun s : ℝ ↦ S.indicator (fun p ↦ ENNReal.ofReal p.1) (θ, s)) :=
        (ENNReal.measurable_ofReal.comp measurable_fst |>.indicator hS).comp
          (measurable_const.prodMk measurable_id)
      rw [κ_fam_apply_of_mem_Icc ht_Icc, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, smul_eq_mul, smul_eq_mul, lintegral_dirac' θ hg_meas]
      have hdir_val : S.indicator (fun p ↦ ENNReal.ofReal p.1) (θ, θ) =
          B.indicator (fun y ↦ ENNReal.ofReal y) θ := by
        by_cases hθB : θ ∈ B <;> simp [S, hθB]
      have hp_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (p_coarse θ s)) :=
        ENNReal.measurable_ofReal.comp
          (continuous_p_coarse_uncurry.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hdir_val, κ_coarse_apply, lintegral_withDensity_eq_lintegral_mul _ hp_meas hg_meas,
        ν_coarse_ref, lintegral_shift_coarse]
      congr 2
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp only [Pi.mul_apply]
      have hp : ENNReal.ofReal (p_coarse θ (x + 2)) =
          ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x) := by
        rw [p_coarse, clamp01_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩, add_sub_cancel_right,
          ENNReal.ofReal_mul (w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩)]
      by_cases hxB : x + 2 ∈ B
      · have hmemS : (θ, x + 2) ∈ S := hxB
        rw [indicator_of_mem hmemS, indicator_of_mem hxB, Pi.one_apply, one_mul, hp]
        ring
      · have hnmemS : (θ, x + 2) ∉ S := hxB
        rw [indicator_of_notMem hnmemS, indicator_of_notMem hxB]; simp
    rw [lintegral_congr_ae hcongr]
    have hm_left : Measurable
        (fun θ : ℝ ↦ ENNReal.ofReal (1 - t) * B.indicator (fun y ↦ ENNReal.ofReal y) θ) :=
      measurable_const.mul (ENNReal.measurable_ofReal.indicator hB)
    have hm_j1 : Measurable (Function.uncurry fun θ x : ℝ ↦
        B.indicator 1 (x + 2) * ENNReal.ofReal θ *
          (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x))) :=
      (((measurable_one.indicator hB).comp (measurable_snd.add measurable_const)).mul
        (ENNReal.measurable_ofReal.comp measurable_fst)).mul
        ((ENNReal.measurable_ofReal.comp continuous_w_lin_uncurry.measurable).mul
          (ENNReal.measurable_ofReal.comp (continuous_h_poly.comp continuous_snd).measurable))
    have hm_int1 : Measurable (fun θ : ℝ ↦ ∫⁻ x, B.indicator 1 (x + 2) * ENNReal.ofReal θ *
        (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x) :=
      hm_j1.lintegral_prod_right'
    rw [lintegral_add_left hm_left,
      lintegral_const_mul _ (ENNReal.measurable_ofReal.indicator hB),
      lintegral_const_mul _ hm_int1]
  have hrhs : (∫⁻ θ, ∫⁻ s, S.indicator (fun p ↦ ENNReal.ofReal (m_post p.2)) (θ, s)
        ∂κ_fam t θ ∂μ_θ) =
      ENNReal.ofReal (1 - t) * (∫⁻ θ, B.indicator (fun y ↦ ENNReal.ofReal y) θ ∂μ_θ) +
        ENNReal.ofReal t *
          ∫⁻ θ, ∫⁻ x, B.indicator 1 (x + 2) * ENNReal.ofReal x *
            (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x ∂μ_θ := by
    have hcongr : ∀ᵐ θ ∂μ_θ,
        (∫⁻ s, S.indicator (fun p ↦ ENNReal.ofReal (m_post p.2)) (θ, s) ∂κ_fam t θ) =
          ENNReal.ofReal (1 - t) * B.indicator (fun y ↦ ENNReal.ofReal y) θ +
            ENNReal.ofReal t *
              ∫⁻ x, B.indicator 1 (x + 2) * ENNReal.ofReal x *
                (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hg_meas : Measurable
          (fun s : ℝ ↦ S.indicator (fun p ↦ ENNReal.ofReal (m_post p.2)) (θ, s)) :=
        (ENNReal.measurable_ofReal.comp (measurable_m_post.comp measurable_snd)
          |>.indicator hS).comp (measurable_const.prodMk measurable_id)
      rw [κ_fam_apply_of_mem_Icc ht_Icc, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, smul_eq_mul, smul_eq_mul, lintegral_dirac' θ hg_meas]
      have hmθ : m_post θ = θ := if_pos (by linarith [hθ.2] : θ < 3 / 2)
      have hdir_val : S.indicator (fun p ↦ ENNReal.ofReal (m_post p.2)) (θ, θ) =
          B.indicator (fun y ↦ ENNReal.ofReal y) θ := by
        by_cases hθB : θ ∈ B <;> simp [S, hθB, hmθ]
      have hp_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (p_coarse θ s)) :=
        ENNReal.measurable_ofReal.comp
          (continuous_p_coarse_uncurry.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hdir_val, κ_coarse_apply, lintegral_withDensity_eq_lintegral_mul _ hp_meas hg_meas,
        ν_coarse_ref, lintegral_shift_coarse]
      congr 2
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp only [Pi.mul_apply]
      have hmx : m_post (x + 2) = x := by
        rw [m_post, if_neg (by linarith [hx.1] : ¬ x + 2 < 3 / 2)]; ring
      have hp : ENNReal.ofReal (p_coarse θ (x + 2)) =
          ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x) := by
        rw [p_coarse, clamp01_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩, add_sub_cancel_right,
          ENNReal.ofReal_mul (w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩)]
      by_cases hxB : x + 2 ∈ B
      · have hmemS : (θ, x + 2) ∈ S := hxB
        rw [indicator_of_mem hmemS, indicator_of_mem hxB, Pi.one_apply, one_mul, hmx, hp]
        ring
      · have hnmemS : (θ, x + 2) ∉ S := hxB
        rw [indicator_of_notMem hnmemS, indicator_of_notMem hxB]; simp
    rw [lintegral_congr_ae hcongr]
    have hm_left : Measurable
        (fun θ : ℝ ↦ ENNReal.ofReal (1 - t) * B.indicator (fun y ↦ ENNReal.ofReal y) θ) :=
      measurable_const.mul (ENNReal.measurable_ofReal.indicator hB)
    have hm_j2 : Measurable (Function.uncurry fun θ x : ℝ ↦
        B.indicator 1 (x + 2) * ENNReal.ofReal x *
          (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x))) :=
      (((measurable_one.indicator hB).comp (measurable_snd.add measurable_const)).mul
        (ENNReal.measurable_ofReal.comp measurable_snd)).mul
        ((ENNReal.measurable_ofReal.comp continuous_w_lin_uncurry.measurable).mul
          (ENNReal.measurable_ofReal.comp (continuous_h_poly.comp continuous_snd).measurable))
    have hm_int2 : Measurable (fun θ : ℝ ↦ ∫⁻ x, B.indicator 1 (x + 2) * ENNReal.ofReal x *
        (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_x) :=
      hm_j2.lintegral_prod_right'
    rw [lintegral_add_left hm_left,
      lintegral_const_mul _ (ENNReal.measurable_ofReal.indicator hB),
      lintegral_const_mul _ hm_int2]
  rw [hlhs, hrhs]
  congr 2
  have hm_j1 : Measurable (Function.uncurry fun θ x : ℝ ↦
      B.indicator 1 (x + 2) * ENNReal.ofReal θ *
        (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x))) :=
    (((measurable_one.indicator hB).comp (measurable_snd.add measurable_const)).mul
      (ENNReal.measurable_ofReal.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp continuous_w_lin_uncurry.measurable).mul
        (ENNReal.measurable_ofReal.comp (continuous_h_poly.comp continuous_snd).measurable))
  have hm_j2 : Measurable (Function.uncurry fun θ x : ℝ ↦
      B.indicator 1 (x + 2) * ENNReal.ofReal x *
        (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x))) :=
    (((measurable_one.indicator hB).comp (measurable_snd.add measurable_const)).mul
      (ENNReal.measurable_ofReal.comp measurable_snd)).mul
      ((ENNReal.measurable_ofReal.comp continuous_w_lin_uncurry.measurable).mul
        (ENNReal.measurable_ofReal.comp (continuous_h_poly.comp continuous_snd).measurable))
  rw [lintegral_lintegral_swap hm_j1.aemeasurable, lintegral_lintegral_swap hm_j2.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hm_θm : Measurable (fun θ : ℝ ↦ ENNReal.ofReal (θ * w_lin θ x)) :=
    ENNReal.measurable_ofReal.comp
      (by unfold w_lin; fun_prop : Continuous fun θ ↦ θ * w_lin θ x).measurable
  have hm_θ1 : Measurable (fun θ : ℝ ↦ ENNReal.ofReal (w_lin θ x)) :=
    ENNReal.measurable_ofReal.comp
      (by unfold w_lin; fun_prop : Continuous fun θ ↦ w_lin θ x).measurable
  have h1 : (∫⁻ θ, B.indicator 1 (x + 2) * ENNReal.ofReal θ *
        (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_θ) =
      (B.indicator 1 (x + 2) * ENNReal.ofReal (h_poly x)) *
        ∫⁻ θ, ENNReal.ofReal (θ * w_lin θ x) ∂μ_θ := by
    have hpull : ∀ θ ∈ Ioo (0 : ℝ) 1, B.indicator 1 (x + 2) * ENNReal.ofReal θ *
          (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) =
        (B.indicator 1 (x + 2) * ENNReal.ofReal (h_poly x)) *
          ENNReal.ofReal (θ * w_lin θ x) := by
      intro θ hθ
      rw [ENNReal.ofReal_mul hθ.1.le]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hpull, lintegral_const_mul _ hm_θm]
  have h2 : (∫⁻ θ, B.indicator 1 (x + 2) * ENNReal.ofReal x *
        (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) ∂μ_θ) =
      (B.indicator 1 (x + 2) * ENNReal.ofReal (h_poly x)) *
        (ENNReal.ofReal x * ∫⁻ θ, ENNReal.ofReal (w_lin θ x) ∂μ_θ) := by
    have hpull : ∀ θ, B.indicator 1 (x + 2) * ENNReal.ofReal x *
          (ENNReal.ofReal (w_lin θ x) * ENNReal.ofReal (h_poly x)) =
        (B.indicator 1 (x + 2) * ENNReal.ofReal (h_poly x) * ENNReal.ofReal x) *
          ENNReal.ofReal (w_lin θ x) := fun _ ↦ by ring
    simp_rw [hpull]
    rw [lintegral_const_mul _ hm_θ1, mul_assoc]
  rw [h1, h2]
  congr 1
  have hint_m : IntegrableOn (fun θ ↦ θ * w_lin θ x) (Ioo 0 1) volume :=
    (by unfold w_lin; fun_prop : Continuous fun θ ↦ θ * w_lin θ x).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hnn_m : 0 ≤ᵐ[μ_θ] fun θ ↦ θ * w_lin θ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact mul_nonneg hθ.1.le (w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩)
  have hint_1 : IntegrableOn (fun θ ↦ w_lin θ x) (Ioo 0 1) volume :=
    (by unfold w_lin; fun_prop : Continuous fun θ ↦ w_lin θ x).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hnn_1 : 0 ≤ᵐ[μ_θ] fun θ ↦ w_lin θ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact w_lin_nonneg ⟨hθ.1.le, hθ.2.le⟩ ⟨hx.1.le, hx.2.le⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_m hnn_m,
    ← ofReal_integral_eq_lintegral_ofReal hint_1 hnn_1,
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_mul_w_lin_theta, integral_w_lin_theta, ENNReal.ofReal_one, mul_one]

private lemma κ_fam_zero_eq_id : κ_fam 0 = Kernel.id := by
  ext θ B hB
  rw [κ_fam_apply_of_mem_Icc ⟨le_rfl, zero_le_one⟩, Kernel.id_apply]
  simp

private lemma inducesPosteriorValueDist_id :
    InducesPosteriorValueDist uniformZeroOne.μ Kernel.id uniformZeroOne := by
  have h0 := inducesPosteriorValueDist_κ_fam (t := 0) ⟨le_rfl, zero_lt_one⟩
  unfold InducesPosteriorValueDist at h0 ⊢
  rwa [κ_fam_zero_eq_id, F_fam_zero_μ] at h0

/-! ### 4. Rank-Matching Log-Odds, Disaster Integral, and Global Reversal -/

private def logistic (r : ℝ) : ℝ :=
  1 / (1 + Real.exp (-r))

private lemma logistic_pos (r : ℝ) : 0 < logistic r :=
  div_pos one_pos (by linarith [Real.exp_pos (-r)])

private lemma logistic_lt_one (r : ℝ) : logistic r < 1 :=
  (div_lt_one (by linarith [Real.exp_pos (-r)])).mpr (by linarith [Real.exp_pos (-r)])

private lemma logistic_mem_Ioo (r : ℝ) : logistic r ∈ Ioo (0 : ℝ) 1 :=
  ⟨logistic_pos r, logistic_lt_one r⟩

private lemma one_sub_logistic (r : ℝ) :
    1 - logistic r = Real.exp (-r) / (1 + Real.exp (-r)) := by
  have hden : 1 + Real.exp (-r) ≠ 0 := (by linarith [Real.exp_pos (-r)] : 0 < 1 + Real.exp (-r)).ne'
  unfold logistic
  field_simp [hden]
  ring

private lemma logistic_div_one_sub (r : ℝ) :
    logistic r / (1 - logistic r) = Real.exp r := by
  have hden : 1 + Real.exp (-r) ≠ 0 := (by linarith [Real.exp_pos (-r)] : 0 < 1 + Real.exp (-r)).ne'
  have hexp : Real.exp (-r) ≠ 0 := (Real.exp_pos (-r)).ne'
  rw [one_sub_logistic, logistic, div_div_div_cancel_right₀ hden, Real.exp_neg, one_div, inv_inv]

private lemma logistic_le_exp (r : ℝ) : logistic r ≤ Real.exp r := by
  have hden : 0 < 1 + Real.exp (-r) := by linarith [Real.exp_pos (-r)]
  rw [logistic, div_le_iff₀ hden, mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [Real.exp_pos r]

private lemma one_sub_mul_logistic_le_quarter (r : ℝ) :
    (1 - logistic r) * logistic r ≤ 1 / 4 := by
  nlinarith [sq_nonneg (logistic r - 1 / 2)]

private lemma continuous_logistic : Continuous logistic :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    fun r ↦ (by linarith [Real.exp_pos (-r)] : 0 < 1 + Real.exp (-r)).ne'

private lemma hasDerivAt_logistic (r : ℝ) :
    HasDerivAt logistic (logistic r * (1 - logistic r)) r := by
  have hden : 1 + Real.exp (-r) ≠ 0 := (by linarith [Real.exp_pos (-r)] : 0 < 1 + Real.exp (-r)).ne'
  have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_add
      ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).fun_neg)
  have hd_inv : HasDerivAt logistic (-(-Real.exp (-r)) / (1 + Real.exp (-r)) ^ 2) r := by
    have heq : logistic = fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹ := funext fun _ ↦ one_div _
    rw [heq]
    exact hd_inner.fun_inv hden
  refine hd_inv.congr_deriv ?_
  rw [one_sub_logistic, logistic]
  field_simp [hden]

private lemma matchingIndex_uniformZeroOne {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    matchingIndex uniformZeroOne.quantileFn w = Real.log (w / (1 - w)) := by
  rw [matchingIndex]
  have hsub_uIcc : uIcc (1 / 2 : ℝ) w ⊆ Ioo (0 : ℝ) 1 :=
    ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ hw
  have hcongr : ∀ s ∈ uIcc (1 / 2 : ℝ) w,
      1 / (uniformZeroOne.quantileFn s * (1 - s)) = 1 / (s * (1 - s)) := by
    intro s hs
    have hs_Ioo := hsub_uIcc hs
    rw [uniformZeroOne_quantileFn_eq ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩]
  rw [intervalIntegral.integral_congr hcongr]
  let P : ℝ → ℝ := fun s ↦ Real.log s - Real.log (1 - s)
  have hderiv : ∀ s ∈ uIcc (1 / 2 : ℝ) w, HasDerivAt P (1 / (s * (1 - s))) s := by
    intro s hs
    have hs_Ioo := hsub_uIcc hs
    have hs_pos : 0 < s := hs_Ioo.1
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
    have hd1 : HasDerivAt Real.log (1 / s) s := by
      simpa [one_div] using Real.hasDerivAt_log hs_pos.ne'
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((0 - 1) / (1 - s)) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).log h1s_pos.ne'
    refine (hd1.fun_sub hd2).congr_deriv ?_
    field_simp [hs_pos.ne', h1s_pos.ne']
    ring
  have hint : IntervalIntegrable (fun s ↦ 1 / (s * (1 - s))) volume (1 / 2) w := by
    refine (continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      ?_).intervalIntegrable
    intro s hs
    have hs_Ioo := hsub_uIcc hs
    exact (mul_pos hs_Ioo.1 (sub_pos.mpr hs_Ioo.2)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [P]
  have hhalf : Real.log (1 / 2 : ℝ) - Real.log (1 - 1 / 2) = 0 := by norm_num
  rw [hhalf, sub_zero, ← Real.log_div hw.1.ne' (sub_pos.mpr hw.2).ne']

private lemma lowerMatchingLimit_uniformZeroOne_lt_coe (r : ℝ) :
    lowerMatchingLimit uniformZeroOne.quantileFn < (r : EReal) := by
  let r' := min (r - 1) (-1)
  have hr'_lt : r' < r := lt_of_le_of_lt (min_le_left _ _) (sub_one_lt r)
  have hr'_neg : r' ≤ -1 := min_le_right _ _
  let w := logistic r'
  have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := logistic_mem_Ioo r'
  have hw_lt_half : w < 1 / 2 := by
    have hexp_gt : 1 < Real.exp (-r') := Real.one_lt_exp_iff.mpr (by linarith)
    rw [show w = 1 / (1 + Real.exp (-r')) from rfl]
    exact one_div_lt_one_div_of_lt zero_lt_two (by linarith)
  let f : ℝ → ℝ := fun s ↦ 1 / (uniformZeroOne.quantileFn s * (1 - s))
  have hf_cont : ContinuousOn f (Icc w (1 / 2)) := by
    refine continuousOn_const.div
      ((uniformZeroOne.continuousOn_quantileFn.mono fun s hs ↦
        ⟨hw_Ioo.1.le.trans hs.1, hs.2.trans_lt (by norm_num)⟩).mul
        (continuousOn_const.sub continuousOn_id)) ?_
    intro s hs
    change uniformZeroOne.quantileFn s * (1 - s) ≠ 0
    rw [uniformZeroOne_quantileFn_eq ⟨hw_Ioo.1.le.trans hs.1, hs.2.trans (by norm_num)⟩]
    exact (mul_pos (hw_Ioo.1.trans_le hs.1) (by linarith [hs.2])).ne'
  have hf_int : IntegrableOn f (Ioo w (1 / 2)) volume :=
    hf_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioo w (1 / 2))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp [f]
    rw [uniformZeroOne_quantileFn_eq ⟨(hw_Ioo.1.trans hs.1).le, hs.2.le.trans (by norm_num)⟩]
    exact div_nonneg zero_le_one (mul_nonneg (hw_Ioo.1.trans hs.1).le (by linarith [hs.2]))
  have hmono : ∫⁻ s in Ioo w (1 / 2), ENNReal.ofReal (f s) ≤
      ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (f s) :=
    lintegral_mono_set (Ioo_subset_Ioo_left hw_Ioo.1.le)
  have heq_int : ∫ s in Ioo w (1 / 2), f s = -r' := by
    have hm := matchingIndex_uniformZeroOne hw_Ioo
    have hw_div : w / (1 - w) = Real.exp r' := logistic_div_one_sub r'
    rw [hw_div, Real.log_exp] at hm
    have hsymm := intervalIntegral.integral_symm (f := f) (μ := volume) (1 / 2) w
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw_lt_half.le, hsymm]
    change -(matchingIndex uniformZeroOne.quantileFn w) = -r'
    rw [hm]
  have hint_nn : 0 ≤ -r' := by linarith
  have hlhs : (∫⁻ s in Ioo w (1 / 2), ENNReal.ofReal (f s)) = ENNReal.ofReal (-r') := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, heq_int]
  have hle_ereal : lowerMatchingLimit uniformZeroOne.quantileFn ≤ (r' : EReal) := by
    unfold lowerMatchingLimit
    have hcoe : (ENNReal.ofReal (-r') : EReal) ≤
        ((∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (f s)) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hlhs ▸ hmono)
    have hneg := EReal.neg_le_neg_iff.mpr hcoe
    rwa [EReal.coe_ennreal_ofReal, max_eq_left hint_nn, ← EReal.coe_neg, neg_neg] at hneg
  exact hle_ereal.trans_lt (EReal.coe_lt_coe_iff.mpr hr'_lt)

private def q_fam (t : ℝ) : ℝ :=
  asymPeaceProb expOneTech (F_fam t) uniformZeroOne

private def g_fam (t s : ℝ) : ℝ :=
  ((F_fam t).quantileFn s - s) / ((F_fam t).quantileFn s * s * (1 - s))

private def L_fam (t u : ℝ) : ℝ :=
  Real.log (u / (1 - u)) + ∫ s in Ioo u 1, g_fam t s

private def v_fam (t u : ℝ) : ℝ :=
  logistic (L_fam t u)

private def Z_fam (t u : ℝ) : ℝ :=
  ∫ s in Ioo 0 u, v_fam t s / (1 - s)

private def ψ_fam (t u : ℝ) : ℝ :=
  (1 - v_fam t u) * v_fam t u * Real.exp (-Z_fam t u)

private lemma continuousOn_g_fam {t : ℝ} (_ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (g_fam t) (Ioo (0 : ℝ) 1) := by
  have hq_cont : ContinuousOn (F_fam t).quantileFn (Ioo (0 : ℝ) 1) :=
    (F_fam t).continuousOn_quantileFn.mono Ioo_subset_Ico_self
  refine (hq_cont.sub continuousOn_id).div
    ((hq_cont.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
  intro s hs
  have hq_pos : 0 < (F_fam t).quantileFn s := by
    have hm := (F_fam t).quantileFn_mem_interiorInterval hs
    rw [F_fam_interiorInterval] at hm
    exact hm.1
  exact (mul_pos (mul_pos hq_pos hs.1) (sub_pos.mpr hs.2)).ne'

private lemma abs_g_fam_le_right {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    |g_fam t s| ≤ 63 * t / (4 * (1 - t) * s ^ 2) := by
  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  obtain ⟨hq_lb, _, _, h1q_ub⟩ := F_fam_quantileFn_bounds ht hs_Icc
  set x := (F_fam t).quantileFn s
  have hx_Icc : x ∈ Icc (0 : ℝ) 1 := F_fam_quantileFn_mem_Icc ht hs_Icc
  have hFx : (F_fam t).cdfFn x = s := F_fam_cdfFn_quantileFn ht hs_Icc
  have hxs_eq : x - s = t * (x - H_poly x) := by
    rw [← hFx, F_fam_cdfFn_eq ht hx_Icc]; ring
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hs_pos : 0 < s := hs.1
  have ht_nn : 0 ≤ t := ht.1
  have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos (by norm_num) hs_pos) hq_lb
  have hnum : |x - s| ≤ (7 * t / (2 * (1 - t))) * (1 - s) := by
    rw [hxs_eq, abs_mul, abs_of_nonneg ht_nn, abs_sub_comm]
    calc t * |H_poly x - x|
      _ ≤ t * ((7 / 2) * (1 - x)) :=
        mul_le_mul_of_nonneg_left (abs_H_poly_sub_le_right hx_Icc.2) ht_nn
      _ ≤ t * ((7 / 2) * ((1 - s) / (1 - t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1q_ub (by norm_num)) ht_nn
      _ = (7 * t / (2 * (1 - t))) * (1 - s) := by
        field_simp [h1t.ne']
  have hden_pos : 0 < x * s * (1 - s) := mul_pos (mul_pos hx_pos hs_pos) h1s
  rw [g_fam, abs_div, abs_of_pos hden_pos]
  calc |x - s| / (x * s * (1 - s))
    _ ≤ ((7 * t / (2 * (1 - t))) * (1 - s)) / (x * s * (1 - s)) :=
      div_le_div_of_nonneg_right hnum hden_pos.le
    _ = (7 * t / (2 * (1 - t))) / (x * s) := by
      field_simp [h1s.ne', hx_pos.ne', hs_pos.ne']
    _ ≤ (7 * t / (2 * (1 - t))) / (((2 / 9) * s) * s) := by
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos (mul_pos (by norm_num) hs_pos) hs_pos) ?_
      exact mul_le_mul_of_nonneg_right hq_lb hs_pos.le
    _ = 63 * t / (4 * (1 - t) * s ^ 2) := by
      field_simp [h1t.ne', hs_pos.ne']
      ring

private lemma integrableOn_g_fam_Ioo {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (g_fam t) (Ioo u 1) volume := by
  let C := 63 * t / (4 * (1 - t) * u ^ 2)
  have hdom : IntegrableOn (fun _ : ℝ ↦ C) (Ioo u 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hmeas : AEStronglyMeasurable (g_fam t) (volume.restrict (Ioo u 1)) :=
    ((continuousOn_g_fam ht).mono (Ioo_subset_Ioo_left hu.1.le)).aestronglyMeasurable
      measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
  rw [Real.norm_eq_abs]
  refine (abs_g_fam_le_right ht hs_Ioo).trans ?_
  dsimp [C]
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have ht_nn : 0 ≤ t := ht.1
  have hu_pos : 0 < u := hu.1
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hs.1.le 2) (by positivity))

private lemma matchingIndex_add_shift_eq_L_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    matchingIndex (F_fam t).quantileFn u +
        matchingShift (F_fam t).quantileFn uniformZeroOne.quantileFn =
      L_fam t u := by
  set Q₁ := (F_fam t).quantileFn
  set Q₂ := uniformZeroOne.quantileFn
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub_u : uIcc (1 / 2 : ℝ) u ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset h12 hu
  have hi1 : IntervalIntegrable (fun s ↦ 1 / (Q₁ s * (1 - s))) volume (1 / 2) u := by
    refine (continuousOn_const.div (((F_fam t).continuousOn_quantileFn.mono
      (hsub_u.trans Ioo_subset_Ico_self)).mul (continuousOn_const.sub continuousOn_id))
      ?_).intervalIntegrable
    intro s hs
    have hs_Ioo := hsub_u hs
    have hq_pos : 0 < Q₁ s := by
      have hm := (F_fam t).quantileFn_mem_interiorInterval hs_Ioo
      rw [F_fam_interiorInterval] at hm; exact hm.1
    exact (mul_pos hq_pos (sub_pos.mpr hs_Ioo.2)).ne'
  have hi2 : IntervalIntegrable (fun s ↦ 1 / (Q₂ s * (1 - s))) volume (1 / 2) u := by
    refine (continuousOn_const.div (((uniformZeroOne).continuousOn_quantileFn.mono
      (hsub_u.trans Ioo_subset_Ico_self)).mul (continuousOn_const.sub continuousOn_id))
      ?_).intervalIntegrable
    intro s hs
    have hs_Ioo := hsub_u hs
    change uniformZeroOne.quantileFn s * (1 - s) ≠ 0
    rw [uniformZeroOne_quantileFn_eq ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩]
    exact (mul_pos hs_Ioo.1 (sub_pos.mpr hs_Ioo.2)).ne'
  have hdiff : matchingIndex Q₁ u - matchingIndex Q₂ u = ∫ s in u..(1 / 2 : ℝ), g_fam t s := by
    unfold matchingIndex
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hsymm := intervalIntegral.integral_symm (f := g_fam t) (μ := volume) (1 / 2) u
    rw [hsymm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Ioo := hsub_u hs
    have hq2 : Q₂ s = s := uniformZeroOne_quantileFn_eq ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
    have hq1_pos : 0 < (F_fam t).quantileFn s := by
      have hm := (F_fam t).quantileFn_mem_interiorInterval hs_Ioo
      rw [F_fam_interiorInterval] at hm; exact hm.1
    have hs_pos : 0 < s := hs_Ioo.1
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
    dsimp only [g_fam, Q₁]
    rw [hq2]
    field_simp [hq1_pos.ne', hs_pos.ne', h1s_pos.ne']
    ring
  have hshift : matchingShift Q₁ Q₂ = ∫ s in (1 / 2 : ℝ)..1, g_fam t s := by
    rw [matchingShift, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    dsimp [matchingShiftIntegrand, g_fam, Q₁, Q₂]
    rw [uniformZeroOne_quantileFn_eq ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩]
  have hg_u_half : IntervalIntegrable (g_fam t) volume u (1 / 2) := by
    have hsub' : uIcc u (1 / 2 : ℝ) ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset hu h12
    exact ((continuousOn_g_fam ht).mono hsub').intervalIntegrable
  have hg_half_1 : IntervalIntegrable (g_fam t) volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (integrableOn_g_fam_Ioo ht h12)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hg_u_half hg_half_1
  have hu1 : ∫ s in u..(1 : ℝ), g_fam t s = ∫ s in Ioo u 1, g_fam t s := by
    rw [intervalIntegral.integral_of_le hu.2.le, integral_Ioc_eq_integral_Ioo]
  have hm2 := matchingIndex_uniformZeroOne hu
  unfold L_fam
  linarith

private lemma lowestEscalatingRank₁_F_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    lowestEscalatingRank₁ (F_fam t).quantileFn uniformZeroOne.quantileFn = 0 := by
  have htail := hasComparableUpperTails_F_fam ht
  have hconv := ((lemmaLimitMatching (F_fam t) uniformZeroOne).2.2.2.1 htail.1).mpr htail
  have hbr := ((lemmaLimitMatching (F_fam t) uniformZeroOne).2.2.2.2.1 hconv).2 expOneTech
  obtain ⟨hu₀_Ico, _, _, hiff, _⟩ := hbr
  by_contra hne
  have hu₀_pos : 0 < lowestEscalatingRank₁ (F_fam t).quantileFn uniformZeroOne.quantileFn :=
    lt_of_le_of_ne hu₀_Ico.1 (Ne.symm hne)
  let u := lowestEscalatingRank₁ (F_fam t).quantileFn uniformZeroOne.quantileFn / 2
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hu₀_pos, by dsimp [u]; linarith [hu₀_Ico.2]⟩
  have hmem := (hiff u hu_Ioo).mp (lowerMatchingLimit_uniformZeroOne_lt_coe _)
  dsimp [u] at hmem
  linarith [hmem.1]

private lemma limitRankMatch_F_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    limitRankMatch (F_fam t).quantileFn uniformZeroOne.quantileFn u = v_fam t u := by
  have htail := hasComparableUpperTails_F_fam ht
  have hconv := ((lemmaLimitMatching (F_fam t) uniformZeroOne).2.2.2.1 htail.1).mpr htail
  have hbr := ((lemmaLimitMatching (F_fam t) uniformZeroOne).2.2.2.2.1 hconv).2 expOneTech
  have hu_u₀ : u ∈ Ioo (lowestEscalatingRank₁ (F_fam t).quantileFn uniformZeroOne.quantileFn) 1 :=
    by rwa [lowestEscalatingRank₁_F_fam ht]
  have huniq := (hbr.2.2.2.2.1 u hu_u₀).2.2
  have hw_Ioo : v_fam t u ∈ Ioo (0 : ℝ) 1 := logistic_mem_Ioo (L_fam t u)
  symm
  refine huniq (v_fam t u) hw_Ioo ?_
  rw [matchingIndex_uniformZeroOne hw_Ioo, v_fam, logistic_div_one_sub, Real.log_exp,
    matchingIndex_add_shift_eq_L_fam ht hu]

private lemma continuousOn_L_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (L_fam t) (Ioo (0 : ℝ) 1) := by
  have hcongr : EqOn (L_fam t)
      (fun u ↦ matchingIndex (F_fam t).quantileFn u +
        matchingShift (F_fam t).quantileFn uniformZeroOne.quantileFn) (Ioo (0 : ℝ) 1) :=
    fun u hu ↦ (matchingIndex_add_shift_eq_L_fam ht hu).symm
  refine ContinuousOn.congr ?_ hcongr
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf_cont : ContinuousOn
      (fun s ↦ 1 / ((F_fam t).quantileFn s * (1 - s))) (Ioo (0 : ℝ) 1) := by
    refine continuousOn_const.div
      (((F_fam t).continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
        (continuousOn_const.sub continuousOn_id)) ?_
    intro s hs
    have hm := (F_fam t).quantileFn_mem_interiorInterval hs
    rw [F_fam_interiorInterval] at hm
    exact (mul_pos hm.1 (sub_pos.mpr hs.2)).ne'
  have hm_cont : ContinuousOn (matchingIndex (F_fam t).quantileFn) (Ioo (0 : ℝ) 1) := by
    intro u hu
    have hsub : uIcc (1 / 2 : ℝ) u ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset h12 hu
    have hd : HasDerivAt (matchingIndex (F_fam t).quantileFn)
        (1 / ((F_fam t).quantileFn u * (1 - u))) u :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.mono hsub).intervalIntegrable
        (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
        (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hu))
    exact hd.continuousAt.continuousWithinAt
  exact hm_cont.add continuousOn_const

private lemma monotoneOn_L_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    MonotoneOn (L_fam t) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  rw [← matchingIndex_add_shift_eq_L_fam ht hu₁, ← matchingIndex_add_shift_eq_L_fam ht hu₂]
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hf_cont : ContinuousOn
        (fun s ↦ 1 / ((F_fam t).quantileFn s * (1 - s))) (Ioo (0 : ℝ) 1) := by
      refine continuousOn_const.div
        (((F_fam t).continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
          (continuousOn_const.sub continuousOn_id)) ?_
      intro s hs
      have hm := (F_fam t).quantileFn_mem_interiorInterval hs
      rw [F_fam_interiorInterval] at hm
      exact (mul_pos hm.1 (sub_pos.mpr hs.2)).ne'
    have hi1 : IntervalIntegrable (fun s ↦ 1 / ((F_fam t).quantileFn s * (1 - s)))
        volume (1 / 2) u₁ :=
      (hf_cont.mono (ordConnected_Ioo.uIcc_subset h12 hu₁)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ 1 / ((F_fam t).quantileFn s * (1 - s)))
        volume u₁ u₂ :=
      (hf_cont.mono (ordConnected_Ioo.uIcc_subset hu₁ hu₂)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn : 0 ≤ ∫ s in u₁..u₂, 1 / ((F_fam t).quantileFn s * (1 - s)) := by
      rw [intervalIntegral.integral_of_le hlt.le]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.1.trans hs.1, hs.2.trans_lt hu₂.2⟩
      have hm := (F_fam t).quantileFn_mem_interiorInterval hs_Ioo
      rw [F_fam_interiorInterval] at hm
      exact div_nonneg zero_le_one (mul_pos hm.1 (sub_pos.mpr hs_Ioo.2)).le
    unfold matchingIndex
    linarith

private lemma continuousOn_v_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (v_fam t) (Ioo (0 : ℝ) 1) :=
  continuous_logistic.comp_continuousOn (continuousOn_L_fam ht)

private lemma Z_fam_nonneg (t : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ Z_fam t u := by
  unfold Z_fam
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
  exact div_nonneg (logistic_pos _).le (by linarith [hs.2, hu.2])

private lemma continuousOn_Z_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (Z_fam t) (Ioo (0 : ℝ) 1) := by
  intro u hu
  let b := (u + 1) / 2
  have hu_lt_b : u < b := by dsimp [b]; linarith [hu.2]
  have hb_lt_1 : b < 1 := by dsimp [b]; linarith [hu.2]
  let f_clamped : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise
    (fun s ↦ v_fam t s / (1 - s)) (fun _ ↦ 0)
  have hf_meas : Measurable f_clamped :=
    ((continuousOn_v_fam ht).div (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ (sub_pos.mpr hs.2).ne').measurable_piecewise
      continuousOn_const measurableSet_Ioo
  have hf_int : IntervalIntegrable f_clamped volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by dsimp [b]; linarith [hu.1, hu.2])]
    refine (integrableOn_const (C := 1 / (1 - b))
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hb_lt_1⟩
    dsimp [f_clamped, v_fam]
    rw [piecewise_eq_of_mem _ _ _ hs_Ioo,
      abs_of_pos (div_pos (logistic_pos _) (sub_pos.mpr hs_Ioo.2))]
    exact (div_le_div_of_nonneg_right (logistic_lt_one _).le (sub_pos.mpr hs_Ioo.2).le).trans
      (one_div_le_one_div_of_le (sub_pos.mpr hb_lt_1) (by linarith [hs.2]))
  have hprim := intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  rw [uIcc_of_le (by dsimp [b]; linarith [hu.1, hu.2])] at hprim
  have hcongr : EqOn (fun y ↦ ∫ s in (0 : ℝ)..y, f_clamped s) (Z_fam t) (Ioo (0 : ℝ) b) := by
    intro y hy
    dsimp only
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo, Z_fam]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    exact piecewise_eq_of_mem _ _ _ ⟨hs.1, hs.2.trans (hy.2.trans hb_lt_1)⟩
  have hc_Ioo : ContinuousOn (Z_fam t) (Ioo (0 : ℝ) b) :=
    (hprim.mono Ioo_subset_Icc_self).congr hcongr.symm
  exact (hc_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hu.1, hu_lt_b⟩)).continuousWithinAt

private lemma continuousOn_ψ_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (ψ_fam t) (Ioo (0 : ℝ) 1) :=
  (((continuousOn_const.sub (continuousOn_v_fam ht)).mul (continuousOn_v_fam ht)).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_Z_fam ht).neg))

private lemma ψ_fam_bounds (t : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ ψ_fam t u ∧ ψ_fam t u ≤ 1 := by
  have hv : v_fam t u ∈ Ioo (0 : ℝ) 1 := logistic_mem_Ioo (L_fam t u)
  have hZ := Z_fam_nonneg t hu
  have hexp_le : Real.exp (-Z_fam t u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨mul_nonneg (mul_nonneg (by linarith [hv.2]) hv.1.le) (Real.exp_pos _).le, ?_⟩
  have hprod_le : (1 - v_fam t u) * v_fam t u ≤ 1 / 4 := one_sub_mul_logistic_le_quarter _
  calc ψ_fam t u
    _ ≤ (1 / 4) * 1 := mul_le_mul hprod_le hexp_le (Real.exp_pos _).le (by norm_num)
    _ ≤ 1 := by norm_num

private lemma integrableOn_ψ_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    IntegrableOn (ψ_fam t) (Ioo (0 : ℝ) 1) volume := by
  refine (integrableOn_const (C := (1 : ℝ))
    (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
    ((continuousOn_ψ_fam ht).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨h0, h1⟩ := ψ_fam_bounds t hu
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

private lemma one_sub_q_fam_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    1 - q_fam t = ∫ u in Ioo (0 : ℝ) 1, ψ_fam t u := by
  have htail := hasComparableUpperTails_F_fam ht
  have hconv := ((lemmaLimitMatching (F_fam t) uniformZeroOne).2.2.2.1 htail.1).mpr htail
  have hbr := (lemmaLimitMatching (F_fam t) uniformZeroOne).2.2.2.2.1 hconv
  let c_seq₀ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hc₀_mem : ∀ n, c_seq₀ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (zero_lt_one.trans hden)
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
    exact ⟨by linarith, by linarith⟩
  have hc₀_lim : Tendsto c_seq₀ atTop (𝓝 1) := by
    have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by dsimp; push_cast; ring
    simpa [c_seq₀] using tendsto_const_nhds.sub ht0
  have hc₀_lt : Tendsto c_seq₀ atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₀_lim, Eventually.of_forall fun n ↦ (hc₀_mem n).2⟩
  set k := matchingShift (F_fam t).quantileFn uniformZeroOne.quantileFn
  have hadm : IsAdmissibleShift (F_fam t).quantileFn uniformZeroOne.quantileFn k :=
    ((lemmaLimitMatching (F_fam t) uniformZeroOne).1 c_seq₀ k hc₀_mem hc₀_lim
      (hbr.1.comp hc₀_lt)).1
  have hdis := lemmaDisasterFormula (F_fam t) uniformZeroOne k hadm expOneTech expOneTech
  have hq_eq : shiftedPeaceProb expOneTech (F_fam t) uniformZeroOne k = q_fam t :=
    hdis.2.2.2.1 hconv rfl
  have hu₀_eq : shiftedLowestRank₁ (F_fam t).quantileFn uniformZeroOne.quantileFn k = 0 :=
    lowestEscalatingRank₁_F_fam ht
  rw [← hq_eq, hdis.2.1, hu₀_eq, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hv_eq : shiftedRankMatch (F_fam t).quantileFn uniformZeroOne.quantileFn k u =
      v_fam t u := limitRankMatch_F_fam ht hu
  have hv_Ioo : v_fam t u ∈ Ioo (0 : ℝ) 1 := logistic_mem_Ioo _
  have hQ₂ : uniformZeroOne.quantileFn (v_fam t u) = v_fam t u :=
    uniformZeroOne_quantileFn_eq ⟨hv_Ioo.1.le, hv_Ioo.2.le⟩
  have hZ_eq : shiftedExposure₁ (F_fam t).quantileFn uniformZeroOne.quantileFn k u =
      Z_fam t u := by
    rw [shiftedExposure₁, hu₀_eq, if_neg (not_le.mpr hu.1),
      intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo, Z_fam]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hu.2⟩
    have hvs : shiftedRankMatch (F_fam t).quantileFn uniformZeroOne.quantileFn k s =
        v_fam t s := limitRankMatch_F_fam ht hs_Ioo
    have hvs_Ioo : v_fam t s ∈ Ioo (0 : ℝ) 1 := logistic_mem_Ioo _
    rw [hvs, uniformZeroOne_quantileFn_eq ⟨hvs_Ioo.1.le, hvs_Ioo.2.le⟩]
  rw [hv_eq, hQ₂, hZ_eq]
  rfl

private lemma one_sub_q_fam_zero : 1 - q_fam 0 = 11 - 4 * Real.exp 1 := by
  rw [one_sub_q_fam_eq ⟨le_rfl, zero_lt_one⟩]
  have hcongr : EqOn (ψ_fam 0) (fun u ↦ (1 - u) ^ 2 * u * Real.exp u) (Ioo (0 : ℝ) 1) := by
    intro u hu
    have hg0 : EqOn (g_fam 0) (fun _ ↦ 0) (Ioo u 1) := by
      intro s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
      have hq0 : (F_fam 0).quantileFn s = s := by
        change quantile (F_fam 0).μ s = s
        rw [F_fam_zero_μ]
        exact uniformZeroOne_quantileFn_eq ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
      simp [g_fam, hq0]
    have hL0 : L_fam 0 u = Real.log (u / (1 - u)) := by
      rw [L_fam, setIntegral_congr_fun measurableSet_Ioo hg0, integral_zero, add_zero]
    have hv0 : v_fam 0 u = u := by
      have hu_div_pos : 0 < u / (1 - u) := div_pos hu.1 (sub_pos.mpr hu.2)
      rw [v_fam, hL0, logistic, Real.exp_neg, Real.exp_log hu_div_pos, inv_div]
      field_simp [hu.1.ne', (sub_pos.mpr hu.2).ne']
      ring
    have hv0_all : ∀ s ∈ Ioo (0 : ℝ) u, v_fam 0 s = s := by
      intro s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hu.2⟩
      have hg0s : EqOn (g_fam 0) (fun _ ↦ 0) (Ioo s 1) := by
        intro w hw
        have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hw.1, hw.2⟩
        have hq0 : (F_fam 0).quantileFn w = w := by
          change quantile (F_fam 0).μ w = w
          rw [F_fam_zero_μ]
          exact uniformZeroOne_quantileFn_eq ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩
        simp [g_fam, hq0]
      have hL0s : L_fam 0 s = Real.log (s / (1 - s)) := by
        rw [L_fam, setIntegral_congr_fun measurableSet_Ioo hg0s, integral_zero, add_zero]
      have hs_div_pos : 0 < s / (1 - s) := div_pos hs_Ioo.1 (sub_pos.mpr hs_Ioo.2)
      rw [v_fam, hL0s, logistic, Real.exp_neg, Real.exp_log hs_div_pos, inv_div]
      field_simp [hs_Ioo.1.ne', (sub_pos.mpr hs_Ioo.2).ne']
      ring
    have hZ0 : Z_fam 0 u = -u - Real.log (1 - u) := by
      rw [Z_fam, setIntegral_congr_fun (g := fun s ↦ s / (1 - s)) measurableSet_Ioo
        (fun s hs ↦ by dsimp only; rw [hv0_all s hs]),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.1.le]
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun w ↦ -w - Real.log (1 - w)) (s / (1 - s)) s := by
        intro s hs
        rw [uIcc_of_le hu.1.le] at hs
        have h1s : 0 < 1 - s := by linarith [hs.2, hu.2]
        have hd1 : HasDerivAt (fun w : ℝ ↦ 1 - w) (0 - 1) s :=
          (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        refine ((hasDerivAt_id s).fun_neg.fun_sub (hd1.log h1s.ne')).congr_deriv ?_
        field_simp [h1s.ne']
        ring
      have hint : IntervalIntegrable (fun s ↦ s / (1 - s)) volume 0 u := by
        refine (continuousOn_id.div (continuousOn_const.sub continuousOn_id) ?_)
          |>.intervalIntegrable_of_Icc hu.1.le
        intro s hs
        exact (by linarith [hs.2, hu.2] : 0 < 1 - s).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    have hexpZ : Real.exp (-Z_fam 0 u) = Real.exp u * (1 - u) := by
      rw [hZ0, show -(-u - Real.log (1 - u)) = u + Real.log (1 - u) by ring,
        Real.exp_add, Real.exp_log (sub_pos.mpr hu.2)]
    dsimp [ψ_fam]
    rw [hv0, hexpZ]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  let A : ℝ → ℝ := fun u ↦ (u ^ 3 - 5 * u ^ 2 + 11 * u - 11) * Real.exp u
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt A ((1 - u) ^ 2 * u * Real.exp u) u := by
    intro u _
    have hpoly : HasDerivAt (fun w : ℝ ↦ w ^ 3 - 5 * w ^ 2 + 11 * w - 11)
        ((3 : ℕ) * u ^ (3 - 1) - 5 * ((2 : ℕ) * u ^ (2 - 1)) + 11 * 1 - 0) u :=
      ((((hasDerivAt_pow 3 u).fun_sub ((hasDerivAt_pow 2 u).const_mul 5)).fun_add
        ((hasDerivAt_id u).const_mul 11)).fun_sub (hasDerivAt_const u 11))
    refine (hpoly.fun_mul (Real.hasDerivAt_exp u)).congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ 2 * u * Real.exp u).intervalIntegrable 0 1)]
  dsimp [A]
  rw [Real.exp_zero]
  ring

private def t_b_rev : ℝ := 1 - 3 / (10 : ℝ) ^ 11

private lemma t_b_rev_mem_Ioo : t_b_rev ∈ Ioo (0 : ℝ) 1 := by
  unfold t_b_rev
  constructor <;> norm_num

private lemma q_fam_zero_lt_t_b_rev : q_fam 0 < q_fam t_b_rev := by
  have ht_b : t_b_rev ∈ Ico (0 : ℝ) 1 := ⟨t_b_rev_mem_Ioo.1.le, t_b_rev_mem_Ioo.2⟩
  have hq0 : 12 / 100 < 1 - q_fam 0 := by
    rw [one_sub_q_fam_zero]
    linarith [Real.exp_one_lt_d9]
  suffices hqb : 1 - q_fam t_b_rev < 12 / 100 by linarith
  let s_b : ℝ := 1 - 1 / (10 : ℝ) ^ 11
  have hs_b_eq : s_b = 1 - (1 - t_b_rev) / 3 := by dsimp [s_b, t_b_rev]; norm_num
  have h910_lt_sb : (9 / 10 : ℝ) < s_b := by dsimp [s_b]; norm_num
  have hsb_lt_1 : s_b < 1 := by dsimp [s_b]; norm_num
  have hL_910 : L_fam t_b_rev (9 / 10) < -4 := by
    have hg_910_1 : IntegrableOn (g_fam t_b_rev) (Ioo (9 / 10 : ℝ) 1) volume :=
      integrableOn_g_fam_Ioo ht_b ⟨by norm_num, by norm_num⟩
    have hiv1 : IntervalIntegrable (g_fam t_b_rev) volume (9 / 10) s_b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h910_lt_sb.le).mpr
        (hg_910_1.mono_set (Ioo_subset_Ioo_right hsb_lt_1.le))
    have hiv2 : IntervalIntegrable (g_fam t_b_rev) volume s_b 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hsb_lt_1.le).mpr
        (hg_910_1.mono_set (Ioo_subset_Ioo_left h910_lt_sb.le))
    have hsplit : ∫ s in Ioo (9 / 10 : ℝ) 1, g_fam t_b_rev s =
        (∫ s in (9 / 10 : ℝ)..s_b, g_fam t_b_rev s) +
          ∫ s in s_b..(1 : ℝ), g_fam t_b_rev s := by
      rw [intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2,
        intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    have h_part2 : ∫ s in s_b..(1 : ℝ), g_fam t_b_rev s ≤ 0 := by
      rw [intervalIntegral.integral_of_le hsb_lt_1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_trans (by norm_num) (h910_lt_sb.trans hs.1)
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs_pos, hs.2⟩
      have hqs : (F_fam t_b_rev).quantileFn s = 1 - (1 - s) / (1 - t_b_rev) :=
        F_fam_quantileFn_high ht_b (hs_b_eq ▸ hs.1.le) hs.2.le
      have h1t : 0 < 1 - t_b_rev := sub_pos.mpr ht_b.2
      have hq_pos : 0 < (F_fam t_b_rev).quantileFn s := by
        have hm := (F_fam t_b_rev).quantileFn_mem_interiorInterval hs_Ioo
        rw [F_fam_interiorInterval] at hm; exact hm.1
      have hnum : (F_fam t_b_rev).quantileFn s - s ≤ 0 := by
        rw [hqs]
        have hgt : 1 - s ≤ (1 - s) / (1 - t_b_rev) := by
          rw [le_div_iff₀ h1t]
          nlinarith [hs.2, t_b_rev_mem_Ioo.1]
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum
        (mul_nonneg (mul_nonneg hq_pos.le hs_Ioo.1.le) (sub_pos.mpr hs_Ioo.2).le)
    have h_part1 : ∫ s in (9 / 10 : ℝ)..s_b, g_fam t_b_rev s ≤
        (7 / 20 : ℝ) * Real.log (1 / (10 : ℝ) ^ 10) := by
      have hq_sb : (F_fam t_b_rev).quantileFn s_b = 2 / 3 := by
        rw [F_fam_quantileFn_high ht_b (hs_b_eq ▸ le_rfl) hsb_lt_1.le]
        dsimp [s_b, t_b_rev]; norm_num
      have hmaj_int : IntervalIntegrable (fun s : ℝ ↦ -(7 / 20 : ℝ) / (1 - s))
          volume (9 / 10) s_b := by
        refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_)
          |>.intervalIntegrable_of_Icc h910_lt_sb.le
        intro s hs
        exact (by linarith [hs.2, hsb_lt_1] : 0 < 1 - s).ne'
      have hmono := intervalIntegral.integral_mono_on_of_le_Ioo h910_lt_sb.le hiv1 hmaj_int ?_
      · have hderiv : ∀ s ∈ uIcc (9 / 10 : ℝ) s_b,
            HasDerivAt (fun w : ℝ ↦ (7 / 20 : ℝ) * Real.log (1 - w))
              (-(7 / 20 : ℝ) / (1 - s)) s := by
          intro s hs
          rw [uIcc_of_le h910_lt_sb.le] at hs
          have h1s : 0 < 1 - s := by linarith [hs.2, hsb_lt_1]
          have hd1 : HasDerivAt (fun w : ℝ ↦ 1 - w) (0 - 1) s :=
            (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
          refine ((hd1.log h1s.ne').const_mul (7 / 20 : ℝ)).congr_deriv ?_
          field_simp [h1s.ne']; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hmaj_int] at hmono
        have hlog_sub : Real.log (1 - s_b) - Real.log (1 - 9 / 10) =
            Real.log (1 / (10 : ℝ) ^ 10) := by
          have h1 : (0 : ℝ) < 1 - s_b := by dsimp [s_b]; norm_num
          have h2 : (0 : ℝ) < 1 - 9 / 10 := by norm_num
          rw [← Real.log_div h1.ne' h2.ne']
          congr 1
          dsimp [s_b]; norm_num
        linarith
      · intro s hs
        have hs_pos : 0 < s := lt_trans (by norm_num) hs.1
        have hsb_nn : 0 ≤ s_b := le_trans (by norm_num) h910_lt_sb.le
        have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs_pos, hs.2.trans hsb_lt_1⟩
        have hqs_le : (F_fam t_b_rev).quantileFn s ≤ 2 / 3 := by
          rw [← hq_sb]
          exact (F_fam t_b_rev).strictMonoOn_quantileFn.monotoneOn
            ⟨hs_Ioo.1.le, hs_Ioo.2⟩ ⟨hsb_nn, hsb_lt_1⟩ hs.2.le
        have hqs_pos : 0 < (F_fam t_b_rev).quantileFn s := by
          have hm := (F_fam t_b_rev).quantileFn_mem_interiorInterval hs_Ioo
          rw [F_fam_interiorInterval] at hm; exact hm.1
        have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
        have hprod_le : (F_fam t_b_rev).quantileFn s * s ≤ 2 / 3 := by
          nlinarith [hqs_pos, hqs_le, hs_Ioo.1, hs_Ioo.2]
        have hnum_le : (F_fam t_b_rev).quantileFn s - s ≤ -(7 / 30 : ℝ) := by
          linarith [hqs_le, hs.1]
        rw [g_fam, div_le_div_iff₀ (mul_pos (mul_pos hqs_pos hs_Ioo.1) h1s_pos) h1s_pos]
        have hmul1 : ((F_fam t_b_rev).quantileFn s - s) * (1 - s) ≤ -(7 / 30 : ℝ) * (1 - s) :=
          mul_le_mul_of_nonneg_right hnum_le h1s_pos.le
        have hmul2 : -(7 / 30 : ℝ) * (1 - s) ≤
            -(7 / 20 : ℝ) * ((F_fam t_b_rev).quantileFn s * s * (1 - s)) := by
          nlinarith [hprod_le, h1s_pos]
        exact hmul1.trans hmul2
    have hlog9 : Real.log ((9 / 10 : ℝ) / (1 - 9 / 10)) < 3 := by
      rw [show (9 / 10 : ℝ) / (1 - 9 / 10) = 9 by norm_num]
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he3 : (5 / 2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [show (9 : ℝ) < (5 / 2) ^ 3 by norm_num]
    have hlog10 : Real.log (1 / (10 : ℝ) ^ 10) < -20 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have he20 : (Real.exp 1) ^ 20 < (272 / 100 : ℝ) ^ 20 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      have hexp20 : (Real.exp 1) ^ 20 = Real.exp 20 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hnum20 : (272 / 100 : ℝ) ^ 20 < (10 : ℝ) ^ 10 := by norm_num
      have hlt_exp20 : Real.exp 20 < (10 : ℝ) ^ 10 := by linarith
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos 20) hlt_exp20
    have hp1_lt : ∫ s in (9 / 10 : ℝ)..s_b, g_fam t_b_rev s < -7 := by
      linarith [h_part1, hlog10]
    calc L_fam t_b_rev (9 / 10)
      _ = Real.log ((9 / 10 : ℝ) / (1 - 9 / 10)) +
            ((∫ s in (9 / 10 : ℝ)..s_b, g_fam t_b_rev s) +
              ∫ s in s_b..(1 : ℝ), g_fam t_b_rev s) := by
        rw [L_fam, hsplit]
      _ < 3 + (-7 + 0) := add_lt_add hlog9 (add_lt_add_of_lt_of_le hp1_lt h_part2)
      _ = -4 := by norm_num
  have hexp_neg4 : Real.exp (-4) < 1 / 20 := by
    have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (5 / 2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hgt20 : (20 : ℝ) < Real.exp 4 := by
      linarith [show (20 : ℝ) < (5 / 2) ^ 4 by norm_num]
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hgt20
  rw [one_sub_q_fam_eq ht_b, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hψ_int := integrableOn_ψ_fam ht_b
  have hiv_low : IntervalIntegrable (ψ_fam t_b_rev) volume 0 (9 / 10) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (hψ_int.mono_set (Ioo_subset_Ioo_right (by norm_num)))
  have hiv_high : IntervalIntegrable (ψ_fam t_b_rev) volume (9 / 10) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (hψ_int.mono_set (Ioo_subset_Ioo_left (by norm_num)))
  rw [← intervalIntegral.integral_add_adjacent_intervals hiv_low hiv_high]
  have hbound_low : ∫ u in (0 : ℝ)..(9 / 10), ψ_fam t_b_rev u ≤ 9 / 200 := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hiv_low
      (intervalIntegrable_const (c := (1 / 20 : ℝ))) ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    · intro u hu
      have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
      have hLu_le : L_fam t_b_rev u ≤ L_fam t_b_rev (9 / 10) :=
        monotoneOn_L_fam ht_b hu_Ioo ⟨by norm_num, by norm_num⟩ hu.2.le
      have hv_le : v_fam t_b_rev u ≤ 1 / 20 :=
        (logistic_le_exp _).trans
          ((Real.exp_le_exp.mpr (hLu_le.trans hL_910.le)).trans hexp_neg4.le)
      have hv_mem : v_fam t_b_rev u ∈ Ioo (0 : ℝ) 1 := logistic_mem_Ioo (L_fam t_b_rev u)
      have hexp_le : Real.exp (-Z_fam t_b_rev u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Z_fam_nonneg t_b_rev hu_Ioo))
      dsimp [ψ_fam]
      calc (1 - v_fam t_b_rev u) * v_fam t_b_rev u * Real.exp (-Z_fam t_b_rev u)
        _ ≤ 1 * (1 / 20) * 1 := by
          refine mul_le_mul (mul_le_mul (by linarith [hv_mem.1]) hv_le hv_mem.1.le zero_le_one)
            hexp_le (Real.exp_pos _).le (by norm_num)
        _ = 1 / 20 := by norm_num
  have hbound_high : ∫ u in (9 / 10 : ℝ)..1, ψ_fam t_b_rev u ≤ 1 / 40 := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hiv_high
      (intervalIntegrable_const (c := (1 / 4 : ℝ))) ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    · intro u hu
      have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
      have hexp_le : Real.exp (-Z_fam t_b_rev u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Z_fam_nonneg t_b_rev hu_Ioo))
      dsimp [ψ_fam]
      calc (1 - v_fam t_b_rev u) * v_fam t_b_rev u * Real.exp (-Z_fam t_b_rev u)
        _ ≤ (1 / 4) * 1 := mul_le_mul (one_sub_mul_logistic_le_quarter _) hexp_le
            (Real.exp_pos _).le (by norm_num)
        _ = 1 / 4 := mul_one _
  linarith

/-! ### 5. Continuity at `0` and Parametric Differentiability Along `(0, 1)` -/

private lemma tendsto_q_fam_zero_right :
    Tendsto q_fam (𝓝[Ico (0 : ℝ) (1 / 2)] 0) (𝓝 (q_fam 0)) := by
  let l := 𝓝[Ico (0 : ℝ) (1 / 2)] (0 : ℝ)
  have ht_lim : Tendsto (id : ℝ → ℝ) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hL_lim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun t ↦ L_fam t u) l (𝓝 (L_fam 0 u)) := by
    intro u hu
    have hg0 : EqOn (g_fam 0) (fun _ ↦ 0) (Ioo u 1) := by
      intro s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
      have hq0 : (F_fam 0).quantileFn s = s := by
        change quantile (F_fam 0).μ s = s
        rw [F_fam_zero_μ]
        exact uniformZeroOne_quantileFn_eq ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
      simp [g_fam, hq0]
    have hL0 : L_fam 0 u = Real.log (u / (1 - u)) := by
      rw [L_fam, setIntegral_congr_fun measurableSet_Ioo hg0, integral_zero, add_zero]
    rw [hL0]
    suffices h_int0 : Tendsto (fun t ↦ ∫ s in Ioo u 1, g_fam t s) l (𝓝 0) by
      simpa [L_fam] using tendsto_const_nhds.add h_int0
    have hub_lim : Tendsto (fun t : ℝ ↦ (63 / (2 * u ^ 2)) * t) l (𝓝 0) := by
      simpa using ht_lim.const_mul (63 / (2 * u ^ 2))
    refine squeeze_zero_norm' ?_ hub_lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2]
    have hpt : ∀ s ∈ Ioo u 1, ‖g_fam t s‖ ≤ 63 * t / (2 * u ^ 2) := by
      intro s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
      rw [Real.norm_eq_abs]
      refine (abs_g_fam_le_right ht_Ico hs_Ioo).trans ?_
      have hu_pos : 0 < u := hu.1
      have ht_nn : 0 ≤ t := ht.1
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hp : u ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hu_pos.le hs.1.le 2
      nlinarith [hp, h1t]
    have hnorm := norm_setIntegral_le_of_norm_le_const
      (s := Ioo u 1) (C := 63 * t / (2 * u ^ 2))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      fun s hs ↦ hpt s hs
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hu.2).le] at hnorm
    have hle1 : 1 - u ≤ 1 := by linarith [hu.1]
    have hC_nn : 0 ≤ 63 * t / (2 * u ^ 2) := by
      have ht_nn : 0 ≤ t := ht.1
      have hu_pos : 0 < u := hu.1
      positivity
    calc ‖∫ s in Ioo u 1, g_fam t s‖
      _ ≤ 63 * t / (2 * u ^ 2) * (1 - u) := hnorm
      _ ≤ 63 * t / (2 * u ^ 2) * 1 := mul_le_mul_of_nonneg_left hle1 hC_nn
      _ = (63 / (2 * u ^ 2)) * t := by ring
  have hv_lim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun t ↦ v_fam t u) l (𝓝 (v_fam 0 u)) :=
    fun u hu ↦ (continuous_logistic.tendsto _).comp (hL_lim u hu)
  have hZ_lim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun t ↦ Z_fam t u) l (𝓝 (Z_fam 0 u)) := by
    intro u hu
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioo (0 : ℝ) u))
      (fun _ ↦ 1 / (1 - u)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      exact (((continuousOn_v_fam ht_Ico).mono (Ioo_subset_Ioo_right hu.2.le)).div
        (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ (by linarith [hs.2, hu.2] : 0 < 1 - s).ne').aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with t _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1s : 0 < 1 - s := by linarith [hs.2, hu.2]
      dsimp only [v_fam]
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (logistic_pos _) h1s)]
      exact (div_le_div_of_nonneg_right (logistic_lt_one _).le h1s.le).trans
        (one_div_le_one_div_of_le (sub_pos.mpr hu.2) (by linarith [hs.2]))
    · exact integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hv_lim s ⟨hs.1, hs.2.trans hu.2⟩).div_const (1 - s)
  have hψ_lim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun t ↦ ψ_fam t u) l (𝓝 (ψ_fam 0 u)) := by
    intro u hu
    exact (((tendsto_const_nhds.sub (hv_lim u hu)).mul (hv_lim u hu)).mul
      ((Real.continuous_exp.tendsto _).comp (hZ_lim u hu).neg))
  have hint_lim : Tendsto (fun t ↦ ∫ u in Ioo (0 : ℝ) 1, ψ_fam t u) l
      (𝓝 (∫ u in Ioo (0 : ℝ) 1, ψ_fam 0 u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      exact (continuousOn_ψ_fam ht_Ico).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with t _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      obtain ⟨h0, h1⟩ := ψ_fam_bounds t hu
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    · exact integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hψ_lim u hu
  have hsub_lim := tendsto_const_nhds (x := (1 : ℝ)).sub hint_lim
  rw [← one_sub_q_fam_eq ⟨le_rfl, zero_lt_one⟩, sub_sub_cancel] at hsub_lim
  refine hsub_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [← one_sub_q_fam_eq ht_Ico, sub_sub_cancel]

private def Q'_fam (t s : ℝ) : ℝ :=
  -(H_poly ((F_fam t).quantileFn s) - (F_fam t).quantileFn s) /
    f_fam t ((F_fam t).quantileFn s)

private def g'_fam (t s : ℝ) : ℝ :=
  Q'_fam t s / ((F_fam t).quantileFn s ^ 2 * (1 - s))

private def L'_fam (t u : ℝ) : ℝ :=
  ∫ s in Ioo u 1, g'_fam t s

private def v'_fam (t u : ℝ) : ℝ :=
  v_fam t u * (1 - v_fam t u) * L'_fam t u

private def Z'_fam (t u : ℝ) : ℝ :=
  ∫ s in Ioo 0 u, v'_fam t s / (1 - s)

private def ψ'_fam (t u : ℝ) : ℝ :=
  ((1 - 2 * v_fam t u) * v'_fam t u - (1 - v_fam t u) * v_fam t u * Z'_fam t u) *
    Real.exp (-Z_fam t u)

private def q'_fam (t : ℝ) : ℝ :=
  -∫ u in Ioo (0 : ℝ) 1, ψ'_fam t u

private lemma hasDerivAt_quantileFn_t {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ (F_fam t).quantileFn s) (Q'_fam t₀ s) t₀ := by
  classical
  have ht₀_Ico : t₀ ∈ Ico (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2⟩
  set x₀ := (F_fam t₀).quantileFn s
  have hx₀_int : x₀ ∈ (F_fam t₀).interiorInterval := (F_fam t₀).quantileFn_mem_interiorInterval hs
  have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 := by rwa [F_fam_interiorInterval] at hx₀_int
  have hdf : HasDerivAt (F_fam t₀).cdfFn (f_fam t₀ x₀) x₀ := by
    rw [← F_fam_f_eq ht₀_Ico x₀]
    exact (F_fam t₀).hasDerivAt_cdfFn hx₀_int
  let sec := Function.update
    (fun y ↦ ((F_fam t₀).cdfFn y - (F_fam t₀).cdfFn x₀) / (y - x₀)) x₀ (f_fam t₀ x₀)
  have hsec_cont : ContinuousAt sec x₀ := hdf.continuousAt_div
  have hsec_x₀ : sec x₀ = f_fam t₀ x₀ := by simp [sec]
  have hsec_mul : ∀ y : ℝ, (F_fam t₀).cdfFn y - (F_fam t₀).cdfFn x₀ = sec y * (y - x₀) := by
    intro y
    by_cases hy : y = x₀
    · subst hy; simp
    · simp only [sec, Function.update_of_ne hy]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hy)).symm
  have hxt_tend : Tendsto (fun t ↦ (F_fam t).quantileFn s) (𝓝 t₀) (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1t₀ : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    let δ := min (min (t₀ / 2) ((1 - t₀) / 2)) ((1 - t₀) * ε / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos ht₀.1) (half_pos h1t₀))
      (div_pos (mul_pos h1t₀ hε) zero_lt_two)
    filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
    rw [Metric.mem_ball] at ht
    rw [Real.dist_eq] at ht ⊢
    have hδ1 : δ ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ (1 - t₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ (1 - t₀) * ε / 2 := min_le_right _ _
    have habs_t := abs_lt.mp ht
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    set xt := (F_fam t).quantileFn s
    have hxt_Icc : xt ∈ Icc (0 : ℝ) 1 := F_fam_quantileFn_mem_Icc ht_Ico ⟨hs.1.le, hs.2.le⟩
    have hFt_xt : (F_fam t).cdfFn xt = s := F_fam_cdfFn_quantileFn ht_Ico ⟨hs.1.le, hs.2.le⟩
    have hFt₀_x₀ : (F_fam t₀).cdfFn x₀ = s :=
      F_fam_cdfFn_quantileFn ht₀_Ico ⟨hs.1.le, hs.2.le⟩
    have hcdf_diff : (F_fam t₀).cdfFn xt - (F_fam t₀).cdfFn x₀ =
        -(t - t₀) * (H_poly xt - xt) := by
      calc (F_fam t₀).cdfFn xt - (F_fam t₀).cdfFn x₀
        _ = (F_fam t₀).cdfFn xt - (F_fam t).cdfFn xt := by rw [hFt_xt, hFt₀_x₀]
        _ = -(t - t₀) * (H_poly xt - xt) := by
          rw [F_fam_cdfFn_eq ht₀_Ico hxt_Icc, F_fam_cdfFn_eq ht_Ico hxt_Icc]; ring
    have hlb_cdf : (1 - t₀) * |xt - x₀| ≤ |(F_fam t₀).cdfFn xt - (F_fam t₀).cdfFn x₀| := by
      have hint_eq : (F_fam t₀).cdfFn xt - (F_fam t₀).cdfFn x₀ = ∫ y in x₀..xt, f_fam t₀ y := by
        rw [F_fam_cdfFn_eq ht₀_Ico hxt_Icc, F_fam_cdfFn_eq ht₀_Ico ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩,
          integral_f_fam]
        ring
      rw [hint_eq]
      rcases le_total x₀ xt with hle | hge
      · have hm := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
          ((continuous_f_fam t₀).intervalIntegrable x₀ xt) fun y _ ↦ f_fam_ge_one_sub ht₀.1.le y
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        have hnn : 0 ≤ (1 - t₀) * (xt - x₀) := mul_nonneg h1t₀.le (sub_nonneg.mpr hle)
        have hint_nn : 0 ≤ ∫ y in x₀..xt, f_fam t₀ y := by linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hint_nn]
        linarith
      · have hm := intervalIntegral.integral_mono_on hge (intervalIntegrable_const (μ := volume))
          ((continuous_f_fam t₀).intervalIntegrable xt x₀) fun y _ ↦ f_fam_ge_one_sub ht₀.1.le y
        have hsym := intervalIntegral.integral_symm (f := f_fam t₀) (μ := volume) xt x₀
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        have hnn : 0 ≤ (1 - t₀) * (x₀ - xt) := mul_nonneg h1t₀.le (sub_nonneg.mpr hge)
        have hint_nn : 0 ≤ ∫ y in xt..x₀, f_fam t₀ y := by linarith
        rw [hsym, abs_neg, abs_of_nonpos (sub_nonpos.mpr hge), abs_of_nonneg hint_nn]
        linarith
    have hH_bdd : |H_poly xt - xt| ≤ 1 := by
      have hH := H_poly_mem_Icc xt
      exact abs_le.mpr ⟨by linarith [hH.1, hxt_Icc.2], by linarith [hH.2, hxt_Icc.1]⟩
    have hprod_le : (1 - t₀) * |xt - x₀| ≤ |t - t₀| := by
      calc (1 - t₀) * |xt - x₀|
        _ ≤ |-(t - t₀) * (H_poly xt - xt)| := hcdf_diff ▸ hlb_cdf
        _ = |t - t₀| * |H_poly xt - xt| := by rw [abs_mul, abs_neg]
        _ ≤ |t - t₀| * 1 := mul_le_mul_of_nonneg_left hH_bdd (abs_nonneg _)
        _ = |t - t₀| := mul_one _
    have hlt_mul : (1 - t₀) * |xt - x₀| < (1 - t₀) * ε := by linarith [ht, hδ3]
    exact lt_of_mul_lt_mul_left hlt_mul h1t₀.le
  have hsec_tend : Tendsto (fun t ↦ sec ((F_fam t).quantileFn s)) (𝓝 t₀) (𝓝 (f_fam t₀ x₀)) := by
    rw [← hsec_x₀]
    exact hsec_cont.tendsto.comp hxt_tend
  have hf_pos : 0 < f_fam t₀ x₀ := f_fam_pos ht₀_Ico x₀
  have hnum_tend : Tendsto
      (fun t ↦ -(H_poly ((F_fam t).quantileFn s) - (F_fam t).quantileFn s))
      (𝓝 t₀) (𝓝 (-(H_poly x₀ - x₀))) :=
    ((continuous_H_poly.tendsto x₀).comp hxt_tend |>.sub hxt_tend).neg
  have hquot_tend : Tendsto
      (fun t ↦ -(H_poly ((F_fam t).quantileFn s) - (F_fam t).quantileFn s) /
        sec ((F_fam t).quantileFn s))
      (𝓝 t₀) (𝓝 (Q'_fam t₀ s)) :=
    hnum_tend.div hsec_tend hf_pos.ne'
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hquot_tend.mono_left nhdsWithin_le_nhds).congr' ?_
  have hev_pos : ∀ᶠ t in 𝓝 t₀, 0 < sec ((F_fam t).quantileFn s) :=
    hsec_tend (Ioi_mem_nhds hf_pos)
  have hev_Ioo : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht₀
  filter_upwards [nhdsWithin_le_nhds (hev_pos.and hev_Ioo), self_mem_nhdsWithin]
    with t ⟨hsec_pos, ht_Ioo⟩ ht_ne
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht_Ioo.1.le, ht_Ioo.2⟩
  set xt := (F_fam t).quantileFn s
  have hxt_Icc : xt ∈ Icc (0 : ℝ) 1 := F_fam_quantileFn_mem_Icc ht_Ico ⟨hs.1.le, hs.2.le⟩
  have hFt_xt : (F_fam t).cdfFn xt = s := F_fam_cdfFn_quantileFn ht_Ico ⟨hs.1.le, hs.2.le⟩
  have hFt₀_x₀ : (F_fam t₀).cdfFn x₀ = s := F_fam_cdfFn_quantileFn ht₀_Ico ⟨hs.1.le, hs.2.le⟩
  have hcdf_eq : sec xt * (xt - x₀) = -(t - t₀) * (H_poly xt - xt) := by
    rw [← hsec_mul xt]
    calc (F_fam t₀).cdfFn xt - (F_fam t₀).cdfFn x₀
      _ = (F_fam t₀).cdfFn xt - (F_fam t).cdfFn xt := by rw [hFt_xt, hFt₀_x₀]
      _ = -(t - t₀) * (H_poly xt - xt) := by
        rw [F_fam_cdfFn_eq ht₀_Ico hxt_Icc, F_fam_cdfFn_eq ht_Ico hxt_Icc]; ring
  have htt₀ : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
  rw [slope_def_field]
  change -(H_poly xt - xt) / sec xt = (xt - x₀) / (t - t₀)
  rw [div_eq_div_iff hsec_pos.ne' htt₀]
  linarith [hcdf_eq]

private lemma hasDerivAt_g_fam_t {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ g_fam t s) (g'_fam t₀ s) t₀ := by
  have hdQ := hasDerivAt_quantileFn_t ht₀ hs
  have hq_pos : 0 < (F_fam t₀).quantileFn s := by
    have hm := (F_fam t₀).quantileFn_mem_interiorInterval hs
    rw [F_fam_interiorInterval] at hm; exact hm.1
  have hd_inv : HasDerivAt (fun t ↦ (1 / s - ((F_fam t).quantileFn s)⁻¹) / (1 - s))
      ((0 - -(Q'_fam t₀ s) / (F_fam t₀).quantileFn s ^ 2) / (1 - s)) t₀ :=
    ((hasDerivAt_const t₀ (1 / s)).fun_sub (hdQ.fun_inv hq_pos.ne')).div_const (1 - s)
  have hd_eq : HasDerivAt (fun t ↦ (1 / s - ((F_fam t).quantileFn s)⁻¹) / (1 - s))
      (g'_fam t₀ s) t₀ := by
    refine hd_inv.congr_deriv ?_
    dsimp [g'_fam]
    field_simp [hq_pos.ne', (sub_pos.mpr hs.2).ne']
    ring
  refine hd_eq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
  have hqt_pos : 0 < (F_fam t).quantileFn s := by
    have hm := (F_fam t).quantileFn_mem_interiorInterval hs
    rw [F_fam_interiorInterval] at hm; exact hm.1
  dsimp [g_fam]
  field_simp [hqt_pos.ne', hs.1.ne', (sub_pos.mpr hs.2).ne']

private lemma continuousOn_Q'_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (Q'_fam t) (Ioo (0 : ℝ) 1) := by
  have hq : ContinuousOn (F_fam t).quantileFn (Ioo (0 : ℝ) 1) :=
    (F_fam t).continuousOn_quantileFn.mono Ioo_subset_Ico_self
  refine ((continuous_H_poly.comp_continuousOn hq).sub hq).neg.div
    ((continuous_f_fam t).comp_continuousOn hq) fun s _ ↦ (f_fam_pos ht _).ne'

private lemma continuousOn_g'_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (g'_fam t) (Ioo (0 : ℝ) 1) := by
  have hq : ContinuousOn (F_fam t).quantileFn (Ioo (0 : ℝ) 1) :=
    (F_fam t).continuousOn_quantileFn.mono Ioo_subset_Ico_self
  refine (continuousOn_Q'_fam ht).div
    ((hq.pow 2).mul (continuousOn_const.sub continuousOn_id)) ?_
  intro s hs
  have hm := (F_fam t).quantileFn_mem_interiorInterval hs
  rw [F_fam_interiorInterval] at hm
  exact (mul_pos (pow_pos hm.1 2) (sub_pos.mpr hs.2)).ne'

private lemma g'_fam_bounds {B t : ℝ} (hB : B ∈ Ioo (0 : ℝ) 1) (ht0 : 0 ≤ t) (htB : t ≤ B)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    |g'_fam t s| ≤ 567 / (8 * (1 - B) ^ 2 * s ^ 2) ∧
      (s ≤ 1 / 2 → |g'_fam t s| ≤ 63 / (2 * (1 - B) * s)) := by
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht0, htB.trans_lt hB.2⟩
  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  obtain ⟨hq_lb, _, _, h1q_ub⟩ := F_fam_quantileFn_bounds ht_Ico hs_Icc
  set x := (F_fam t).quantileFn s
  have hx_Icc : x ∈ Icc (0 : ℝ) 1 := F_fam_quantileFn_mem_Icc ht_Ico hs_Icc
  have hα : 0 < 1 - B := sub_pos.mpr hB.2
  have h1t : 1 - B ≤ 1 - t := by linarith
  have hf_lb : 1 - B ≤ f_fam t x := h1t.trans (f_fam_ge_one_sub ht0 x)
  have hf_pos : 0 < f_fam t x := lt_of_lt_of_le hα hf_lb
  have hs_pos : 0 < s := hs.1
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos (by norm_num) hs_pos) hq_lb
  have hQ'_ub1 : |Q'_fam t s| ≤ (7 / (2 * (1 - B) ^ 2)) * (1 - s) := by
    rw [Q'_fam, abs_div, abs_neg, abs_of_pos hf_pos]
    calc |H_poly x - x| / f_fam t x
      _ ≤ ((7 / 2) * (1 - x)) / (1 - B) :=
        div_le_div₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr hx_Icc.2))
          (abs_H_poly_sub_le_right hx_Icc.2) hα hf_lb
      _ ≤ ((7 / 2) * ((1 - s) / (1 - t))) / (1 - B) := by
        refine div_le_div_of_nonneg_right ?_ hα.le
        exact mul_le_mul_of_nonneg_left h1q_ub (by norm_num)
      _ ≤ ((7 / 2) * ((1 - s) / (1 - B))) / (1 - B) := by
        refine div_le_div_of_nonneg_right ?_ hα.le
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h1s_pos.le hα h1t) (by norm_num)
      _ = (7 / (2 * (1 - B) ^ 2)) * (1 - s) := by
        field_simp [hα.ne']
  have hQ'_ub2 : |Q'_fam t s| ≤ (7 / (2 * (1 - B))) * x := by
    rw [Q'_fam, abs_div, abs_neg, abs_of_pos hf_pos]
    calc |H_poly x - x| / f_fam t x
      _ ≤ ((7 / 2) * x) / (1 - B) :=
        div_le_div₀ (by positivity) (abs_H_poly_sub_le_left hx_Icc.1) hα hf_lb
      _ = (7 / (2 * (1 - B))) * x := by field_simp [hα.ne']
  refine ⟨?_, fun hs_half ↦ ?_⟩
  · rw [g'_fam, abs_div, abs_of_pos (mul_pos (pow_pos hx_pos 2) h1s_pos)]
    calc |Q'_fam t s| / (x ^ 2 * (1 - s))
      _ ≤ ((7 / (2 * (1 - B) ^ 2)) * (1 - s)) / (x ^ 2 * (1 - s)) :=
        div_le_div_of_nonneg_right hQ'_ub1 (mul_pos (pow_pos hx_pos 2) h1s_pos).le
      _ = (7 / (2 * (1 - B) ^ 2)) / x ^ 2 := by
        field_simp [h1s_pos.ne', hx_pos.ne']
      _ ≤ (7 / (2 * (1 - B) ^ 2)) / ((2 / 9) * s) ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity)
          (pow_pos (mul_pos (by norm_num) hs_pos) 2) ?_
        exact pow_le_pow_left₀ (by positivity) hq_lb 2
      _ = 567 / (8 * (1 - B) ^ 2 * s ^ 2) := by
        field_simp [hα.ne', hs_pos.ne']; ring
  · rw [g'_fam, abs_div, abs_of_pos (mul_pos (pow_pos hx_pos 2) h1s_pos)]
    have h1s_half : 1 / 2 ≤ 1 - s := by linarith
    calc |Q'_fam t s| / (x ^ 2 * (1 - s))
      _ ≤ ((7 / (2 * (1 - B))) * x) / (x ^ 2 * (1 - s)) :=
        div_le_div_of_nonneg_right hQ'_ub2 (mul_pos (pow_pos hx_pos 2) h1s_pos).le
      _ = (7 / (2 * (1 - B))) / (x * (1 - s)) := by
        field_simp [hx_pos.ne', h1s_pos.ne']
      _ ≤ (7 / (2 * (1 - B))) / (((2 / 9) * s) * (1 / 2)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul hq_lb h1s_half (by norm_num) hx_pos.le
      _ = 63 / (2 * (1 - B) * s) := by
        field_simp [hα.ne', hs_pos.ne']; ring

private lemma integrableOn_g'_fam_Ioo {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (g'_fam t) (Ioo u 1) volume := by
  let B := (max t (1 / 2) + 1) / 2
  have hB : B ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [B]; linarith [le_max_right t (1 / 2)],
     by dsimp [B]; linarith [max_lt ht.2 (by norm_num : (1 / 2 : ℝ) < 1)]⟩
  have htB : t ≤ B := by dsimp [B]; linarith [le_max_left t (1 / 2), ht.2]
  let C := 567 / (8 * (1 - B) ^ 2 * u ^ 2)
  refine (integrableOn_const (C := C)
    (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
    (((continuousOn_g'_fam ht).mono (Ioo_subset_Ioo_left hu.1.le)).aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
  rw [Real.norm_eq_abs]
  refine (g'_fam_bounds hB ht.1 htB hs_Ioo).1.trans ?_
  dsimp [C]
  have hα : 0 < 1 - B := sub_pos.mpr hB.2
  have hu_pos : 0 < u := hu.1
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hs.1.le 2) (by positivity))

private lemma hasDerivAt_L_fam_t {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ L_fam t u) (L'_fam t₀ u) t₀ := by
  let B := (t₀ + 1) / 2
  have hB : B ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [B]; linarith [ht₀.1], by dsimp [B]; linarith [ht₀.2]⟩
  let U := Ioo (t₀ / 2) B
  have hU_nhds : U ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht₀.1], by dsimp [B]; linarith [ht₀.2]⟩
  let C := 567 / (8 * (1 - B) ^ 2 * u ^ 2)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo u 1)) (F := g_fam) (F' := g'_fam) (bound := fun _ ↦ C)
    hU_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · simpa [L_fam, L'_fam] using (hasDerivAt_const t₀ (Real.log (u / (1 - u)))).fun_add hd_int
  · filter_upwards [hU_nhds] with t ht
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht₀.1, ht.1], ht.2.trans hB.2⟩
    exact ((continuousOn_g_fam ht_Ico).mono (Ioo_subset_Ioo_left hu.1.le)).aestronglyMeasurable
      measurableSet_Ioo
  · exact integrableOn_g_fam_Ioo ⟨ht₀.1.le, ht₀.2⟩ hu
  · exact ((continuousOn_g'_fam ⟨ht₀.1.le, ht₀.2⟩).mono
      (Ioo_subset_Ioo_left hu.1.le)).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro t ht
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
    rw [Real.norm_eq_abs]
    refine (g'_fam_bounds hB (by linarith [ht₀.1, ht.1]) ht.2.le hs_Ioo).1.trans ?_
    dsimp [C]
    have hα : 0 < 1 - B := sub_pos.mpr hB.2
    have hu_pos : 0 < u := hu.1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hs.1.le 2) (by positivity))
  · exact integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro t ht
    exact hasDerivAt_g_fam_t ⟨by linarith [ht₀.1, ht.1], ht.2.trans hB.2⟩
      ⟨hu.1.trans hs.1, hs.2⟩

private lemma hasDerivAt_v_fam_t {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ v_fam t u) (v'_fam t₀ u) t₀ :=
  (hasDerivAt_logistic (L_fam t₀ u)).comp t₀ (hasDerivAt_L_fam_t ht₀ hu)

private lemma continuousOn_L'_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (L'_fam t) (Ioo (0 : ℝ) 1) := by
  intro u hu
  let a := u / 2
  have ha_pos : 0 < a := half_pos hu.1
  have ha_lt_u : a < u := half_lt_self hu.1
  let f_clamped : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise (g'_fam t) (fun _ ↦ 0)
  have hg_int := integrableOn_g'_fam_Ioo ht ⟨ha_pos, ha_lt_u.trans hu.2⟩
  have hf_int : IntervalIntegrable f_clamped volume 1 a := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le (ha_lt_u.trans hu.2).le).mpr ?_).symm
    refine hg_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (piecewise_eq_of_mem (Ioo (0 : ℝ) 1) (g'_fam t) (fun _ ↦ 0)
      ⟨ha_pos.trans hs.1, hs.2⟩).symm
  have hprim := (intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc).neg
  rw [uIcc_comm, uIcc_of_le (ha_lt_u.trans hu.2).le] at hprim
  have hcongr : EqOn (fun y ↦ -∫ s in (1 : ℝ)..y, f_clamped s) (L'_fam t) (Ioo a 1) := by
    intro y hy
    dsimp only
    rw [← intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy.2.le,
      integral_Ioc_eq_integral_Ioo, L'_fam]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    exact piecewise_eq_of_mem _ _ _ ⟨(ha_pos.trans hy.1).trans hs.1, hs.2⟩
  have hc_Ioo : ContinuousOn (L'_fam t) (Ioo a 1) :=
    (hprim.mono Ioo_subset_Icc_self).congr hcongr.symm
  exact (hc_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨ha_lt_u, hu.2⟩)).continuousWithinAt

private lemma continuousOn_v'_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (v'_fam t) (Ioo (0 : ℝ) 1) :=
  ((continuousOn_v_fam ht).mul (continuousOn_const.sub (continuousOn_v_fam ht))).mul
    (continuousOn_L'_fam ht)

private def v'_bound (B : ℝ) : ℝ :=
  let α := 1 - B
  let K₃ := Real.exp (63 / (2 * α) + α * Real.log 2)
  let K₁ := 567 / (4 * α ^ 2)
  let K₂ := 63 / (2 * α ^ 2)
  max (2 * K₃ * (K₁ + K₂)) (567 / (2 * α ^ 2))

private lemma v'_fam_uniform_bounds {B t : ℝ} (hB : B ∈ Ioo (0 : ℝ) 1) (ht0 : 0 ≤ t)
    (htB : t ≤ B) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |v'_fam t u| ≤ v'_bound B ∧ |v'_fam t u / (1 - u)| ≤ v'_bound B := by
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht0, htB.trans_lt hB.2⟩
  set α := 1 - B
  have hα : 0 < α := sub_pos.mpr hB.2
  have h1t : α ≤ 1 - t := by dsimp [α]; linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hv_mem : v_fam t u ∈ Ioo (0 : ℝ) 1 := logistic_mem_Ioo _
  suffices hdiv : |v'_fam t u / (1 - u)| ≤ v'_bound B by
    refine ⟨?_, hdiv⟩
    have hle1 : 1 - u ≤ 1 := by linarith [hu.1]
    rw [abs_div, abs_of_pos h1u, div_le_iff₀ h1u] at hdiv
    have hB_nn : 0 ≤ v'_bound B := by
      by_contra hneg
      have hprod_neg : v'_bound B * (1 - u) < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hneg) h1u
      linarith [abs_nonneg (v'_fam t u)]
    calc |v'_fam t u|
      _ ≤ v'_bound B * (1 - u) := hdiv
      _ ≤ v'_bound B * 1 := mul_le_mul_of_nonneg_left hle1 hB_nn
      _ = v'_bound B := mul_one _
  rcases le_or_gt (1 / 2) u with hu_hi | hu_lo
  · have hL'_ub : |L'_fam t u| ≤ (567 / (2 * α ^ 2)) * (1 - u) := by
      have hpt : ∀ s ∈ Ioo u 1, ‖g'_fam t s‖ ≤ 567 / (2 * α ^ 2) := by
        intro s hs
        have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
        rw [Real.norm_eq_abs]
        refine (g'_fam_bounds hB ht0 htB hs_Ioo).1.trans ?_
        have hs_half : (1 / 2 : ℝ) ≤ s := hu_hi.trans hs.1.le
        have hs_sq : (1 / 4 : ℝ) ≤ s ^ 2 := by nlinarith
        calc 567 / (8 * α ^ 2 * s ^ 2)
          _ ≤ 567 / (8 * α ^ 2 * (1 / 4)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hs_sq (by positivity))
          _ = 567 / (2 * α ^ 2) := by field_simp [hα.ne']; ring
      have hnorm := norm_setIntegral_le_of_norm_le_const
        (s := Ioo u 1) (C := 567 / (2 * α ^ 2))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) fun s hs ↦ hpt s hs
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal h1u.le, Real.norm_eq_abs] at hnorm
      exact hnorm
    have hv_prod : v_fam t u * (1 - v_fam t u) ≤ 1 := by nlinarith [hv_mem.1, hv_mem.2]
    have hv'_ub : |v'_fam t u| ≤ (567 / (2 * α ^ 2)) * (1 - u) := by
      rw [v'_fam, abs_mul, abs_of_pos (mul_pos hv_mem.1 (sub_pos.mpr hv_mem.2))]
      calc v_fam t u * (1 - v_fam t u) * |L'_fam t u|
        _ ≤ 1 * ((567 / (2 * α ^ 2)) * (1 - u)) :=
          mul_le_mul hv_prod hL'_ub (abs_nonneg _) zero_le_one
        _ = (567 / (2 * α ^ 2)) * (1 - u) := one_mul _
    rw [abs_div, abs_of_pos h1u]
    calc |v'_fam t u| / (1 - u)
      _ ≤ ((567 / (2 * α ^ 2)) * (1 - u)) / (1 - u) :=
        div_le_div_of_nonneg_right hv'_ub h1u.le
      _ = 567 / (2 * α ^ 2) := mul_div_cancel_right₀ _ h1u.ne'
      _ ≤ v'_bound B := le_max_right _ _
  · set K₃ := Real.exp (63 / (2 * α) + α * Real.log 2)
    set K₁ := 567 / (4 * α ^ 2)
    set K₂ := 63 / (2 * α ^ 2)
    have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hg'_int := integrableOn_g'_fam_Ioo ht_Ico hu
    have hiv1 : IntervalIntegrable (g'_fam t) volume u (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu_lo.le).mpr
        (hg'_int.mono_set (Ioo_subset_Ioo_right (by norm_num)))
    have hiv2 : IntervalIntegrable (g'_fam t) volume (1 / 2) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
        (hg'_int.mono_set (Ioo_subset_Ioo_left hu_lo.le))
    have hL'_split : L'_fam t u =
        (∫ s in Ioo u (1 / 2), g'_fam t s) + ∫ s in Ioo (1 / 2) 1, g'_fam t s := by
      rw [L'_fam, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
        ← intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2,
        intervalIntegral.integral_of_le hu_lo.le, intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have h_hi : |∫ s in Ioo (1 / 2 : ℝ) 1, g'_fam t s| ≤ K₁ := by
      have hpt : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, ‖g'_fam t s‖ ≤ 567 / (2 * α ^ 2) := by
        intro s hs
        rw [Real.norm_eq_abs]
        refine (g'_fam_bounds hB ht0 htB ⟨by linarith [hs.1], hs.2⟩).1.trans ?_
        have hs_sq : (1 / 4 : ℝ) ≤ s ^ 2 := by nlinarith [hs.1]
        calc 567 / (8 * α ^ 2 * s ^ 2)
          _ ≤ 567 / (8 * α ^ 2 * (1 / 4)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hs_sq (by positivity))
          _ = 567 / (2 * α ^ 2) := by field_simp [hα.ne']; ring
      have hnorm := norm_setIntegral_le_of_norm_le_const
        (s := Ioo (1 / 2 : ℝ) 1) (C := 567 / (2 * α ^ 2))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) fun s hs ↦ hpt s hs
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
        Real.norm_eq_abs] at hnorm
      refine hnorm.trans_eq ?_
      dsimp [K₁]; field_simp [hα.ne']; norm_num
    have h_lo : |∫ s in Ioo u (1 / 2), g'_fam t s| ≤ (63 / (2 * α)) * (-Real.log u) := by
      have hmaj_int : IntervalIntegrable (fun s : ℝ ↦ 63 / (2 * α * s)) volume u (1 / 2) := by
        refine (continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_)
          |>.intervalIntegrable_of_Icc hu_lo.le
        intro s hs; exact (mul_pos (by positivity) (hu.1.trans_le hs.1)).ne'
      have hderiv : ∀ s ∈ uIcc u (1 / 2),
          HasDerivAt (fun w : ℝ ↦ (63 / (2 * α)) * Real.log w) (63 / (2 * α * s)) s := by
        intro s hs
        rw [uIcc_of_le hu_lo.le] at hs
        have hs_pos : 0 < s := hu.1.trans_le hs.1
        refine ((Real.hasDerivAt_log hs_pos.ne').const_mul (63 / (2 * α))).congr_deriv ?_
        field_simp [hα.ne', hs_pos.ne']
      have hval : ∫ s in u..(1 / 2 : ℝ), 63 / (2 * α * s) =
          (63 / (2 * α)) * (Real.log (1 / 2) - Real.log u) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hmaj_int]; ring
      have hnorm_le : |∫ s in u..(1 / 2 : ℝ), g'_fam t s| ≤
          ∫ s in u..(1 / 2 : ℝ), |g'_fam t s| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := g'_fam t) hu_lo.le
      have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hu_lo.le hiv1.abs hmaj_int
        fun s hs ↦ (g'_fam_bounds hB ht0 htB ⟨hu.1.trans hs.1, hs.2.trans (by norm_num)⟩).2 hs.2.le
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu_lo.le]
      have hlog_half : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
      have hc_nn : 0 ≤ 63 / (2 * α) := by positivity
      calc |∫ s in u..(1 / 2 : ℝ), g'_fam t s|
        _ ≤ (63 / (2 * α)) * (Real.log (1 / 2) - Real.log u) :=
          hnorm_le.trans (hmono.trans_eq hval)
        _ ≤ (63 / (2 * α)) * (0 - Real.log u) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_nn
        _ = (63 / (2 * α)) * (-Real.log u) := by ring
    have hlog_exp : -Real.log u ≤ Real.exp (-(α * Real.log u)) / α := by
      rw [le_div_iff₀ hα]
      have hexp := Real.add_one_le_exp (-(α * Real.log u))
      linarith
    have hL'_tot : |L'_fam t u| ≤ K₁ + K₂ * Real.exp (-(α * Real.log u)) := by
      have habs : |L'_fam t u| ≤
          |∫ s in Ioo u (1 / 2), g'_fam t s| + |∫ s in Ioo (1 / 2) 1, g'_fam t s| := by
        rw [hL'_split]; exact abs_add_le _ _
      have h2 : (63 / (2 * α)) * (-Real.log u) ≤ K₂ * Real.exp (-(α * Real.log u)) := by
        calc (63 / (2 * α)) * (-Real.log u)
          _ ≤ (63 / (2 * α)) * (Real.exp (-(α * Real.log u)) / α) :=
            mul_le_mul_of_nonneg_left hlog_exp (by positivity)
          _ = K₂ * Real.exp (-(α * Real.log u)) := by
            dsimp [K₂]; field_simp [hα.ne']
      linarith
    have hv_ub : v_fam t u ≤ K₃ * Real.exp (α * Real.log u) := by
      have hκ_ub : matchingShift (F_fam t).quantileFn uniformZeroOne.quantileFn ≤
          63 / (2 * α) := by
        have hpt : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, ‖g_fam t s‖ ≤ 63 / α := by
          intro s hs
          rw [Real.norm_eq_abs]
          refine (abs_g_fam_le_right ht_Ico ⟨by linarith [hs.1], hs.2⟩).trans ?_
          have hs_sq : (1 / 4 : ℝ) ≤ s ^ 2 := by nlinarith [hs.1]
          have ht_le1 : t ≤ 1 := ht_Ico.2.le
          calc 63 * t / (4 * (1 - t) * s ^ 2)
            _ ≤ 63 * 1 / (4 * α * (1 / 4)) := by
              refine div_le_div₀ (by norm_num) (by linarith) (by positivity) ?_
              exact mul_le_mul (by linarith) hs_sq (by norm_num) (by positivity)
            _ = 63 / α := by field_simp [hα.ne']
        have heq : matchingShift (F_fam t).quantileFn uniformZeroOne.quantileFn =
            ∫ s in Ioo (1 / 2 : ℝ) 1, g_fam t s := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          dsimp [matchingShiftIntegrand, g_fam]
          rw [uniformZeroOne_quantileFn_eq ⟨by linarith [hs.1], hs.2.le⟩]
        have hnorm := norm_setIntegral_le_of_norm_le_const
          (s := Ioo (1 / 2 : ℝ) 1) (C := 63 / α)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) fun s hs ↦ hpt s hs
        rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
          Real.norm_eq_abs, ← heq] at hnorm
        have hle_abs := le_abs_self (matchingShift (F_fam t).quantileFn uniformZeroOne.quantileFn)
        calc matchingShift (F_fam t).quantileFn uniformZeroOne.quantileFn
          _ ≤ 63 / α * (1 - 1 / 2) := hle_abs.trans hnorm
          _ = 63 / (2 * α) := by field_simp [hα.ne']; norm_num
      have hΛ_ub : matchingIndex (F_fam t).quantileFn u ≤ α * Real.log 2 + α * Real.log u := by
        have hsym := intervalIntegral.integral_symm
          (f := fun s ↦ 1 / ((F_fam t).quantileFn s * (1 - s))) (μ := volume) u (1 / 2)
        have hf_int : IntervalIntegrable
            (fun s ↦ 1 / ((F_fam t).quantileFn s * (1 - s))) volume u (1 / 2) := by
          refine (continuousOn_const.div
            (((F_fam t).continuousOn_quantileFn.mono fun s hs ↦
              ⟨(hu.1.trans_le hs.1).le, hs.2.trans_lt (by norm_num)⟩).mul
              (continuousOn_const.sub continuousOn_id)) ?_).intervalIntegrable_of_Icc hu_lo.le
          intro s hs
          change (F_fam t).quantileFn s * (1 - s) ≠ 0
          have hm := (F_fam t).quantileFn_mem_interiorInterval
            ⟨hu.1.trans_le hs.1, hs.2.trans_lt (by norm_num)⟩
          rw [F_fam_interiorInterval] at hm
          exact (mul_pos hm.1 (by linarith [hs.2])).ne'
        have hmin_int : IntervalIntegrable (fun s : ℝ ↦ α / s) volume u (1 / 2) := by
          refine (continuousOn_const.div continuousOn_id
            fun s hs ↦ (hu.1.trans_le hs.1).ne').intervalIntegrable_of_Icc hu_lo.le
        have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hu_lo.le hmin_int hf_int ?_
        · have hderiv : ∀ s ∈ uIcc u (1 / 2),
              HasDerivAt (fun w : ℝ ↦ α * Real.log w) (α / s) s := by
            intro s hs
            rw [uIcc_of_le hu_lo.le] at hs
            have hs_pos : 0 < s := hu.1.trans_le hs.1
            refine ((Real.hasDerivAt_log hs_pos.ne').const_mul α).congr_deriv ?_
            field_simp [hs_pos.ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hmin_int] at hmono
          have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
            rw [one_div, Real.log_inv]
          rw [hlog_half] at hmono
          rw [matchingIndex, hsym]
          linarith
        · intro s hs
          have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨(hu.1.trans hs.1).le, hs.2.le.trans (by norm_num)⟩
          have hq_ub := (F_fam_quantileFn_bounds ht_Ico hs_Icc).2.1
          have hq_pos : 0 < (F_fam t).quantileFn s := by
            have hm := (F_fam t).quantileFn_mem_interiorInterval
              ⟨hu.1.trans hs.1, hs.2.trans (by norm_num)⟩
            rw [F_fam_interiorInterval] at hm; exact hm.1
          have hs_pos : 0 < s := hu.1.trans hs.1
          have h1s_pos : 0 < 1 - s := by linarith [hs.2]
          have h1s_le1 : 1 - s ≤ 1 := by linarith [hs_pos]
          have hprod_ub : (F_fam t).quantileFn s * (1 - s) ≤ s / α := by
            calc (F_fam t).quantileFn s * (1 - s)
              _ ≤ (s / (1 - t)) * 1 :=
                mul_le_mul hq_ub h1s_le1 h1s_pos.le (div_nonneg hs_pos.le (hα.trans_le h1t).le)
              _ = s / (1 - t) := mul_one _
              _ ≤ s / α := div_le_div_of_nonneg_left hs_pos.le hα h1t
          calc α / s
            _ = 1 / (s / α) := by field_simp [hα.ne', hs_pos.ne']
            _ ≤ 1 / ((F_fam t).quantileFn s * (1 - s)) :=
              one_div_le_one_div_of_le (mul_pos hq_pos h1s_pos) hprod_ub
      have hL_ub : L_fam t u ≤ (63 / (2 * α) + α * Real.log 2) + α * Real.log u := by
        rw [← matchingIndex_add_shift_eq_L_fam ht_Ico hu]
        linarith
      calc v_fam t u
        _ ≤ Real.exp (L_fam t u) := logistic_le_exp _
        _ ≤ Real.exp ((63 / (2 * α) + α * Real.log 2) + α * Real.log u) :=
          Real.exp_le_exp.mpr hL_ub
        _ = K₃ * Real.exp (α * Real.log u) := Real.exp_add _ _
    have hexp_le1 : Real.exp (α * Real.log u) ≤ 1 := by
      have hlog_neg : Real.log u < 0 := Real.log_neg hu.1 (hu_lo.trans (by norm_num))
      exact Real.exp_le_one_iff.mpr (mul_neg_of_pos_of_neg hα hlog_neg).le
    have hprod_ub : |v'_fam t u| ≤ K₃ * (K₁ + K₂) := by
      have h1v_le : 1 - v_fam t u ≤ 1 := by linarith [hv_mem.1]
      rw [v'_fam, abs_mul, abs_of_pos (mul_pos hv_mem.1 (sub_pos.mpr hv_mem.2))]
      calc v_fam t u * (1 - v_fam t u) * |L'_fam t u|
        _ ≤ (v_fam t u * 1) * |L'_fam t u| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1v_le hv_mem.1.le) (abs_nonneg _)
        _ = v_fam t u * |L'_fam t u| := by ring
        _ ≤ (K₃ * Real.exp (α * Real.log u)) * (K₁ + K₂ * Real.exp (-(α * Real.log u))) :=
          mul_le_mul hv_ub hL'_tot (abs_nonneg _) (by positivity)
        _ = K₃ * K₁ * Real.exp (α * Real.log u) +
              K₃ * K₂ * (Real.exp (α * Real.log u) * Real.exp (-(α * Real.log u))) := by ring
        _ = K₃ * K₁ * Real.exp (α * Real.log u) + K₃ * K₂ := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ K₃ * K₁ * 1 + K₃ * K₂ := by
          gcongr
        _ = K₃ * (K₁ + K₂) := by ring
    have h1u_half : (1 / 2 : ℝ) ≤ 1 - u := by linarith
    rw [abs_div, abs_of_pos h1u]
    calc |v'_fam t u| / (1 - u)
      _ ≤ (K₃ * (K₁ + K₂)) / (1 / 2) :=
        div_le_div₀ (by positivity) hprod_ub (by norm_num) h1u_half
      _ = 2 * K₃ * (K₁ + K₂) := by ring
      _ ≤ v'_bound B := le_max_left _ _

private lemma hasDerivAt_Z_fam_t {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ Z_fam t u) (Z'_fam t₀ u) t₀ := by
  let B := (t₀ + 1) / 2
  have hB : B ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [B]; linarith [ht₀.1], by dsimp [B]; linarith [ht₀.2]⟩
  let U := Ioo (t₀ / 2) B
  have hU_nhds : U ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht₀.1], by dsimp [B]; linarith [ht₀.2]⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo 0 u))
    (F := fun t s ↦ v_fam t s / (1 - s))
    (F' := fun t s ↦ v'_fam t s / (1 - s))
    (bound := fun _ ↦ v'_bound B)
    hU_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hU_nhds] with t ht
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht₀.1, ht.1], ht.2.trans hB.2⟩
    exact (((continuousOn_v_fam ht_Ico).mono (Ioo_subset_Ioo_right hu.2.le)).div
      (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ (by linarith [hs.2, hu.2] : 0 < 1 - s).ne').aestronglyMeasurable
      measurableSet_Ioo
  · refine (integrableOn_const (C := 1 / (1 - u))
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      ((((continuousOn_v_fam ⟨ht₀.1.le, ht₀.2⟩).mono (Ioo_subset_Ioo_right hu.2.le)).div
        (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ (by linarith [hs.2, hu.2] : 0 < 1 - s).ne').aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1s : 0 < 1 - s := by linarith [hs.2, hu.2]
    dsimp only [v_fam]
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (logistic_pos _) h1s)]
    exact (div_le_div_of_nonneg_right (logistic_lt_one _).le h1s.le).trans
      (one_div_le_one_div_of_le (sub_pos.mpr hu.2) (by linarith [hs.2]))
  · exact (((continuousOn_v'_fam ⟨ht₀.1.le, ht₀.2⟩).mono (Ioo_subset_Ioo_right hu.2.le)).div
      (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ (by linarith [hs.2, hu.2] : 0 < 1 - s).ne').aestronglyMeasurable
      measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro t ht
    rw [Real.norm_eq_abs]
    exact (v'_fam_uniform_bounds hB (by linarith [ht₀.1, ht.1]) ht.2.le ⟨hs.1, hs.2.trans hu.2⟩).2
  · exact integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro t ht
    exact (hasDerivAt_v_fam_t ⟨by linarith [ht₀.1, ht.1], ht.2.trans hB.2⟩
      ⟨hs.1, hs.2.trans hu.2⟩).div_const (1 - s)

private lemma continuousOn_Z'_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (Z'_fam t) (Ioo (0 : ℝ) 1) := by
  let B := (max t (1 / 2) + 1) / 2
  have hB : B ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [B]; linarith [le_max_right t (1 / 2)],
     by dsimp [B]; linarith [max_lt ht.2 (by norm_num : (1 / 2 : ℝ) < 1)]⟩
  have htB : t ≤ B := by dsimp [B]; linarith [le_max_left t (1 / 2), ht.2]
  let f_clamped : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise
    (fun s ↦ v'_fam t s / (1 - s)) (fun _ ↦ 0)
  have hf_meas : Measurable f_clamped :=
    ((continuousOn_v'_fam ht).div (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ (sub_pos.mpr hs.2).ne').measurable_piecewise
      continuousOn_const measurableSet_Ioo
  have hf_int : IntervalIntegrable f_clamped volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine (integrableOn_const (C := v'_bound B)
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp [f_clamped]
    rw [piecewise_eq_of_mem _ _ _ hs]
    exact (v'_fam_uniform_bounds hB ht.1 htB hs).2
  have hprim := intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hprim
  have hcongr : EqOn (fun y ↦ ∫ s in (0 : ℝ)..y, f_clamped s) (Z'_fam t) (Ioo (0 : ℝ) 1) := by
    intro y hy
    dsimp only
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo, Z'_fam]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    exact piecewise_eq_of_mem _ _ _ ⟨hs.1, hs.2.trans hy.2⟩
  exact (hprim.mono Ioo_subset_Icc_self).congr hcongr.symm

private lemma continuousOn_ψ'_fam {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (ψ'_fam t) (Ioo (0 : ℝ) 1) :=
  ((((continuousOn_const.sub (continuousOn_const.mul (continuousOn_v_fam ht))).mul
    (continuousOn_v'_fam ht)).sub
    (((continuousOn_const.sub (continuousOn_v_fam ht)).mul (continuousOn_v_fam ht)).mul
      (continuousOn_Z'_fam ht))).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_Z_fam ht).neg))

private lemma hasDerivAt_ψ_fam_t {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ ψ_fam t u) (ψ'_fam t₀ u) t₀ := by
  have hdv := hasDerivAt_v_fam_t ht₀ hu
  have hdZ := hasDerivAt_Z_fam_t ht₀ hu
  have hd_prod : HasDerivAt (fun t ↦ (1 - v_fam t u) * v_fam t u)
      ((0 - v'_fam t₀ u) * v_fam t₀ u + (1 - v_fam t₀ u) * v'_fam t₀ u) t₀ :=
    ((hasDerivAt_const t₀ (1 : ℝ)).fun_sub hdv).fun_mul hdv
  have hd_exp : HasDerivAt (fun t ↦ Real.exp (-Z_fam t u))
      (Real.exp (-Z_fam t₀ u) * -(Z'_fam t₀ u)) t₀ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-Z_fam t₀ u)).comp t₀ hdZ.fun_neg
  refine (hd_prod.fun_mul hd_exp).congr_deriv ?_
  dsimp [ψ'_fam]
  ring

private lemma hasDerivAt_q_fam {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt q_fam (q'_fam t₀) t₀ := by
  let B := (t₀ + 1) / 2
  have hB : B ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [B]; linarith [ht₀.1], by dsimp [B]; linarith [ht₀.2]⟩
  let U := Ioo (t₀ / 2) B
  have hU_nhds : U ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht₀.1], by dsimp [B]; linarith [ht₀.2]⟩
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := ψ_fam) (F' := ψ'_fam) (bound := fun _ ↦ 2 * v'_bound B)
    hU_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · have hd_sub : HasDerivAt (fun t ↦ 1 - ∫ u in Ioo (0 : ℝ) 1, ψ_fam t u) (q'_fam t₀) t₀ := by
      simpa [q'_fam] using (hasDerivAt_const t₀ (1 : ℝ)).fun_sub hd_int
    refine hd_sub.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    rw [← one_sub_q_fam_eq ⟨ht.1.le, ht.2⟩]
    ring
  · filter_upwards [hU_nhds] with t ht
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht₀.1, ht.1], ht.2.trans hB.2⟩
    exact (continuousOn_ψ_fam ht_Ico).aestronglyMeasurable measurableSet_Ioo
  · exact integrableOn_ψ_fam ⟨ht₀.1.le, ht₀.2⟩
  · exact (continuousOn_ψ'_fam ⟨ht₀.1.le, ht₀.2⟩).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht₀.1, ht.1]
    have htB : t ≤ B := ht.2.le
    obtain ⟨hv'_ub, _⟩ := v'_fam_uniform_bounds hB ht0 htB hu
    have hZ'_ub : |Z'_fam t u| ≤ v'_bound B := by
      have hnorm := norm_setIntegral_le_of_norm_le_const
        (s := Ioo 0 u) (C := v'_bound B)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact (v'_fam_uniform_bounds hB ht0 htB ⟨hs.1, hs.2.trans hu.2⟩).2
      rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.1.le,
        Real.norm_eq_abs] at hnorm
      have hB_nn : 0 ≤ v'_bound B := (abs_nonneg _).trans hv'_ub
      exact hnorm.trans (mul_le_of_le_one_right hB_nn hu.2.le)
    have hv_mem : v_fam t u ∈ Ioo (0 : ℝ) 1 := logistic_mem_Ioo _
    have h12v : |1 - 2 * v_fam t u| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hv_mem.2], by linarith [hv_mem.1]⟩
    have hvv : |(1 - v_fam t u) * v_fam t u| ≤ 1 := by
      rw [abs_of_pos (mul_pos (sub_pos.mpr hv_mem.2) hv_mem.1)]
      exact (one_sub_mul_logistic_le_quarter _).trans (by norm_num)
    have hexp_le : Real.exp (-Z_fam t u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Z_fam_nonneg t hu))
    rw [Real.norm_eq_abs, ψ'_fam, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub_ub : |(1 - 2 * v_fam t u) * v'_fam t u -
        (1 - v_fam t u) * v_fam t u * Z'_fam t u| ≤ 2 * v'_bound B := by
      have h1 : |(1 - 2 * v_fam t u) * v'_fam t u| ≤ v'_bound B := by
        rw [abs_mul]
        calc |1 - 2 * v_fam t u| * |v'_fam t u|
          _ ≤ 1 * v'_bound B := mul_le_mul h12v hv'_ub (abs_nonneg _) zero_le_one
          _ = v'_bound B := one_mul _
      have h2 : |(1 - v_fam t u) * v_fam t u * Z'_fam t u| ≤ v'_bound B := by
        rw [abs_mul]
        calc |(1 - v_fam t u) * v_fam t u| * |Z'_fam t u|
          _ ≤ 1 * v'_bound B := mul_le_mul hvv hZ'_ub (abs_nonneg _) zero_le_one
          _ = v'_bound B := one_mul _
      linarith [abs_sub ((1 - 2 * v_fam t u) * v'_fam t u)
        ((1 - v_fam t u) * v_fam t u * Z'_fam t u)]
    have hB_nn : 0 ≤ 2 * v'_bound B := by linarith [abs_nonneg (v'_fam t u)]
    calc |(1 - 2 * v_fam t u) * v'_fam t u - (1 - v_fam t u) * v_fam t u * Z'_fam t u| *
          Real.exp (-Z_fam t u)
      _ ≤ (2 * v'_bound B) * 1 :=
        mul_le_mul hsub_ub hexp_le (Real.exp_pos _).le hB_nn
      _ = 2 * v'_bound B := mul_one _
  · exact integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro t ht
    exact hasDerivAt_ψ_fam_t ⟨by linarith [ht₀.1, ht.1], ht.2.trans hB.2⟩ hu

/-! ### 6. Mean Value Theorem Assembly (`thmLocalOnesidedPartTwo`) -/

private lemma continuousOn_q_fam_Icc : ContinuousOn q_fam (Icc 0 t_b_rev) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[Icc 0 t_b_rev] 0) (𝓝[Ico 0 (1 / 2)] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs1 hs2
      exact ⟨hs1.1, hs2⟩
    exact tendsto_q_fam_zero_right.comp hid
  · exact (hasDerivAt_q_fam ⟨ht_pos, ht.2.trans_lt t_b_rev_mem_Ioo.2⟩).continuousAt
      |>.continuousWithinAt

/-- **Theorem 3(ii)** (`\ref{onesided}(ii)`, Local improvements and reversals — part (ii);
`main.tex`, Section 2.3, proved in Appendix D). -/
theorem thmLocalOnesidedPartTwo :
    ∃ (μ_prior : Measure ℝ) (F₂ F₁_start : RegularValueDist)
      (κ₂ κ_start : ProbabilityTheory.Kernel ℝ ℝ)
      (F₁_imp : ℝ → RegularValueDist) (κ_imp : ℝ → ProbabilityTheory.Kernel ℝ ℝ)
      (hBar : ℝ),
      IsProbabilityMeasure μ_prior ∧
        μ_prior (Ici (0 : ℝ))ᶜ = 0 ∧
        Integrable (fun x : ℝ ↦ x) μ_prior ∧
        0 < hBar ∧
        F₁_start.μ ≠ F₂.μ ∧
        InducesPosteriorValueDist μ_prior κ₂ F₂ ∧
        InducesPosteriorValueDist μ_prior κ_start F₁_start ∧
        HasComparableUpperTails F₁_start F₂ ∧
        (∃ C > 0, ∀ h ∈ Ioo (0 : ℝ) hBar, ∀ x ∈ F₁_start.interiorInterval,
          |(F₁_imp h).f x - F₁_start.f x| ≤ C * h * F₁_start.f x) ∧
        (∀ ε > 0, ∃ δ₀ > 0, ∀ h ∈ Ioo (0 : ℝ) δ₀, ∀ x : ℝ,
          |(F₁_imp h).cdfFn x - F₁_start.cdfFn x| < ε) ∧
        ∀ h ∈ Ioo (0 : ℝ) hBar,
          (F₁_imp h).θMin = F₁_start.θMin ∧
            InducesPosteriorValueDist μ_prior (κ_imp h) (F₁_imp h) ∧
            IsBlackwellMoreInformative μ_prior (κ_imp h) κ_start ∧
            IsMeanPreservingSpread F₁_start.μ (F₁_imp h).μ ∧
            IsNontrivialComparison F₁_start.μ (F₁_imp h).μ ∧
            HasComparableUpperTails (F₁_imp h) F₂ ∧
            ∀ G : EscalationTech,
              IsAsymWildTypeSelectedProfile G (F₁_imp h) F₂
                (asymSelectedPhysicalStrategy₁ G (F₁_imp h) F₂)
                (asymSelectedPhysicalStrategy₂ G (F₁_imp h) F₂) ∧
                IsAsymWildTypeSelectedProfile G F₁_start F₂
                  (asymSelectedPhysicalStrategy₁ G F₁_start F₂)
                  (asymSelectedPhysicalStrategy₂ G F₁_start F₂) ∧
                (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                  (∀ c ∈ Ioo (0 : ℝ) 1,
                    IsAsymPerturbedEquilibrium G (F₁_imp h) F₂ c (s₁ c) (s₂ c)) →
                  Tendsto
                    (fun c ↦ perturbedStrategyPeaceProb G (F₁_imp h).μ F₂.μ c (s₁ c) (s₂ c))
                    (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G (F₁_imp h) F₂))) ∧
                (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                  (∀ c ∈ Ioo (0 : ℝ) 1,
                    IsAsymPerturbedEquilibrium G F₁_start F₂ c (s₁ c) (s₂ c)) →
                  Tendsto
                    (fun c ↦ perturbedStrategyPeaceProb G F₁_start.μ F₂.μ c (s₁ c) (s₂ c))
                    (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F₁_start F₂))) ∧
                asymPeaceProb G (F₁_imp h) F₂ < asymPeaceProb G F₁_start F₂ := by
  classical
  obtain ⟨t_star, ht_star_sub, hderiv_eq⟩ :=
    exists_hasDerivAt_eq_slope q_fam q'_fam t_b_rev_mem_Ioo.1 continuousOn_q_fam_Icc
      fun t ht ↦ hasDerivAt_q_fam ⟨ht.1, ht.2.trans t_b_rev_mem_Ioo.2⟩
  have ht_star : t_star ∈ Ioo (0 : ℝ) 1 :=
    ⟨ht_star_sub.1, ht_star_sub.2.trans t_b_rev_mem_Ioo.2⟩
  have ht_star_Ico : t_star ∈ Ico (0 : ℝ) 1 := ⟨ht_star.1.le, ht_star.2⟩
  have h1t_star : 0 < 1 - t_star := sub_pos.mpr ht_star.2
  have hq'_pos : 0 < q'_fam t_star := by
    rw [hderiv_eq, sub_zero]
    exact div_pos (sub_pos.mpr q_fam_zero_lt_t_b_rev) t_b_rev_mem_Ioo.1
  let dq := Function.update
    (fun t ↦ (q_fam t - q_fam t_star) / (t - t_star)) t_star (q'_fam t_star)
  have hdq_cont : ContinuousAt dq t_star := (hasDerivAt_q_fam ht_star).continuousAt_div
  have hdq_val : dq t_star = q'_fam t_star := by simp [dq]
  have hev_dq : ∀ᶠ t in 𝓝 t_star, 0 < dq t :=
    hdq_cont.tendsto (Ioi_mem_nhds (hdq_val.symm ▸ hq'_pos))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hev_dq
  let hBar := min (t_star / 2) δ₁
  have hBar_pos : 0 < hBar := lt_min (half_pos ht_star.1) hδ₁_pos
  have hBar_le1 : hBar ≤ t_star / 2 := min_le_left _ _
  have hBar_le2 : hBar ≤ δ₁ := min_le_right _ _
  refine ⟨uniformZeroOne.μ, uniformZeroOne, F_fam t_star, Kernel.id, κ_fam t_star,
    fun h ↦ F_fam (t_star - h), fun h ↦ κ_fam (t_star - h), hBar,
    uniformZeroOne.isProb, uniformZeroOne.measure_compl_Ici_zero, uniformZeroOne.integrable_id,
    hBar_pos, F_fam_μ_ne_uniformZeroOne ht_star, inducesPosteriorValueDist_id,
    inducesPosteriorValueDist_κ_fam ht_star_Ico, hasComparableUpperTails_F_fam ht_star_Ico,
    ?_, ?_, ?_⟩
  · refine ⟨(7 / 2) / (1 - t_star), by positivity, fun h hh x _ ↦ ?_⟩
    have ht'_Ico : t_star - h ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [ht_star.1, hh.2, hBar_le1], by linarith [ht_star.2, hh.1]⟩
    rw [F_fam_f_eq ht'_Ico x, F_fam_f_eq ht_star_Ico x]
    have hf_diff : f_fam (t_star - h) x - f_fam t_star x = h * (1 - h_poly x) := by
      dsimp [f_fam]; ring
    have hf_lb : 1 - t_star ≤ f_fam t_star x := f_fam_ge_one_sub ht_star.1.le x
    rw [hf_diff, abs_mul, abs_of_pos hh.1]
    calc h * |1 - h_poly x|
      _ ≤ h * (7 / 2) := mul_le_mul_of_nonneg_left (abs_one_sub_h_poly_le x) hh.1.le
      _ = ((7 / 2) / (1 - t_star)) * h * (1 - t_star) := by
        field_simp [h1t_star.ne']
      _ ≤ ((7 / 2) / (1 - t_star)) * h * f_fam t_star x := by
        have hch_nn : 0 ≤ ((7 / 2) / (1 - t_star)) * h := mul_nonneg (by positivity) hh.1.le
        exact mul_le_mul_of_nonneg_left hf_lb hch_nn
  · intro ε hε
    let δ₀ := min hBar (ε / 2)
    refine ⟨δ₀, lt_min hBar_pos (half_pos hε), fun h hh x ↦ ?_⟩
    have hh_lt_bar : h < hBar := hh.2.trans_le (min_le_left _ _)
    have hh_lt_eps : h < ε / 2 := hh.2.trans_le (min_le_right _ _)
    have ht'_Ico : t_star - h ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [ht_star.1, hh_lt_bar, hBar_le1], by linarith [ht_star.2, hh.1]⟩
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [(F_fam (t_star - h)).cdfFn_of_le_θMin (by rwa [F_fam_θMin]),
        (F_fam t_star).cdfFn_of_le_θMin (by rwa [F_fam_θMin]), sub_self, abs_zero]
      exact hε
    · rcases le_or_gt 1 x with hx1 | hx1
      · have hm1 : (F_fam (t_star - h)).θMax ≤ ENNReal.ofReal x := by
          rw [F_fam_θMax, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx1
        have hm2 : (F_fam t_star).θMax ≤ ENNReal.ofReal x := by
          rw [F_fam_θMax, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx1
        rw [(F_fam (t_star - h)).cdfFn_of_θMax_le hm1,
          (F_fam t_star).cdfFn_of_θMax_le hm2, sub_self, abs_zero]
        exact hε
      · have hx_Icc : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
        rw [F_fam_cdfFn_eq ht'_Ico hx_Icc, F_fam_cdfFn_eq ht_star_Ico hx_Icc]
        have hcdf_diff : (1 - (t_star - h)) * x + (t_star - h) * H_poly x -
            ((1 - t_star) * x + t_star * H_poly x) = h * (x - H_poly x) := by ring
        have hH := H_poly_mem_Icc x
        have hxH_le : |x - H_poly x| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hx_Icc.1, hH.2], by linarith [hx_Icc.2, hH.1]⟩
        rw [hcdf_diff, abs_mul, abs_of_pos hh.1]
        calc h * |x - H_poly x|
          _ ≤ h * 1 := mul_le_mul_of_nonneg_left hxH_le hh.1.le
          _ < ε := by linarith
  · intro h hh
    set t' := t_star - h
    have ht'_pos : 0 < t' := by dsimp [t']; linarith [ht_star.1, hh.2, hBar_le1]
    have ht'_lt : t' < t_star := by dsimp [t']; linarith [hh.1]
    have ht'_Ico : t' ∈ Ico (0 : ℝ) 1 := ⟨ht'_pos.le, ht'_lt.trans ht_star.2⟩
    refine ⟨by rw [F_fam_θMin, F_fam_θMin],
      inducesPosteriorValueDist_κ_fam ht'_Ico,
      isBlackwellMoreInformative_κ_fam ht'_pos.le ht'_lt ht_star.2,
      isMeanPreservingSpread_F_fam ht'_pos.le ht'_lt.le ht_star.2,
      isNontrivialComparison_F_fam ht'_pos.le ht'_lt ht_star.2,
      hasComparableUpperTails_F_fam ht'_Ico, fun G ↦ ?_⟩
    obtain ⟨hsel_imp, htend_imp, hneut_imp⟩ :=
      selected_and_tendsto_of_comparableUpperTails (hasComparableUpperTails_F_fam ht'_Ico) G
    obtain ⟨hsel_st, htend_st, hneut_st⟩ :=
      selected_and_tendsto_of_comparableUpperTails (hasComparableUpperTails_F_fam ht_star_Ico) G
    refine ⟨hsel_imp, hsel_st, htend_imp, htend_st, ?_⟩
    rw [hneut_imp, hneut_st]
    change q_fam t' < q_fam t_star
    have hball : t' ∈ Metric.ball t_star δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : t' - t_star = -h := by dsimp [t']; ring
      rw [hsub, abs_neg, abs_of_pos hh.1]
      exact hh.2.trans_le hBar_le2
    have hdq_t' : 0 < dq t' := hδ₁ hball
    have ht'_ne : t' ≠ t_star := ht'_lt.ne
    simp only [dq, Function.update_of_ne ht'_ne] at hdq_t'
    have hsub_neg : t' - t_star < 0 := sub_neg.mpr ht'_lt
    have hnum_neg := mul_neg_of_pos_of_neg hdq_t' hsub_neg
    rw [div_mul_cancel₀ _ hsub_neg.ne] at hnum_neg
    linarith

end

end Escalation
