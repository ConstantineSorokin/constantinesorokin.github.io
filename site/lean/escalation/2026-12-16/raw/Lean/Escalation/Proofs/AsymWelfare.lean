/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.QuantileFoundation
import Escalation.Proofs.SymmetricEquilibrium
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Sided Information Can Lower Equilibrium Welfare

Proves Proposition 2 (`\ref{prop:asym-welfare}`; `main.tex`, Section 4.1, proved in Appendix E):
* **Proposition 2** (`propAsymWelfareCanFall_of_tailClassification`, `\ref{prop:asym-welfare}`):
  starting from the symmetric baseline $F_0 = \mathrm{Beta}(1/4, 2)$ on $[0, 1]$, giving party 1
  an independent multiplicative signal $Y_1 \sim \mathrm{Uniform}[1/2, 3/2]$ yields a nontrivial
  mean-preserving spread $F_1$ on $[0, 3/2]$ whose selected equilibrium at $(F_1, F_0)$ achieves
  peace with probability $1 > q_G[F_0]$ while strictly lowering both party 2's equilibrium utility
  and aggregate equilibrium utility for every escalation technology $G$.
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Interval

/-! ## 1. Baseline Distribution $F_0 = \mathrm{Beta}(1/4, 2)$ on $[0, 1]$ -/

private theorem integral_zero_to_rpow {y r : ℝ} (hr : -1 < r) :
    ∫ x in (0 : ℝ)..y, x ^ r = y ^ (r + 1) / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [integral_rpow (Or.inl hr), Real.zero_rpow hr1, sub_zero]

private theorem integral_zero_one_rpow {r : ℝ} (hr : -1 < r) :
    ∫ x in (0 : ℝ)..1, x ^ r = 1 / (r + 1) := by
  rw [integral_zero_to_rpow hr, Real.one_rpow]

private def betaQuarterTwoDensity (x : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 then (5 / 16 : ℝ) * x ^ (-(3 / 4 : ℝ)) * (1 - x) else 0

private def betaQuarterTwoCdf (x : ℝ) : ℝ :=
  (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ) - (1 / 4 : ℝ) * x ^ (5 / 4 : ℝ)

private theorem rpow_mul_self_of_pos {x a : ℝ} (hx : 0 < x) :
    x ^ a * x = x ^ (a + 1) := by
  calc x ^ a * x = x ^ a * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (a + 1) := (Real.rpow_add hx a 1).symm

private theorem betaQuarterTwoDensity_eq_sub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaQuarterTwoDensity x =
      (5 / 16 : ℝ) * x ^ (-(3 / 4 : ℝ)) - (5 / 16 : ℝ) * x ^ (1 / 4 : ℝ) := by
  rw [betaQuarterTwoDensity, if_pos hx]
  have hmul : x ^ (-(3 / 4 : ℝ)) * x = x ^ (1 / 4 : ℝ) := by
    rw [rpow_mul_self_of_pos hx.1]; norm_num
  linear_combination (5 / 16 : ℝ) * -hmul

private theorem mul_betaQuarterTwoDensity_eq_sub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * betaQuarterTwoDensity x =
      (5 / 16 : ℝ) * x ^ (1 / 4 : ℝ) - (5 / 16 : ℝ) * x ^ (5 / 4 : ℝ) := by
  rw [betaQuarterTwoDensity_eq_sub hx]
  have h1 : x * x ^ (-(3 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
    rw [mul_comm, rpow_mul_self_of_pos hx.1]; norm_num
  have h2 : x * x ^ (1 / 4 : ℝ) = x ^ (5 / 4 : ℝ) := by
    rw [mul_comm, rpow_mul_self_of_pos hx.1]; norm_num
  linear_combination (5 / 16 : ℝ) * h1 - (5 / 16 : ℝ) * h2

private theorem betaQuarterTwoDensity_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < betaQuarterTwoDensity x := by
  rw [betaQuarterTwoDensity, if_pos hx]
  have h1 : 0 < x ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hx.1 _
  have h2 : 0 < 1 - x := sub_pos.mpr hx.2
  positivity

private theorem betaQuarterTwoDensity_continuousOn :
    ContinuousOn betaQuarterTwoDensity (Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.congr ?_ (fun x hx ↦ if_pos hx)
  refine (continuousOn_const.mul ?_).mul (continuousOn_const.sub continuousOn_id)
  intro x hx
  exact (Real.continuousAt_rpow_const x _ (Or.inl hx.1.ne')).continuousWithinAt

private theorem integrableOn_and_integral_betaQuarterTwoDensity {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    IntegrableOn betaQuarterTwoDensity (Ioo (0 : ℝ) y) volume ∧
      ∫ x in (0 : ℝ)..y, betaQuarterTwoDensity x = betaQuarterTwoCdf y := by
  let g : ℝ → ℝ := fun x ↦
    (5 / 16 : ℝ) * x ^ (-(3 / 4 : ℝ)) - (5 / 16 : ℝ) * x ^ (1 / 4 : ℝ)
  have hg1 : IntervalIntegrable (fun x : ℝ ↦ (5 / 16 : ℝ) * x ^ (-(3 / 4 : ℝ))) volume 0 y :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul _
  have hg2 : IntervalIntegrable (fun x : ℝ ↦ (5 / 16 : ℝ) * x ^ (1 / 4 : ℝ)) volume 0 y :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 4)).const_mul _
  have hg_int : IntervalIntegrable g volume 0 y := hg1.sub hg2
  have hg_Ioo : IntegrableOn g (Ioo (0 : ℝ) y) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1).mp hg_int
  have hcongr_Ioo : EqOn betaQuarterTwoDensity g (Ioo (0 : ℝ) y) := fun x hx ↦
    betaQuarterTwoDensity_eq_sub ⟨hx.1, hx.2.trans_le hy.2⟩
  have hint : IntegrableOn betaQuarterTwoDensity (Ioo (0 : ℝ) y) volume :=
    hg_Ioo.congr_fun hcongr_Ioo.symm measurableSet_Ioo
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
  dsimp only [g]
  rw [intervalIntegral.integral_sub hg1 hg2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_zero_to_rpow (by norm_num), integral_zero_to_rpow (by norm_num),
    betaQuarterTwoCdf]
  norm_num
  ring

private theorem integrableOn_and_integral_mul_betaQuarterTwoDensity :
    IntegrableOn (fun x ↦ x * betaQuarterTwoDensity x) (Ioo (0 : ℝ) 1) volume ∧
      ∫ x in Ioo (0 : ℝ) 1, x * betaQuarterTwoDensity x = 1 / 9 := by
  let g : ℝ → ℝ := fun x ↦
    (5 / 16 : ℝ) * x ^ (1 / 4 : ℝ) - (5 / 16 : ℝ) * x ^ (5 / 4 : ℝ)
  have hg1 : IntervalIntegrable (fun x : ℝ ↦ (5 / 16 : ℝ) * x ^ (1 / 4 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 4)).const_mul _
  have hg2 : IntervalIntegrable (fun x : ℝ ↦ (5 / 16 : ℝ) * x ^ (5 / 4 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 5 / 4)).const_mul _
  have hg_int : IntervalIntegrable g volume 0 1 := hg1.sub hg2
  have hg_Ioo : IntegrableOn g (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg_int
  have hcongr : EqOn (fun x ↦ x * betaQuarterTwoDensity x) g (Ioo (0 : ℝ) 1) :=
    fun x hx ↦ mul_betaQuarterTwoDensity_eq_sub hx
  refine ⟨hg_Ioo.congr_fun hcongr.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  dsimp only [g]
  rw [intervalIntegral.integral_sub hg1 hg2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_zero_one_rpow (by norm_num), integral_zero_one_rpow (by norm_num)]
  norm_num

private theorem set_Ioo_zero_one_eq :
    {x : ℝ | (0 : ℝ) < x ∧ ENNReal.ofReal x < ENNReal.ofReal 1} = Ioo (0 : ℝ) 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_Ioo]
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨hx0, (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hx1⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨hx0, ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hx1⟩⟩

private def betaQuarterTwo : RegularValueDist where
  μ := (volume.restrict {x : ℝ | (0 : ℝ) < x ∧ ENNReal.ofReal x < ENNReal.ofReal 1}).withDensity
    (fun x ↦ ENNReal.ofReal (betaQuarterTwoDensity x))
  θMin := 0
  θMax := ENNReal.ofReal 1
  f := betaQuarterTwoDensity
  isProb := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, set_Ioo_zero_one_eq]
    obtain ⟨hint, hval⟩ :=
      integrableOn_and_integral_betaQuarterTwoDensity ⟨zero_le_one, le_rfl⟩
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] betaQuarterTwoDensity := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (betaQuarterTwoDensity_pos hx).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, hval]
    norm_num [betaQuarterTwoCdf]
  θMin_nonneg := le_rfl
  θMin_lt_θMax := by simp
  integrable_id := by
    rw [set_Ioo_zero_one_eq]
    have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (betaQuarterTwoDensity x))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (betaQuarterTwoDensity_continuousOn.aemeasurable measurableSet_Ioo)
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_withDensity_eq_lintegral_mul₀ hf_meas
      (Measurable.enorm (f := fun a : ℝ ↦ a) measurable_id').aemeasurable]
    dsimp only [Pi.mul_apply]
    have hcongr : (fun x ↦ ENNReal.ofReal (betaQuarterTwoDensity x) * ‖x‖ₑ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ENNReal.ofReal (x * betaQuarterTwoDensity x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.enorm_eq_ofReal hx.1.le, mul_comm, ← ENNReal.ofReal_mul hx.1.le]
    rw [lintegral_congr_ae hcongr]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ x * betaQuarterTwoDensity x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg hx.1.le (betaQuarterTwoDensity_pos hx).le
    rw [← ofReal_integral_eq_lintegral_ofReal
      integrableOn_and_integral_mul_betaQuarterTwoDensity.1 hnn]
    exact ENNReal.ofReal_lt_top
  μ_eq_withDensity := rfl
  f_continuousOn := by
    rw [set_Ioo_zero_one_eq]
    exact betaQuarterTwoDensity_continuousOn
  f_pos := by
    intro x hx0 hx1
    exact betaQuarterTwoDensity_pos ⟨hx0, (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hx1⟩

private theorem betaQuarterTwo_interiorInterval :
    betaQuarterTwo.interiorInterval = Ioo (0 : ℝ) 1 :=
  set_Ioo_zero_one_eq

private theorem betaQuarterTwo_halfOpenSupport :
    betaQuarterTwo.halfOpenSupport = Ico (0 : ℝ) 1 := by
  ext x
  simp only [RegularValueDist.halfOpenSupport, betaQuarterTwo, mem_ofPred_eq, mem_Ico]
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨hx0, (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hx1⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨hx0, (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx1⟩⟩

private theorem betaQuarterTwo_supportInterval :
    betaQuarterTwo.supportInterval = Icc (0 : ℝ) 1 := by
  ext x
  simp only [RegularValueDist.supportInterval, betaQuarterTwo, mem_ofPred_eq, mem_Icc]
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨hx0, ?_⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨hx0, ENNReal.ofReal_le_ofReal hx1⟩⟩
  simpa [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal hx0] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hx1

private theorem betaQuarterTwo_mean : betaQuarterTwo.mean = 1 / 9 := by
  rw [RegularValueDist.mean, betaQuarterTwo.integral_eq_integral_f,
    betaQuarterTwo_interiorInterval]
  exact integrableOn_and_integral_mul_betaQuarterTwoDensity.2

private theorem isBetaDist_betaQuarterTwo : IsBetaDist betaQuarterTwo (1 / 4) 2 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, rfl, 5 / 16, by norm_num, ?_⟩
  intro x hx
  change betaQuarterTwoDensity x = _
  rw [betaQuarterTwoDensity, if_pos hx, show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

private theorem betaQuarterTwo_cdfFn_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    betaQuarterTwo.cdfFn x = betaQuarterTwoCdf x := by
  have hx' : x ∈ betaQuarterTwo.supportInterval := by
    rwa [betaQuarterTwo_supportInterval]
  rw [betaQuarterTwo.cdfFn_eq_integral hx']
  exact (integrableOn_and_integral_betaQuarterTwoDensity hx).2

private theorem betaQuarterTwo_survivalFn_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    betaQuarterTwo.survivalFn x =
      1 - (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ) + (1 / 4 : ℝ) * x ^ (5 / 4 : ℝ) := by
  change 1 - betaQuarterTwo.cdfFn x = _
  rw [betaQuarterTwo_cdfFn_eq hx, betaQuarterTwoCdf]
  ring

/-! ## 2. Baseline Symmetric Welfare Bound $2 \overline U_G[F_0] \ge 15 / 7$ -/

private theorem rpow_quarter_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ (1 / 4 : ℝ)) ^ k = x ^ ((k : ℝ) / 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

private theorem integral_betaQuarterTwo_survivalFn_sq :
    ∫ x in (0 : ℝ)..1, (betaQuarterTwo.survivalFn x) ^ 2 = 2 / 63 := by
  let p : ℝ → ℝ := fun x ↦
    1 - (5 / 2 : ℝ) * x ^ (1 / 4 : ℝ) + (25 / 16 : ℝ) * x ^ (2 / 4 : ℝ) +
      (1 / 2 : ℝ) * x ^ (5 / 4 : ℝ) - (5 / 8 : ℝ) * x ^ (6 / 4 : ℝ) +
      (1 / 16 : ℝ) * x ^ (10 / 4 : ℝ)
  have heq : EqOn (fun x ↦ (betaQuarterTwo.survivalFn x) ^ 2) p (Ioo (0 : ℝ) 1) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    dsimp only
    rw [betaQuarterTwo_survivalFn_eq ⟨hx0, hx.2.le⟩]
    set t := x ^ (1 / 4 : ℝ)
    have ht5 : x ^ (5 / 4 : ℝ) = t ^ 5 := (rpow_quarter_pow hx0 5).symm
    have hpoly : (1 - (5 / 4 : ℝ) * t + (1 / 4 : ℝ) * t ^ 5) ^ 2 =
        1 - (5 / 2 : ℝ) * t + (25 / 16 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t ^ 5 -
          (5 / 8 : ℝ) * t ^ 6 + (1 / 16 : ℝ) * t ^ 10 := by ring
    rw [ht5, hpoly]
    dsimp only [p, t]
    rw [rpow_quarter_pow hx0 2, rpow_quarter_pow hx0 5, rpow_quarter_pow hx0 6,
      rpow_quarter_pow hx0 10]
    norm_num
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ (5 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (25 / 16 : ℝ) * x ^ (2 / 4 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (5 / 4 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hi4 : IntervalIntegrable (fun x : ℝ ↦ (5 / 8 : ℝ) * x ^ (6 / 4 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hi5 : IntervalIntegrable (fun x : ℝ ↦ (1 / 16 : ℝ) * x ^ (10 / 4 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  dsimp only [p]
  rw [intervalIntegral.integral_add ((((hi0.sub hi1).add hi2).add hi3).sub hi4) hi5,
    intervalIntegral.integral_sub (((hi0.sub hi1).add hi2).add hi3) hi4,
    intervalIntegral.integral_add ((hi0.sub hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.sub hi1) hi2,
    intervalIntegral.integral_sub hi0 hi1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_const_mul,
    integral_zero_one_rpow (by norm_num : (-1 : ℝ) < 1 / 4),
    integral_zero_one_rpow (by norm_num : (-1 : ℝ) < 2 / 4),
    integral_zero_one_rpow (by norm_num : (-1 : ℝ) < 5 / 4),
    integral_zero_one_rpow (by norm_num : (-1 : ℝ) < 6 / 4),
    integral_zero_one_rpow (by norm_num : (-1 : ℝ) < 10 / 4)]
  norm_num

private theorem measure_Ioi_eq_ofReal_survivalFn (F : RegularValueDist) (z : ℝ) :
    F.μ (Ioi z) = ENNReal.ofReal (F.survivalFn z) := by
  have hcompl : Ioi z = (Iic z)ᶜ := compl_Iic.symm
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    ← ProbabilityTheory.ofReal_cdf F.μ z, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (ProbabilityTheory.cdf_nonneg F.μ z)]
  rfl

private theorem ae_mem_prod_Ioo_betaQuarterTwo :
    ∀ᵐ θ ∂(betaQuarterTwo.μ.prod betaQuarterTwo.μ),
      θ.1 ∈ Ioo (0 : ℝ) 1 ∧ θ.2 ∈ Ioo (0 : ℝ) 1 := by
  have h0 : betaQuarterTwo.μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [← betaQuarterTwo_interiorInterval]
    exact betaQuarterTwo.measure_compl_interiorInterval
  have h1 : betaQuarterTwo.μ (Ioo (0 : ℝ) 1) = 1 := by
    have h := measure_add_measure_compl (μ := betaQuarterTwo.μ) (s := Ioo (0 : ℝ) 1)
      measurableSet_Ioo
    rw [h0, add_zero, measure_univ] at h
    exact h
  have hprod : (betaQuarterTwo.μ.prod betaQuarterTwo.μ) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, h1, mul_one]
  rw [ae_iff]
  change (betaQuarterTwo.μ.prod betaQuarterTwo.μ) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ = 0
  rw [measure_compl (measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _),
    measure_univ, hprod, tsub_self]

private theorem integral_primitive_min_betaQuarterTwo {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ioo (0 : ℝ) 1))
    (hψ_nn : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ ψ z)
    (hψ_int : ∀ m ∈ Ioo (0 : ℝ) 1, IntervalIntegrable ψ volume 0 m)
    (hψS_int : IntegrableOn (fun z ↦ ψ z * (betaQuarterTwo.survivalFn z) ^ 2)
      (Ioo (0 : ℝ) 1) volume) :
    Integrable (fun θ : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..min θ.1 θ.2, ψ z)
        (betaQuarterTwo.μ.prod betaQuarterTwo.μ) ∧
      (∫ θ : ℝ × ℝ, (∫ z in (0 : ℝ)..min θ.1 θ.2, ψ z)
          ∂(betaQuarterTwo.μ.prod betaQuarterTwo.μ)) =
        ∫ z in (0 : ℝ)..1, ψ z * (betaQuarterTwo.survivalFn z) ^ 2 := by
  let μ2 := betaQuarterTwo.μ.prod betaQuarterTwo.μ
  let m0 := volume.restrict (Ioo (0 : ℝ) 1)
  let cΨ : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise (fun m ↦ ∫ z in (0 : ℝ)..m, ψ z) (fun _ ↦ 0)
  have hcΨ_cont : ContinuousOn (fun m ↦ ∫ z in (0 : ℝ)..m, ψ z) (Ioo (0 : ℝ) 1) := by
    intro m hm
    set m₁ := (m + 1) / 2
    have hm_lt : m < m₁ := by dsimp [m₁]; linarith [hm.2]
    have hm₁ : m₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [m₁]; linarith [hm.1], by dsimp [m₁]; linarith [hm.2]⟩
    have hprim : ContinuousOn (fun w ↦ ∫ z in (0 : ℝ)..w, ψ z) (uIcc 0 m₁) :=
      intervalIntegral.continuousOn_primitive_interval' (hψ_int m₁ hm₁) left_mem_uIcc
    rw [uIcc_of_le hm₁.1.le] at hprim
    refine (hprim m ⟨hm.1.le, hm_lt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio m₁, isOpen_Iio, hm_lt, fun w hw ↦ ⟨hw.2.1.le, hw.1.le⟩⟩
  have hcΨ_meas : Measurable cΨ :=
    hcΨ_cont.measurable_piecewise continuousOn_const measurableSet_Ioo
  let cψ : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise ψ (fun _ ↦ 0)
  have hcψ_meas : Measurable cψ :=
    hψ_cont.measurable_piecewise continuousOn_const measurableSet_Ioo
  let K : (ℝ × ℝ) × ℝ → ℝ≥0∞ := {p | p.2 < p.1.1 ∧ p.2 < p.1.2}.indicator
    (fun p ↦ ENNReal.ofReal (cψ p.2))
  have hK_meas : Measurable K :=
    (ENNReal.measurable_ofReal.comp (hcψ_meas.comp measurable_snd)).indicator
      ((measurableSet_lt measurable_snd measurable_fst.fst).inter
        (measurableSet_lt measurable_snd measurable_fst.snd))
  have hslice_θ : ∀ θ : ℝ × ℝ, θ.1 ∈ Ioo (0 : ℝ) 1 → θ.2 ∈ Ioo (0 : ℝ) 1 →
      ENNReal.ofReal (∫ z in (0 : ℝ)..min θ.1 θ.2, ψ z) = ∫⁻ z, K (θ, z) ∂m0 := by
    intro θ h1 h2
    set m := min θ.1 θ.2
    have hm : m ∈ Ioo (0 : ℝ) 1 := ⟨lt_min h1.1 h2.1, (min_le_left _ _).trans_lt h1.2⟩
    have hint_m : IntegrableOn ψ (Ioo (0 : ℝ) m) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hm.1.le).mp (hψ_int m hm)
    have hnn_m : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) m)] ψ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hψ_nn z ⟨hz.1, hz.2.trans hm.2⟩
    rw [intervalIntegral.integral_of_le hm.1.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hint_m hnn_m]
    have hcongr : ∀ z ∈ Ioo (0 : ℝ) 1,
        K (θ, z) = (Iio m).indicator (fun z ↦ ENNReal.ofReal (ψ z)) z := by
      intro z hz
      have hlt_iff : (z < θ.1 ∧ z < θ.2) ↔ z < m := lt_min_iff.symm
      by_cases hzm : z < m
      · simp [K, hlt_iff.mpr hzm, hzm, cψ, piecewise_eq_of_mem _ _ _ hz]
      · simp [K, mt hlt_iff.mp hzm, hzm]
    have hinter : Iio m ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) m := by
      ext z; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hm.2⟩⟩
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hinter]
  have hslice_z : ∀ z ∈ Ioo (0 : ℝ) 1,
      ∫⁻ θ, K (θ, z) ∂μ2 = ENNReal.ofReal (ψ z * (betaQuarterTwo.survivalFn z) ^ 2) := by
    intro z hz
    have hind : (fun θ : ℝ × ℝ ↦ K (θ, z)) =
        (Ioi z ×ˢ Ioi z).indicator (fun _ ↦ ENNReal.ofReal (ψ z)) := by
      ext θ
      by_cases h : z < θ.1 ∧ z < θ.2
      · simp [K, h, mem_prod, cψ, piecewise_eq_of_mem _ _ _ hz]
      · simp [K, h, mem_prod]
    have hS_nn : 0 ≤ betaQuarterTwo.survivalFn z :=
      sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)
    rw [hind, lintegral_indicator_const (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.prod_prod, measure_Ioi_eq_ofReal_survivalFn, ← ENNReal.ofReal_mul hS_nn, ← sq,
      ← ENNReal.ofReal_mul (hψ_nn z hz)]
  have htonelli : ∫⁻ θ, ENNReal.ofReal (cΨ (min θ.1 θ.2)) ∂μ2 =
      ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (ψ z * (betaQuarterTwo.survivalFn z) ^ 2) := by
    have hae_θ : (fun θ : ℝ × ℝ ↦ ENNReal.ofReal (cΨ (min θ.1 θ.2))) =ᵐ[μ2]
        fun θ ↦ ∫⁻ z, K (θ, z) ∂m0 := by
      filter_upwards [ae_mem_prod_Ioo_betaQuarterTwo] with θ hθ
      have hm : min θ.1 θ.2 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_min hθ.1.1 hθ.2.1, (min_le_left _ _).trans_lt hθ.1.2⟩
      dsimp only [cΨ]
      rw [piecewise_eq_of_mem _ _ _ hm]
      exact hslice_θ θ hθ.1 hθ.2
    rw [lintegral_congr_ae hae_θ, ← lintegral_prod _ hK_meas.aemeasurable,
      lintegral_prod_symm _ hK_meas.aemeasurable]
    exact setLIntegral_congr_fun measurableSet_Ioo hslice_z
  have hnn_rhs : 0 ≤ᵐ[m0] fun z ↦ ψ z * (betaQuarterTwo.survivalFn z) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact mul_nonneg (hψ_nn z hz) (sq_nonneg _)
  have hcΨ_nn : ∀ θ : ℝ × ℝ, 0 ≤ cΨ (min θ.1 θ.2) := by
    intro θ
    by_cases hm : min θ.1 θ.2 ∈ Ioo (0 : ℝ) 1
    · dsimp only [cΨ]
      rw [piecewise_eq_of_mem _ _ _ hm, intervalIntegral.integral_of_le hm.1.le,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun z hz ↦ hψ_nn z ⟨hz.1, hz.2.trans hm.2⟩
    · simp [cΨ, piecewise_eq_of_notMem _ _ _ hm]
  have hcΨ_int : Integrable (fun θ : ℝ × ℝ ↦ cΨ (min θ.1 θ.2)) μ2 := by
    refine ⟨(hcΨ_meas.comp (measurable_fst.min measurable_snd)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have henorm : (fun θ : ℝ × ℝ ↦ ‖cΨ (min θ.1 θ.2)‖ₑ) =
        fun θ ↦ ENNReal.ofReal (cΨ (min θ.1 θ.2)) :=
      funext fun θ ↦ Real.enorm_eq_ofReal (hcΨ_nn θ)
    rw [henorm, htonelli, ← ofReal_integral_eq_lintegral_ofReal hψS_int hnn_rhs]
    exact ENNReal.ofReal_lt_top
  have hae_eq : (fun θ : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..min θ.1 θ.2, ψ z) =ᵐ[μ2]
      fun θ ↦ cΨ (min θ.1 θ.2) := by
    filter_upwards [ae_mem_prod_Ioo_betaQuarterTwo] with θ hθ
    have hm : min θ.1 θ.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min hθ.1.1 hθ.2.1, (min_le_left _ _).trans_lt hθ.1.2⟩
    exact (piecewise_eq_of_mem (Ioo (0 : ℝ) 1) (fun m ↦ ∫ z in (0 : ℝ)..m, ψ z)
      (fun _ ↦ 0) hm).symm
  refine ⟨hcΨ_int.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hofReal : ENNReal.ofReal (∫ θ, cΨ (min θ.1 θ.2) ∂μ2) =
      ENNReal.ofReal (∫ z in Ioo (0 : ℝ) 1, ψ z * (betaQuarterTwo.survivalFn z) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hcΨ_int (Eventually.of_forall hcΨ_nn), htonelli,
      ofReal_integral_eq_lintegral_ofReal hψS_int hnn_rhs]
  have htr := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal (integral_nonneg hcΨ_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hnn_rhs)] at htr

private theorem integrable_and_integral_min_betaQuarterTwo :
    Integrable (fun θ : ℝ × ℝ ↦ min θ.1 θ.2) (betaQuarterTwo.μ.prod betaQuarterTwo.μ) ∧
      (∫ θ : ℝ × ℝ, min θ.1 θ.2 ∂(betaQuarterTwo.μ.prod betaQuarterTwo.μ)) = 2 / 63 := by
  have hS_cont : Continuous fun z ↦ (betaQuarterTwo.survivalFn z) ^ 2 :=
    betaQuarterTwo.continuous_survivalFn.pow 2
  have hS_int : IntegrableOn (fun z ↦ (1 : ℝ) * (betaQuarterTwo.survivalFn z) ^ 2)
      (Ioo (0 : ℝ) 1) volume := by
    simpa [one_mul] using hS_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨hint, hval⟩ := integral_primitive_min_betaQuarterTwo continuousOn_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ intervalIntegrable_const) hS_int
  have hsimp : (fun θ : ℝ × ℝ ↦ ∫ _ in (0 : ℝ)..min θ.1 θ.2, (1 : ℝ)) =
      fun θ ↦ min θ.1 θ.2 := by
    ext θ; simp
  rw [hsimp] at hint hval
  refine ⟨hint, ?_⟩
  simpa [one_mul, integral_betaQuarterTwo_survivalFn_sq] using hval

private theorem integrable_and_integral_firstConcessionExposure_betaQuarterTwo :
    Integrable (firstConcessionExposure betaQuarterTwo) (betaQuarterTwo.μ.prod betaQuarterTwo.μ) ∧
      (∫ θ, firstConcessionExposure betaQuarterTwo θ ∂(betaQuarterTwo.μ.prod betaQuarterTwo.μ)) =
        1 / 63 := by
  let F₀ := betaQuarterTwo
  have hψ_cont : ContinuousOn (fun z ↦ z * F₀.hazardRate z) (Ioo (0 : ℝ) 1) := by
    rw [← betaQuarterTwo_interiorInterval]
    exact continuousOn_id.mul F₀.continuousOn_hazardRate
  have hψ_nn : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ z * F₀.hazardRate z := by
    intro z hz
    have hz' : z ∈ F₀.interiorInterval := by rwa [betaQuarterTwo_interiorInterval]
    exact mul_nonneg hz.1.le (F₀.hazardRate_pos hz').le
  have hψ_int : ∀ m ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun z ↦ z * F₀.hazardRate z) volume 0 m := by
    intro m hm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hm.1.le]
    have hm_lt : ENNReal.ofReal m < F₀.θMax :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hm.2
    have hSm_pos : 0 < F₀.survivalFn m := F₀.survivalFn_pos hm_lt
    have hf_int : IntegrableOn F₀.f (Ioo (0 : ℝ) m) volume :=
      (integrableOn_and_integral_betaQuarterTwoDensity ⟨hm.1.le, hm.2.le⟩).1
    refine (hf_int.const_mul (1 / F₀.survivalFn m)).mono'
      ((hψ_cont.mono (Ioo_subset_Ioo_right hm.2.le)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.trans hm.2⟩
    have hSz_ge : F₀.survivalFn m ≤ F₀.survivalFn z :=
      sub_le_sub_left (ProbabilityTheory.monotone_cdf F₀.μ hz.2.le) 1
    have hf_pos : 0 < F₀.f z := betaQuarterTwoDensity_pos hz_Ioo
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn z hz_Ioo)]
    calc z * F₀.hazardRate z = z * (F₀.f z / F₀.survivalFn z) := rfl
      _ ≤ 1 * (F₀.f z / F₀.survivalFn m) :=
          mul_le_mul hz_Ioo.2.le (div_le_div_of_nonneg_left hf_pos.le hSm_pos hSz_ge)
            (div_nonneg hf_pos.le (hSm_pos.le.trans hSz_ge)) zero_le_one
      _ = 1 / F₀.survivalFn m * F₀.f z := by ring
  have hzfS_eq : EqOn (fun z ↦ z * F₀.hazardRate z * (F₀.survivalFn z) ^ 2)
      (fun z ↦ z * F₀.f z * F₀.survivalFn z) (Ioo (0 : ℝ) 1) := by
    intro z hz
    have hz_lt : ENNReal.ofReal z < F₀.θMax :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz.2
    have hS_ne : F₀.survivalFn z ≠ 0 := (F₀.survivalFn_pos hz_lt).ne'
    dsimp only [RegularValueDist.hazardRate]
    field_simp [hS_ne]
  have hzfS_int : IntegrableOn (fun z ↦ z * F₀.f z * F₀.survivalFn z) (Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun z ↦ z * F₀.f z * F₀.survivalFn z) (Ioo (0 : ℝ) 1) :=
      ((continuousOn_id.mul betaQuarterTwoDensity_continuousOn).mul
        F₀.continuous_survivalFn.continuousOn)
    refine integrableOn_and_integral_mul_betaQuarterTwoDensity.1.mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hS_nn : 0 ≤ F₀.survivalFn z := sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)
    have hS_le : F₀.survivalFn z ≤ 1 :=
      sub_le_self _ (ProbabilityTheory.cdf_nonneg _ _)
    have hzf_nn : 0 ≤ z * F₀.f z := mul_nonneg hz.1.le (betaQuarterTwoDensity_pos hz).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hzf_nn hS_nn)]
    exact mul_le_of_le_one_right hzf_nn hS_le
  have hψS_int : IntegrableOn (fun z ↦ z * F₀.hazardRate z * (F₀.survivalFn z) ^ 2)
      (Ioo (0 : ℝ) 1) volume :=
    hzfS_int.congr_fun hzfS_eq.symm measurableSet_Ioo
  obtain ⟨hint, hval⟩ := integral_primitive_min_betaQuarterTwo hψ_cont hψ_nn hψ_int hψS_int
  refine ⟨hint, ?_⟩
  change ∫ θ : ℝ × ℝ, (∫ z in (0 : ℝ)..min θ.1 θ.2, z * F₀.hazardRate z) ∂(F₀.μ.prod F₀.μ) = 1 / 63
  rw [hval, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hzfS_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hu_cont : ContinuousOn (fun z : ℝ ↦ z) [[0, 1]] := continuousOn_id
  have hv_cont : ContinuousOn (fun z : ℝ ↦ (F₀.survivalFn z) ^ 2) [[0, 1]] :=
    (F₀.continuous_survivalFn.pow 2).continuousOn
  have hu_deriv : ∀ z ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt (fun w : ℝ ↦ w) 1 z :=
    fun z _ ↦ hasDerivAt_id z
  have hv_deriv : ∀ z ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun w : ℝ ↦ (F₀.survivalFn w) ^ 2) (-2 * F₀.f z * F₀.survivalFn z) z := by
    intro z hz
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hz
    have hz' : z ∈ F₀.interiorInterval := by rwa [betaQuarterTwo_interiorInterval]
    have hdS : HasDerivAt F₀.survivalFn (-F₀.f z) z := (F₀.hasDerivAt_cdfFn hz').const_sub 1
    exact (hdS.pow 2).congr_deriv (by ring)
  have hv'_int : IntervalIntegrable (fun z ↦ -2 * F₀.f z * F₀.survivalFn z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hcont : ContinuousOn (fun z ↦ -2 * F₀.f z * F₀.survivalFn z) (Ioo (0 : ℝ) 1) :=
      ((continuousOn_const.mul betaQuarterTwoDensity_continuousOn).mul
        F₀.continuous_survivalFn.continuousOn)
    refine ((integrableOn_and_integral_betaQuarterTwoDensity ⟨zero_le_one, le_rfl⟩).1.const_mul
      2).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hS_nn : 0 ≤ F₀.survivalFn z := sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)
    have hS_le : F₀.survivalFn z ≤ 1 := sub_le_self _ (ProbabilityTheory.cdf_nonneg _ _)
    have hf_nn : 0 ≤ F₀.f z := (betaQuarterTwoDensity_pos hz).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
      neg_neg, abs_of_nonneg hf_nn, abs_of_nonneg hS_nn]
    change 2 * F₀.f z * F₀.survivalFn z ≤ 2 * F₀.f z
    nlinarith
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hu_cont hv_cont
    hu_deriv hv_deriv intervalIntegrable_const hv'_int
  have hS1 : F₀.survivalFn 1 = 0 := by
    rw [betaQuarterTwo_survivalFn_eq ⟨zero_le_one, le_rfl⟩]; norm_num
  simp only [one_mul, hS1, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero] at hibp
  have hterm1 : IntervalIntegrable (fun z ↦ (F₀.survivalFn z) ^ 2) volume 0 1 :=
    (F₀.continuous_survivalFn.pow 2).intervalIntegrable 0 1
  have hterm2 : IntervalIntegrable (fun z ↦ z * F₀.f z * F₀.survivalFn z) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hzfS_int
  have hrew : (fun z ↦ (F₀.survivalFn z) ^ 2 + z * (-2 * F₀.f z * F₀.survivalFn z)) =
      fun z ↦ (F₀.survivalFn z) ^ 2 - 2 * (z * F₀.f z * F₀.survivalFn z) := by
    ext z; ring
  rw [hrew, intervalIntegral.integral_sub hterm1 (hterm2.const_mul 2),
    intervalIntegral.integral_const_mul, integral_betaQuarterTwo_survivalFn_sq] at hibp
  linarith

private theorem monotone_selectedExtendedStrategy (G : EscalationTech) (F : RegularValueDist) :
    Monotone (selectedExtendedStrategy G F) := by
  have hmono_τ := (propSelectedSymmetricEquilibrium F G).2.2.2.1
  intro x y hxy
  dsimp only [selectedExtendedStrategy, toExtendedStrategy]
  by_cases hx1 : x < F.θMin
  · simp [hx1]
  · have hy1 : ¬ y < F.θMin := not_lt.mpr ((not_lt.mp hx1).trans hxy)
    rw [if_neg hx1, if_neg hy1]
    by_cases hy2 : ENNReal.ofReal y < F.θMax
    · have hx2 : ENNReal.ofReal x < F.θMax := (ENNReal.ofReal_le_ofReal hxy).trans_lt hy2
      rw [if_pos hx2, if_pos hy2]
      exact ENNReal.ofReal_le_ofReal
        (hmono_τ.monotoneOn ⟨not_lt.mp hx1, hx2⟩ ⟨not_lt.mp hy1, hy2⟩ hxy)
    · rw [if_neg hy2]; exact le_top

private theorem two_mul_exAnteUtility_betaQuarterTwo_ge (G : EscalationTech) :
    15 / 7 ≤ 2 * exAnteUtility G betaQuarterTwo := by
  let F₀ := betaQuarterTwo
  let τ := selectedPhysicalStrategy G F₀
  let σ := selectedExtendedStrategy G F₀
  have hprop1 := propSelectedSymmetricEquilibrium F₀ G
  have hτ_mono : StrictMonoOn τ F₀.halfOpenSupport := hprop1.2.2.2.1
  have hτ_ident := hprop1.2.2.2.2.2.1
  have hσ_meas : Measurable σ := (monotone_selectedExtendedStrategy G F₀).measurable
  have hfub : exAnteUtility G F₀ =
      ∫ θ : ℝ × ℝ, actionPayoff G θ.1 (σ θ.1) (σ θ.2) ∂(F₀.μ.prod F₀.μ) :=
    strategyExAnteUtility_eq_integral_actionPayoff G F₀.μ F₀.μ F₀.integrable_id hσ_meas hσ_meas
  let A : ℝ × ℝ → ℝ := fun θ ↦ actionPayoff G θ.1 (σ θ.1) (σ θ.2)
  have hA_meas : Measurable A := by
    have ha₁ : Measurable fun θ : ℝ × ℝ ↦ σ θ.1 := hσ_meas.comp measurable_fst
    have ha₂ : Measurable fun θ : ℝ × ℝ ↦ σ θ.2 := hσ_meas.comp measurable_snd
    have hs₁ : Measurable fun θ : ℝ × ℝ ↦ G.extSurvivalFn (σ θ.1) :=
      G.continuous_extSurvivalFn.measurable.comp ha₁
    have hs₂ : Measurable fun θ : ℝ × ℝ ↦ G.extSurvivalFn (σ θ.2) :=
      G.continuous_extSurvivalFn.measurable.comp ha₂
    have heqA : A = fun θ ↦ if σ θ.1 < σ θ.2 then G.extSurvivalFn (σ θ.1)
        else if σ θ.2 < σ θ.1 then (1 + θ.1) * G.extSurvivalFn (σ θ.2)
        else (1 + θ.1 / 2) * G.extSurvivalFn (σ θ.1) := by
      ext θ
      rcases lt_trichotomy (σ θ.1) (σ θ.2) with hlt | heq | hgt
      · simp [A, hlt, actionPayoff_of_lt G θ.1 hlt]
      · simp [A, heq, actionPayoff_self]
      · simp [A, not_lt.mpr hgt.le, hgt, actionPayoff_of_gt G θ.1 hgt]
    rw [heqA]
    exact Measurable.ite (measurableSet_lt ha₁ ha₂) hs₁
      (Measurable.ite (measurableSet_lt ha₂ ha₁)
        ((measurable_const.add measurable_fst).mul hs₂)
        ((measurable_const.add (measurable_fst.div_const 2)).mul hs₁))
  have hA_int : Integrable A (F₀.μ.prod F₀.μ) := by
    have hdom : Integrable (fun θ : ℝ × ℝ ↦ 1 + ‖θ.1‖) (F₀.μ.prod F₀.μ) :=
      (integrable_const (1 : ℝ)).add (F₀.integrable_id.comp_fst F₀.μ).norm
    refine hdom.mono' hA_meas.aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
    have hs_nn : ∀ a, 0 ≤ G.extSurvivalFn a := G.extSurvivalFn_nonneg
    have hs_le : ∀ a, G.extSurvivalFn a ≤ 1 := G.extSurvivalFn_le_one
    rcases lt_trichotomy (σ θ.1) (σ θ.2) with hlt | heq | hgt
    · dsimp only [A]
      rw [actionPayoff_of_lt G θ.1 hlt, Real.norm_of_nonneg (hs_nn _)]
      linarith [hs_le (σ θ.1), norm_nonneg θ.1]
    · dsimp only [A]
      rw [heq, actionPayoff_self, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nn _)]
      have h1 : |1 + θ.1 / 2| ≤ 1 + ‖θ.1‖ := by
        have := norm_add_le (1 : ℝ) (θ.1 / 2)
        rw [Real.norm_eq_abs, norm_one, norm_div, Real.norm_ofNat] at this
        linarith [norm_nonneg θ.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hs_le _)).trans h1
    · dsimp only [A]
      rw [actionPayoff_of_gt G θ.1 hgt, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nn _)]
      have h1 : |1 + θ.1| ≤ 1 + ‖θ.1‖ := by
        simpa [Real.norm_eq_abs] using norm_add_le (1 : ℝ) θ.1
      exact (mul_le_of_le_one_right (abs_nonneg _) (hs_le _)).trans h1
  have hswap_int : Integrable (fun θ : ℝ × ℝ ↦ A (Prod.swap θ)) (F₀.μ.prod F₀.μ) := by
    have hmap : Measure.map Prod.swap (F₀.μ.prod F₀.μ) = F₀.μ.prod F₀.μ := Measure.prod_swap
    exact (integrable_map_measure (by rw [hmap]; exact hA_meas.aestronglyMeasurable)
      measurable_swap.aemeasurable).mp (by rwa [hmap])
  have hswap_eq : ∫ θ, A (Prod.swap θ) ∂(F₀.μ.prod F₀.μ) = ∫ θ, A θ ∂(F₀.μ.prod F₀.μ) := by
    conv_rhs => rw [← @Measure.prod_swap _ _ _ _ F₀.μ F₀.μ]
    exact (integral_map measurable_swap.aemeasurable
      (by rw [Measure.prod_swap]; exact hA_meas.aestronglyMeasurable)).symm
  have hsum_eq : 2 * exAnteUtility G F₀ =
      ∫ θ, (A θ + A (Prod.swap θ)) ∂(F₀.μ.prod F₀.μ) := by
    rw [integral_add hA_int hswap_int, hswap_eq, hfub, two_mul]
  have _ := F₀.nullSingletonClass
  have hae_ne : ∀ᵐ θ : ℝ × ℝ ∂(F₀.μ.prod F₀.μ), θ.1 ≠ θ.2 := by
    rw [ae_iff]
    simp only [Classical.not_not]
    change (F₀.μ.prod F₀.μ) {θ : ℝ × ℝ | θ.1 = θ.2} = 0
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp
  have hi1 : Integrable (fun θ : ℝ × ℝ ↦ θ.1) (F₀.μ.prod F₀.μ) :=
    F₀.integrable_id.comp_fst F₀.μ
  have hi2 : Integrable (fun θ : ℝ × ℝ ↦ θ.2) (F₀.μ.prod F₀.μ) :=
    F₀.integrable_id.comp_snd F₀.μ
  have himin := integrable_and_integral_min_betaQuarterTwo.1
  have hiZ := integrable_and_integral_firstConcessionExposure_betaQuarterTwo.1
  let L : ℝ × ℝ → ℝ := fun θ ↦
    2 + θ.1 + θ.2 - min θ.1 θ.2 - 3 * firstConcessionExposure F₀ θ
  have hL_int : Integrable L (F₀.μ.prod F₀.μ) :=
    Integrable.sub (Integrable.sub (Integrable.add (Integrable.add (integrable_const (2 : ℝ)) hi1)
      hi2) himin) (hiZ.const_mul 3)
  have hL_le : L ≤ᵐ[F₀.μ.prod F₀.μ] fun θ ↦ A θ + A (Prod.swap θ) := by
    filter_upwards [ae_mem_prod_Ioo_betaQuarterTwo, hae_ne] with θ hθ hne
    have h1_ho : θ.1 ∈ F₀.halfOpenSupport := by
      rw [betaQuarterTwo_halfOpenSupport]; exact ⟨hθ.1.1.le, hθ.1.2⟩
    have h2_ho : θ.2 ∈ F₀.halfOpenSupport := by
      rw [betaQuarterTwo_halfOpenSupport]; exact ⟨hθ.2.1.le, hθ.2.2⟩
    have hσ_val : ∀ x (hx : x ∈ F₀.halfOpenSupport),
        σ x = ENNReal.ofReal (τ x) ∧
          G.extSurvivalFn (σ x) = Real.exp (-plannedExposure F₀ x) := by
      intro x hx
      have h1 : σ x = ENNReal.ofReal (τ x) := by
        dsimp only [σ, selectedExtendedStrategy, toExtendedStrategy]
        rw [if_neg (not_lt.mpr hx.1), if_pos hx.2]
      refine ⟨h1, ?_⟩
      rw [h1, EscalationTech.extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (hτ_ident x hx).1.1, (hτ_ident x hx).2.2]
    have hsum_pt : A θ + A (Prod.swap θ) =
        (2 + max θ.1 θ.2) * Real.exp (-firstConcessionExposure F₀ θ) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hσ_lt : σ θ.1 < σ θ.2 := by
          rw [(hσ_val θ.1 h1_ho).1, (hσ_val θ.2 h2_ho).1]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hτ_ident θ.1 h1_ho).1.1).mpr
            (hτ_mono h1_ho h2_ho hlt)
        dsimp only [A, Prod.swap, firstConcessionExposure]
        rw [actionPayoff_of_lt G θ.1 hσ_lt, actionPayoff_of_gt G θ.2 hσ_lt,
          (hσ_val θ.1 h1_ho).2, min_eq_left hlt.le, max_eq_right hlt.le]
        ring
      · have hσ_gt : σ θ.2 < σ θ.1 := by
          rw [(hσ_val θ.1 h1_ho).1, (hσ_val θ.2 h2_ho).1]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hτ_ident θ.2 h2_ho).1.1).mpr
            (hτ_mono h2_ho h1_ho hgt)
        dsimp only [A, Prod.swap, firstConcessionExposure]
        rw [actionPayoff_of_gt G θ.1 hσ_gt, actionPayoff_of_lt G θ.2 hσ_gt,
          (hσ_val θ.2 h2_ho).2, min_eq_right hgt.le, max_eq_left hgt.le]
        ring
    rw [hsum_pt]
    set m := min θ.1 θ.2
    set M := max θ.1 θ.2
    set Z := firstConcessionExposure F₀ θ
    have hm_Ioo : m ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hθ.1.1 hθ.2.1, (min_le_left _ _).trans_lt hθ.1.2⟩
    have hM_pos : 0 ≤ M := hθ.1.1.le.trans (le_max_left _ _)
    have hM_le : M ≤ 1 := max_le hθ.1.2.le hθ.2.2.le
    have hZ_nn : 0 ≤ Z := by
      dsimp only [Z, firstConcessionExposure, plannedExposure]
      change 0 ≤ ∫ z in (0 : ℝ)..m, z * F₀.hazardRate z
      rw [intervalIntegral.integral_of_le hm_Ioo.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun z hz ↦ ?_
      have hz' : z ∈ F₀.interiorInterval := by
        rw [betaQuarterTwo_interiorInterval]; exact ⟨hz.1, hz.2.trans hm_Ioo.2⟩
      exact mul_nonneg hz.1.le (F₀.hazardRate_pos hz').le
    have hexp : 1 - Z ≤ Real.exp (-Z) := by linarith [Real.add_one_le_exp (-Z)]
    have hmax_min : M + m = θ.1 + θ.2 := max_add_min θ.1 θ.2
    have hprod_ge : 2 + M - 3 * Z ≤ (2 + M) * (1 - Z) := by nlinarith
    have hprod_exp : (2 + M) * (1 - Z) ≤ (2 + M) * Real.exp (-Z) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    dsimp only [L]
    linarith
  have hint_le := integral_mono_ae hL_int (hA_int.add hswap_int) hL_le
  dsimp only [Pi.add_apply] at hint_le
  rw [← hsum_eq] at hint_le
  have hv1 : ∫ θ : ℝ × ℝ, θ.1 ∂(F₀.μ.prod F₀.μ) = F₀.mean := by
    rw [integral_prod _ hi1]; simp [RegularValueDist.mean]
  have hv2 : ∫ θ : ℝ × ℝ, θ.2 ∂(F₀.μ.prod F₀.μ) = F₀.mean := by
    rw [integral_prod_symm _ hi2]; simp [RegularValueDist.mean]
  have hL_val : ∫ θ, L θ ∂(F₀.μ.prod F₀.μ) = 15 / 7 := by
    have hstep1 := integral_sub (μ := F₀.μ.prod F₀.μ)
      (f := fun θ : ℝ × ℝ ↦ 2 + θ.1 + θ.2 - min θ.1 θ.2)
      (g := fun θ : ℝ × ℝ ↦ 3 * firstConcessionExposure F₀ θ)
      (Integrable.sub (Integrable.add (Integrable.add (integrable_const (2 : ℝ)) hi1) hi2) himin)
      (hiZ.const_mul 3)
    have hstep2 := integral_sub (μ := F₀.μ.prod F₀.μ)
      (f := fun θ : ℝ × ℝ ↦ 2 + θ.1 + θ.2) (g := fun θ : ℝ × ℝ ↦ min θ.1 θ.2)
      (Integrable.add (Integrable.add (integrable_const (2 : ℝ)) hi1) hi2) himin
    have hstep3 := integral_add (μ := F₀.μ.prod F₀.μ)
      (f := fun θ : ℝ × ℝ ↦ 2 + θ.1) (g := fun θ : ℝ × ℝ ↦ θ.2)
      (Integrable.add (integrable_const (2 : ℝ)) hi1) hi2
    have hstep4 := integral_add (μ := F₀.μ.prod F₀.μ)
      (f := fun _ : ℝ × ℝ ↦ (2 : ℝ)) (g := fun θ : ℝ × ℝ ↦ θ.1)
      (integrable_const (2 : ℝ)) hi1
    dsimp only [L]
    rw [hstep1, hstep2, hstep3, hstep4, integral_const_mul, integral_const, probReal_univ,
      one_smul, hv1, hv2, betaQuarterTwo_mean, integrable_and_integral_min_betaQuarterTwo.2,
      integrable_and_integral_firstConcessionExposure_betaQuarterTwo.2]
    norm_num
  linarith

/-! ## 3. Multiplicative Spread Distribution $F_1 = \mathcal L(X Y)$ on $[0, 3 / 2]$ -/

private def spreadAntideriv (t : ℝ) : ℝ :=
  -(4 / 3 : ℝ) * t ^ (-(3 / 4 : ℝ)) - 4 * t ^ (1 / 4 : ℝ)

private theorem hasDerivAt_spreadAntideriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt spreadAntideriv (t ^ (-(7 / 4 : ℝ)) * (1 - t)) t := by
  have hd1 := (Real.hasDerivAt_rpow_const (x := t) (p := -(3 / 4 : ℝ))
    (Or.inl ht.ne')).const_mul (-(4 / 3 : ℝ))
  have hd2 := (Real.hasDerivAt_rpow_const (x := t) (p := (1 / 4 : ℝ))
    (Or.inl ht.ne')).const_mul (4 : ℝ)
  refine (hd1.sub hd2).congr_deriv ?_
  have hmul : t ^ (-(7 / 4 : ℝ)) * t = t ^ (-(3 / 4 : ℝ)) := by
    rw [rpow_mul_self_of_pos ht]; norm_num
  have hsub1 : (-(3 / 4 : ℝ)) - 1 = -(7 / 4 : ℝ) := by norm_num
  have hsub2 : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
  rw [hsub1, hsub2]
  linear_combination hmul

private theorem continuousOn_spreadAntideriv : ContinuousOn spreadAntideriv (Ioi (0 : ℝ)) := by
  intro t ht
  exact (hasDerivAt_spreadAntideriv ht).continuousAt.continuousWithinAt

private def spreadDensity (z : ℝ) : ℝ :=
  if z ∈ Ioo (0 : ℝ) (3 / 2) then
    (5 / 16 : ℝ) * (spreadAntideriv (min (2 * z) 1) - spreadAntideriv (2 * z / 3))
  else 0

private theorem betaQuarterTwoDensity_div_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaQuarterTwoDensity x / x = (5 / 16 : ℝ) * (x ^ (-(7 / 4 : ℝ)) * (1 - x)) := by
  rw [betaQuarterTwoDensity, if_pos hx]
  have hpow : x ^ (-(7 / 4 : ℝ)) * x = x ^ (-(3 / 4 : ℝ)) := by
    rw [rpow_mul_self_of_pos hx.1]; norm_num
  rw [← hpow]
  field_simp [hx.1.ne']

private theorem spreadDensity_eq_integral {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (3 / 2)) :
    spreadDensity z = ∫ x in (2 * z / 3)..(min (2 * z) 1), betaQuarterTwoDensity x / x ∧
      0 < spreadDensity z ∧
      ENNReal.ofReal (spreadDensity z) =
        ∫⁻ x in Ioo (2 * z / 3) (min (2 * z) 1),
          ENNReal.ofReal (betaQuarterTwoDensity x / x) := by
  set a := 2 * z / 3
  set b := min (2 * z) 1
  have ha_pos : 0 < a := by dsimp [a]; linarith [hz.1]
  have hab : a < b := lt_min (by dsimp [a]; linarith [hz.1]) (by dsimp [a]; linarith [hz.2])
  have hb_le : b ≤ 1 := min_le_right _ _
  let g : ℝ → ℝ := fun x ↦ (5 / 16 : ℝ) * (x ^ (-(7 / 4 : ℝ)) * (1 - x))
  have hg_cont : ContinuousOn g (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    refine continuousOn_const.mul (ContinuousOn.mul ?_ (continuousOn_const.sub continuousOn_id))
    intro x hx
    exact (Real.continuousAt_rpow_const x _ (Or.inl (ha_pos.trans_le hx.1).ne')).continuousWithinAt
  have hg_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun w ↦ (5 / 16 : ℝ) * spreadAntideriv w) (g x) x := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    exact (hasDerivAt_spreadAntideriv (ha_pos.trans_le hx.1)).const_mul (5 / 16 : ℝ)
  have hftc : ∫ x in a..b, g x = spreadDensity z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable,
      spreadDensity, if_pos hz]
    ring
  have hsub_Ioo : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨ha_pos.trans hx.1, hx.2.trans_le hb_le⟩
  have hcongr_Ioo : EqOn (fun x ↦ betaQuarterTwoDensity x / x) g (Ioo a b) :=
    fun x hx ↦ betaQuarterTwoDensity_div_eq (hsub_Ioo hx)
  have hint_eq : ∫ x in a..b, betaQuarterTwoDensity x / x = ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr_Ioo
  have hpos_g : 0 < ∫ x in a..b, g x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hg_cont.intervalIntegrable ?_ hab
    intro x hx
    rw [← hcongr_Ioo hx]
    exact div_pos (betaQuarterTwoDensity_pos (hsub_Ioo hx)) (hsub_Ioo hx).1
  have hint_f : IntegrableOn (fun x ↦ betaQuarterTwoDensity x / x) (Ioo a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      hg_cont.intervalIntegrable).congr_fun hcongr_Ioo.symm measurableSet_Ioo
  have hnn_f : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun x ↦ betaQuarterTwoDensity x / x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonneg (betaQuarterTwoDensity_pos (hsub_Ioo hx)).le (hsub_Ioo hx).1.le
  refine ⟨hftc.symm.trans hint_eq.symm, hftc ▸ hpos_g, ?_⟩
  rw [← hftc, ← hint_eq, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint_f hnn_f]

private theorem spreadDensity_continuousOn :
    ContinuousOn spreadDensity (Ioo (0 : ℝ) (3 / 2)) := by
  refine ContinuousOn.congr ?_ (fun z hz ↦ if_pos hz)
  have hc1 : ContinuousOn (fun z : ℝ ↦ spreadAntideriv (min (2 * z) 1)) (Ioo 0 (3 / 2)) :=
    continuousOn_spreadAntideriv.comp ((continuous_const.mul continuous_id).min
      continuous_const).continuousOn
      (fun z hz ↦ mem_Ioi.mpr (lt_min (by linarith [hz.1]) zero_lt_one))
  have hc2 : ContinuousOn (fun z : ℝ ↦ spreadAntideriv (2 * z / 3)) (Ioo 0 (3 / 2)) :=
    continuousOn_spreadAntideriv.comp
      ((continuous_const.mul continuous_id).div_const 3).continuousOn
      (fun z hz ↦ mem_Ioi.mpr (by linarith [hz.1]))
  exact continuousOn_const.mul (hc1.sub hc2)

private theorem lintegral_spreadDensity_eq {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ z in Ioo (0 : ℝ) (3 / 2), h z * ENNReal.ofReal (spreadDensity z)) =
      ∫⁻ x in Ioo (0 : ℝ) 1,
        (∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), h (x * y)) *
          ENNReal.ofReal (betaQuarterTwoDensity x) := by
  let mx := volume.restrict (Ioo (0 : ℝ) 1)
  let mz := volume.restrict (Ioo (0 : ℝ) (3 / 2))
  have hf₀_meas : Measurable betaQuarterTwoDensity :=
    Measurable.ite measurableSet_Ioo
      ((measurable_const.mul (measurable_id.pow_const _)).mul (measurable_const.sub measurable_id))
      measurable_const
  let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.1 / 2 < p.2 ∧ p.2 < 3 * p.1 / 2}.indicator
    (fun p ↦ h p.2 * ENNReal.ofReal (betaQuarterTwoDensity p.1 / p.1))
  have hK_meas : Measurable K := by
    refine ((hh.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp
        ((hf₀_meas.comp measurable_fst).div measurable_fst))).indicator ?_
    exact (measurableSet_lt (measurable_fst.div_const 2) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_const.mul measurable_fst).div_const 2))
  have hslice_x : ∀ x ∈ Ioo (0 : ℝ) 1,
      ∫⁻ z, K (x, z) ∂mz =
        (∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), h (x * y)) *
          ENNReal.ofReal (betaQuarterTwoDensity x) := by
    intro x hx
    let g : ℝ → ℝ≥0∞ := (Ioo (x / 2) (3 * x / 2)).indicator h
    have hg_meas : Measurable g := hh.indicator measurableSet_Ioo
    have hind_y : (Ioo (1 / 2 : ℝ) (3 / 2)).indicator (fun y ↦ h (x * y)) = fun y ↦ g (x * y) := by
      ext y
      have hmem_iff : y ∈ Ioo (1 / 2 : ℝ) (3 / 2) ↔ x * y ∈ Ioo (x / 2) (3 * x / 2) := by
        simp only [mem_Ioo]
        exact ⟨fun hy ↦ ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.1, hy.2]⟩,
          fun hy ↦ ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.1, hy.2]⟩⟩
      by_cases hy : y ∈ Ioo (1 / 2 : ℝ) (3 / 2)
      · dsimp only [g]
        rw [indicator_of_mem hy, indicator_of_mem (hmem_iff.mp hy)]
      · dsimp only [g]
        rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem_iff.mpr hy)]
    have hscale : ∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), h (x * y) =
        ENNReal.ofReal x⁻¹ * ∫⁻ z in Ioo (x / 2) (3 * x / 2), h z := by
      calc ∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), h (x * y)
          = ∫⁻ y, (Ioo (1 / 2 : ℝ) (3 / 2)).indicator (fun y ↦ h (x * y)) y :=
              (lintegral_indicator measurableSet_Ioo _).symm
        _ = ∫⁻ y, g (x * y) := by rw [hind_y]
        _ = ∫⁻ z, g z ∂(Measure.map (x * ·) volume) :=
              (lintegral_map hg_meas (measurable_const_mul x)).symm
        _ = ENNReal.ofReal x⁻¹ * ∫⁻ z, g z := by
              rw [Real.map_volume_mul_left hx.1.ne', lintegral_smul_measure, smul_eq_mul,
                abs_of_pos (inv_pos.mpr hx.1)]
        _ = ENNReal.ofReal x⁻¹ * ∫⁻ z in Ioo (x / 2) (3 * x / 2), h z := by
              rw [lintegral_indicator measurableSet_Ioo]
    have hsub_z : Ioo (x / 2) (3 * x / 2) ⊆ Ioo (0 : ℝ) (3 / 2) := fun z hz ↦
      ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩
    have hind_z : (fun z ↦ K (x, z)) =
        (Ioo (x / 2) (3 * x / 2)).indicator
          (fun z ↦ h z * ENNReal.ofReal (betaQuarterTwoDensity x / x)) := by
      ext z
      by_cases hz : z ∈ Ioo (x / 2) (3 * x / 2)
      · have hz' : (x, z) ∈ {p : ℝ × ℝ | p.1 / 2 < p.2 ∧ p.2 < 3 * p.1 / 2} := hz
        dsimp only [K]
        rw [indicator_of_mem hz', indicator_of_mem hz]
      · have hz' : (x, z) ∉ {p : ℝ × ℝ | p.1 / 2 < p.2 ∧ p.2 < 3 * p.1 / 2} := hz
        dsimp only [K]
        rw [indicator_of_notMem hz', indicator_of_notMem hz]
    have hmul_c : ENNReal.ofReal x⁻¹ * ENNReal.ofReal (betaQuarterTwoDensity x) =
        ENNReal.ofReal (betaQuarterTwoDensity x / x) := by
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hx.1).le, inv_mul_eq_div]
    rw [hind_z, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub_z,
      lintegral_mul_const _ hh, hscale, mul_comm (ENNReal.ofReal x⁻¹), mul_assoc, hmul_c]
  have hslice_z : ∀ z ∈ Ioo (0 : ℝ) (3 / 2),
      ∫⁻ x, K (x, z) ∂mx = h z * ENNReal.ofReal (spreadDensity z) := by
    intro z hz
    have hsub_x : Ioo (2 * z / 3) (min (2 * z) 1) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [hz.1, hx.1], hx.2.trans_le (min_le_right _ _)⟩
    have hcongr_x : ∀ x ∈ Ioo (0 : ℝ) 1,
        K (x, z) = (Ioo (2 * z / 3) (min (2 * z) 1)).indicator
          (fun x ↦ h z * ENNReal.ofReal (betaQuarterTwoDensity x / x)) x := by
      intro x hx
      have hiff : (x / 2 < z ∧ z < 3 * x / 2) ↔ x ∈ Ioo (2 * z / 3) (min (2 * z) 1) := by
        simp only [mem_Ioo, lt_min_iff]
        exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1], hx.2⟩,
          fun h ↦ ⟨by linarith [h.2.1], by linarith [h.1]⟩⟩
      by_cases hm : x ∈ Ioo (2 * z / 3) (min (2 * z) 1)
      · simp [K, hiff.mpr hm, hm]
      · simp [K, mt hiff.mp hm, hm]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_x,
      lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left hsub_x,
      lintegral_const_mul (h z)
        (f := fun a ↦ ENNReal.ofReal (betaQuarterTwoDensity a / a))
        (ENNReal.measurable_ofReal.comp (hf₀_meas.div measurable_id')),
      (spreadDensity_eq_integral hz).2.2]
  calc (∫⁻ z in Ioo (0 : ℝ) (3 / 2), h z * ENNReal.ofReal (spreadDensity z))
      = ∫⁻ z, (∫⁻ x, K (x, z) ∂mx) ∂mz :=
          (setLIntegral_congr_fun measurableSet_Ioo hslice_z).symm
    _ = ∫⁻ p, K p ∂(mx.prod mz) := (lintegral_prod_symm K hK_meas.aemeasurable).symm
    _ = ∫⁻ x, (∫⁻ z, K (x, z) ∂mz) ∂mx := lintegral_prod K hK_meas.aemeasurable
    _ = ∫⁻ x in Ioo (0 : ℝ) 1,
          (∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), h (x * y)) *
            ENNReal.ofReal (betaQuarterTwoDensity x) :=
          setLIntegral_congr_fun measurableSet_Ioo hslice_x

private theorem set_Ioo_zero_threeHalves_eq :
    {z : ℝ | (0 : ℝ) < z ∧ ENNReal.ofReal z < ENNReal.ofReal (3 / 2)} =
      Ioo (0 : ℝ) (3 / 2) := by
  ext z
  simp only [mem_ofPred_eq, mem_Ioo]
  have hpos : (0 : ℝ) < 3 / 2 := by norm_num
  exact ⟨fun ⟨hz0, hz1⟩ ↦ ⟨hz0, (ENNReal.ofReal_lt_ofReal_iff hpos).mp hz1⟩,
    fun ⟨hz0, hz1⟩ ↦ ⟨hz0, (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hz1⟩⟩

private theorem lintegral_mul_unif_threeHalves {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal |x * y| = ENNReal.ofReal x := by
  have hcongr : ∀ y ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      ENNReal.ofReal |x * y| = ENNReal.ofReal (x * y) := by
    intro y hy
    rw [abs_of_nonneg (mul_nonneg hx (by linarith [hy.1]))]
  have hint : IntegrableOn (fun y : ℝ ↦ x * y) (Ioo (1 / 2 : ℝ) (3 / 2)) volume :=
    ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) (3 / 2))] fun y : ℝ ↦ x * y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact mul_nonneg hx (by linarith [hy.1])
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2),
    intervalIntegral.integral_const_mul]
  have hy_int : ∫ y in (1 / 2 : ℝ)..(3 / 2), y = 1 := by
    have hpow := integral_pow (a := (1 / 2 : ℝ)) (b := (3 / 2 : ℝ)) 1
    simpa using hpow.trans (by norm_num)
  rw [hy_int, mul_one]

private def spreadDist : RegularValueDist where
  μ := (volume.restrict
    {z : ℝ | (0 : ℝ) < z ∧ ENNReal.ofReal z < ENNReal.ofReal (3 / 2)}).withDensity
      (fun z ↦ ENNReal.ofReal (spreadDensity z))
  θMin := 0
  θMax := ENNReal.ofReal (3 / 2)
  f := spreadDensity
  isProb := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      set_Ioo_zero_threeHalves_eq]
    have h1 := lintegral_spreadDensity_eq (h := fun _ ↦ 1) measurable_const
    simp only [one_mul, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioo] at h1
    rw [h1]
    have hvol : ENNReal.ofReal ((3 / 2 : ℝ) - 1 / 2) = 1 := by norm_num
    simp only [hvol, one_mul]
    have hm := betaQuarterTwo.isProb.measure_univ
    rw [betaQuarterTwo.μ_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hm
    dsimp only [betaQuarterTwo] at hm
    rwa [set_Ioo_zero_one_eq] at hm
  θMin_nonneg := le_rfl
  θMin_lt_θMax := by simp
  integrable_id := by
    rw [set_Ioo_zero_threeHalves_eq]
    have hf_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (spreadDensity z))
        (volume.restrict (Ioo (0 : ℝ) (3 / 2))) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (spreadDensity_continuousOn.aemeasurable measurableSet_Ioo)
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_withDensity_eq_lintegral_mul₀ hf_meas
      (Measurable.enorm (f := fun a : ℝ ↦ a) measurable_id').aemeasurable]
    dsimp only [Pi.mul_apply]
    have hcomm : (fun z ↦ ENNReal.ofReal (spreadDensity z) * ‖z‖ₑ) =
        fun z ↦ ENNReal.ofReal |z| * ENNReal.ofReal (spreadDensity z) := by
      ext z; rw [mul_comm, Real.enorm_eq_ofReal_abs]
    rw [hcomm, lintegral_spreadDensity_eq (h := fun z ↦ ENNReal.ofReal |z|)
      (ENNReal.measurable_ofReal.comp continuous_abs.measurable)]
    have hrhs : ∀ x ∈ Ioo (0 : ℝ) 1,
        (∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal |x * y|) *
          ENNReal.ofReal (betaQuarterTwoDensity x) =
        ENNReal.ofReal (x * betaQuarterTwoDensity x) := by
      intro x hx
      rw [lintegral_mul_unif_threeHalves hx.1.le, ← ENNReal.ofReal_mul hx.1.le]
    rw [setLIntegral_congr_fun measurableSet_Ioo hrhs]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ x * betaQuarterTwoDensity x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg hx.1.le (betaQuarterTwoDensity_pos hx).le
    rw [← ofReal_integral_eq_lintegral_ofReal
      integrableOn_and_integral_mul_betaQuarterTwoDensity.1 hnn]
    exact ENNReal.ofReal_lt_top
  μ_eq_withDensity := rfl
  f_continuousOn := by
    rw [set_Ioo_zero_threeHalves_eq]
    exact spreadDensity_continuousOn
  f_pos := by
    intro z hz0 hz1
    have hpos : (0 : ℝ) < 3 / 2 := by norm_num
    exact (spreadDensity_eq_integral ⟨hz0, (ENNReal.ofReal_lt_ofReal_iff hpos).mp hz1⟩).2.1

private theorem spreadDist_interiorInterval :
    spreadDist.interiorInterval = Ioo (0 : ℝ) (3 / 2) :=
  set_Ioo_zero_threeHalves_eq

private theorem spreadDist_mean : spreadDist.mean = 1 / 9 := by
  rw [RegularValueDist.mean, spreadDist.integral_eq_integral_f, spreadDist_interiorInterval]
  have hint_z : IntegrableOn (fun z ↦ z * spreadDensity z) (Ioo (0 : ℝ) (3 / 2)) volume := by
    have hcont : ContinuousOn (fun z ↦ z * spreadDensity z) (Ioo (0 : ℝ) (3 / 2)) :=
      continuousOn_id.mul spreadDensity_continuousOn
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∀ z ∈ Ioo (0 : ℝ) (3 / 2),
        ‖z * spreadDensity z‖ₑ =
          ENNReal.ofReal |z| * ENNReal.ofReal (spreadDensity z) := by
      intro z hz
      rw [Real.enorm_eq_ofReal (mul_nonneg hz.1.le (spreadDensity_eq_integral hz).2.1.le),
        ENNReal.ofReal_mul hz.1.le, abs_of_nonneg hz.1.le]
    rw [setLIntegral_congr_fun measurableSet_Ioo heq,
      lintegral_spreadDensity_eq (h := fun z ↦ ENNReal.ofReal |z|)
        (ENNReal.measurable_ofReal.comp continuous_abs.measurable)]
    have hrhs : ∀ x ∈ Ioo (0 : ℝ) 1,
        (∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal |x * y|) *
          ENNReal.ofReal (betaQuarterTwoDensity x) =
        ENNReal.ofReal (x * betaQuarterTwoDensity x) := by
      intro x hx
      rw [lintegral_mul_unif_threeHalves hx.1.le, ← ENNReal.ofReal_mul hx.1.le]
    rw [setLIntegral_congr_fun measurableSet_Ioo hrhs]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ x * betaQuarterTwoDensity x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg hx.1.le (betaQuarterTwoDensity_pos hx).le
    rw [← ofReal_integral_eq_lintegral_ofReal
      integrableOn_and_integral_mul_betaQuarterTwoDensity.1 hnn]
    exact ENNReal.ofReal_lt_top
  have hnn_z : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (3 / 2))] fun z ↦ z * spreadDensity z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact mul_nonneg hz.1.le (spreadDensity_eq_integral hz).2.1.le
  have hofReal : ENNReal.ofReal (∫ z in Ioo (0 : ℝ) (3 / 2), z * spreadDensity z) =
      ENNReal.ofReal (1 / 9) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_z hnn_z]
    have heq : ∀ z ∈ Ioo (0 : ℝ) (3 / 2),
        ENNReal.ofReal (z * spreadDensity z) =
          ENNReal.ofReal |z| * ENNReal.ofReal (spreadDensity z) := by
      intro z hz
      rw [ENNReal.ofReal_mul hz.1.le, abs_of_nonneg hz.1.le]
    rw [setLIntegral_congr_fun measurableSet_Ioo heq,
      lintegral_spreadDensity_eq (h := fun z ↦ ENNReal.ofReal |z|)
        (ENNReal.measurable_ofReal.comp continuous_abs.measurable)]
    have hrhs : ∀ x ∈ Ioo (0 : ℝ) 1,
        (∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal |x * y|) *
          ENNReal.ofReal (betaQuarterTwoDensity x) =
        ENNReal.ofReal (x * betaQuarterTwoDensity x) := by
      intro x hx
      rw [lintegral_mul_unif_threeHalves hx.1.le, ← ENNReal.ofReal_mul hx.1.le]
    rw [setLIntegral_congr_fun measurableSet_Ioo hrhs]
    have hnn_x : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ x * betaQuarterTwoDensity x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg hx.1.le (betaQuarterTwoDensity_pos hx).le
    rw [← ofReal_integral_eq_lintegral_ofReal
      integrableOn_and_integral_mul_betaQuarterTwoDensity.1 hnn_x,
      integrableOn_and_integral_mul_betaQuarterTwoDensity.2]
  have htr := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hnn_z),
    ENNReal.toReal_ofReal (by norm_num)] at htr

private theorem isMeanPreservingSpread_spreadDist :
    IsMeanPreservingSpread betaQuarterTwo.μ spreadDist.μ := by
  intro φ hφ
  have hφ_cont : Continuous φ := hφ.locallyLipschitz.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (3 / 2)) hφ_cont.continuousOn
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 3 / 2)) hφ_cont.continuousOn
  set m := φ z₀
  have hφ_int₀ : Integrable φ betaQuarterTwo.μ := by
    refine Integrable.of_bound hφ_cont.measurable.aestronglyMeasurable M ?_
    filter_upwards [ae_iff.mpr betaQuarterTwo.measure_compl_interiorInterval] with x hx
    rw [betaQuarterTwo_interiorInterval] at hx
    exact hM x ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
  have hφ_int₁ : Integrable φ spreadDist.μ := by
    refine Integrable.of_bound hφ_cont.measurable.aestronglyMeasurable M ?_
    filter_upwards [ae_iff.mpr spreadDist.measure_compl_interiorInterval] with z hz
    rw [spreadDist_interiorInterval] at hz
    exact hM z ⟨hz.1.le, hz.2.le⟩
  rw [upperExpectation_eq_coe_integral_of_integrable φ betaQuarterTwo.μ hφ_int₀,
    upperExpectation_eq_coe_integral_of_integrable φ spreadDist.μ hφ_int₁, EReal.coe_le_coe_iff]
  let ψ : ℝ → ℝ := fun z ↦ φ z - m
  have hψ_cont : Continuous ψ := hφ_cont.sub continuous_const
  have hψ_nn : ∀ z ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ ψ z :=
    fun z hz ↦ sub_nonneg.mpr (hz₀_min hz)
  have hψ_int₀ : Integrable ψ betaQuarterTwo.μ := hφ_int₀.sub (integrable_const m)
  have hψ_int₁ : Integrable ψ spreadDist.μ := hφ_int₁.sub (integrable_const m)
  have hlhs_lint : ENNReal.ofReal (∫ z, ψ z ∂spreadDist.μ) =
      ∫⁻ z in Ioo (0 : ℝ) (3 / 2),
        ENNReal.ofReal (ψ z) * ENNReal.ofReal (spreadDensity z) := by
    have hnn₁ : 0 ≤ᵐ[spreadDist.μ] ψ := by
      filter_upwards [ae_iff.mpr spreadDist.measure_compl_interiorInterval] with z hz
      rw [spreadDist_interiorInterval] at hz
      exact hψ_nn z ⟨hz.1.le, hz.2.le⟩
    rw [ofReal_integral_eq_lintegral_ofReal hψ_int₁ hnn₁, spreadDist.μ_eq_withDensity]
    dsimp only [spreadDist]
    rw [set_Ioo_zero_threeHalves_eq]
    have hf_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (spreadDensity z))
        (volume.restrict (Ioo (0 : ℝ) (3 / 2))) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (spreadDensity_continuousOn.aemeasurable measurableSet_Ioo)
    rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun z ↦ ENNReal.ofReal (ψ z)) hf_meas
      (ENNReal.measurable_ofReal.comp hψ_cont.measurable).aemeasurable]
    exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      dsimp only [Pi.mul_apply]; exact mul_comm _ _
  have hmid_ineq : ∀ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (ψ x) ≤ ∫⁻ y in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (ψ (x * y)) := by
    intro x hx
    have hxy_mem : ∀ y ∈ Ioo (1 / 2 : ℝ) (3 / 2), x * y ∈ Icc (0 : ℝ) (3 / 2) := fun y hy ↦
      ⟨mul_nonneg hx.1.le (by linarith [hy.1]),
        (mul_le_of_le_one_left (by linarith [hy.1]) hx.2.le).trans hy.2.le⟩
    have hint_y : IntegrableOn (fun y ↦ ψ (x * y)) (Ioo (1 / 2 : ℝ) (3 / 2)) volume :=
      ((hψ_cont.comp (continuous_const.mul continuous_id)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hnn_y : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) (3 / 2))] fun y ↦ ψ (x * y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hψ_nn (x * y) (hxy_mem y hy)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt : ∀ y : ℝ, ψ x ≤ (1 / 2 : ℝ) * ψ (x * y) + (1 / 2 : ℝ) * ψ (x * (2 - y)) := by
      intro y
      have hmid := hφ.2 trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        (x := x * y) (y := x * (2 - y))
      have hcomb : (1 / 2 : ℝ) • (x * y) + (1 / 2 : ℝ) • (x * (2 - y)) = x := by
        simp only [smul_eq_mul]; ring
      rw [hcomb] at hmid
      simp only [smul_eq_mul] at hmid
      dsimp only [ψ]
      linarith
    have hi_left : IntervalIntegrable (fun y ↦ ψ (x * y)) volume (1 / 2) (3 / 2) :=
      (hψ_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi_right : IntervalIntegrable (fun y ↦ ψ (x * (2 - y))) volume (1 / 2) (3 / 2) :=
      (hψ_cont.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable
        _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
      intervalIntegrable_const ((hi_left.const_mul (1 / 2)).add (hi_right.const_mul (1 / 2)))
      (fun y _ ↦ hpt y)
    have hrefl : ∫ y in (1 / 2 : ℝ)..(3 / 2), ψ (x * (2 - y)) =
        ∫ y in (1 / 2 : ℝ)..(3 / 2), ψ (x * y) := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ ψ (x * u)) (2 : ℝ)
        (a := (1 / 2 : ℝ)) (b := (3 / 2 : ℝ))
      norm_num at hcomp
      exact hcomp
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hi_left.const_mul _) (hi_right.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hrefl] at hmono
    linarith
  have hψ_0_lint : ENNReal.ofReal (∫ x, ψ x ∂betaQuarterTwo.μ) =
      ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (ψ x) * ENNReal.ofReal (betaQuarterTwoDensity x) := by
    have hnn₀ : 0 ≤ᵐ[betaQuarterTwo.μ] ψ := by
      filter_upwards [ae_iff.mpr betaQuarterTwo.measure_compl_interiorInterval] with x hx
      rw [betaQuarterTwo_interiorInterval] at hx
      exact hψ_nn x ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
    rw [ofReal_integral_eq_lintegral_ofReal hψ_int₀ hnn₀, betaQuarterTwo.μ_eq_withDensity]
    dsimp only [betaQuarterTwo]
    rw [set_Ioo_zero_one_eq]
    have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (betaQuarterTwoDensity x))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (betaQuarterTwoDensity_continuousOn.aemeasurable measurableSet_Ioo)
    rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun z ↦ ENNReal.ofReal (ψ z)) hf_meas
      (ENNReal.measurable_ofReal.comp hψ_cont.measurable).aemeasurable]
    exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      dsimp only [Pi.mul_apply]; exact mul_comm _ _
  have hlint_le : ENNReal.ofReal (∫ x, ψ x ∂betaQuarterTwo.μ) ≤
      ENNReal.ofReal (∫ z, ψ z ∂spreadDist.μ) := by
    rw [hψ_0_lint, hlhs_lint,
      lintegral_spreadDensity_eq (h := fun z ↦ ENNReal.ofReal (ψ z))
        (ENNReal.measurable_ofReal.comp hψ_cont.measurable)]
    exact setLIntegral_mono' measurableSet_Ioo fun x hx ↦ by
      gcongr; exact hmid_ineq x hx
  have hnn_int₁ : 0 ≤ ∫ z, ψ z ∂spreadDist.μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr spreadDist.measure_compl_interiorInterval] with z hz
    rw [spreadDist_interiorInterval] at hz
    exact hψ_nn z ⟨hz.1.le, hz.2.le⟩
  have hψ_le : ∫ x, ψ x ∂betaQuarterTwo.μ ≤ ∫ z, ψ z ∂spreadDist.μ :=
    (ENNReal.ofReal_le_ofReal_iff hnn_int₁).mp hlint_le
  dsimp only [ψ] at hψ_le
  rw [integral_sub hφ_int₀ (integrable_const m), integral_sub hφ_int₁ (integrable_const m),
    integral_const, integral_const, probReal_univ, probReal_univ, one_smul] at hψ_le
  linarith

private theorem isNontrivialComparison_spreadDist :
    IsNontrivialComparison betaQuarterTwo.μ spreadDist.μ := by
  have hlt : ENNReal.ofReal 1 < spreadDist.θMax :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)
  have hev := ((tendsto_order.mp spreadDist.tendsto_ofReal_quantileFn_left_one).1
    (ENNReal.ofReal 1) hlt).and (Ioo_mem_nhdsLT zero_lt_one)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  set a := max l 0
  have ha_lt : a < 1 := max_lt hlu.1 zero_lt_one
  have hsub_diff : Ioo a 1 ⊆
      {w ∈ Ioo (0 : ℝ) 1 | quantile betaQuarterTwo.μ w ≠ quantile spreadDist.μ w} := by
    intro w hw
    have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right l 0).trans_lt hw.1, hw.2⟩
    have hw_ev := hsub ⟨(le_max_left l 0).trans_lt hw.1, hw.2.trans hlu.2⟩ hw.2
    have hq0_lt : quantile betaQuarterTwo.μ w < 1 := by
      have hmem := betaQuarterTwo.quantileFn_mem_interiorInterval hw_Ioo
      rw [betaQuarterTwo_interiorInterval] at hmem
      exact hmem.2
    have hq1_gt : 1 < quantile spreadDist.μ w := by
      by_contra hle
      push Not at hle
      exact not_le_of_gt hw_ev.1 (ENNReal.ofReal_le_ofReal hle)
    exact ⟨hw_Ioo, (hq0_lt.trans hq1_gt).ne⟩
  have hvol_pos : (0 : ℝ≥0∞) < volume (Ioo a 1) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)
  exact hvol_pos.trans_le (measure_mono hsub_diff)

/-! ## 4. Proof of Proposition 2 (`propAsymWelfareCanFall_of_tailClassification`) -/

private theorem not_tendsto_perturbedMatchingShift_atBot :
    ¬ Tendsto (perturbedMatchingShift spreadDist.quantileFn betaQuarterTwo.quantileFn)
      (𝓝[<] (1 : ℝ)) atBot := by
  let F₀ := betaQuarterTwo
  let F₁ := spreadDist
  let Q₀ := F₀.quantileFn
  let Q₁ := F₁.quantileFn
  have hF₀_ne_top : F₀.θMax ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF₁_ne_top : F₁.θMax ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlt : ENNReal.ofReal 1 < F₁.θMax :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)
  obtain ⟨u₀, hu₀_gt, hu₀_mem⟩ :=
    (((tendsto_order.mp F₁.tendsto_ofReal_quantileFn_left_one).1 (ENNReal.ofReal 1) hlt).and
      (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hQ₁_u₀ : 1 ≤ Q₁ u₀ := by
    by_contra hlt'
    push Not at hlt'
    exact not_le_of_gt hu₀_gt (ENNReal.ofReal_le_ofReal hlt'.le)
  have hQ₀_half_pos : 0 < Q₀ (1 / 2) := by
    have hm := F₀.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [betaQuarterTwo_interiorInterval] at hm
    exact hm.1
  have hQ₁_half_pos : 0 < Q₁ (1 / 2) := by
    have hm := F₁.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [spreadDist_interiorInterval] at hm
    exact hm.1
  have hQ₀_one : Q₀ 1 = 1 := by
    dsimp only [Q₀]
    rw [F₀.quantileFn_one_of_ne_top hF₀_ne_top]
    simp [F₀, betaQuarterTwo]
  let B : ℝ := -(u₀ - 1 / 2) / (Q₁ (1 / 2) * (1 - u₀))
  have hB_le : ∀ c ∈ Ioo (0 : ℝ) 1, B ≤ perturbedMatchingShift Q₁ Q₀ c := by
    intro c hc
    have hden_pos : ∀ (F : RegularValueDist) (htop : F.θMax ≠ ⊤)
        (hhalf : 0 < F.quantileFn (1 / 2)),
        ContinuousOn (fun s ↦ 1 / (F.quantileFn s * (1 - c * s))) (Icc (1 / 2) 1) := by
      intro F htop hhalf
      refine continuousOn_const.div
        ((F.continuousOn_quantileFn_Icc htop |>.mono
          (Icc_subset_Icc_left (by norm_num))).mul
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))) ?_
      intro s hs
      have hQs_pos : 0 < F.quantileFn s :=
        hhalf.trans_le ((F.strictMonoOn_quantileFn_Icc htop).monotoneOn
          ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], hs.2⟩ hs.1)
      have h1cs_pos : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs.2]
      exact (mul_pos hQs_pos h1cs_pos).ne'
    have hc₀ := hden_pos F₀ hF₀_ne_top hQ₀_half_pos
    have hc₁ := hden_pos F₁ hF₁_ne_top hQ₁_half_pos
    have hi₀_1 : IntervalIntegrable (fun s ↦ 1 / (Q₀ s * (1 - c * s))) volume (1 / 2) u₀ :=
      (hc₀.mono (Icc_subset_Icc_right hu₀_mem.2.le)).intervalIntegrable_of_Icc hu₀_mem.1.le
    have hi₀_2 : IntervalIntegrable (fun s ↦ 1 / (Q₀ s * (1 - c * s))) volume u₀ 1 :=
      (hc₀.mono (Icc_subset_Icc_left hu₀_mem.1.le)).intervalIntegrable_of_Icc hu₀_mem.2.le
    have hi₁_1 : IntervalIntegrable (fun s ↦ 1 / (Q₁ s * (1 - c * s))) volume (1 / 2) u₀ :=
      (hc₁.mono (Icc_subset_Icc_right hu₀_mem.2.le)).intervalIntegrable_of_Icc hu₀_mem.1.le
    have hi₁_2 : IntervalIntegrable (fun s ↦ 1 / (Q₁ s * (1 - c * s))) volume u₀ 1 :=
      (hc₁.mono (Icc_subset_Icc_left hu₀_mem.1.le)).intervalIntegrable_of_Icc hu₀_mem.2.le
    have hsplit₀ := (intervalIntegral.integral_add_adjacent_intervals hi₀_1 hi₀_2).symm
    have hsplit₁ := (intervalIntegral.integral_add_adjacent_intervals hi₁_1 hi₁_2).symm
    have hnn₀_1 : 0 ≤ ∫ s in (1 / 2 : ℝ)..u₀, 1 / (Q₀ s * (1 - c * s)) := by
      refine intervalIntegral.integral_nonneg hu₀_mem.1.le fun s hs ↦ ?_
      have hQs : 0 < Q₀ s := hQ₀_half_pos.trans_le
        ((F₀.strictMonoOn_quantileFn_Icc hF₀_ne_top).monotoneOn
          ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], hs.2.trans hu₀_mem.2.le⟩ hs.1)
      have h1cs : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs.2, hu₀_mem.2]
      positivity
    have hub₁_1 : ∫ s in (1 / 2 : ℝ)..u₀, 1 / (Q₁ s * (1 - c * s)) ≤
        (u₀ - 1 / 2) / (Q₁ (1 / 2) * (1 - u₀)) := by
      have hconst : ∫ _ in (1 / 2 : ℝ)..u₀, (1 / (Q₁ (1 / 2) * (1 - u₀))) =
          (u₀ - 1 / 2) / (Q₁ (1 / 2) * (1 - u₀)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hu₀_mem.1.le hi₁_1 intervalIntegrable_const ?_
      intro s hs
      have hQs_ge : Q₁ (1 / 2) ≤ Q₁ s :=
        (F₁.strictMonoOn_quantileFn_Icc hF₁_ne_top).monotoneOn
          ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], hs.2.trans hu₀_mem.2.le⟩ hs.1
      have h1u_pos : 0 < 1 - u₀ := sub_pos.mpr hu₀_mem.2
      have h1cs_ge : 1 - u₀ ≤ 1 - c * s := by nlinarith [hc.1, hc.2, hs.1, hs.2]
      exact one_div_le_one_div_of_le (mul_pos hQ₁_half_pos h1u_pos)
        (mul_le_mul hQs_ge h1cs_ge h1u_pos.le (hQ₁_half_pos.le.trans hQs_ge))
    have htail_ge : ∫ s in u₀..1, 1 / (Q₁ s * (1 - c * s)) ≤
        ∫ s in u₀..1, 1 / (Q₀ s * (1 - c * s)) := by
      refine intervalIntegral.integral_mono_on hu₀_mem.2.le hi₁_2 hi₀_2 fun s hs ↦ ?_
      have hQ₀_pos : 0 < Q₀ s := hQ₀_half_pos.trans_le
        ((F₀.strictMonoOn_quantileFn_Icc hF₀_ne_top).monotoneOn
          ⟨by norm_num, by norm_num⟩ ⟨by linarith [hu₀_mem.1, hs.1], hs.2⟩
          (hu₀_mem.1.le.trans hs.1))
      have hQ₀_le_1 : Q₀ s ≤ 1 := by
        rw [← hQ₀_one]
        exact (F₀.strictMonoOn_quantileFn_Icc hF₀_ne_top).monotoneOn
          ⟨by linarith [hu₀_mem.1, hs.1], hs.2⟩ ⟨zero_le_one, le_rfl⟩ hs.2
      have hQ₁_ge_1 : 1 ≤ Q₁ s := hQ₁_u₀.trans
        ((F₁.strictMonoOn_quantileFn_Icc hF₁_ne_top).monotoneOn
          ⟨by linarith [hu₀_mem.1], hu₀_mem.2.le⟩
          ⟨by linarith [hu₀_mem.1, hs.1], hs.2⟩ hs.1)
      have h1cs_pos : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs.2]
      exact one_div_le_one_div_of_le (mul_pos hQ₀_pos h1cs_pos)
        (mul_le_mul_of_nonneg_right (hQ₀_le_1.trans hQ₁_ge_1) h1cs_pos.le)
    change B ≤ perturbedMatchingIndex Q₀ c 1 - perturbedMatchingIndex Q₁ c 1
    unfold perturbedMatchingIndex
    rw [hsplit₀, hsplit₁]
    have hB_eq : B = -((u₀ - 1 / 2) / (Q₁ (1 / 2) * (1 - u₀))) := neg_div _ _
    rw [hB_eq]
    linarith
  intro hbot
  obtain ⟨c, hc_le, hc_mem⟩ :=
    (((tendsto_atBot.mp hbot) (B - 1)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  linarith [hB_le c hc_mem]

private theorem measurable_instantExitExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) :
    Measurable (instantExitExtendedStrategy₁ G F₁ F₂) := by
  by_cases htop : F₂.θMax = ⊤
  · have heq : instantExitExtendedStrategy₁ G F₁ F₂ = fun x ↦
        if x ≤ F₁.θMin then 0 else if ENNReal.ofReal x < F₁.θMax then G.tMax else ⊤ := by
      ext x; simp [instantExitExtendedStrategy₁, htop]
    rw [heq]
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
        measurable_const measurable_const)
  · classical
    let inner : ℝ → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (G.invHazardClock (F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x))))
    have hinner_cont : ContinuousOn inner F₁.interiorInterval := by
      refine ENNReal.continuous_ofReal.comp_continuousOn
        (G.continuousOn_invHazardClock.comp ?_ ?_)
      · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
        · exact continuousOn_const.div (continuousOn_const.sub F₁.continuous_cdfFn.continuousOn)
            fun x hx ↦ (sub_pos.mpr (F₁.cdfFn_lt_one hx.2)).ne'
        · intro x hx
          exact (one_div_pos.mpr (sub_pos.mpr (F₁.cdfFn_lt_one hx.2))).ne'
      · intro x hx
        have h1 : 1 ≤ 1 / (1 - F₁.cdfFn x) :=
          one_le_one_div (sub_pos.mpr (F₁.cdfFn_lt_one hx.2))
            (sub_le_self 1 (ProbabilityTheory.cdf_nonneg F₁.μ x))
        exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg h1)
    let pInner : ℝ → ℝ≥0∞ := F₁.interiorInterval.piecewise inner (fun _ ↦ ⊤)
    have hpInner_meas : Measurable pInner :=
      hinner_cont.measurable_piecewise continuousOn_const F₁.isOpen_interiorInterval.measurableSet
    have heq : instantExitExtendedStrategy₁ G F₁ F₂ =
        fun x ↦ if x ≤ F₁.θMin then 0 else pInner x := by
      ext x
      by_cases h1 : x ≤ F₁.θMin
      · simp [instantExitExtendedStrategy₁, h1]
      · have hgt : F₁.θMin < x := not_le.mp h1
        by_cases h2 : ENNReal.ofReal x < F₁.θMax
        · have hx : x ∈ F₁.interiorInterval := ⟨hgt, h2⟩
          dsimp only [instantExitExtendedStrategy₁, pInner]
          rw [if_neg h1, if_pos h2, if_neg htop, if_neg h1, piecewise_eq_of_mem _ _ _ hx]
        · have hx : x ∉ F₁.interiorInterval := fun h ↦ h2 h.2
          dsimp only [instantExitExtendedStrategy₁, pInner]
          rw [if_neg h1, if_neg h2, if_neg h1, piecewise_eq_of_notMem _ _ _ hx]
    rw [heq]
    exact Measurable.ite measurableSet_Iic measurable_const hpInner_meas

private theorem instantExitExtendedStrategy₁_pos (G : EscalationTech) {x : ℝ}
    (hx : x ∈ spreadDist.interiorInterval) :
    0 < instantExitExtendedStrategy₁ G spreadDist betaQuarterTwo x := by
  have hx' : 0 < x ∧ ENNReal.ofReal x < spreadDist.θMax := hx
  have h1 : ¬ x ≤ spreadDist.θMin := not_le.mpr hx'.1
  have htop : betaQuarterTwo.θMax ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmax_toReal : betaQuarterTwo.θMax.toReal = 1 := by
    simp [betaQuarterTwo]
  rw [instantExitExtendedStrategy₁, if_neg h1, if_pos hx'.2, if_neg htop, hmax_toReal, one_mul]
  have hcdf_pos : 0 < spreadDist.cdfFn x := by
    rw [← spreadDist.cdfFn_of_le_θMin le_rfl]
    exact spreadDist.strictMonoOn_cdfFn ⟨le_rfl, spreadDist.θMin_lt_θMax.le⟩
      ⟨hx'.1.le, hx'.2.le⟩ hx'.1
  have hcdf_lt : spreadDist.cdfFn x < 1 := spreadDist.cdfFn_lt_one hx'.2
  have hdiv_gt : 1 < 1 / (1 - spreadDist.cdfFn x) :=
    (lt_one_div (by norm_num) (sub_pos.mpr hcdf_lt)).mpr (by linarith)
  have hlog_pos : 0 < Real.log (1 / (1 - spreadDist.cdfFn x)) := Real.log_pos hdiv_gt
  have hinv_pos : 0 < G.invHazardClock (Real.log (1 / (1 - spreadDist.cdfFn x))) := by
    rw [← G.invHazardClock_zero]
    exact G.strictMonoOn_invHazardClock self_mem_Ici hlog_pos.le hlog_pos
  exact ENNReal.ofReal_pos.mpr hinv_pos

/-- **Proposition 2** (`\ref{prop:asym-welfare}`, One-sided information can lower welfare;
`main.tex`, Section 4.1, proved in Appendix E). -/
theorem propAsymWelfareCanFall_of_tailClassification
    (hProp4 : propSufficientShapeConditionsSpec) (hProp3 : propUpperTailSelectionSpec)
    (hThm2 : thmGlobalPeaceSpec) :
    propAsymWelfareCanFallSpec := by
  let F₀ := betaQuarterTwo
  let F₁ := spreadDist
  have hConv₀ : HasConvexBaselineExposure F₀ :=
    (hProp4.2.2.1 (1 / 4) 2 1 (by norm_num) (by norm_num) (by norm_num)).2
      F₀ isBetaDist_betaQuarterTwo
  have hne : F₀.μ ≠ F₁.μ := by
    intro h
    have hnt := isNontrivialComparison_spreadDist
    unfold IsNontrivialComparison at hnt
    change 0 < volume {u ∈ Ioo (0 : ℝ) 1 | quantile F₀.μ u ≠ quantile F₁.μ u} at hnt
    simp [h] at hnt
  refine ⟨F₀, F₁, hConv₀, isMeanPreservingSpread_spreadDist, hne,
    isNontrivialComparison_spreadDist, ?_⟩
  intro G
  let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₀
  let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
  obtain ⟨hex, _, hA_imp, _, huniv⟩ := hProp3 F₁ F₀ G
  have hθMax_ne : F₁.θMax ≠ F₀.θMax := by
    change ENNReal.ofReal (3 / 2) ≠ ENNReal.ofReal 1
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)).ne'
  have hcaseA := hA_imp hθMax_ne
  have hatTop : Tendsto (perturbedMatchingShift F₁.quantileFn F₀.quantileFn)
      (𝓝[<] (1 : ℝ)) atTop :=
    hcaseA.resolve_right not_tendsto_perturbedMatchingShift_atBot
  classical
  let s₁₀ : ℝ → ℝ → ℝ≥0∞ := fun c ↦
    if hc : c ∈ Ioo (0 : ℝ) 1 then (hex c hc).choose else fun _ ↦ 0
  let s₂₀ : ℝ → ℝ → ℝ≥0∞ := fun c ↦
    if hc : c ∈ Ioo (0 : ℝ) 1 then (hex c hc).choose_spec.choose else fun _ ↦ 0
  have hs₀ : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₀ c (s₁₀ c) (s₂₀ c) := by
    intro c hc
    dsimp only [s₁₀, s₂₀]
    rw [dif_pos hc, dif_pos hc]
    exact (hex c hc).choose_spec.choose_spec
  have hbranch := (huniv s₁₀ s₂₀ hs₀).1 hatTop
  obtain ⟨h_sel, h_br1, h_br2, h_any_sel, h_peace_exit, _⟩ := hbranch
  have h_peace_lt : peaceProb G F₀ < 1 := by
    have hsel_lt := (((hThm2 F₀ F₁ F₀ G hConv₀ isMeanPreservingSpread_spreadDist
      (ConvexOrder.refl F₀.μ)).2 s₁₀ s₂₀ hs₀).2.2.2 σ₁_exit σ₂_exit h_sel).2.2
      (Or.inl hne)
    rwa [h_peace_exit] at hsel_lt
  have h_tendsto_peace : ∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
      (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₀ c (s₁ c) (s₂ c)) →
      Tendsto (fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₀.μ c (s₁ c) (s₂ c))
        (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    fun s₁ s₂ hs ↦ ((huniv s₁ s₂ hs).1 hatTop).2.2.2.2.2
  have hσ₁_meas : Measurable σ₁_exit := measurable_instantExitExtendedStrategy₁ G F₁ F₀
  have hσ₂_meas : Measurable σ₂_exit := measurable_const
  have hsurv_zero : G.extSurvivalFn 0 = 1 := by
    rw [EscalationTech.extSurvivalFn, if_neg ENNReal.zero_ne_top, ENNReal.toReal_zero,
      G.survivalFn_of_nonpos le_rfl]
  have hwelfare_drop : ∀ p₁ p₂ : ℝ → ℝ≥0∞,
      IsAsymWildTypeSelectedExtendedProfile G F₁ F₀ p₁ p₂ →
      Measurable p₁ → Measurable p₂ →
      strategyPeaceProb G F₁.μ F₀.μ p₁ p₂ = 1 ∧
        strategyExAnteUtility G F₀.μ F₁.μ p₂ p₁ < exAnteUtility G F₀ ∧
        strategyExAnteUtility G F₁.μ F₀.μ p₁ p₂ +
          strategyExAnteUtility G F₀.μ F₁.μ p₂ p₁ < 2 * exAnteUtility G F₀ := by
    intro p₁ p₂ hp_sel hp₁_meas hp₂_meas
    have hpeace_p : strategyPeaceProb G F₁.μ F₀.μ p₁ p₂ = 1 := (h_any_sel p₁ p₂ hp_sel).2
    have hp₁_eq : ∀ x ∈ F₁.interiorInterval, p₁ x = σ₁_exit x := fun x hx ↦
      tendsto_nhds_unique ((hp_sel.2 s₁₀ s₂₀ hs₀).1 x hx) ((h_sel.2 s₁₀ s₂₀ hs₀).1 x hx)
    have hp₂_eq : ∀ y ∈ F₀.interiorInterval, p₂ y = 0 := fun y hy ↦
      tendsto_nhds_unique ((hp_sel.2 s₁₀ s₂₀ hs₀).2 y hy) ((h_sel.2 s₁₀ s₂₀ hs₀).2 y hy)
    have hae_10 : ∀ᵐ θ : ℝ × ℝ ∂(F₁.μ.prod F₀.μ),
        θ.1 ∈ F₁.interiorInterval ∧ θ.2 ∈ F₀.interiorInterval := by
      have hm₁ := F₁.isOpen_interiorInterval.measurableSet
      have hm₀ := F₀.isOpen_interiorInterval.measurableSet
      have h1 : F₁.μ F₁.interiorInterval = 1 := by
        have h := measure_add_measure_compl (μ := F₁.μ) hm₁
        rw [F₁.measure_compl_interiorInterval, add_zero, measure_univ] at h; exact h
      have h0 : F₀.μ F₀.interiorInterval = 1 := by
        have h := measure_add_measure_compl (μ := F₀.μ) hm₀
        rw [F₀.measure_compl_interiorInterval, add_zero, measure_univ] at h; exact h
      have hprod : (F₁.μ.prod F₀.μ) (F₁.interiorInterval ×ˢ F₀.interiorInterval) = 1 := by
        rw [Measure.prod_prod, h1, h0, mul_one]
      rw [ae_iff]
      change (F₁.μ.prod F₀.μ) (F₁.interiorInterval ×ˢ F₀.interiorInterval)ᶜ = 0
      rw [measure_compl (hm₁.prod hm₀) (measure_ne_top _ _), measure_univ, hprod, tsub_self]
    have hae_01 : ∀ᵐ θ : ℝ × ℝ ∂(F₀.μ.prod F₁.μ),
        θ.1 ∈ F₀.interiorInterval ∧ θ.2 ∈ F₁.interiorInterval := by
      have hm₁ := F₁.isOpen_interiorInterval.measurableSet
      have hm₀ := F₀.isOpen_interiorInterval.measurableSet
      have h1 : F₁.μ F₁.interiorInterval = 1 := by
        have h := measure_add_measure_compl (μ := F₁.μ) hm₁
        rw [F₁.measure_compl_interiorInterval, add_zero, measure_univ] at h; exact h
      have h0 : F₀.μ F₀.interiorInterval = 1 := by
        have h := measure_add_measure_compl (μ := F₀.μ) hm₀
        rw [F₀.measure_compl_interiorInterval, add_zero, measure_univ] at h; exact h
      have hprod : (F₀.μ.prod F₁.μ) (F₀.interiorInterval ×ˢ F₁.interiorInterval) = 1 := by
        rw [Measure.prod_prod, h0, h1, mul_one]
      rw [ae_iff]
      change (F₀.μ.prod F₁.μ) (F₀.interiorInterval ×ˢ F₁.interiorInterval)ᶜ = 0
      rw [measure_compl (hm₀.prod hm₁) (measure_ne_top _ _), measure_univ, hprod, tsub_self]
    have hu1 : strategyExAnteUtility G F₁.μ F₀.μ p₁ p₂ = 10 / 9 := by
      rw [strategyExAnteUtility_eq_integral_actionPayoff G F₁.μ F₀.μ F₁.integrable_id
        hp₁_meas hp₂_meas]
      have hae : (fun θ : ℝ × ℝ ↦ actionPayoff G θ.1 (p₁ θ.1) (p₂ θ.2)) =ᵐ[F₁.μ.prod F₀.μ]
          fun θ ↦ 1 + θ.1 := by
        filter_upwards [hae_10] with θ hθ
        have hgt : p₂ θ.2 < p₁ θ.1 := by
          rw [hp₂_eq θ.2 hθ.2, hp₁_eq θ.1 hθ.1]
          exact instantExitExtendedStrategy₁_pos G hθ.1
        rw [actionPayoff_of_gt G θ.1 hgt, hp₂_eq θ.2 hθ.2, hsurv_zero, mul_one]
      have hi_θ1 : Integrable (fun θ : ℝ × ℝ ↦ θ.1) (F₁.μ.prod F₀.μ) :=
        F₁.integrable_id.comp_fst F₀.μ
      have hv_θ1 : ∫ θ : ℝ × ℝ, θ.1 ∂(F₁.μ.prod F₀.μ) = F₁.mean := by
        rw [integral_prod _ hi_θ1]; simp [RegularValueDist.mean]
      rw [integral_congr_ae hae,
        integral_add (f := fun _ : ℝ × ℝ ↦ (1 : ℝ)) (g := fun θ : ℝ × ℝ ↦ θ.1)
          (integrable_const 1) hi_θ1,
        integral_const, probReal_univ, one_smul, hv_θ1, spreadDist_mean]
      norm_num
    have hu2 : strategyExAnteUtility G F₀.μ F₁.μ p₂ p₁ = 1 := by
      rw [strategyExAnteUtility_eq_integral_actionPayoff G F₀.μ F₁.μ F₀.integrable_id
        hp₂_meas hp₁_meas]
      have hae : (fun θ : ℝ × ℝ ↦ actionPayoff G θ.1 (p₂ θ.1) (p₁ θ.2)) =ᵐ[F₀.μ.prod F₁.μ]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [hae_01] with θ hθ
        have hlt : p₂ θ.1 < p₁ θ.2 := by
          rw [hp₂_eq θ.1 hθ.1, hp₁_eq θ.2 hθ.2]
          exact instantExitExtendedStrategy₁_pos G hθ.2
        rw [actionPayoff_of_lt G θ.1 hlt, hp₂_eq θ.1 hθ.1, hsurv_zero]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    have hbase := two_mul_exAnteUtility_betaQuarterTwo_ge G
    refine ⟨hpeace_p, by linarith, by linarith⟩
  have hexit_drop := hwelfare_drop σ₁_exit σ₂_exit h_sel hσ₁_meas hσ₂_meas
  exact ⟨h_sel, h_br1, h_br2, h_peace_exit, h_peace_lt, h_tendsto_peace, hwelfare_drop,
    hexit_drop.2.1, hexit_drop.2.2⟩

end

end Escalation
