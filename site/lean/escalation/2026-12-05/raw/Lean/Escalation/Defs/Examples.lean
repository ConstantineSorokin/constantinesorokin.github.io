/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Named Distributions and Perturbation Directions (`Escalation.Defs.Examples`)

Defines the concrete model witnesses referenced directly in public statements of *Informational
Effects in Conflict Escalation*:

* `uniformZeroOne` — $F^0(x) = x$ on $[0, 1]$ (`main.tex` §4.2, Proposition 3(ii)).
* `quadraticZeroOne` — $F^1(x) = x^2$ ($f^1(x) = 2x$) on $[0, 1]$ (`main.tex` §4.2,
  Proposition 3(ii)).
* `uniformTwoThree` — Uniform distribution $F(x) = x - 2$ on $[2, 3]$ (`online.tex`, Online
  Appendix OD, Remark OD.3).
* `onesidedReverseDirection` — Polynomial perturbation direction
  $\delta(x) = 6(x - 2) - 24(x - 2)^2 + 20(x - 2)^3$ on $(2, 3)$, extended by $0$ outside $(2, 3)$
  (`online.tex`, Online Appendix OD, Remark OD.3).
* `expOneTech` — Unit-rate exponential escalation technology $G(t) = 1 - e^{-t}$ on $[0, \infty)$.
-/

namespace Escalation

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

private theorem interior_zero_one_eq_Ioo :
    {x : ℝ | (0 : ℝ) < x ∧ ENNReal.ofReal x < (1 : ℝ≥0∞)} = Ioo (0 : ℝ) 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
  intro _
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

private theorem interior_two_three_eq_Ioo :
    {x : ℝ | (2 : ℝ) < x ∧ ENNReal.ofReal x < ENNReal.ofReal 3} = Ioo (2 : ℝ) 3 := by
  ext x
  simp only [mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
  intro _
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3)

private theorem quadraticZeroOne_isProb :
    IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (2 * x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcont : Continuous (fun x : ℝ ↦ 2 * x) := continuous_const.mul continuous_id'
  have hint : IntegrableOn (fun x : ℝ ↦ 2 * x) (Ioo 0 1) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ ↦ 2 * x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Pi.zero_apply]
    linarith [hx.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    intro x _
    simpa [two_mul] using hasDerivAt_pow 2 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  norm_num

/-- Uniform posterior-value distribution $F^0(x) = x$ on $[0, 1]$ (`main.tex` §4.2,
Proposition 3(ii)). -/
def uniformZeroOne : RegularValueDist where
  μ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun _ ↦ 1)
  θMin := 0
  θMax := 1
  f := fun _ ↦ 1
  isProb := ⟨by simp [Real.volume_Ioo]⟩
  θMin_nonneg := le_rfl
  θMin_lt_θMax := by simp
  integrable_id := by
    rw [show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    exact continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  μ_eq_withDensity := by rw [interior_zero_one_eq_Ioo]; simp
  f_continuousOn := continuousOn_const
  f_pos _ _ _ := zero_lt_one

/-- Quadratic posterior-value distribution $F^1(x) = x^2$ with density $f^1(x) = 2x$ on $[0, 1]$
(`main.tex` §4.2, Proposition 3(ii)). -/
def quadraticZeroOne : RegularValueDist where
  μ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (2 * x))
  θMin := 0
  θMax := 1
  f := fun x ↦ 2 * x
  isProb := quadraticZeroOne_isProb
  θMin_nonneg := le_rfl
  θMin_lt_θMax := by simp
  integrable_id := by
    have := quadraticZeroOne_isProb
    have hcompl : ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (2 * x))) (Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo.compl,
        Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self,
        Measure.restrict_empty, lintegral_zero_measure]
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_iff.mpr hcompl] with x hx
    rw [Real.norm_of_nonneg hx.1.le]
    exact hx.2.le
  μ_eq_withDensity := by rw [interior_zero_one_eq_Ioo]
  f_continuousOn := (continuous_const.mul continuous_id).continuousOn
  f_pos _ hx _ := by linarith

/-- Uniform posterior-value distribution $F(x) = x - 2$ on $[2, 3]$ (`online.tex`, Online Appendix
OD, Remark OD.3). -/
def uniformTwoThree : RegularValueDist where
  μ := (volume.restrict (Ioo (2 : ℝ) 3)).withDensity (fun _ ↦ 1)
  θMin := 2
  θMax := ENNReal.ofReal 3
  f := fun _ ↦ 1
  isProb := ⟨by simp [Real.volume_Ioo]; norm_num⟩
  θMin_nonneg := by norm_num
  θMin_lt_θMax := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num)
  integrable_id := by
    rw [show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    exact continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  μ_eq_withDensity := by rw [interior_two_three_eq_Ioo]; simp
  f_continuousOn := continuousOn_const
  f_pos _ _ _ := zero_lt_one

/-- Polynomial density perturbation $\delta(x) = 6(x - 2) - 24(x - 2)^2 + 20(x - 2)^3$ on $(2, 3)$,
extended by $0$ outside $(2, 3)$ (`online.tex`, Online Appendix OD, Remark OD.3). -/
def onesidedReverseDirection (x : ℝ) : ℝ :=
  if x ∈ Ioo (2 : ℝ) 3 then 6 * (x - 2) - 24 * (x - 2) ^ 2 + 20 * (x - 2) ^ 3 else 0

/-- Unit-rate exponential escalation technology $G(t) = 1 - e^{-t}$ with density $g(t) = e^{-t}$
on $[0, \infty)$. -/
def expOneTech : EscalationTech where
  μ := (volume.restrict {t : ℝ | 0 < t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)}).withDensity
    (fun t ↦ ENNReal.ofReal (Real.exp (-t)))
  tMax := ⊤
  g := fun t ↦ Real.exp (-t)
  isProb := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)} = Ioi (0 : ℝ) := by
      ext t; simp [ENNReal.ofReal_lt_top]
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun t ↦ (Real.exp_pos (-t)).le), integral_exp_neg_Ioi_zero,
      ENNReal.ofReal_one]
  tMax_pos := ENNReal.zero_lt_top
  μ_eq_withDensity := rfl
  g_continuousOn := (Real.continuous_exp.comp continuous_neg).continuousOn
  g_pos _ _ _ := Real.exp_pos _

end

end Escalation
