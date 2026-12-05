/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Foundational Properties of Distributions, Quantiles, and Hazard Clocks

Provides the core analytic and measure-theoretic APIs for general supports
($0 \le \underline\theta < \bar\theta \le \infty$ and $0 < \bar T \le \infty$):
1. `RegularValueDist` (CDF, survival, hazard rate, inverse quantile bijection on $[0, 1)$, mean);
2. `EscalationTech` (survival, disaster-hazard clock $H_G$ and inverse $H_G^{-1}$, `actionPayoff`,
   canonical `expTech`, and the hazard-action isomorphism `toHazardAction` / `fromHazardAction`);
3. General lower-bounded probability measures (`quantile` Galois connection, pushforward
   `map_quantile_eq`, and the Hardy–Littlewood–Pólya quantile characterization of `ConvexOrder`).
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ## 1. `RegularValueDist` Basic Properties -/

private theorem continuous_cdf_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, (cdf μ).right_continuous x⟩
  rw [← continuousWithinAt_Iio_iff_Iic, (cdf μ).mono.continuousWithinAt_Iio_iff_leftLim_eq]
  have h0 : ENNReal.ofReal (cdf μ x - Function.leftLim (cdf μ) x) = 0 := by
    rw [← (cdf μ).measure_singleton, measure_cdf, measure_singleton]
  have hle : Function.leftLim (cdf μ) x ≤ cdf μ x := (cdf μ).mono.leftLim_le le_rfl
  have hsub : cdf μ x - Function.leftLim (cdf μ) x ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
  linarith

namespace RegularValueDist

/-- The upper support endpoint $\bar\theta$ is strictly positive. -/
theorem θMax_pos (F : RegularValueDist) : 0 < F.θMax :=
  pos_of_gt F.θMin_lt_θMax

private theorem θMin_lt_toReal_θMax (F : RegularValueDist) (h : F.θMax ≠ ⊤) :
    F.θMin < F.θMax.toReal := by
  by_contra hle
  exact not_le_of_gt F.θMin_lt_θMax
    ((ENNReal.ofReal_toReal h).symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hle)))

private theorem ofReal_le_θMax_iff (F : RegularValueDist) (h : F.θMax ≠ ⊤) {x : ℝ} :
    ENNReal.ofReal x ≤ F.θMax ↔ x ≤ F.θMax.toReal := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ (ENNReal.ofReal_le_ofReal hx).trans_eq (ENNReal.ofReal_toReal h)⟩
  rcases le_or_gt 0 x with hx0 | hx0
  · simpa [ENNReal.toReal_ofReal hx0] using ENNReal.toReal_mono h hx
  · exact hx0.le.trans ENNReal.toReal_nonneg

private theorem ofReal_lt_θMax_iff (F : RegularValueDist) (h : F.θMax ≠ ⊤) {x : ℝ} :
    ENNReal.ofReal x < F.θMax ↔ x < F.θMax.toReal := by
  refine ⟨fun hx ↦ lt_of_not_ge fun hge ↦ not_le_of_gt hx
    ((ENNReal.ofReal_toReal h).symm.trans_le (ENNReal.ofReal_le_ofReal hge)), fun hx ↦ ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [ENNReal.ofReal_eq_zero.mpr hx0]
    exact F.θMax_pos
  · rw [← ENNReal.ofReal_toReal h]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.le).mpr hx

private theorem supportInterval_eq_Ici (F : RegularValueDist) (h : F.θMax = ⊤) :
    F.supportInterval = Ici F.θMin := by
  ext x; simp [supportInterval, h]

private theorem supportInterval_eq_Icc (F : RegularValueDist) (h : F.θMax ≠ ⊤) :
    F.supportInterval = Icc F.θMin F.θMax.toReal := by
  ext x; simp [supportInterval, F.ofReal_le_θMax_iff h]

private theorem interiorInterval_eq_Ioi (F : RegularValueDist) (h : F.θMax = ⊤) :
    F.interiorInterval = Ioi F.θMin := by
  ext x; simp [interiorInterval, h, ENNReal.ofReal_lt_top]

private theorem interiorInterval_eq_Ioo (F : RegularValueDist) (h : F.θMax ≠ ⊤) :
    F.interiorInterval = Ioo F.θMin F.θMax.toReal := by
  ext x; simp [interiorInterval, F.ofReal_lt_θMax_iff h]

/-- `F.μ` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous (F : RegularValueDist) : F.μ ≪ volume := by
  rw [F.μ_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- `F.μ` assigns zero mass to singletons. -/
theorem nullSingletonClass (F : RegularValueDist) : NullSingletonClass F.μ :=
  ⟨fun x ↦ F.absolutelyContinuous (measure_singleton x)⟩

/-- `F.supportInterval` is closed in $\mathbb R$. -/
theorem isClosed_supportInterval (F : RegularValueDist) : IsClosed F.supportInterval := by
  by_cases h : F.θMax = ⊤
  · rw [F.supportInterval_eq_Ici h]; exact isClosed_Ici
  · rw [F.supportInterval_eq_Icc h]; exact isClosed_Icc

/-- `F.interiorInterval` is open in $\mathbb R$. -/
theorem isOpen_interiorInterval (F : RegularValueDist) : IsOpen F.interiorInterval := by
  by_cases h : F.θMax = ⊤
  · rw [F.interiorInterval_eq_Ioi h]; exact isOpen_Ioi
  · rw [F.interiorInterval_eq_Ioo h]; exact isOpen_Ioo

/-- `F.μ` assigns zero mass outside `F.interiorInterval`. -/
theorem measure_compl_interiorInterval (F : RegularValueDist) :
    F.μ F.interiorIntervalᶜ = 0 := by
  have hm : MeasurableSet F.interiorIntervalᶜ := F.isOpen_interiorInterval.measurableSet.compl
  rw [F.μ_eq_withDensity, ← interiorInterval, withDensity_apply _ hm,
    Measure.restrict_restrict hm, compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- `F.μ` assigns zero mass outside `F.supportInterval`. -/
theorem measure_compl_supportInterval (F : RegularValueDist) :
    F.μ F.supportIntervalᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
    F.measure_compl_interiorInterval

/-- `F.μ` assigns zero mass outside `F.halfOpenSupport`. -/
theorem measure_compl_halfOpenSupport (F : RegularValueDist) :
    F.μ F.halfOpenSupportᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr fun _ hx ↦ ⟨hx.1.le, hx.2⟩)
    F.measure_compl_interiorInterval

/-- `F.μ` assigns zero mass outside `F.posSupportInterval`. -/
theorem measure_compl_posSupportInterval (F : RegularValueDist) :
    F.μ F.posSupportIntervalᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
    F.measure_compl_interiorInterval

/-- `F.μ` assigns zero mass below `F.θMin`. -/
theorem measure_compl_Ici_θMin (F : RegularValueDist) :
    F.μ (Ici F.θMin)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr fun _ hx ↦ hx.1.le)
    F.measure_compl_interiorInterval

/-- `F.μ` is supported on `[0, ∞)`. -/
theorem measure_compl_Ici_zero (F : RegularValueDist) :
    F.μ (Ici 0)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr fun _ hx ↦ F.θMin_nonneg.trans hx.1.le)
    F.measure_compl_interiorInterval

/-- The topological support of `F.μ` is `F.supportInterval`. -/
theorem support_eq (F : RegularValueDist) :
    Measure.support F.μ = F.supportInterval := by
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed F.isClosed_supportInterval F.measure_compl_supportInterval)
    fun x hx ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hex : ∃ a b, a < b ∧ Ioo a b ⊆ U ∧ Ioo a b ⊆ F.interiorInterval := by
    by_cases h : F.θMax = ⊤
    · refine ⟨max l F.θMin, u, max_lt (hlu.1.trans hlu.2) (hx.1.trans_lt hlu.2),
        (Ioo_subset_Ioo_left (le_max_left _ _)).trans hsub, fun t ht ↦ ?_⟩
      exact ⟨(le_max_right _ _).trans_lt ht.1, h.symm ▸ ENNReal.ofReal_lt_top⟩
    · have hxb : x ≤ F.θMax.toReal := (F.ofReal_le_θMax_iff h).mp hx.2
      refine ⟨max l F.θMin, min u F.θMax.toReal, ?_,
        (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)).trans hsub, fun t ht ↦ ?_⟩
      · exact lt_min (max_lt (hlu.1.trans hlu.2) (hx.1.trans_lt hlu.2))
          (max_lt (hlu.1.trans_le hxb) (F.θMin_lt_toReal_θMax h))
      · exact ⟨(le_max_right _ _).trans_lt ht.1,
          (F.ofReal_lt_θMax_iff h).mpr (ht.2.trans_le (min_le_right _ _))⟩
  obtain ⟨a, b, hab, hsubU, hsubI⟩ := hex
  refine lt_of_lt_of_le ?_ (measure_mono hsubU)
  rw [F.μ_eq_withDensity, ← interiorInterval, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsubI]
  let a' := (2 * a + b) / 3
  let b' := (a + 2 * b) / 3
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hIcc_sub : Icc a' b' ⊆ Ioo a b := fun t ht ↦ by
    dsimp [a', b'] at ht; constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn F.f (Icc a' b') := F.f_continuousOn.mono (hIcc_sub.trans hsubI)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha'b'.le) hcont
  have hx₀_int := hsubI (hIcc_sub hx₀)
  have hpos : 0 < F.f x₀ := F.f_pos x₀ hx₀_int.1 hx₀_int.2
  calc (0 : ℝ≥0∞)
    _ < ENNReal.ofReal (F.f x₀) * volume (Icc a' b') := by
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpos).ne' ?_
        rw [Real.volume_Icc]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha'b')).ne'
    _ = ∫⁻ _ in Icc a' b', ENNReal.ofReal (F.f x₀) := by simp
    _ ≤ ∫⁻ t in Icc a' b', ENNReal.ofReal (F.f t) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        exact ENNReal.ofReal_le_ofReal (hmin ht)
    _ ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (F.f t) := lintegral_mono_set hIcc_sub

/-- The density `F.f` is integrable on `F.interiorInterval`. -/
theorem integrableOn_f (F : RegularValueDist) :
    IntegrableOn F.f F.interiorInterval volume := by
  have hm := F.isOpen_interiorInterval.measurableSet
  refine ⟨F.f_continuousOn.aestronglyMeasurable hm, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun x ↦ ‖F.f x‖ₑ) =ᵐ[volume.restrict F.interiorInterval]
      fun x ↦ ENNReal.ofReal (F.f x) := by
    filter_upwards [ae_restrict_mem hm] with x hx
    exact Real.enorm_eq_ofReal (F.f_pos x hx.1 hx.2).le
  rw [lintegral_congr_ae hcongr]
  have huniv : ∫⁻ x in F.interiorInterval, ENNReal.ofReal (F.f x) = F.μ univ := by
    rw [F.μ_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  rw [huniv, measure_univ]
  exact ENNReal.one_lt_top

/-- `F.f` integrates to $1$ over `F.interiorInterval`. -/
theorem integral_f_eq_one (F : RegularValueDist) :
    ∫ x in F.interiorInterval, F.f x = 1 := by
  have hm := F.isOpen_interiorInterval.measurableSet
  have hnn : 0 ≤ᵐ[volume.restrict F.interiorInterval] F.f := by
    filter_upwards [ae_restrict_mem hm] with x hx using (F.f_pos x hx.1 hx.2).le
  have huniv : ∫⁻ x in F.interiorInterval, ENNReal.ofReal (F.f x) = F.μ univ := by
    rw [F.μ_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  have h1 : ENNReal.ofReal (∫ x in F.interiorInterval, F.f x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal F.integrableOn_f hnn, huniv, measure_univ]
  have hint_nn : 0 ≤ ∫ x in F.interiorInterval, F.f x := setIntegral_nonneg_of_ae_restrict hnn
  simpa [ENNReal.toReal_ofReal hint_nn] using congrArg ENNReal.toReal h1

/-- Integration against `F.μ` reduces to Lebesgue integration against `F.f` on
`F.interiorInterval`. -/
theorem integral_eq_integral_f (F : RegularValueDist) (h : ℝ → ℝ) :
    ∫ x, h x ∂F.μ = ∫ x in F.interiorInterval, h x * F.f x := by
  have hm := F.isOpen_interiorInterval.measurableSet
  have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (F.f x))
      (volume.restrict F.interiorInterval) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (F.f_continuousOn.aemeasurable hm)
  have hf_top : ∀ᵐ x ∂volume.restrict F.interiorInterval, ENNReal.ofReal (F.f x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [F.μ_eq_withDensity]
  change ∫ x, h x ∂(volume.restrict F.interiorInterval).withDensity
      (fun x ↦ ENNReal.ofReal (F.f x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_top]
  refine setIntegral_congr_fun hm fun x hx ↦ ?_
  simp [ENNReal.toReal_ofReal (F.f_pos x hx.1 hx.2).le, mul_comm]

/-- `F.cdfFn x = 0` for `x ≤ F.θMin`. -/
theorem cdfFn_of_le_θMin (F : RegularValueDist) {x : ℝ} (hx : x ≤ F.θMin) :
    F.cdfFn x = 0 := by
  rw [cdfFn, cdf_eq_real, measureReal_def, F.μ_eq_withDensity,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hempty : Iic x ∩ F.interiorInterval = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_Iic, interiorInterval, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and]
    intro htx htmin _
    linarith
  change (∫⁻ t in Iic x ∩ F.interiorInterval, ENNReal.ofReal (F.f t)).toReal = 0
  simp [hempty]

/-- `F.cdfFn x = 1` whenever `F.θMax ≤ ENNReal.ofReal x`. -/
theorem cdfFn_of_θMax_le (F : RegularValueDist) {x : ℝ} (hx : F.θMax ≤ ENNReal.ofReal x) :
    F.cdfFn x = 1 := by
  rw [cdfFn, cdf_eq_real, measureReal_def]
  have hcompl : F.μ (Iic x)ᶜ = 0 := by
    rw [compl_Iic, F.μ_eq_withDensity, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hempty : Ioi x ∩ F.interiorInterval = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, interiorInterval, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_and]
      intro hxt _ htmax
      exact not_le_of_gt htmax (hx.trans (ENNReal.ofReal_le_ofReal hxt.le))
    change ∫⁻ t in Ioi x ∩ F.interiorInterval, ENNReal.ofReal (F.f t) = 0
    simp [hempty]
  have hadd := measure_add_measure_compl (μ := F.μ) (s := Iic x) measurableSet_Iic
  rw [hcompl, add_zero, measure_univ] at hadd
  rw [hadd, ENNReal.toReal_one]

/-- `F.cdfFn` tends to $1$ at $+\infty$. -/
theorem tendsto_cdfFn_atTop (F : RegularValueDist) : Tendsto F.cdfFn atTop (𝓝 1) :=
  tendsto_cdf_atTop F.μ

/-- On `F.supportInterval`, `F.cdfFn x` is the integral of `F.f` from `F.θMin` to `x`. -/
theorem cdfFn_eq_integral (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.supportInterval) :
    F.cdfFn x = ∫ t in F.θMin..x, F.f t := by
  rw [cdfFn, cdf_eq_real, measureReal_def, F.μ_eq_withDensity,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  have hsubI : Ioo F.θMin x ⊆ F.interiorInterval := fun _ ht ↦
    ⟨ht.1, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (F.θMin_nonneg.trans ht.1.le)).mpr
      ht.2).trans_le hx.2⟩
  have hset : (Iic x ∩ F.interiorInterval : Set ℝ) =ᵐ[volume] (Ioo F.θMin x : Set ℝ) := by
    have hsub1 : Ioo F.θMin x ⊆ Iic x ∩ F.interiorInterval := fun t ht ↦ ⟨ht.2.le, hsubI ht⟩
    have hsub2 : Iic x ∩ F.interiorInterval ⊆ Ioc F.θMin x := fun t ht ↦ ⟨ht.2.1, ht.1⟩
    exact EventuallyLE.antisymm
      ((LE.le.eventuallyLE hsub2).trans Ioo_ae_eq_Ioc.symm.le)
      (LE.le.eventuallyLE hsub1)
  change (∫⁻ t in Iic x ∩ F.interiorInterval, ENNReal.ofReal (F.f t)).toReal = _
  rw [Measure.restrict_congr_set hset]
  have hint : IntegrableOn F.f (Ioo F.θMin x) volume := F.integrableOn_f.mono_set hsubI
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo F.θMin x)] F.f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (F.f_pos t (hsubI ht).1 (hsubI ht).2).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hnn)]

/-- `F.cdfFn` is continuous on $\mathbb R$. -/
theorem continuous_cdfFn (F : RegularValueDist) : Continuous F.cdfFn := by
  have := F.nullSingletonClass
  exact continuous_cdf_of_nullSingletonClass F.μ

private theorem Ioo_subset_interiorInterval (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) :
    Ioo a b ⊆ F.interiorInterval := fun _ ht ↦
  ⟨ha.1.trans_lt ht.1,
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (F.θMin_nonneg.trans (ha.1.trans ht.1.le))).mpr
      ht.2).trans_le hb.2⟩

private theorem intervalIntegrable_f (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) :
    IntervalIntegrable F.f volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (F.integrableOn_f.mono_set (F.Ioo_subset_interiorInterval ha hb))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (F.integrableOn_f.mono_set (F.Ioo_subset_interiorInterval hb ha))).symm

/-- `F.cdfFn` is strictly increasing on `F.supportInterval`. -/
theorem strictMonoOn_cdfFn (F : RegularValueDist) :
    StrictMonoOn F.cdfFn F.supportInterval := by
  intro x hx y hy hxy
  rw [F.cdfFn_eq_integral hx, F.cdfFn_eq_integral hy]
  have hmin : F.θMin ∈ F.supportInterval := ⟨le_rfl, F.θMin_lt_θMax.le⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (F.intervalIntegrable_f hmin hx) (F.intervalIntegrable_f hx hy)
  rw [← hsplit]
  have hsub := F.Ioo_subset_interiorInterval hx hy
  have hpos : 0 < ∫ t in x..y, F.f t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (F.intervalIntegrable_f hx hy)
      (fun t ht ↦ F.f_pos t (hsub ht).1 (hsub ht).2) hxy
  linarith

/-- `F.cdfFn x < 1` whenever `ENNReal.ofReal x < F.θMax`. -/
theorem cdfFn_lt_one (F : RegularValueDist) {x : ℝ} (hx : ENNReal.ofReal x < F.θMax) :
    F.cdfFn x < 1 := by
  rcases le_or_gt x F.θMin with hle | hgt
  · rw [F.cdfFn_of_le_θMin hle]; exact zero_lt_one
  · have hx_supp : x ∈ F.supportInterval := ⟨hgt.le, hx.le⟩
    by_cases h : F.θMax = ⊤
    · have hy_supp : x + 1 ∈ F.supportInterval := ⟨by linarith, h ▸ le_top⟩
      exact (F.strictMonoOn_cdfFn hx_supp hy_supp (lt_add_one x)).trans_le (cdf_le_one F.μ (x + 1))
    · have hy_supp : F.θMax.toReal ∈ F.supportInterval :=
        ⟨(F.θMin_lt_toReal_θMax h).le, (ENNReal.ofReal_toReal h).le⟩
      exact (F.strictMonoOn_cdfFn hx_supp hy_supp ((F.ofReal_lt_θMax_iff h).mp hx)).trans_le
        (cdf_le_one F.μ F.θMax.toReal)

/-- `F.cdfFn` has derivative `F.f x` at every interior point `x ∈ F.interiorInterval`. -/
theorem hasDerivAt_cdfFn (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.interiorInterval) :
    HasDerivAt F.cdfFn (F.f x) x := by
  have hmin : F.θMin ∈ F.supportInterval := ⟨le_rfl, F.θMin_lt_θMax.le⟩
  have hint : IntervalIntegrable F.f volume F.θMin x :=
    F.intervalIntegrable_f hmin ⟨hx.1.le, hx.2.le⟩
  have hnhds := F.isOpen_interiorInterval.mem_nhds hx
  have hmeas : StronglyMeasurableAtFilter F.f (𝓝 x) volume :=
    ⟨F.interiorInterval, hnhds,
      F.f_continuousOn.aestronglyMeasurable F.isOpen_interiorInterval.measurableSet⟩
  have hcont : ContinuousAt F.f x := F.f_continuousOn.continuousAt hnhds
  refine (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  exact F.cdfFn_eq_integral ⟨hy.1.le, hy.2.le⟩

/-- `F.survivalFn x > 0` whenever `ENNReal.ofReal x < F.θMax`. -/
theorem survivalFn_pos (F : RegularValueDist) {x : ℝ} (hx : ENNReal.ofReal x < F.θMax) :
    0 < F.survivalFn x :=
  sub_pos.mpr (F.cdfFn_lt_one hx)

/-- `F.survivalFn x = 0` whenever `F.θMax ≤ ENNReal.ofReal x`. -/
theorem survivalFn_of_θMax_le (F : RegularValueDist) {x : ℝ} (hx : F.θMax ≤ ENNReal.ofReal x) :
    F.survivalFn x = 0 :=
  sub_eq_zero.mpr (F.cdfFn_of_θMax_le hx).symm

/-- `F.survivalFn` is continuous on $\mathbb R$. -/
theorem continuous_survivalFn (F : RegularValueDist) : Continuous F.survivalFn :=
  continuous_const.sub F.continuous_cdfFn

/-- `F.hazardRate` is continuous on `F.interiorInterval`. -/
theorem continuousOn_hazardRate (F : RegularValueDist) :
    ContinuousOn F.hazardRate F.interiorInterval :=
  F.f_continuousOn.div F.continuous_survivalFn.continuousOn fun _ hx ↦ (F.survivalFn_pos hx.2).ne'

/-- `F.hazardRate` is strictly positive on `F.interiorInterval`. -/
theorem hazardRate_pos (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.interiorInterval) :
    0 < F.hazardRate x :=
  div_pos (F.f_pos x hx.1 hx.2) (F.survivalFn_pos hx.2)

/-- `F.quantileFn 0 = F.θMin`. -/
theorem quantileFn_zero (F : RegularValueDist) : F.quantileFn 0 = F.θMin := by
  rw [quantileFn, quantile, if_pos le_rfl, F.support_eq]
  by_cases h : F.θMax = ⊤
  · rw [F.supportInterval_eq_Ici h, csInf_Ici]
  · rw [F.supportInterval_eq_Icc h, csInf_Icc (F.θMin_lt_toReal_θMax h).le]

/-- Left inverse identity `F.quantileFn (F.cdfFn x) = x` on all of `F.supportInterval`. -/
theorem quantileFn_cdfFn (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.supportInterval) :
    F.quantileFn (F.cdfFn x) = x := by
  rcases hx.1.eq_or_lt with rfl | hgt
  · rw [F.cdfFn_of_le_θMin le_rfl, F.quantileFn_zero]
  · have hpos : 0 < F.cdfFn x := by
      rw [← F.cdfFn_of_le_θMin le_rfl]
      exact F.strictMonoOn_cdfFn ⟨le_rfl, F.θMin_lt_θMax.le⟩ hx hgt
    rw [quantileFn, quantile, if_neg (not_le_of_gt hpos)]
    have hset : {y : ℝ | F.cdfFn x ≤ cdf F.μ y} = Ici x := by
      ext y
      simp only [mem_ofPred_eq, mem_Ici]
      refine ⟨fun hy ↦ ?_, fun hy ↦ (cdf F.μ).mono hy⟩
      by_contra hlt
      push Not at hlt
      rcases le_or_gt y F.θMin with hyle | hygt
      · have hy0 : cdf F.μ y = 0 := F.cdfFn_of_le_θMin hyle
        linarith
      · have hy_supp : y ∈ F.supportInterval :=
          ⟨hygt.le, (ENNReal.ofReal_le_ofReal hlt.le).trans hx.2⟩
        exact not_le_of_gt (F.strictMonoOn_cdfFn hy_supp hx hlt) hy
    rw [hset, csInf_Ici]

private theorem exists_mem_halfOpenSupport_cdfFn_eq (F : RegularValueDist) {u : ℝ}
    (hu : u ∈ Ico 0 1) :
    ∃ x ∈ F.halfOpenSupport, F.cdfFn x = u := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.mp F.tendsto_cdfFn_atTop).1 u hu.2)
  let B := max F.θMin R
  have hivt := intermediate_value_Icc (le_max_left F.θMin R) F.continuous_cdfFn.continuousOn
  have hmem : u ∈ Icc (F.cdfFn F.θMin) (F.cdfFn B) := by
    rw [F.cdfFn_of_le_θMin le_rfl]
    exact ⟨hu.1, (hR B (le_max_right F.θMin R)).le⟩
  obtain ⟨x, hx, hFx⟩ := hivt hmem
  refine ⟨x, ⟨hx.1, lt_of_not_ge fun hge ↦ ?_⟩, hFx⟩
  have h1 := F.cdfFn_of_θMax_le hge
  linarith [hu.2]

/-- `F.quantileFn` maps `[0, 1)` into `F.halfOpenSupport`. -/
theorem quantileFn_mem_halfOpenSupport (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ico 0 1) :
    F.quantileFn u ∈ F.halfOpenSupport := by
  obtain ⟨x, hx, rfl⟩ := F.exists_mem_halfOpenSupport_cdfFn_eq hu
  rwa [F.quantileFn_cdfFn ⟨hx.1, hx.2.le⟩]

/-- Right inverse identity `F.cdfFn (F.quantileFn u) = u` for `u ∈ [0, 1)`. -/
theorem cdfFn_quantileFn (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ico 0 1) :
    F.cdfFn (F.quantileFn u) = u := by
  obtain ⟨x, hx, rfl⟩ := F.exists_mem_halfOpenSupport_cdfFn_eq hu
  rw [F.quantileFn_cdfFn ⟨hx.1, hx.2.le⟩]

/-- `F.quantileFn` maps `(0, 1)` into `F.interiorInterval`. -/
theorem quantileFn_mem_interiorInterval (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    F.quantileFn u ∈ F.interiorInterval := by
  have hq := F.quantileFn_mem_halfOpenSupport ⟨hu.1.le, hu.2⟩
  refine ⟨lt_of_not_ge fun hle ↦ ?_, hq.2⟩
  have h0 := F.cdfFn_of_le_θMin hle
  rw [F.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩] at h0
  linarith [hu.1]

/-- When `F.θMax ≠ ⊤`, `F.quantileFn 1 = F.θMax.toReal`. -/
theorem quantileFn_one_of_ne_top (F : RegularValueDist) (h : F.θMax ≠ ⊤) :
    F.quantileFn 1 = F.θMax.toReal := by
  have hx : F.θMax.toReal ∈ F.supportInterval :=
    ⟨(F.θMin_lt_toReal_θMax h).le, (ENNReal.ofReal_toReal h).le⟩
  rw [← F.cdfFn_of_θMax_le (ENNReal.ofReal_toReal h).ge]
  exact F.quantileFn_cdfFn hx

/-- `F.quantileFn` is continuous on `[0, 1)`. -/
theorem continuousOn_quantileFn (F : RegularValueDist) :
    ContinuousOn F.quantileFn (Ico 0 1) := by
  have : OrdConnected F.halfOpenSupport :=
    ⟨fun _ hx _ hy _ hz ↦ ⟨hx.1.trans hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy.2⟩⟩
  let e : F.halfOpenSupport ≃o Ico (0 : ℝ) 1 :=
    { toFun := fun x ↦ ⟨F.cdfFn x.1, cdf_nonneg F.μ x.1, F.cdfFn_lt_one x.2.2⟩
      invFun := fun u ↦ ⟨F.quantileFn u.1, F.quantileFn_mem_halfOpenSupport u.2⟩
      left_inv := fun x ↦ Subtype.ext (F.quantileFn_cdfFn ⟨x.2.1, x.2.2.le⟩)
      right_inv := fun u ↦ Subtype.ext (F.cdfFn_quantileFn u.2)
      map_rel_iff' := fun {x y} ↦
        F.strictMonoOn_cdfFn.le_iff_le ⟨x.2.1, x.2.2.le⟩ ⟨y.2.1, y.2.2.le⟩ }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.symm.continuous

/-- `F.quantileFn` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_quantileFn (F : RegularValueDist) :
    StrictMonoOn F.quantileFn (Ico 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hle
  push Not at hle
  have hcdf : F.cdfFn (F.quantileFn u₂) ≤ F.cdfFn (F.quantileFn u₁) := (cdf F.μ).mono hle
  rw [F.cdfFn_quantileFn hu₁, F.cdfFn_quantileFn hu₂] at hcdf
  exact not_le_of_gt hlt hcdf

/-- As $u \uparrow 1$, `ENNReal.ofReal (F.quantileFn u)` tends to `F.θMax`. -/
theorem tendsto_ofReal_quantileFn_left_one (F : RegularValueDist) :
    Tendsto (fun u ↦ ENNReal.ofReal (F.quantileFn u)) (𝓝[<] 1) (𝓝 F.θMax) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have ha_ne : a ≠ ⊤ := (lt_of_lt_of_le ha le_top).ne
    let m := max F.θMin a.toReal
    have hm : m ∈ F.halfOpenSupport := by
      refine ⟨le_max_left _ _, ?_⟩
      dsimp [m]
      rcases max_choice F.θMin a.toReal with heq | heq <;> rw [heq]
      · exact F.θMin_lt_θMax
      · rwa [ENNReal.ofReal_toReal ha_ne]
    have hcm : F.cdfFn m ∈ Ico (0 : ℝ) 1 := ⟨cdf_nonneg F.μ m, F.cdfFn_lt_one hm.2⟩
    filter_upwards [Ioo_mem_nhdsLT hcm.2] with u hu
    have hu_mem : u ∈ Ico (0 : ℝ) 1 := ⟨hcm.1.trans hu.1.le, hu.2⟩
    have hm_lt : m < F.quantileFn u := by
      have hlt := F.strictMonoOn_quantileFn hcm hu_mem hu.1
      rwa [F.quantileFn_cdfFn ⟨hm.1, hm.2.le⟩] at hlt
    rw [← ENNReal.ofReal_toReal ha_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
      ((le_max_right F.θMin a.toReal).trans_lt hm_lt)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (F.quantileFn_mem_halfOpenSupport ⟨hu.1.le, hu.2⟩).2.trans ha

private theorem cdfFn_quantileFn_Icc (F : RegularValueDist) (h : F.θMax ≠ ⊤) {u : ℝ}
    (hu : u ∈ Icc 0 1) :
    F.cdfFn (F.quantileFn u) = u := by
  rcases hu.2.eq_or_lt with rfl | hlt
  · rw [F.quantileFn_one_of_ne_top h]
    exact F.cdfFn_of_θMax_le (ENNReal.ofReal_toReal h).ge
  · exact F.cdfFn_quantileFn ⟨hu.1, hlt⟩

private theorem quantileFn_mem_supportInterval_Icc (F : RegularValueDist) (h : F.θMax ≠ ⊤) {u : ℝ}
    (hu : u ∈ Icc 0 1) :
    F.quantileFn u ∈ F.supportInterval := by
  rcases hu.2.eq_or_lt with rfl | hlt
  · rw [F.quantileFn_one_of_ne_top h]
    exact ⟨(F.θMin_lt_toReal_θMax h).le, (ENNReal.ofReal_toReal h).le⟩
  · have hq := F.quantileFn_mem_halfOpenSupport ⟨hu.1, hlt⟩
    exact ⟨hq.1, hq.2.le⟩

/-- When `F.θMax ≠ ⊤`, `F.quantileFn` is continuous on the closed unit interval `[0, 1]`. -/
theorem continuousOn_quantileFn_Icc (F : RegularValueDist) (h : F.θMax ≠ ⊤) :
    ContinuousOn F.quantileFn (Icc 0 1) := by
  have : OrdConnected F.supportInterval :=
    ⟨fun _ hx _ hy _ hz ↦ ⟨hx.1.trans hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans hy.2⟩⟩
  let e : F.supportInterval ≃o Icc (0 : ℝ) 1 :=
    { toFun := fun x ↦ ⟨F.cdfFn x.1, cdf_nonneg F.μ x.1, cdf_le_one F.μ x.1⟩
      invFun := fun u ↦ ⟨F.quantileFn u.1, F.quantileFn_mem_supportInterval_Icc h u.2⟩
      left_inv := fun x ↦ Subtype.ext (F.quantileFn_cdfFn x.2)
      right_inv := fun u ↦ Subtype.ext (F.cdfFn_quantileFn_Icc h u.2)
      map_rel_iff' := fun {x y} ↦ F.strictMonoOn_cdfFn.le_iff_le x.2 y.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.symm.continuous

/-- When `F.θMax ≠ ⊤`, `F.quantileFn` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_quantileFn_Icc (F : RegularValueDist) (h : F.θMax ≠ ⊤) :
    StrictMonoOn F.quantileFn (Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hle
  push Not at hle
  have hcdf : F.cdfFn (F.quantileFn u₂) ≤ F.cdfFn (F.quantileFn u₁) := (cdf F.μ).mono hle
  rw [F.cdfFn_quantileFn_Icc h hu₁, F.cdfFn_quantileFn_Icc h hu₂] at hcdf
  exact not_le_of_gt hlt hcdf

end RegularValueDist

/-! ## 2. `EscalationTech`, `actionPayoff`, and the `expTech` Hazard Isomorphism -/

namespace EscalationTech

private theorem toReal_tMax_pos (G : EscalationTech) (h : G.tMax ≠ ⊤) :
    0 < G.tMax.toReal :=
  ENNReal.toReal_pos G.tMax_pos.ne' h

private theorem ofReal_lt_tMax_iff (G : EscalationTech) (h : G.tMax ≠ ⊤) {t : ℝ} :
    ENNReal.ofReal t < G.tMax ↔ t < G.tMax.toReal := by
  refine ⟨fun ht ↦ lt_of_not_ge fun hge ↦ not_le_of_gt ht
    ((ENNReal.ofReal_toReal h).symm.trans_le (ENNReal.ofReal_le_ofReal hge)), fun ht ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [ENNReal.ofReal_eq_zero.mpr ht0]
    exact G.tMax_pos
  · rw [← ENNReal.ofReal_toReal h]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mpr ht

/-- `G.μ` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous (G : EscalationTech) : G.μ ≪ volume := by
  rw [G.μ_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- `G.μ` assigns zero mass to singletons. -/
theorem nullSingletonClass (G : EscalationTech) : NullSingletonClass G.μ :=
  ⟨fun x ↦ G.absolutelyContinuous (measure_singleton x)⟩

/-- `G.interiorInterval` is open in $\mathbb R$. -/
theorem isOpen_interiorInterval (G : EscalationTech) : IsOpen G.interiorInterval := by
  by_cases h : G.tMax = ⊤
  · have heq : G.interiorInterval = Ioi 0 := by
      ext t; simp [interiorInterval, h, ENNReal.ofReal_lt_top]
    rw [heq]; exact isOpen_Ioi
  · have heq : G.interiorInterval = Ioo 0 G.tMax.toReal := by
      ext t; simp [interiorInterval, G.ofReal_lt_tMax_iff h]
    rw [heq]; exact isOpen_Ioo

/-- `G.μ` assigns zero mass outside `G.interiorInterval`. -/
theorem measure_compl_interiorInterval (G : EscalationTech) :
    G.μ G.interiorIntervalᶜ = 0 := by
  have hm := G.isOpen_interiorInterval.measurableSet.compl
  rw [G.μ_eq_withDensity, ← interiorInterval, withDensity_apply _ hm,
    Measure.restrict_restrict hm, compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- `G.μ` assigns zero mass outside `G.halfOpenSupport`. -/
theorem measure_compl_halfOpenSupport (G : EscalationTech) :
    G.μ G.halfOpenSupportᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr fun _ ht ↦ ⟨ht.1.le, ht.2⟩)
    G.measure_compl_interiorInterval

/-- The density `G.g` is integrable on `G.interiorInterval`. -/
theorem integrableOn_g (G : EscalationTech) :
    IntegrableOn G.g G.interiorInterval volume := by
  have hm := G.isOpen_interiorInterval.measurableSet
  refine ⟨G.g_continuousOn.aestronglyMeasurable hm, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun t ↦ ‖G.g t‖ₑ) =ᵐ[volume.restrict G.interiorInterval]
      fun t ↦ ENNReal.ofReal (G.g t) := by
    filter_upwards [ae_restrict_mem hm] with t ht
    exact Real.enorm_eq_ofReal (G.g_pos t ht.1 ht.2).le
  rw [lintegral_congr_ae hcongr]
  have huniv : ∫⁻ t in G.interiorInterval, ENNReal.ofReal (G.g t) = G.μ univ := by
    rw [G.μ_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  rw [huniv, measure_univ]
  exact ENNReal.one_lt_top

/-- `G.cdfFn t = 0` for `t ≤ 0`. -/
theorem cdfFn_of_nonpos (G : EscalationTech) {t : ℝ} (ht : t ≤ 0) :
    G.cdfFn t = 0 := by
  rw [cdfFn, cdf_eq_real, measureReal_def, G.μ_eq_withDensity,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hempty : Iic t ∩ G.interiorInterval = ∅ := by
    ext s
    simp only [mem_inter_iff, mem_Iic, interiorInterval, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and]
    intro hst hs0 _
    linarith
  change (∫⁻ s in Iic t ∩ G.interiorInterval, ENNReal.ofReal (G.g s)).toReal = 0
  simp [hempty]

/-- `G.cdfFn t = 1` whenever `G.tMax ≤ ENNReal.ofReal t`. -/
theorem cdfFn_of_tMax_le (G : EscalationTech) {t : ℝ} (ht : G.tMax ≤ ENNReal.ofReal t) :
    G.cdfFn t = 1 := by
  rw [cdfFn, cdf_eq_real, measureReal_def]
  have hcompl : G.μ (Iic t)ᶜ = 0 := by
    rw [compl_Iic, G.μ_eq_withDensity, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hempty : Ioi t ∩ G.interiorInterval = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_Ioi, interiorInterval, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_and]
      intro hts _ hsmax
      exact not_le_of_gt hsmax (ht.trans (ENNReal.ofReal_le_ofReal hts.le))
    change ∫⁻ s in Ioi t ∩ G.interiorInterval, ENNReal.ofReal (G.g s) = 0
    simp [hempty]
  have hadd := measure_add_measure_compl (μ := G.μ) (s := Iic t) measurableSet_Iic
  rw [hcompl, add_zero, measure_univ] at hadd
  rw [hadd, ENNReal.toReal_one]

/-- Integral representation of `G.cdfFn t` whenever `0 ≤ t` and `ENNReal.ofReal t ≤ G.tMax`. -/
theorem cdfFn_eq_integral_of_le (G : EscalationTech) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ENNReal.ofReal t ≤ G.tMax) :
    G.cdfFn t = ∫ s in (0 : ℝ)..t, G.g s := by
  rw [cdfFn, cdf_eq_real, measureReal_def, G.μ_eq_withDensity,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    intervalIntegral.integral_of_le ht0, integral_Ioc_eq_integral_Ioo]
  have hsubI : Ioo 0 t ⊆ G.interiorInterval := fun s hs ↦
    ⟨hs.1, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.1.le).mpr hs.2).trans_le ht⟩
  have hset : (Iic t ∩ G.interiorInterval : Set ℝ) =ᵐ[volume] (Ioo 0 t : Set ℝ) := by
    have hsub1 : Ioo 0 t ⊆ Iic t ∩ G.interiorInterval := fun s hs ↦ ⟨hs.2.le, hsubI hs⟩
    have hsub2 : Iic t ∩ G.interiorInterval ⊆ Ioc 0 t := fun s hs ↦ ⟨hs.2.1, hs.1⟩
    exact EventuallyLE.antisymm
      ((LE.le.eventuallyLE hsub2).trans Ioo_ae_eq_Ioc.symm.le)
      (LE.le.eventuallyLE hsub1)
  change (∫⁻ s in Iic t ∩ G.interiorInterval, ENNReal.ofReal (G.g s)).toReal = _
  rw [Measure.restrict_congr_set hset]
  have hint : IntegrableOn G.g (Ioo 0 t) volume := G.integrableOn_g.mono_set hsubI
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] G.g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (G.g_pos s (hsubI hs).1 (hsubI hs).2).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hnn)]

/-- On `G.halfOpenSupport`, `G.cdfFn t` equals `∫ s in 0..t, G.g s`. -/
theorem cdfFn_eq_integral (G : EscalationTech) {t : ℝ} (ht : t ∈ G.halfOpenSupport) :
    G.cdfFn t = ∫ s in (0 : ℝ)..t, G.g s :=
  G.cdfFn_eq_integral_of_le ht.1 ht.2.le

/-- `G.cdfFn` is continuous on $\mathbb R$. -/
theorem continuous_cdfFn (G : EscalationTech) : Continuous G.cdfFn := by
  have := G.nullSingletonClass
  exact continuous_cdf_of_nullSingletonClass G.μ

/-- `G.survivalFn` is continuous on $\mathbb R$. -/
theorem continuous_survivalFn (G : EscalationTech) : Continuous G.survivalFn :=
  continuous_const.sub G.continuous_cdfFn

/-- `G.survivalFn t = 1` for `t ≤ 0`. -/
theorem survivalFn_of_nonpos (G : EscalationTech) {t : ℝ} (ht : t ≤ 0) :
    G.survivalFn t = 1 := by
  rw [survivalFn, survival, ← cdfFn, G.cdfFn_of_nonpos ht, sub_zero]

/-- `G.survivalFn t = 0` whenever `G.tMax ≤ ENNReal.ofReal t`. -/
theorem survivalFn_of_tMax_le (G : EscalationTech) {t : ℝ} (ht : G.tMax ≤ ENNReal.ofReal t) :
    G.survivalFn t = 0 :=
  sub_eq_zero.mpr (G.cdfFn_of_tMax_le ht).symm

private theorem Ioo_subset_interiorInterval (G : EscalationTech) {a b : ℝ}
    (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ G.tMax) (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ G.tMax) :
    Ioo a b ⊆ G.interiorInterval := fun _ hs ↦
  ⟨ha.1.trans_lt hs.1,
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ha.1.trans hs.1.le)).mpr hs.2).trans_le hb.2⟩

private theorem intervalIntegrable_g (G : EscalationTech) {a b : ℝ}
    (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ G.tMax) (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ G.tMax) :
    IntervalIntegrable G.g volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (G.integrableOn_g.mono_set (G.Ioo_subset_interiorInterval ha hb))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (G.integrableOn_g.mono_set (G.Ioo_subset_interiorInterval hb ha))).symm

/-- `G.cdfFn` is strictly increasing on `{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ G.tMax}`. -/
theorem strictMonoOn_cdfFn (G : EscalationTech) :
    StrictMonoOn G.cdfFn {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ G.tMax} := by
  intro x hx y hy hxy
  rw [G.cdfFn_eq_integral_of_le hx.1 hx.2, G.cdfFn_eq_integral_of_le hy.1 hy.2]
  have h0 : 0 ≤ (0 : ℝ) ∧ ENNReal.ofReal 0 ≤ G.tMax := ⟨le_rfl, by simp⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (G.intervalIntegrable_g h0 hx) (G.intervalIntegrable_g hx hy)]
  have hsub := G.Ioo_subset_interiorInterval hx hy
  have hpos : 0 < ∫ s in x..y, G.g s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (G.intervalIntegrable_g hx hy)
      (fun s hs ↦ G.g_pos s (hsub hs).1 (hsub hs).2) hxy
  linarith

/-- `G.survivalFn` is strictly decreasing on `{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ G.tMax}`. -/
theorem strictAntiOn_survivalFn (G : EscalationTech) :
    StrictAntiOn G.survivalFn {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ G.tMax} := by
  intro x hx y hy hxy
  simp only [survivalFn, survival, sub_lt_sub_iff_left]
  exact G.strictMonoOn_cdfFn hx hy hxy

/-- `G.survivalFn t > 0` whenever `ENNReal.ofReal t < G.tMax`. -/
theorem survivalFn_pos (G : EscalationTech) {t : ℝ} (ht : ENNReal.ofReal t < G.tMax) :
    0 < G.survivalFn t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [G.survivalFn_of_nonpos ht0]; exact zero_lt_one
  · rw [survivalFn, survival, sub_pos]
    have ht_supp : t ∈ {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ G.tMax} := ⟨ht0.le, ht.le⟩
    by_cases h : G.tMax = ⊤
    · have hy_supp : t + 1 ∈ {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ G.tMax} :=
        ⟨by linarith, h ▸ le_top⟩
      exact (G.strictMonoOn_cdfFn ht_supp hy_supp (lt_add_one t)).trans_le
        (cdf_le_one G.μ (t + 1))
    · have hy_supp : G.tMax.toReal ∈ {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ G.tMax} :=
        ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h).le⟩
      exact (G.strictMonoOn_cdfFn ht_supp hy_supp ((G.ofReal_lt_tMax_iff h).mp ht)).trans_le
        (cdf_le_one G.μ G.tMax.toReal)

/-- `G.survivalFn` tends to $0$ at $+\infty$. -/
theorem tendsto_survivalFn_atTop (G : EscalationTech) :
    Tendsto G.survivalFn atTop (𝓝 0) := by
  unfold survivalFn survival
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop G.μ)

/-- `G.survivalFn` has derivative `-G.g t` on `G.interiorInterval`. -/
theorem hasDerivAt_survivalFn (G : EscalationTech) {t : ℝ} (ht : t ∈ G.interiorInterval) :
    HasDerivAt G.survivalFn (-G.g t) t := by
  have hint : IntervalIntegrable G.g volume 0 t :=
    G.intervalIntegrable_g ⟨le_rfl, by simp⟩ ⟨ht.1.le, ht.2.le⟩
  have hnhds := G.isOpen_interiorInterval.mem_nhds ht
  have hmeas : StronglyMeasurableAtFilter G.g (𝓝 t) volume :=
    ⟨G.interiorInterval, hnhds,
      G.g_continuousOn.aestronglyMeasurable G.isOpen_interiorInterval.measurableSet⟩
  have hcont : ContinuousAt G.g t := G.g_continuousOn.continuousAt hnhds
  have hderiv_cdf : HasDerivAt G.cdfFn (G.g t) t := by
    refine (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with s hs
    exact G.cdfFn_eq_integral_of_le hs.1.le hs.2.le
  exact hderiv_cdf.const_sub 1

/-- `G.hazardClock` has derivative `G.hazardRate t` on `G.interiorInterval`. -/
theorem hasDerivAt_hazardClock (G : EscalationTech) {t : ℝ} (ht : t ∈ G.interiorInterval) :
    HasDerivAt G.hazardClock (G.hazardRate t) t := by
  have hlog := ((G.hasDerivAt_survivalFn ht).log (G.survivalFn_pos ht.2).ne').neg
  have heq : -(-G.g t / G.survivalFn t) = G.hazardRate t := by unfold hazardRate; ring
  rw [heq] at hlog
  exact hlog.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private theorem invHazardClock_eq_of_survivalFn_eq (G : EscalationTech) {t b : ℝ}
    (ht : t ∈ G.halfOpenSupport) (heq : G.survivalFn t = Real.exp (-b)) :
    G.invHazardClock b = t := by
  rw [invHazardClock]
  have hset : {s : ℝ | 0 ≤ s ∧ G.survivalFn s ≤ Real.exp (-b)} = Ici t := by
    ext s
    simp only [mem_ofPred_eq, mem_Ici]
    refine ⟨fun ⟨hs0, hsle⟩ ↦ ?_, fun hts ↦ ⟨ht.1.trans hts, ?_⟩⟩
    · by_contra hlt
      push Not at hlt
      have hs_supp : s ∈ {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r ≤ G.tMax} :=
        ⟨hs0, (ENNReal.ofReal_le_ofReal hlt.le).trans ht.2.le⟩
      have hgt := G.strictAntiOn_survivalFn hs_supp ⟨ht.1, ht.2.le⟩ hlt
      linarith
    · rw [← heq]
      exact sub_le_sub_left ((cdf G.μ).mono hts) 1
  rw [hset, csInf_Ici]

private theorem exists_mem_halfOpenSupport_survivalFn_eq_exp_neg (G : EscalationTech) {b : ℝ}
    (hb : 0 ≤ b) :
    ∃ t ∈ G.halfOpenSupport, G.survivalFn t = Real.exp (-b) := by
  have hexp_pos : 0 < Real.exp (-b) := Real.exp_pos (-b)
  have hexp_le_one : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_order.mp G.tendsto_survivalFn_atTop).2 (Real.exp (-b)) hexp_pos)
  let T := max 0 R
  have hivt := intermediate_value_Icc' (le_max_left 0 R) G.continuous_survivalFn.continuousOn
  have hmem : Real.exp (-b) ∈ Icc (G.survivalFn T) (G.survivalFn 0) := by
    rw [G.survivalFn_of_nonpos le_rfl]
    exact ⟨(hR T (le_max_right 0 R)).le, hexp_le_one⟩
  obtain ⟨t, ht, hSt⟩ := hivt hmem
  refine ⟨t, ⟨ht.1, lt_of_not_ge fun hge ↦ ?_⟩, hSt⟩
  have h0 := G.survivalFn_of_tMax_le hge
  linarith

/-- `G.invHazardClock` maps `[0, ∞)` into `G.halfOpenSupport`. -/
theorem invHazardClock_mem_halfOpenSupport (G : EscalationTech) {b : ℝ} (hb : 0 ≤ b) :
    G.invHazardClock b ∈ G.halfOpenSupport := by
  obtain ⟨t, ht, hSt⟩ := G.exists_mem_halfOpenSupport_survivalFn_eq_exp_neg hb
  rwa [G.invHazardClock_eq_of_survivalFn_eq ht hSt]

/-- `G.invHazardClock b ≥ 0` for `b ≥ 0`. -/
theorem invHazardClock_nonneg (G : EscalationTech) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ G.invHazardClock b :=
  (G.invHazardClock_mem_halfOpenSupport hb).1

/-- `G.invHazardClock 0 = 0`. -/
theorem invHazardClock_zero (G : EscalationTech) : G.invHazardClock 0 = 0 := by
  refine G.invHazardClock_eq_of_survivalFn_eq ⟨le_rfl, by simpa using G.tMax_pos⟩ ?_
  simp [G.survivalFn_of_nonpos le_rfl]

/-- `G.survivalFn (G.invHazardClock b) = Real.exp (-b)` for `b ≥ 0`. -/
theorem survivalFn_invHazardClock (G : EscalationTech) {b : ℝ} (hb : 0 ≤ b) :
    G.survivalFn (G.invHazardClock b) = Real.exp (-b) := by
  obtain ⟨t, ht, hSt⟩ := G.exists_mem_halfOpenSupport_survivalFn_eq_exp_neg hb
  rwa [G.invHazardClock_eq_of_survivalFn_eq ht hSt]

/-- `G.hazardClock (G.invHazardClock b) = b` for `b ≥ 0`. -/
theorem hazardClock_invHazardClock (G : EscalationTech) {b : ℝ} (hb : 0 ≤ b) :
    G.hazardClock (G.invHazardClock b) = b := by
  simp [hazardClock, G.survivalFn_invHazardClock hb]

/-- `G.invHazardClock (G.hazardClock t) = t` for `t ∈ G.halfOpenSupport`. -/
theorem invHazardClock_hazardClock (G : EscalationTech) {t : ℝ} (ht : t ∈ G.halfOpenSupport) :
    G.invHazardClock (G.hazardClock t) = t := by
  refine G.invHazardClock_eq_of_survivalFn_eq ht ?_
  simp [hazardClock, Real.exp_log (G.survivalFn_pos ht.2)]

/-- `G.hazardClock t ≥ 0` for `t ∈ G.halfOpenSupport`. -/
theorem hazardClock_nonneg (G : EscalationTech) {t : ℝ} (ht : t ∈ G.halfOpenSupport) :
    0 ≤ G.hazardClock t := by
  rw [hazardClock, Left.nonneg_neg_iff]
  have hle : G.survivalFn t ≤ 1 := by
    rw [← G.survivalFn_of_nonpos le_rfl]
    exact sub_le_sub_left ((cdf G.μ).mono ht.1) 1
  exact Real.log_nonpos (G.survivalFn_pos ht.2).le hle

/-- `G.hazardClock` is strictly increasing on `G.halfOpenSupport`. -/
theorem strictMonoOn_hazardClock (G : EscalationTech) :
    StrictMonoOn G.hazardClock G.halfOpenSupport := by
  intro x hx y hy hxy
  rw [hazardClock, hazardClock, neg_lt_neg_iff]
  exact Real.log_lt_log (G.survivalFn_pos hy.2)
    (G.strictAntiOn_survivalFn ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy)

/-- `G.invHazardClock` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_invHazardClock (G : EscalationTech) :
    StrictMonoOn G.invHazardClock (Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  by_contra hle
  push Not at hle
  have hmon := G.strictMonoOn_hazardClock.monotoneOn
    (G.invHazardClock_mem_halfOpenSupport hb₂) (G.invHazardClock_mem_halfOpenSupport hb₁) hle
  rw [G.hazardClock_invHazardClock hb₁, G.hazardClock_invHazardClock hb₂] at hmon
  exact not_le_of_gt hlt hmon

/-- `G.invHazardClock` is continuous on `[0, ∞)`. -/
theorem continuousOn_invHazardClock (G : EscalationTech) :
    ContinuousOn G.invHazardClock (Ici 0) := by
  have : OrdConnected G.halfOpenSupport :=
    ⟨fun _ hx _ hy _ hz ↦ ⟨hx.1.trans hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy.2⟩⟩
  let e : G.halfOpenSupport ≃o Ici (0 : ℝ) :=
    { toFun := fun t ↦ ⟨G.hazardClock t.1, G.hazardClock_nonneg t.2⟩
      invFun := fun b ↦ ⟨G.invHazardClock b.1, G.invHazardClock_mem_halfOpenSupport b.2⟩
      left_inv := fun t ↦ Subtype.ext (G.invHazardClock_hazardClock t.2)
      right_inv := fun b ↦ Subtype.ext (G.hazardClock_invHazardClock b.2)
      map_rel_iff' := fun {x y} ↦ G.strictMonoOn_hazardClock.le_iff_le x.2 y.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.symm.continuous

/-- Derivative of `G.invHazardClock` on `(0, ∞)`. -/
theorem hasDerivAt_invHazardClock (G : EscalationTech) {b : ℝ} (hb : 0 < b) :
    HasDerivAt G.invHazardClock (1 / G.hazardRate (G.invHazardClock b)) b := by
  have hcont : ContinuousAt G.invHazardClock b :=
    G.continuousOn_invHazardClock.continuousAt (Ici_mem_nhds hb)
  have ht_pos : 0 < G.invHazardClock b := by
    rw [← G.invHazardClock_zero]
    exact G.strictMonoOn_invHazardClock self_mem_Ici hb.le hb
  have ht_mem : G.invHazardClock b ∈ G.interiorInterval :=
    ⟨ht_pos, (G.invHazardClock_mem_halfOpenSupport hb.le).2⟩
  have hf : HasDerivAt G.hazardClock (G.hazardRate (G.invHazardClock b)) (G.invHazardClock b) :=
    G.hasDerivAt_hazardClock ht_mem
  have hf_ne : G.hazardRate (G.invHazardClock b) ≠ 0 :=
    (div_pos (G.g_pos _ ht_mem.1 ht_mem.2) (G.survivalFn_pos ht_mem.2)).ne'
  have hfg : ∀ᶠ y in 𝓝 b, G.hazardClock (G.invHazardClock y) = y := by
    filter_upwards [Ici_mem_nhds hb] with y hy
    exact G.hazardClock_invHazardClock hy
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse hcont hf hf_ne hfg

/-- As $b \to +\infty$, `ENNReal.ofReal (G.invHazardClock b)` tends to `G.tMax`. -/
theorem tendsto_ofReal_invHazardClock_atTop (G : EscalationTech) :
    Tendsto (fun b ↦ ENNReal.ofReal (G.invHazardClock b)) atTop (𝓝 G.tMax) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have ha_ne : a ≠ ⊤ := (lt_of_lt_of_le ha le_top).ne
    have ha_mem : a.toReal ∈ G.halfOpenSupport :=
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal ha_ne]⟩
    let B := G.hazardClock a.toReal + 1
    have hB_pos : 0 ≤ B := add_nonneg (G.hazardClock_nonneg ha_mem) zero_le_one
    filter_upwards [Ici_mem_atTop B] with b hb
    have hlt : a.toReal < G.invHazardClock b := by
      calc a.toReal = G.invHazardClock (G.hazardClock a.toReal) :=
            (G.invHazardClock_hazardClock ha_mem).symm
        _ < G.invHazardClock B := G.strictMonoOn_invHazardClock
            (G.hazardClock_nonneg ha_mem) hB_pos (lt_add_one _)
        _ ≤ G.invHazardClock b := G.strictMonoOn_invHazardClock.monotoneOn hB_pos
            (hB_pos.trans hb) hb
    rw [← ENNReal.ofReal_toReal ha_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hlt
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with b hb
    exact (G.invHazardClock_mem_halfOpenSupport hb).2.trans ha

/-- `G.extSurvivalFn` is continuous on `[0, ∞]` (`ℝ≥0∞`). -/
theorem continuous_extSurvivalFn (G : EscalationTech) : Continuous G.extSurvivalFn := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : a = ⊤
  · subst ha
    rw [ContinuousAt, Filter.tendsto_def]
    intro U hU
    have hU0 : (0 : ℝ) ∈ U := by simpa [extSurvivalFn] using mem_of_mem_nhds hU
    obtain ⟨R, hR⟩ := eventually_atTop.mp (G.tendsto_survivalFn_atTop hU)
    let M := max 0 R
    filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := M))] with x hx
    by_cases hx_top : x = ⊤
    · simpa [extSurvivalFn, hx_top] using hU0
    · simp only [mem_preimage, extSurvivalFn, hx_top, ↓reduceIte]
      have hMx : M ≤ x.toReal := by
        have hlt : (ENNReal.ofReal M).toReal ≤ x.toReal :=
          ENNReal.toReal_mono hx_top (mem_Ioi.mp hx).le
        rwa [ENNReal.toReal_ofReal (le_max_left 0 R)] at hlt
      exact hR x.toReal ((le_max_right 0 R).trans hMx)
  · have hopen : IsOpen {x : ℝ≥0∞ | x ≠ ⊤} := isOpen_ne_fun continuous_id continuous_const
    have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ G.survivalFn x.toReal) a :=
      G.continuous_survivalFn.continuousAt.comp (ENNReal.continuousAt_toReal ha)
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds ha] with x hx
    simp [extSurvivalFn, hx]

/-- `G.extSurvivalFn` is nonnegative everywhere on `[0, ∞]`. -/
theorem extSurvivalFn_nonneg (G : EscalationTech) (a : ℝ≥0∞) : 0 ≤ G.extSurvivalFn a := by
  by_cases ha : a = ⊤
  · simp [extSurvivalFn, ha]
  · simp only [extSurvivalFn, ha, ↓reduceIte, survivalFn, survival, sub_nonneg]
    exact cdf_le_one G.μ a.toReal

/-- `G.extSurvivalFn` is bounded above by $1$. -/
theorem extSurvivalFn_le_one (G : EscalationTech) (a : ℝ≥0∞) : G.extSurvivalFn a ≤ 1 := by
  by_cases ha : a = ⊤
  · simp [extSurvivalFn, ha]
  · simp only [extSurvivalFn, ha, ↓reduceIte, survivalFn, survival, sub_le_self_iff]
    exact cdf_nonneg G.μ a.toReal

/-- `G.extSurvivalFn` is antitone on `[0, ∞]`. -/
theorem antitone_extSurvivalFn (G : EscalationTech) : Antitone G.extSurvivalFn := by
  intro a b hab
  by_cases hb : b = ⊤
  · simpa [extSurvivalFn, hb] using G.extSurvivalFn_nonneg a
  · have ha : a ≠ ⊤ := (lt_of_le_of_lt hab (lt_top_iff_ne_top.mpr hb)).ne
    simp only [extSurvivalFn, ha, hb, ↓reduceIte, survivalFn, survival, sub_le_sub_iff_left]
    exact (cdf G.μ).mono (ENNReal.toReal_mono hb hab)

/-- `G.extSurvivalFn a = 0` iff `G.tMax ≤ a`. -/
theorem extSurvivalFn_eq_zero_iff (G : EscalationTech) {a : ℝ≥0∞} :
    G.extSurvivalFn a = 0 ↔ G.tMax ≤ a := by
  by_cases ha : a = ⊤
  · simp [extSurvivalFn, ha]
  · simp only [extSurvivalFn, ha, ↓reduceIte]
    refine ⟨fun h0 ↦ not_lt.mp fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · rw [← ENNReal.ofReal_toReal ha] at hlt
      exact (G.survivalFn_pos hlt).ne' h0
    · rw [← ENNReal.ofReal_toReal ha] at hle
      exact G.survivalFn_of_tMax_le hle

/-- `G.extSurvivalFn a > 0` iff `a < G.tMax`. -/
theorem extSurvivalFn_pos_iff (G : EscalationTech) {a : ℝ≥0∞} :
    0 < G.extSurvivalFn a ↔ a < G.tMax := by
  refine ⟨fun h ↦ not_le.mp fun hle ↦ (G.extSurvivalFn_eq_zero_iff.mpr hle ▸ h).false,
    fun h ↦ lt_of_le_of_ne (G.extSurvivalFn_nonneg a)
      (Ne.symm (G.extSurvivalFn_eq_zero_iff.not.mpr h.not_ge))⟩

/-- `G.extSurvivalFn` is strictly decreasing on `Iic G.tMax`. -/
theorem strictAntiOn_extSurvivalFn (G : EscalationTech) :
    StrictAntiOn G.extSurvivalFn (Iic G.tMax) := by
  intro a ha b hb hab
  have ha_lt : a < G.tMax := lt_of_lt_of_le hab hb
  have ha_ne : a ≠ ⊤ := (lt_of_lt_of_le ha_lt le_top).ne
  by_cases hb_top : b = ⊤
  · simpa [extSurvivalFn, hb_top] using G.extSurvivalFn_pos_iff.mpr ha_lt
  · simp only [extSurvivalFn, ha_ne, hb_top, ↓reduceIte]
    exact G.strictAntiOn_survivalFn
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal ha_ne]⟩
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal hb_top]⟩
      ((ENNReal.toReal_lt_toReal ha_ne hb_top).mpr hab)

/-- Maps a physical action $a \in [0, \infty]$ to its hazard-clock exposure in $[0, \infty]$,
collapsing $[G.\mathrm{tMax}, \infty]$ to `⊤`. -/
def toHazardAction (G : EscalationTech) (a : ℝ≥0∞) : ℝ≥0∞ :=
  if a < G.tMax then ENNReal.ofReal (G.hazardClock a.toReal) else ⊤

/-- Maps a hazard-clock exposure $b \in [0, \infty]$ back to a physical action in
$[0, G.\mathrm{tMax}]$, sending `⊤` to `G.tMax`. -/
def fromHazardAction (G : EscalationTech) (b : ℝ≥0∞) : ℝ≥0∞ :=
  if b = ⊤ then G.tMax else ENNReal.ofReal (G.invHazardClock b.toReal)

@[simp]
theorem toHazardAction_top (G : EscalationTech) : G.toHazardAction ⊤ = ⊤ := by
  simp [toHazardAction]

@[simp]
theorem fromHazardAction_top (G : EscalationTech) : G.fromHazardAction ⊤ = G.tMax := by
  simp [fromHazardAction]

/-- `G.toHazardAction` is monotone on `[0, ∞]`. -/
theorem monotone_toHazardAction (G : EscalationTech) : Monotone G.toHazardAction := by
  intro a₁ a₂ hle
  by_cases h₂ : a₂ < G.tMax
  · have h₁ : a₁ < G.tMax := lt_of_le_of_lt hle h₂
    have h₁_ne : a₁ ≠ ⊤ := (lt_of_lt_of_le h₁ le_top).ne
    have h₂_ne : a₂ ≠ ⊤ := (lt_of_lt_of_le h₂ le_top).ne
    simp only [toHazardAction, h₁, h₂, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (G.strictMonoOn_hazardClock.monotoneOn
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal h₁_ne]⟩
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal h₂_ne]⟩
      (ENNReal.toReal_mono h₂_ne hle))
  · simp [toHazardAction, h₂]

/-- `G.toHazardAction` is strictly increasing on `Iic G.tMax`. -/
theorem strictMonoOn_toHazardAction (G : EscalationTech) :
    StrictMonoOn G.toHazardAction (Iic G.tMax) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have h₁ : a₁ < G.tMax := lt_of_lt_of_le hlt ha₂
  have h₁_ne : a₁ ≠ ⊤ := (lt_of_lt_of_le h₁ le_top).ne
  have hm₁ : a₁.toReal ∈ G.halfOpenSupport :=
    ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal h₁_ne]⟩
  by_cases h₂ : a₂ < G.tMax
  · have h₂_ne : a₂ ≠ ⊤ := (lt_of_lt_of_le h₂ le_top).ne
    have hm₂ : a₂.toReal ∈ G.halfOpenSupport :=
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal h₂_ne]⟩
    simp only [toHazardAction, h₁, h₂, ↓reduceIte]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (G.hazardClock_nonneg hm₁)).mpr
      (G.strictMonoOn_hazardClock hm₁ hm₂ ((ENNReal.toReal_lt_toReal h₁_ne h₂_ne).mpr hlt))
  · simp [toHazardAction, h₁, h₂, ENNReal.ofReal_lt_top]

/-- `G.fromHazardAction` is strictly increasing on `[0, ∞]`. -/
theorem strictMono_fromHazardAction (G : EscalationTech) : StrictMono G.fromHazardAction := by
  intro b₁ b₂ hlt
  have hb₁ : b₁ ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
  by_cases hb₂ : b₂ = ⊤
  · simp only [fromHazardAction, hb₁, hb₂, ↓reduceIte]
    exact (G.invHazardClock_mem_halfOpenSupport ENNReal.toReal_nonneg).2
  · simp only [fromHazardAction, hb₁, hb₂, ↓reduceIte]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (G.invHazardClock_nonneg ENNReal.toReal_nonneg)).mpr
      (G.strictMonoOn_invHazardClock ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        ((ENNReal.toReal_lt_toReal hb₁ hb₂).mpr hlt))

/-- `G.toHazardAction` is Borel measurable. -/
theorem measurable_toHazardAction (G : EscalationTech) : Measurable G.toHazardAction :=
  G.monotone_toHazardAction.measurable

/-- `G.fromHazardAction` is Borel measurable. -/
theorem measurable_fromHazardAction (G : EscalationTech) : Measurable G.fromHazardAction :=
  G.strictMono_fromHazardAction.monotone.measurable

/-- `G.toHazardAction (G.fromHazardAction b) = b` for all `b ∈ [0, ∞]`. -/
theorem toHazardAction_fromHazardAction (G : EscalationTech) (b : ℝ≥0∞) :
    G.toHazardAction (G.fromHazardAction b) = b := by
  by_cases hb : b = ⊤
  · simp [fromHazardAction, toHazardAction, hb]
  · have hm := G.invHazardClock_mem_halfOpenSupport (b := b.toReal) ENNReal.toReal_nonneg
    simp only [fromHazardAction, hb, ↓reduceIte, toHazardAction, hm.2,
      ENNReal.toReal_ofReal hm.1, G.hazardClock_invHazardClock ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hb]

/-- `G.fromHazardAction (G.toHazardAction a) = a` whenever `a ≤ G.tMax`. -/
theorem fromHazardAction_toHazardAction (G : EscalationTech) {a : ℝ≥0∞} (ha : a ≤ G.tMax) :
    G.fromHazardAction (G.toHazardAction a) = a := by
  rcases ha.eq_or_lt with rfl | hlt
  · simp [toHazardAction, fromHazardAction]
  · have ha_ne : a ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
    have hm : a.toReal ∈ G.halfOpenSupport :=
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal ha_ne]⟩
    simp only [toHazardAction, hlt, ↓reduceIte, fromHazardAction, ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (G.hazardClock_nonneg hm), G.invHazardClock_hazardClock hm,
      ENNReal.ofReal_toReal ha_ne]

end EscalationTech

private theorem measure_ge_ofReal_eq_ofReal_extSurvivalFn (G : EscalationTech) (m : ℝ≥0∞) :
    G.μ {t : ℝ | m ≤ ENNReal.ofReal t} = ENNReal.ofReal (G.extSurvivalFn m) := by
  by_cases hm : m = ⊤
  · have hempty : {t : ℝ | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal t} = ∅ := by
      ext t; simp [ENNReal.ofReal_ne_top]
    rw [hm, hempty]
    simp [EscalationTech.extSurvivalFn]
  · have hae : ∀ᵐ t ∂G.μ, 0 ≤ t := by
      rw [ae_iff]
      have hsub : {t : ℝ | ¬ 0 ≤ t} ⊆ G.interiorIntervalᶜ := fun t ht hmem ↦ ht hmem.1.le
      exact measure_mono_null hsub G.measure_compl_interiorInterval
    have hcongr : ({t : ℝ | m ≤ ENNReal.ofReal t} : Set ℝ) =ᵐ[G.μ] Ici m.toReal := by
      filter_upwards [hae] with t ht
      change (m ≤ ENNReal.ofReal t) = (m.toReal ≤ t)
      rw [eq_iff_iff]
      conv_lhs => rw [← ENNReal.ofReal_toReal hm]
      exact ENNReal.ofReal_le_ofReal_iff ht
    have _ := G.nullSingletonClass
    have hreal : (G.μ (Ici m.toReal)).toReal = G.survivalFn m.toReal := by
      rw [measure_congr Ioi_ae_eq_Ici.symm, ← compl_Iic,
        prob_compl_eq_one_sub measurableSet_Iic,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def, ← cdf_eq_real]
      rfl
    rw [measure_congr hcongr, ← ENNReal.ofReal_toReal (measure_ne_top G.μ (Ici m.toReal)), hreal,
      EscalationTech.extSurvivalFn, if_neg hm]

private theorem integral_ge_ofReal_eq_mul_extSurvivalFn (G : EscalationTech) (m : ℝ≥0∞) (c : ℝ) :
    ∫ t, (if ENNReal.ofReal t < m then 0 else c) ∂G.μ = c * G.extSurvivalFn m := by
  have hm_set : MeasurableSet {t : ℝ | m ≤ ENNReal.ofReal t} :=
    measurableSet_le measurable_const ENNReal.measurable_ofReal
  have heq : (fun t : ℝ ↦ if ENNReal.ofReal t < m then (0 : ℝ) else c) =
      {t : ℝ | m ≤ ENNReal.ofReal t}.indicator (fun _ ↦ c) := by
    ext t
    by_cases hlt : ENNReal.ofReal t < m
    · simp [hlt, not_le_of_gt hlt]
    · simp [hlt, not_lt.mp hlt]
  rw [heq, integral_indicator_const c hm_set, measureReal_def,
    measure_ge_ofReal_eq_ofReal_extSurvivalFn,
    ENNReal.toReal_ofReal (G.extSurvivalFn_nonneg m), smul_eq_mul, mul_comm]

/-- Expected payoff when conceding strictly before the opponent (`a < b`). -/
theorem actionPayoff_of_lt (G : EscalationTech) (θ : ℝ) {a b : ℝ≥0∞} (hab : a < b) :
    actionPayoff G θ a b = G.extSurvivalFn a := by
  have h := integral_ge_ofReal_eq_mul_extSurvivalFn G a 1
  simpa [actionPayoff, realizedPayoff, min_eq_left hab.le, hab] using h

/-- Expected payoff when the opponent concedes strictly first (`b < a`). -/
theorem actionPayoff_of_gt (G : EscalationTech) (θ : ℝ) {a b : ℝ≥0∞} (hba : b < a) :
    actionPayoff G θ a b = (1 + θ) * G.extSurvivalFn b := by
  have h := integral_ge_ofReal_eq_mul_extSurvivalFn G b (1 + θ)
  simpa [actionPayoff, realizedPayoff, min_eq_right hba.le, hba, not_lt_of_gt hba] using h

/-- Expected payoff under simultaneous concession (`a = a`). -/
theorem actionPayoff_self (G : EscalationTech) (θ : ℝ) (a : ℝ≥0∞) :
    actionPayoff G θ a a = (1 + θ / 2) * G.extSurvivalFn a := by
  have h := integral_ge_ofReal_eq_mul_extSurvivalFn G a (1 + θ / 2)
  simpa [actionPayoff, realizedPayoff] using h

/-- Canonical unit-rate exponential escalation technology (`tMax = ⊤`, $g(t) = e^{-t}$ on
$(0, \infty)$), in which physical time coincides with disaster-hazard exposure. -/
def expTech : EscalationTech where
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
      (Eventually.of_forall fun t ↦ (Real.exp_pos (-t)).le), integral_exp_neg_Ioi_zero,
      ENNReal.ofReal_one]
  tMax_pos := ENNReal.zero_lt_top
  μ_eq_withDensity := rfl
  g_continuousOn := (Real.continuous_exp.comp continuous_neg).continuousOn
  g_pos := fun t _ _ ↦ Real.exp_pos (-t)

@[simp]
theorem expTech_tMax : expTech.tMax = ⊤ := rfl

/-- For `t ≥ 0`, `expTech.survivalFn t = Real.exp (-t)`. -/
theorem expTech_survivalFn_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    expTech.survivalFn t = Real.exp (-t) := by
  have hcdf : expTech.cdfFn t = 1 - Real.exp (-t) := by
    rw [expTech.cdfFn_eq_integral ⟨ht, ENNReal.ofReal_lt_top⟩]
    dsimp [expTech]
    have hderiv (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) t) := by
      have h := ((hasDerivAt_neg s).exp).neg
      have heq : -(Real.exp (-s) * -1) = Real.exp (-s) := by ring
      rw [heq] at h
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)]
    simp [sub_eq_add_neg, add_comm]
  rw [EscalationTech.survivalFn, survival, ← EscalationTech.cdfFn, hcdf]
  ring

/-- Extended survival of `expTech` at `a ∈ [0, ∞]`. -/
theorem expTech_extSurvivalFn (a : ℝ≥0∞) :
    expTech.extSurvivalFn a = if a = ⊤ then 0 else Real.exp (-a.toReal) := by
  by_cases ha : a = ⊤
  · simp [EscalationTech.extSurvivalFn, ha]
  · simp [EscalationTech.extSurvivalFn, ha, expTech_survivalFn_of_nonneg ENNReal.toReal_nonneg]

/-- `expTech.hazardClock` is the identity on `[0, ∞)`. -/
theorem expTech_hazardClock_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    expTech.hazardClock t = t := by
  simp [EscalationTech.hazardClock, expTech_survivalFn_of_nonneg ht]

/-- `expTech.invHazardClock` is the identity on `[0, ∞)`. -/
theorem expTech_invHazardClock_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    expTech.invHazardClock b = b := by
  calc expTech.invHazardClock b = expTech.invHazardClock (expTech.hazardClock b) := by
        rw [expTech_hazardClock_of_nonneg hb]
    _ = b := expTech.invHazardClock_hazardClock ⟨hb, ENNReal.ofReal_lt_top⟩

/-- `expTech.extSurvivalFn (G.toHazardAction a) = G.extSurvivalFn a` for all `a ∈ [0, ∞]`. -/
theorem EscalationTech.expTech_extSurvivalFn_toHazardAction (G : EscalationTech) (a : ℝ≥0∞) :
    expTech.extSurvivalFn (G.toHazardAction a) = G.extSurvivalFn a := by
  by_cases ha : a < G.tMax
  · have ha_ne : a ≠ ⊤ := (lt_of_lt_of_le ha le_top).ne
    have hm : a.toReal ∈ G.halfOpenSupport :=
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal ha_ne]⟩
    rw [EscalationTech.toHazardAction, if_pos ha, expTech_extSurvivalFn,
      if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (G.hazardClock_nonneg hm),
      EscalationTech.hazardClock, neg_neg, Real.exp_log (G.survivalFn_pos hm.2),
      EscalationTech.extSurvivalFn, if_neg ha_ne]
  · rw [not_lt] at ha
    simp [EscalationTech.toHazardAction, not_lt_of_ge ha, expTech_extSurvivalFn,
      G.extSurvivalFn_eq_zero_iff.mpr ha]

/-- **Hazard-action payoff isomorphism:** `actionPayoff` under any escalation technology `G`
equals `actionPayoff` under `expTech` after pushing actions forward via `G.toHazardAction`. -/
theorem actionPayoff_eq_expTech (G : EscalationTech) (θ : ℝ) (a b : ℝ≥0∞) :
    actionPayoff G θ a b = actionPayoff expTech θ (G.toHazardAction a) (G.toHazardAction b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [actionPayoff_of_lt G θ hab]
    by_cases ha : a < G.tMax
    · have ha'b' : G.toHazardAction a < G.toHazardAction b := by
        by_cases hb : b < G.tMax
        · exact G.strictMonoOn_toHazardAction ha.le hb.le hab
        · simp [EscalationTech.toHazardAction, ha, hb, ENNReal.ofReal_lt_top]
      rw [actionPayoff_of_lt expTech θ ha'b', G.expTech_extSurvivalFn_toHazardAction]
    · rw [not_lt] at ha
      have hb : ¬ b < G.tMax := not_lt_of_ge (ha.trans hab.le)
      simp [EscalationTech.toHazardAction, not_lt_of_ge ha, hb, G.extSurvivalFn_eq_zero_iff.mpr ha,
        actionPayoff_self, expTech_extSurvivalFn]
  · rw [actionPayoff_self, actionPayoff_self, G.expTech_extSurvivalFn_toHazardAction]
  · rw [actionPayoff_of_gt G θ hba]
    by_cases hb : b < G.tMax
    · have hb'a' : G.toHazardAction b < G.toHazardAction a := by
        by_cases ha : a < G.tMax
        · exact G.strictMonoOn_toHazardAction hb.le ha.le hba
        · simp [EscalationTech.toHazardAction, hb, ha, ENNReal.ofReal_lt_top]
      rw [actionPayoff_of_gt expTech θ hb'a', G.expTech_extSurvivalFn_toHazardAction]
    · rw [not_lt] at hb
      have ha : ¬ a < G.tMax := not_lt_of_ge (hb.trans hba.le)
      simp [EscalationTech.toHazardAction, not_lt_of_ge hb, ha, G.extSurvivalFn_eq_zero_iff.mpr hb,
        actionPayoff_self, expTech_extSurvivalFn]

/-- `perturbedInterimPayoff` under `G` reduces to `expTech` via `G.toHazardAction`. -/
theorem perturbedInterimPayoff_eq_expTech (G : EscalationTech) (F : RegularValueDist)
    (c θ_i : ℝ) (a_i : ℝ≥0∞) (σ_opp : ℝ → ℝ≥0∞) :
    perturbedInterimPayoff G F c θ_i a_i σ_opp =
      perturbedInterimPayoff expTech F c θ_i (G.toHazardAction a_i)
        (G.toHazardAction ∘ σ_opp) := by
  simp only [perturbedInterimPayoff, Function.comp_apply, actionPayoff_eq_expTech G,
    G.toHazardAction_top]

/-- `unperturbedInterimPayoff` under `G` reduces to `expTech` via `G.toHazardAction`. -/
theorem unperturbedInterimPayoff_eq_expTech (G : EscalationTech) (F : RegularValueDist)
    (θ_i : ℝ) (a_i : ℝ≥0∞) (σ_opp : ℝ → ℝ≥0∞) :
    unperturbedInterimPayoff G F θ_i a_i σ_opp =
      unperturbedInterimPayoff expTech F θ_i (G.toHazardAction a_i)
        (G.toHazardAction ∘ σ_opp) := by
  simp only [unperturbedInterimPayoff, Function.comp_apply, actionPayoff_eq_expTech G]

/-- Fubini reduction of `strategyPeaceProb` to integrating `G.extSurvivalFn ∘ min` over
`μ₁.prod μ₂`. -/
theorem strategyPeaceProb_eq_integral_extSurvivalFn (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ =
      ∫ θ, G.extSurvivalFn (min (σ₁ θ.1) (σ₂ θ.2)) ∂(μ₁.prod μ₂) := by
  have hm : MeasurableSet {p : (ℝ × ℝ) × ℝ | min (σ₁ p.1.1) (σ₂ p.1.2) ≤ ENNReal.ofReal p.2} :=
    measurableSet_le ((hσ₁.comp measurable_fst.fst).min (hσ₂.comp measurable_fst.snd))
      (ENNReal.measurable_ofReal.comp measurable_snd)
  rw [strategyPeaceProb, measureReal_def, Measure.prod_apply hm]
  simp_rw [preimage_ofPred_eq, measure_ge_ofReal_eq_ofReal_extSurvivalFn]
  have hmeas_min : Measurable fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₁ θ.1) (σ₂ θ.2)) :=
    G.continuous_extSurvivalFn.measurable.comp
      ((hσ₁.comp measurable_fst).min (hσ₂.comp measurable_snd))
  have hint : Integrable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₁ θ.1) (σ₂ θ.2)))
      (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono' hmeas_min.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (G.extSurvivalFn_nonneg _)]
        exact G.extSurvivalFn_le_one _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ G.extSurvivalFn_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ G.extSurvivalFn_nonneg _)]

/-- `strategyPeaceProb` under `G` equals `strategyPeaceProb` under `expTech` with hazard-transformed
strategies. -/
theorem strategyPeaceProb_eq_expTech (G : EscalationTech) (μ₁ μ₂ : Measure ℝ) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ =
      strategyPeaceProb expTech μ₁ μ₂ (G.toHazardAction ∘ σ₁) (G.toHazardAction ∘ σ₂) := by
  have hm₁ : MeasurableSet {p : (ℝ × ℝ) × ℝ | min (σ₁ p.1.1) (σ₂ p.1.2) ≤ ENNReal.ofReal p.2} :=
    measurableSet_le ((hσ₁.comp measurable_fst.fst).min (hσ₂.comp measurable_fst.snd))
      (ENNReal.measurable_ofReal.comp measurable_snd)
  have hm₂ : MeasurableSet {p : (ℝ × ℝ) × ℝ |
      min (G.toHazardAction (σ₁ p.1.1)) (G.toHazardAction (σ₂ p.1.2)) ≤ ENNReal.ofReal p.2} :=
    measurableSet_le
      (((G.measurable_toHazardAction.comp hσ₁).comp measurable_fst.fst).min
        ((G.measurable_toHazardAction.comp hσ₂).comp measurable_fst.snd))
      (ENNReal.measurable_ofReal.comp measurable_snd)
  rw [strategyPeaceProb, strategyPeaceProb, measureReal_def, measureReal_def]
  congr 1
  dsimp only [Function.comp_apply]
  rw [Measure.prod_apply hm₁, Measure.prod_apply hm₂]
  refine lintegral_congr fun θ ↦ ?_
  simp only [preimage_ofPred_eq, measure_ge_ofReal_eq_ofReal_extSurvivalFn,
    ← G.monotone_toHazardAction.map_min, G.expTech_extSurvivalFn_toHazardAction]

/-- `perturbedStrategyPeaceProb` under `G` reduces to `expTech` via `G.toHazardAction`. -/
theorem perturbedStrategyPeaceProb_eq_expTech (G : EscalationTech) (μ₁ μ₂ : Measure ℝ) (c : ℝ)
    {σ₁ σ₂ : ℝ → ℝ≥0∞} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    perturbedStrategyPeaceProb G μ₁ μ₂ c σ₁ σ₂ =
      perturbedStrategyPeaceProb expTech μ₁ μ₂ c
        (G.toHazardAction ∘ σ₁) (G.toHazardAction ∘ σ₂) := by
  have htop : (G.toHazardAction ∘ fun _ : ℝ ↦ (⊤ : ℝ≥0∞)) = fun _ ↦ ⊤ := by
    ext; simp
  rw [perturbedStrategyPeaceProb, perturbedStrategyPeaceProb,
    strategyPeaceProb_eq_expTech G μ₁ μ₂ hσ₁ hσ₂,
    strategyPeaceProb_eq_expTech G μ₁ μ₂ hσ₁ measurable_const,
    strategyPeaceProb_eq_expTech G μ₁ μ₂ measurable_const hσ₂, htop]

private theorem integrable_realizedPayoff_prod (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : Integrable (fun x : ℝ ↦ x) μ₁)
    {σ₁ σ₂ : ℝ → ℝ≥0∞} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    Integrable (fun p : (ℝ × ℝ) × ℝ ↦ realizedPayoff p.1.1 (σ₁ p.1.1) (σ₂ p.1.2) p.2)
      ((μ₁.prod μ₂).prod G.μ) := by
  have hm₁ : Measurable fun p : (ℝ × ℝ) × ℝ ↦ σ₁ p.1.1 := hσ₁.comp measurable_fst.fst
  have hm₂ : Measurable fun p : (ℝ × ℝ) × ℝ ↦ σ₂ p.1.2 := hσ₂.comp measurable_fst.snd
  have hθ : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 := measurable_fst.fst
  have hmeas : Measurable fun p : (ℝ × ℝ) × ℝ ↦ realizedPayoff p.1.1 (σ₁ p.1.1) (σ₂ p.1.2) p.2 :=
    Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hm₁.min hm₂))
      measurable_const
      (Measurable.ite (measurableSet_lt hm₁ hm₂) measurable_const
        (Measurable.ite (measurableSet_lt hm₂ hm₁) (measurable_const.add hθ)
          (measurable_const.add (hθ.div_const 2))))
  have hbound : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ 1 + ‖p.1.1‖) ((μ₁.prod μ₂).prod G.μ) :=
    (integrable_const (1 : ℝ)).add (((h₁.comp_fst μ₂).comp_fst G.μ).norm)
  refine hbound.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  dsimp [realizedPayoff]
  split_ifs
  · simp only [abs_zero]; linarith [abs_nonneg p.1.1]
  · simp only [abs_one]; linarith [abs_nonneg p.1.1]
  · exact (norm_add_le 1 p.1.1).trans_eq (by simp)
  · refine (norm_add_le 1 (p.1.1 / 2)).trans ?_
    rw [norm_one, norm_div, Real.norm_ofNat, Real.norm_eq_abs]
    linarith [abs_nonneg p.1.1]

/-- Fubini reduction of `strategyExAnteUtility` to integrating `actionPayoff` over
`μ₁.prod μ₂`. -/
theorem strategyExAnteUtility_eq_integral_actionPayoff (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : Integrable (fun x : ℝ ↦ x) μ₁)
    {σ₁ σ₂ : ℝ → ℝ≥0∞} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    strategyExAnteUtility G μ₁ μ₂ σ₁ σ₂ =
      ∫ θ, actionPayoff G θ.1 (σ₁ θ.1) (σ₂ θ.2) ∂(μ₁.prod μ₂) :=
  integral_prod _ (integrable_realizedPayoff_prod G μ₁ μ₂ h₁ hσ₁ hσ₂)

/-- `strategyExAnteUtility` under `G` reduces to `expTech` via `G.toHazardAction`. -/
theorem strategyExAnteUtility_eq_expTech (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : Integrable (fun x : ℝ ↦ x) μ₁)
    {σ₁ σ₂ : ℝ → ℝ≥0∞} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    strategyExAnteUtility G μ₁ μ₂ σ₁ σ₂ =
      strategyExAnteUtility expTech μ₁ μ₂ (G.toHazardAction ∘ σ₁) (G.toHazardAction ∘ σ₂) := by
  rw [strategyExAnteUtility_eq_integral_actionPayoff G μ₁ μ₂ h₁ hσ₁ hσ₂,
    strategyExAnteUtility_eq_integral_actionPayoff expTech μ₁ μ₂ h₁
      (G.measurable_toHazardAction.comp hσ₁) (G.measurable_toHazardAction.comp hσ₂)]
  simp only [Function.comp_apply, actionPayoff_eq_expTech G]

/-! ## 3. General Lower-Bounded Quantiles & Convex-Order Characterization -/

private theorem cdf_eq_zero_of_lt_left {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) {y : ℝ} (hy : y < a) :
    cdf μ y = 0 := by
  rw [cdf_eq_real, measureReal_def]
  have hsub : Iic y ⊆ (Ici a)ᶜ := fun z hz hmem ↦ not_le_of_gt hy (hmem.trans hz)
  rw [measure_mono_null hsub hsupp, ENNReal.toReal_zero]

private theorem cdf_eq_one_of_right_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hsupp : μ (Icc a b)ᶜ = 0) {y : ℝ} (hy : b ≤ y) :
    cdf μ y = 1 := by
  rw [cdf_eq_real, measureReal_def]
  have hsub : (Iic y)ᶜ ⊆ (Icc a b)ᶜ := by
    rw [compl_Iic]
    exact fun z hz hmem ↦ not_le_of_gt (lt_of_le_of_lt hy hz) hmem.2
  have hcompl : μ (Iic y)ᶜ = 0 := measure_mono_null hsub hsupp
  have hadd := measure_add_measure_compl (μ := μ) (s := Iic y) measurableSet_Iic
  rw [hcompl, add_zero, measure_univ] at hadd
  rw [hadd, ENNReal.toReal_one]

/-- Quantile Galois connection on `(0, 1)` for any probability measure supported on `[a, ∞)`. -/
theorem quantile_le_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) {u : ℝ} (hu : u ∈ Ioo 0 1) (x : ℝ) :
    quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  rw [quantile, if_neg (not_le_of_gt hu.1)]
  let S := {y : ℝ | u ≤ cdf μ y}
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := ((tendsto_order.mp (tendsto_cdf_atTop μ)).1 u hu.2).exists
    exact ⟨y, hy.le⟩
  have hS_bdd : BddBelow S := by
    refine ⟨a, fun y hy ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have h0 := cdf_eq_zero_of_lt_left hsupp hlt
    have hy' : u ≤ cdf μ y := hy
    linarith [hu.1]
  have hq_mem : u ≤ cdf μ (sInf S) := by
    rw [← (cdf μ).iInf_Ioi_eq (sInf S)]
    have : Nonempty (Ioi (sInf S)) := ⟨⟨sInf S + 1, mem_Ioi.mpr (lt_add_one _)⟩⟩
    refine le_ciInf fun r ↦ ?_
    obtain ⟨y, hyS, hyr⟩ := exists_lt_of_csInf_lt hS_ne r.2
    exact le_trans hyS ((cdf μ).mono hyr.le)
  exact ⟨fun hle ↦ le_trans hq_mem ((cdf μ).mono hle), fun hx ↦ csInf_le hS_bdd hx⟩

/-- `quantile μ` is nondecreasing on `(0, 1)` when `μ` is supported on `[a, ∞)`. -/
theorem monotoneOn_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) :
    MonotoneOn (quantile μ) (Ioo 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  rw [quantile_le_iff hsupp hu₁]
  exact le_trans hle ((quantile_le_iff hsupp hu₂ (quantile μ u₂)).mp le_rfl)

/-- Lower bound `a ≤ quantile μ u` on `(0, 1)` when `μ` is supported on `[a, ∞)`. -/
theorem quantile_ge_of_support_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    a ≤ quantile μ u := by
  by_contra hlt
  push Not at hlt
  let m := (quantile μ u + a) / 2
  have hqm : quantile μ u ≤ m := by dsimp [m]; linarith
  have hma : m < a := by dsimp [m]; linarith
  have hcdf := (quantile_le_iff hsupp hu m).mp hqm
  rw [cdf_eq_zero_of_lt_left hsupp hma] at hcdf
  linarith [hu.1]

/-- Compact-support bound `quantile μ u ∈ [a, b]` on `(0, 1)` when `μ (Icc a b)ᶜ = 0`. -/
theorem quantile_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (hsupp : μ (Icc a b)ᶜ = 0) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    quantile μ u ∈ Icc a b := by
  have _ := hab
  have hsupp' : μ (Ici a)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr Icc_subset_Ici_self) hsupp
  refine ⟨quantile_ge_of_support_Ici hsupp' hu, (quantile_le_iff hsupp' hu b).mpr ?_⟩
  rw [cdf_eq_one_of_right_le hsupp le_rfl]
  exact hu.2.le

/-- `quantile μ` is a.e. measurable on `(0, 1)` when `μ` is supported on `[a, ∞)`. -/
theorem aemeasurable_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) :
    AEMeasurable (quantile μ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (monotoneOn_quantile hsupp)

private theorem isProbabilityMeasure_restrict_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  norm_num

/-- Pushing uniform measure on `(0, 1)` forward by `quantile μ` recovers `μ`. -/
theorem map_quantile_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (quantile μ) = μ := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Ioo_zero_one
  have hmeas := aemeasurable_quantile hsupp
  let ν := (volume.restrict (Ioo (0 : ℝ) 1)).map (quantile μ)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas
  refine Measure.eq_of_cdf ν μ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hmeas measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  have hle1 : cdf μ x ≤ 1 := cdf_le_one μ x
  have hnn : 0 ≤ cdf μ x := cdf_nonneg μ x
  rcases hle1.eq_or_lt with heq1 | hlt1
  · have hset : quantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
      intro hu
      rw [quantile_le_iff hsupp hu, heq1]
      exact hu.2.le
    rw [hset, Real.volume_Ioo, heq1]
    norm_num
  · have hset : quantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioc 0 (cdf μ x) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
      refine ⟨fun ⟨hq, hu⟩ ↦ ⟨hu.1, (quantile_le_iff hsupp hu x).mp hq⟩,
        fun ⟨hu0, huc⟩ ↦ ?_⟩
      have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, lt_of_le_of_lt huc hlt1⟩
      exact ⟨(quantile_le_iff hsupp hu x).mpr huc, hu⟩
    rw [hset, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hnn]

/-- Change-of-variables formula `∫ x, h x ∂μ = ∫ u in 0..1, h (quantile μ u)`. -/
theorem integral_eq_integral_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) {h : ℝ → ℝ} (hh : Integrable h μ) :
    ∫ x, h x ∂μ = ∫ u in (0 : ℝ)..1, h (quantile μ u) := by
  have hmap := map_quantile_eq hsupp
  have hmeas := aemeasurable_quantile hsupp
  have hh' : AEStronglyMeasurable h ((volume.restrict (Ioo (0 : ℝ) 1)).map (quantile μ)) := by
    rw [hmap]
    exact hh.aestronglyMeasurable
  conv_lhs => rw [← hmap]
  rw [integral_map hmeas hh', intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- `quantile μ` is integrable on `(0, 1)` whenever `μ` is supported on `[a, ∞)` with finite
mean. -/
theorem integrableOn_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) (hid : Integrable (fun x : ℝ ↦ x) μ) :
    IntegrableOn (quantile μ) (Ioo (0 : ℝ) 1) volume := by
  rw [← map_quantile_eq hsupp] at hid
  exact (integrable_map_measure hid.aestronglyMeasurable (aemeasurable_quantile hsupp)).mp hid

/-- `quantile μ` is interval-integrable on `[0, 1]` whenever `μ` is supported on `[a, ∞)` with
finite mean. -/
theorem intervalIntegrable_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hsupp : μ (Ici a)ᶜ = 0) (hid : Integrable (fun x : ℝ ↦ x) μ) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (quantile μ) volume u v := by
  have hint := integrableOn_quantile hsupp hid
  rcases le_total u v with huv | hvu
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mpr
      (hint.mono_set (Ioo_subset_Ioo hu.1 hv.2))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hvu).mpr
      (hint.mono_set (Ioo_subset_Ioo hv.1 hu.2))).symm

private theorem integral_le_of_convexOrder_of_integrable {μ₀ μ₁ : Measure ℝ}
    (hcx : ConvexOrder μ₀ μ₁) {φ : ℝ → ℝ}
    (h₀ : Integrable φ μ₀) (h₁ : Integrable φ μ₁) (hconv : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂μ₀ ≤ ∫ x, φ x ∂μ₁ := by
  have hle := hcx φ hconv
  rw [upperExpectation_eq_coe_integral_of_integrable φ μ₀ h₀,
    upperExpectation_eq_coe_integral_of_integrable φ μ₁ h₁] at hle
  exact EReal.coe_le_coe_iff.mp hle

private theorem integrable_putOption_of_support_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ} (hsupp : μ (Ici a)ᶜ = 0) (t : ℝ) :
    Integrable (fun x ↦ max (t - x) 0) μ := by
  have hcont : Continuous (fun x ↦ max (t - x) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  refine (integrable_const (max (t - a) 0)).mono' hcont.aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂μ, x ∈ Ici a := ae_iff.mpr hsupp
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le_max_right 0 (sub_le_sub_left hx t)

/-- **Hardy–Littlewood–Pólya quantile characterization of convex order** for finite-mean
probability measures supported on `[a, ∞)`: equal means (`∫_0^1 (ν₁ - ν₀) = 0`) and nonpositive
cumulative quantile differences (`∫_0^u (ν₁ - ν₀) ≤ 0` for all `u ∈ [0, 1]`). -/
theorem convexOrder_quantile_characterization {μ₀ μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {a : ℝ}
    (hsupp₀ : μ₀ (Ici a)ᶜ = 0) (hsupp₁ : μ₁ (Ici a)ᶜ = 0)
    (hid₀ : Integrable (fun x : ℝ ↦ x) μ₀) (hid₁ : Integrable (fun x : ℝ ↦ x) μ₁)
    (hcx : ConvexOrder μ₀ μ₁) :
    (∫ u in (0 : ℝ)..1, (quantile μ₁ u - quantile μ₀ u) = 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, (quantile μ₁ v - quantile μ₀ v) ≤ 0 := by
  have hmean_le : ∫ x, x ∂μ₀ ≤ ∫ x, x ∂μ₁ :=
    integral_le_of_convexOrder_of_integrable hcx hid₀ hid₁ (convexOn_id convex_univ)
  have hmean_ge : ∫ x, (-x) ∂μ₀ ≤ ∫ x, (-x) ∂μ₁ := by
    refine integral_le_of_convexOrder_of_integrable hcx hid₀.neg hid₁.neg ?_
    refine ⟨convex_univ, fun x _ y _ p q _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  rw [integral_neg, integral_neg, neg_le_neg_iff] at hmean_ge
  have hmean_eq : ∫ u in (0 : ℝ)..1, quantile μ₁ u = ∫ u in (0 : ℝ)..1, quantile μ₀ u := by
    rw [← integral_eq_integral_quantile hsupp₁ hid₁, ← integral_eq_integral_quantile hsupp₀ hid₀]
    exact le_antisymm hmean_ge hmean_le
  have hzero1 : ∫ u in (0 : ℝ)..1, (quantile μ₁ u - quantile μ₀ u) = 0 := by
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_quantile hsupp₁ hid₁ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
      (intervalIntegrable_quantile hsupp₀ hid₀ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩),
      hmean_eq, sub_self]
  refine ⟨hzero1, fun u hu ↦ ?_⟩
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp
  rcases hu.2.eq_or_lt with rfl | hu1
  · exact hzero1.le
  have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
  let t := quantile μ₁ u
  let φ : ℝ → ℝ := fun x ↦ max (t - x) 0
  have hφ_cx : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
    simp only [φ, smul_eq_mul]
    refine max_le ?_ (add_nonneg (mul_nonneg hp (le_max_right _ _))
      (mul_nonneg hq (le_max_right _ _)))
    have hlin : t - (p * x + q * y) = p * (t - x) + q * (t - y) := by
      calc t - (p * x + q * y) = (p + q) * t - (p * x + q * y) := by rw [hpq, one_mul]
        _ = p * (t - x) + q * (t - y) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
  have hi₀ := integrable_putOption_of_support_Ici hsupp₀ t
  have hi₁ := integrable_putOption_of_support_Ici hsupp₁ t
  have hφ_le := integral_le_of_convexOrder_of_integrable hcx hi₀ hi₁ hφ_cx
  rw [integral_eq_integral_quantile hsupp₀ hi₀, integral_eq_integral_quantile hsupp₁ hi₁] at hφ_le
  have hint_φ₀ : IntegrableOn (fun v ↦ φ (quantile μ₀ v)) (Ioo (0 : ℝ) 1) volume := by
    rw [← map_quantile_eq hsupp₀] at hi₀
    exact (integrable_map_measure hi₀.aestronglyMeasurable (aemeasurable_quantile hsupp₀)).mp hi₀
  have hint_φ₁ : IntegrableOn (fun v ↦ φ (quantile μ₁ v)) (Ioo (0 : ℝ) 1) volume := by
    rw [← map_quantile_eq hsupp₁] at hi₁
    exact (integrable_map_measure hi₁.aestronglyMeasurable (aemeasurable_quantile hsupp₁)).mp hi₁
  have hint₀_0u : IntervalIntegrable (fun v ↦ φ (quantile μ₀ v)) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mpr
      (hint_φ₀.mono_set (Ioo_subset_Ioo_right hu.2))
  have hint₀_u1 : IntervalIntegrable (fun v ↦ φ (quantile μ₀ v)) volume u 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2).mpr
      (hint_φ₀.mono_set (Ioo_subset_Ioo_left hu.1))
  have hint₁_0u : IntervalIntegrable (fun v ↦ φ (quantile μ₁ v)) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mpr
      (hint_φ₁.mono_set (Ioo_subset_Ioo_right hu.2))
  have hint₁_u1 : IntervalIntegrable (fun v ↦ φ (quantile μ₁ v)) volume u 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2).mpr
      (hint_φ₁.mono_set (Ioo_subset_Ioo_left hu.1))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₀_0u hint₀_u1,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁_0u hint₁_u1] at hφ_le
  have hrhs1 : ∫ v in (0 : ℝ)..u, φ (quantile μ₁ v) =
      ∫ v in (0 : ℝ)..u, (t - quantile μ₁ v) := by
    rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hle : quantile μ₁ v ≤ t :=
      monotoneOn_quantile hsupp₁ ⟨hv.1, hv.2.trans hu1⟩ hu_mem hv.2.le
    exact max_eq_left (sub_nonneg.mpr hle)
  have hrhs2 : ∫ v in u..(1 : ℝ), φ (quantile μ₁ v) = 0 := by
    rw [intervalIntegral.integral_of_le hu.2, integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ v in Ioo u (1 : ℝ), φ (quantile μ₁ v) = ∫ _ in Ioo u (1 : ℝ), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hge : t ≤ quantile μ₁ v :=
        monotoneOn_quantile hsupp₁ hu_mem ⟨hu0.trans hv.1, hv.2⟩ hv.1.le
      exact max_eq_right (sub_nonpos.mpr hge)
    simp [h0]
  have hlhs1 : ∫ v in (0 : ℝ)..u, (t - quantile μ₀ v) ≤
      ∫ v in (0 : ℝ)..u, φ (quantile μ₀ v) := by
    refine intervalIntegral.integral_mono_on hu.1 ?_ hint₀_0u fun v _ ↦ le_max_left _ _
    exact intervalIntegrable_const.sub
      (intervalIntegrable_quantile hsupp₀ hid₀ ⟨le_rfl, zero_le_one⟩ hu)
  have hlhs2 : 0 ≤ ∫ v in u..(1 : ℝ), φ (quantile μ₀ v) :=
    intervalIntegral.integral_nonneg hu.2 fun v _ ↦ le_max_right _ _
  have hint_q₁ := intervalIntegrable_quantile hsupp₁ hid₁ ⟨le_rfl, zero_le_one⟩ hu
  have hint_q₀ := intervalIntegrable_quantile hsupp₀ hid₀ ⟨le_rfl, zero_le_one⟩ hu
  rw [hrhs1, hrhs2, add_zero,
    intervalIntegral.integral_sub intervalIntegrable_const hint_q₁] at hφ_le
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_q₀] at hlhs1
  rw [intervalIntegral.integral_sub hint_q₁ hint_q₀]
  linarith

/-- Under a nontrivial convex-order comparison on `[a, ∞)` with finite means, the cumulative
quantile difference `∫_0^u (ν₁ - ν₀)` is strictly negative at some interior rank `u₀ ∈ (0, 1)`. -/
theorem exists_strict_neg_cumul_of_nontrivial {μ₀ μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {a : ℝ}
    (hsupp₀ : μ₀ (Ici a)ᶜ = 0) (hsupp₁ : μ₁ (Ici a)ᶜ = 0)
    (hid₀ : Integrable (fun x : ℝ ↦ x) μ₀) (hid₁ : Integrable (fun x : ℝ ↦ x) μ₁)
    (hcx : ConvexOrder μ₀ μ₁) (hnt : IsNontrivialComparison μ₀ μ₁) :
    ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∫ v in (0 : ℝ)..u₀, (quantile μ₁ v - quantile μ₀ v) < 0 := by
  obtain ⟨h1, hcum⟩ := convexOrder_quantile_characterization hsupp₀ hsupp₁ hid₀ hid₁ hcx
  by_contra hno
  push Not at hno
  have heq_all : ∀ u ∈ Icc (0 : ℝ) 1,
      ∫ v in (0 : ℝ)..u, quantile μ₁ v = ∫ v in (0 : ℝ)..u, quantile μ₀ v := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · simp
    rcases hu.2.eq_or_lt with rfl | hu1
    · have hsub := h1
      rwa [intervalIntegral.integral_sub
        (intervalIntegrable_quantile hsupp₁ hid₁ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        (intervalIntegrable_quantile hsupp₀ hid₀ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩),
        sub_eq_zero] at hsub
    · have hzero : ∫ v in (0 : ℝ)..u, (quantile μ₁ v - quantile μ₀ v) = 0 :=
        le_antisymm (hcum u hu) (hno u ⟨hu0, hu1⟩)
      rwa [intervalIntegral.integral_sub
        (intervalIntegrable_quantile hsupp₁ hid₁ ⟨le_rfl, zero_le_one⟩ hu)
        (intervalIntegrable_quantile hsupp₀ hid₀ ⟨le_rfl, zero_le_one⟩ hu),
        sub_eq_zero] at hzero
  let m₀ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure m₀ := isProbabilityMeasure_restrict_Ioo_zero_one
  let f₀ : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (quantile μ₀ v - a)
  let f₁ : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (quantile μ₁ v - a)
  have hf₀_meas : AEMeasurable f₀ m₀ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_quantile hsupp₀).sub_const a)
  have hf₁_meas : AEMeasurable f₁ m₀ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_quantile hsupp₁).sub_const a)
  let ν₀ := m₀.withDensity f₀
  let ν₁ := m₀.withDensity f₁
  have hν₀_fin : IsFiniteMeasure ν₀ :=
    isFiniteMeasure_withDensity
      ((integrableOn_quantile hsupp₀ hid₀).sub (integrable_const a)).lintegral_lt_top.ne
  have hIic_eq : ∀ u : ℝ, ν₀ (Iic u) = ν₁ (Iic u) := by
    intro u
    simp only [ν₀, ν₁, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, m₀]
    rcases le_or_gt u 0 with hu0 | hu0
    · have hempty : Iic u ∩ Ioo (0 : ℝ) 1 = ∅ := by
        ext v; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro hvu hv0 _; linarith
      simp [hempty]
    · let w := min u 1
      have hw : w ∈ Icc (0 : ℝ) 1 := ⟨le_min hu0.le zero_le_one, min_le_right _ _⟩
      have hset : (Iic u ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo 0 w : Set ℝ) := by
        rcases le_or_gt 1 u with hu1 | hu1
        · have hw1 : w = 1 := min_eq_right hu1
          rw [hw1]
          have heq : Iic u ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 :=
            inter_eq_self_of_subset_right fun v hv ↦ hv.2.le.trans hu1
          rw [heq]
          rfl
        · have hwu : w = u := min_eq_left hu1.le
          rw [hwu]
          have heq : Iic u ∩ Ioo (0 : ℝ) 1 = Ioc 0 u := by
            ext v; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hu1⟩⟩
          rw [heq]
          exact Ioo_ae_eq_Ioc.symm
      rw [Measure.restrict_congr_set hset]
      have hint₀ : IntegrableOn (fun v ↦ quantile μ₀ v - a) (Ioo 0 w) volume :=
        ((integrableOn_quantile hsupp₀ hid₀).mono_set (Ioo_subset_Ioo_right hw.2)).sub
          (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      have hint₁ : IntegrableOn (fun v ↦ quantile μ₁ v - a) (Ioo 0 w) volume :=
        ((integrableOn_quantile hsupp₁ hid₁).mono_set (Ioo_subset_Ioo_right hw.2)).sub
          (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      have hnn₀ : 0 ≤ᵐ[volume.restrict (Ioo 0 w)] fun v ↦ quantile μ₀ v - a := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact sub_nonneg.mpr (quantile_ge_of_support_Ici hsupp₀ ⟨hv.1, hv.2.trans_le hw.2⟩)
      have hnn₁ : 0 ≤ᵐ[volume.restrict (Ioo 0 w)] fun v ↦ quantile μ₁ v - a := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact sub_nonneg.mpr (quantile_ge_of_support_Ici hsupp₁ ⟨hv.1, hv.2.trans_le hw.2⟩)
      rw [← ofReal_integral_eq_lintegral_ofReal hint₀ hnn₀,
        ← ofReal_integral_eq_lintegral_ofReal hint₁ hnn₁,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hw.1, ← intervalIntegral.integral_of_le hw.1,
        intervalIntegral.integral_sub
          (intervalIntegrable_quantile hsupp₀ hid₀ ⟨le_rfl, zero_le_one⟩ hw)
          intervalIntegrable_const,
        intervalIntegral.integral_sub
          (intervalIntegrable_quantile hsupp₁ hid₁ ⟨le_rfl, zero_le_one⟩ hw)
          intervalIntegrable_const,
        heq_all w hw]
  have hν_eq : ν₀ = ν₁ := Measure.ext_of_Iic ν₀ ν₁ hIic_eq
  have hae_f : f₀ =ᵐ[m₀] f₁ :=
    (withDensity_eq_iff_of_sigmaFinite hf₀_meas hf₁_meas).mp hν_eq
  have hae_q : ∀ᵐ v ∂m₀, quantile μ₀ v = quantile μ₁ v := by
    filter_upwards [hae_f, ae_restrict_mem measurableSet_Ioo] with v hv hv_mem
    have h0 : 0 ≤ quantile μ₀ v - a := sub_nonneg.mpr (quantile_ge_of_support_Ici hsupp₀ hv_mem)
    have h1' : 0 ≤ quantile μ₁ v - a := sub_nonneg.mpr (quantile_ge_of_support_Ici hsupp₁ hv_mem)
    have htr := congrArg ENNReal.toReal hv
    dsimp [f₀, f₁] at htr
    rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1'] at htr
    linarith
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_q
  have hnt' : volume {v : ℝ | ¬ (v ∈ Ioo (0 : ℝ) 1 → quantile μ₀ v = quantile μ₁ v)} = 0 := hae_q
  have hset_eq : {v ∈ Ioo (0 : ℝ) 1 | quantile μ₀ v ≠ quantile μ₁ v} =
      {v : ℝ | ¬ (v ∈ Ioo (0 : ℝ) 1 → quantile μ₀ v = quantile μ₁ v)} := by
    ext v; simp [and_assoc]
  have hpos : 0 < volume {u ∈ Ioo (0 : ℝ) 1 | quantile μ₀ u ≠ quantile μ₁ u} := hnt
  rw [hset_eq, hnt'] at hpos
  exact lt_irrefl 0 hpos

namespace RegularValueDist

/-- `F.quantileFn` is integrable on `(0, 1)`. -/
theorem integrableOn_quantileFn (F : RegularValueDist) :
    IntegrableOn F.quantileFn (Ioo 0 1) volume :=
  integrableOn_quantile F.measure_compl_Ici_θMin F.integrable_id

/-- `F.quantileFn` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_quantileFn (F : RegularValueDist) {u v : ℝ}
    (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    IntervalIntegrable F.quantileFn volume u v :=
  intervalIntegrable_quantile F.measure_compl_Ici_θMin F.integrable_id hu hv

/-- Mean posterior value equals `∫_0^1 F.quantileFn u du`. -/
theorem mean_eq_integral_quantileFn (F : RegularValueDist) :
    F.mean = ∫ u in (0 : ℝ)..1, F.quantileFn u :=
  integral_eq_integral_quantile F.measure_compl_Ici_θMin F.integrable_id

/-- The mean posterior value `F.mean` is strictly positive. -/
theorem mean_pos (F : RegularValueDist) : 0 < F.mean := by
  rw [F.mean_eq_integral_quantileFn]
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (F.intervalIntegrable_quantileFn h0 hhalf) (F.intervalIntegrable_quantileFn hhalf h1)]
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), F.quantileFn u := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
    exact F.θMin_nonneg.trans
      (F.quantileFn_mem_halfOpenSupport ⟨hu.1.le, hu.2.trans (by norm_num)⟩).1
  have hq_pos : 0 < F.quantileFn (1 / 2) :=
    F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval ⟨by norm_num, by norm_num⟩).1
  have hge : (1 / 2 : ℝ) * F.quantileFn (1 / 2) ≤ ∫ u in (1 / 2 : ℝ)..1, F.quantileFn u := by
    have hconst : ∫ _ in (1 / 2 : ℝ)..1, F.quantileFn (1 / 2) =
        (1 / 2 : ℝ) * F.quantileFn (1 / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (F.integrableOn_quantileFn.mono_set (Ioo_subset_Ioo_left (by norm_num)))
      measurableSet_Ioo fun u hu ↦ ?_
    exact F.strictMonoOn_quantileFn.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hu.1], hu.2⟩ hu.1.le
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hq_pos]

/-- The mean posterior value `F.mean` is nonnegative. -/
theorem mean_nonneg (F : RegularValueDist) : 0 ≤ F.mean :=
  F.mean_pos.le

end RegularValueDist

end

end Escalation
