/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.PerturbedUniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Selected Symmetric Equilibrium and Escalation-Technology Neutrality

Proves (for general supports $0 \le \underline\theta < \bar\theta \le \infty$ with finite mean and
$0 < \bar T \le \infty$):
* **Lemma OA.3 / Proposition 1(b)** (`propSelectedSymmetricEquilibrium`, `online.tex`, Online
  Appendix OA, and `main.tex`, Section 3.1 and Appendix A).
* **Observation 1** (`obsTechnologyNeutrality`, `main.tex`, Section 3.1);
* Quantile coordinate representations for equilibrium peace (`peaceProb_eq_quantilePeaceProb`),
  ex-ante equilibrium utility (`exAnteUtility_eq_quantileUtility`, `main.tex`, Appendix A,
  eq. `\eqref{utility-quantile}`), and first-concession exposure (`online.tex`, Online Appendix
  OD).
-/

namespace Escalation

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Quantile ex-ante equilibrium utility functional
$\overline U[\nu] = \int_0^1 \sigma_\nu(u)\bigl[2(1 - u) + \int_u^1 \nu(v)\,dv\bigr]\,du$
(`main.tex`, Appendix A, eq. `\eqref{utility-quantile}`). -/
def quantileUtilityFunctional (ν : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, quantileSurvival ν u * (2 * (1 - u) + ∫ v in u..1, ν v)

/-! ### Private analytic and measure-theoretic helpers -/

private theorem survivalFn_eq_one_sub_cdfFn (F : RegularValueDist) (x : ℝ) :
    F.survivalFn x = 1 - F.cdfFn x :=
  rfl

private theorem hasDerivAt_survivalFn_of_mem (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.interiorInterval) :
    HasDerivAt F.survivalFn (-F.f x) x :=
  (F.hasDerivAt_cdfFn hx).const_sub 1

private theorem survivalFn_antitone (F : RegularValueDist) : Antitone F.survivalFn :=
  fun _ _ hxy ↦ sub_le_sub_left (ProbabilityTheory.monotone_cdf F.μ hxy) 1

private theorem ae_ne_singleton (x : ℝ) : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ x :=
  ae_iff.mpr (by simp)

private theorem measurableSet_halfOpenSupport (F : RegularValueDist) :
    MeasurableSet F.halfOpenSupport :=
  measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

private theorem exists_gt_mem_interior (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.halfOpenSupport) :
    ∃ y ∈ F.interiorInterval, x < y := by
  by_cases h : F.θMax = ⊤
  · exact ⟨x + 1, ⟨hx.1.trans_lt (lt_add_one x), h ▸ ENNReal.ofReal_lt_top⟩, lt_add_one x⟩
  · have hlt : x < F.θMax.toReal := by
      by_contra hge
      exact not_le_of_gt hx.2
        ((ENNReal.ofReal_toReal h).symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hge)))
    let y := (x + F.θMax.toReal) / 2
    have hxy : x < y := by dsimp [y]; linarith
    have hy_max : y < F.θMax.toReal := by dsimp [y]; linarith
    refine ⟨y, ⟨hx.1.trans_lt hxy, ?_⟩, hxy⟩
    rw [← ENNReal.ofReal_toReal h]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (F.θMin_nonneg.trans (hx.1.trans hxy.le))).mpr
      hy_max

private theorem Ioo_subset_interior (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) :
    Ioo a b ⊆ F.interiorInterval := fun _ hz ↦
  ⟨ha.1.trans_lt hz.1,
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (F.θMin_nonneg.trans (ha.1.trans hz.1.le))).mpr
      hz.2).trans_le hb.2⟩

private theorem intervalIntegrable_mul_hazardRate (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.halfOpenSupport) :
    IntervalIntegrable (fun z ↦ z * F.hazardRate z) volume F.θMin x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
    have hsub : Ioo F.θMin x ⊆ F.interiorInterval :=
      Ioo_subset_interior F ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1, hx.2.le⟩
    have hcont : ContinuousOn (fun z ↦ z * F.hazardRate z) (Ioo F.θMin x) :=
      (continuousOn_id.mul F.continuousOn_hazardRate).mono hsub
    refine ((F.integrableOn_f.mono_set hsub).const_mul (x / F.survivalFn x)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hz' : z ∈ F.interiorInterval := hsub hz
    have hz_nonneg : 0 ≤ z := F.θMin_nonneg.trans hz.1.le
    have hx_nonneg : 0 ≤ x := F.θMin_nonneg.trans hx.1
    have hf_pos : 0 < F.f z := F.f_pos z hz'.1 hz'.2
    have hS_pos : 0 < F.survivalFn x := F.survivalFn_pos hx.2
    have hS_le : F.survivalFn x ≤ F.survivalFn z := survivalFn_antitone F hz.2.le
    have hhr_nonneg : 0 ≤ F.hazardRate z := (F.hazardRate_pos hz').le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz_nonneg hhr_nonneg)]
    calc
      z * F.hazardRate z = z * (F.f z / F.survivalFn z) := rfl
      _ ≤ x * (F.f z / F.survivalFn x) :=
        mul_le_mul hz.2.le (div_le_div_of_nonneg_left hf_pos.le hS_pos hS_le)
          (div_nonneg hf_pos.le (hS_pos.le.trans hS_le)) hx_nonneg
      _ = x / F.survivalFn x * F.f z := by ring

private theorem plannedExposure_θMin (F : RegularValueDist) :
    plannedExposure F F.θMin = 0 :=
  intervalIntegral.integral_same

private theorem plannedExposure_nonneg (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.halfOpenSupport) :
    0 ≤ plannedExposure F x := by
  rw [plannedExposure, intervalIntegral.integral_of_le hx.1]
  refine setIntegral_nonneg_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_singleton x] with z hzx hz
  have hz' : z ∈ F.interiorInterval :=
    Ioo_subset_interior F ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1, hx.2.le⟩
      ⟨hz.1, lt_of_le_of_ne hz.2 hzx⟩
  exact mul_nonneg (F.θMin_nonneg.trans hz.1.le) (F.hazardRate_pos hz').le

private theorem strictMonoOn_plannedExposure (F : RegularValueDist) :
    StrictMonoOn (plannedExposure F) F.halfOpenSupport := by
  intro x hx y hy hxy
  have hint_x := intervalIntegrable_mul_hazardRate F hx
  have hint_y := intervalIntegrable_mul_hazardRate F hy
  have hint_xy : IntervalIntegrable (fun z ↦ z * F.hazardRate z) volume x y :=
    hint_y.mono_set ((uIcc_subset_Icc ⟨hx.1, hxy.le⟩ ⟨hx.1.trans hxy.le, le_rfl⟩).trans
      (uIcc_of_le (hx.1.trans hxy.le)).symm.subset)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_x hint_xy
  have hpos : 0 < ∫ z in x..y, z * F.hazardRate z := by
    rw [intervalIntegral.integral_of_le hxy.le]
    have h_int_on : IntegrableOn (fun z ↦ z * F.hazardRate z) (Ioc x y) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mp hint_xy
    have h_ae : 0 ≤ᵐ[volume.restrict (Ioc x y)] fun z ↦ z * F.hazardRate z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (ae_ne_singleton y)] with z hz hzy
      have hz' : z ∈ F.interiorInterval :=
        Ioo_subset_interior F ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ ⟨hz.1, lt_of_le_of_ne hz.2 hzy⟩
      exact mul_nonneg (F.θMin_nonneg.trans hz'.1.le) (F.hazardRate_pos hz').le
    rw [setIntegral_pos_iff_support_of_nonneg_ae h_ae h_int_on]
    have hsub : Ioo x y ⊆ Function.support (fun z ↦ z * F.hazardRate z) ∩ Ioc x y := by
      intro z hz
      have hz' : z ∈ F.interiorInterval :=
        Ioo_subset_interior F ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hz
      have hz_pos : 0 < z := lt_of_le_of_lt F.θMin_nonneg hz'.1
      exact ⟨(mul_pos hz_pos (F.hazardRate_pos hz')).ne', ⟨hz.1, hz.2.le⟩⟩
    have hvol : 0 < volume (Ioo x y) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  change plannedExposure F x < plannedExposure F y
  unfold plannedExposure
  linarith

private theorem plannedExposure_pos (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.interiorInterval) :
    0 < plannedExposure F x := by
  rw [← plannedExposure_θMin F]
  exact strictMonoOn_plannedExposure F ⟨le_rfl, F.θMin_lt_θMax⟩ ⟨hx.1.le, hx.2⟩ hx.1

private theorem continuousOn_plannedExposure (F : RegularValueDist) :
    ContinuousOn (plannedExposure F) F.halfOpenSupport := by
  intro x hx
  obtain ⟨x₁, hx₁_int, hx_lt_x₁⟩ := exists_gt_mem_interior F hx
  have hx₁ : x₁ ∈ F.halfOpenSupport := ⟨hx₁_int.1.le, hx₁_int.2⟩
  have hcont_x₁ : ContinuousOn (plannedExposure F) (uIcc F.θMin x₁) :=
    intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_mul_hazardRate F hx₁) left_mem_uIcc
  rw [uIcc_of_le hx₁.1] at hcont_x₁
  refine (hcont_x₁ x ⟨hx.1, hx_lt_x₁.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio x₁, isOpen_Iio, hx_lt_x₁, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩

/-- Planned exposure in quantile coordinates: $\beta_F(\nu(u)) = \mathcal Z_\nu(u)$ for
$u \in [0, 1)$ (`main.tex`, Section 3.1 & Appendix A). -/
theorem plannedExposure_quantileFn (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ico 0 1) :
    plannedExposure F (F.quantileFn u) = quantileExposure F.quantileFn u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [F.quantileFn_zero, plannedExposure, quantileExposure]
  · set x := F.quantileFn u
    have hx_int : x ∈ F.interiorInterval := F.quantileFn_mem_interiorInterval ⟨hu_pos, hu.2⟩
    let h : ℝ → ℝ := (Ioc F.θMin x).indicator (fun z ↦ z / F.survivalFn z)
    have hh_meas : Measurable h :=
      (measurable_id.div F.continuous_survivalFn.measurable).indicator measurableSet_Ioc
    have hS_pos : 0 < F.survivalFn x := F.survivalFn_pos hx_int.2
    have hh_int : Integrable h F.μ := by
      refine Integrable.of_bound hh_meas.aestronglyMeasurable (x / F.survivalFn x) ?_
      filter_upwards with z
      by_cases hz : z ∈ Ioc F.θMin x
      · simp only [h, indicator_of_mem hz, Real.norm_eq_abs]
        have hz_nonneg : 0 ≤ z := F.θMin_nonneg.trans hz.1.le
        have hSz_ge : F.survivalFn x ≤ F.survivalFn z := survivalFn_antitone F hz.2
        rw [abs_of_nonneg (div_nonneg hz_nonneg (hS_pos.le.trans hSz_ge))]
        exact (div_le_div_of_nonneg_left hz_nonneg hS_pos hSz_ge).trans
          (div_le_div_of_nonneg_right hz.2 hS_pos.le)
      · simp only [h, indicator_of_notMem hz, norm_zero]
        exact div_nonneg (F.θMin_nonneg.trans hx_int.1.le) hS_pos.le
    have hlhs : ∫ z, h z ∂F.μ = plannedExposure F x := by
      rw [F.integral_eq_integral_f h]
      have hcongr : ∀ z, h z * F.f z =
          (Ioc F.θMin x).indicator (fun z ↦ z * F.hazardRate z) z := by
        intro z
        by_cases hz : z ∈ Ioc F.θMin x
        · simp only [h, indicator_of_mem hz, RegularValueDist.hazardRate]; ring
        · simp [h, indicator_of_notMem hz]
      simp_rw [hcongr]
      have hsub : Ioc F.θMin x ⊆ F.interiorInterval := fun z hz ↦
        ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hx_int.2⟩
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
        ← intervalIntegral.integral_of_le hx_int.1.le, plannedExposure]
    have hrhs : ∫ z, h z ∂F.μ = quantileExposure F.quantileFn u := by
      have hq := integral_eq_integral_quantile F.measure_compl_Ici_θMin hh_int
      change ∫ z, h z ∂F.μ = ∫ v in (0 : ℝ)..1, h (F.quantileFn v) at hq
      rw [hq, intervalIntegral.integral_of_le zero_le_one]
      have hae : EqOn (fun v ↦ h (F.quantileFn v))
          ((Ioc 0 u).indicator (fun v ↦ F.quantileFn v / (1 - v))) (Ioo 0 1) := by
        intro v hv
        have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
        have hqv_gt : F.θMin < F.quantileFn v := (F.quantileFn_mem_interiorInterval hv).1
        have hqv_le_iff : F.quantileFn v ≤ x ↔ v ≤ u :=
          F.strictMonoOn_quantileFn.le_iff_le hv_Ico hu
        have hmem_iff : F.quantileFn v ∈ Ioc F.θMin x ↔ v ∈ Ioc 0 u :=
          ⟨fun hm ↦ ⟨hv.1, hqv_le_iff.mp hm.2⟩,
           fun hm ↦ ⟨hqv_gt, hqv_le_iff.mpr hm.2⟩⟩
        by_cases hvu : v ∈ Ioc 0 u
        · have hqv_mem : F.quantileFn v ∈ Ioc F.θMin x := hmem_iff.mpr hvu
          simp only [h, indicator_of_mem hqv_mem, indicator_of_mem hvu,
            survivalFn_eq_one_sub_cdfFn, F.cdfFn_quantileFn hv_Ico]
        · have hqv_nmem : F.quantileFn v ∉ Ioc F.θMin x := mt hmem_iff.mp hvu
          simp [h, indicator_of_notMem hqv_nmem, indicator_of_notMem hvu]
      have hae_Ioc : (fun v ↦ h (F.quantileFn v)) =ᵐ[volume.restrict (Ioc 0 1)]
          (Ioc 0 u).indicator (fun v ↦ F.quantileFn v / (1 - v)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (ae_ne_singleton 1)] with v hv hv1
        exact hae ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
      rw [integral_congr_ae hae_Ioc, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right hu.2.le),
        ← intervalIntegral.integral_of_le hu_pos.le, quantileExposure]
    exact hlhs.symm.trans hrhs

private def unitOpenMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitOpenMeasure :=
  ⟨by rw [unitOpenMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private def clampedQuantile (F : RegularValueDist) : ℝ → ℝ :=
  (Ico (0 : ℝ) 1).piecewise F.quantileFn (fun _ ↦ 0)

private theorem measurable_clampedQuantile (F : RegularValueDist) :
    Measurable (clampedQuantile F) :=
  F.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico

private theorem map_clampedQuantile_eq (F : RegularValueDist) :
    unitOpenMeasure.map (clampedQuantile F) = F.μ := by
  have hae : clampedQuantile F =ᵐ[unitOpenMeasure] F.quantileFn := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact piecewise_eq_of_mem _ _ _ ⟨hu.1.le, hu.2⟩
  rw [Measure.map_congr hae]
  exact map_quantile_eq F.measure_compl_Ici_θMin

private theorem prod_map_clampedQuantile_eq (F : RegularValueDist) :
    (unitOpenMeasure.prod unitOpenMeasure).map
      (Prod.map (clampedQuantile F) (clampedQuantile F)) = F.μ.prod F.μ := by
  rw [← Measure.map_prod_map unitOpenMeasure unitOpenMeasure
    (measurable_clampedQuantile F) (measurable_clampedQuantile F), map_clampedQuantile_eq]

private theorem measure_eq_one_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s)
    (h0 : μ sᶜ = 0) : μ s = 1 := by
  have h := measure_add_measure_compl hs (μ := μ)
  rw [h0, add_zero, measure_univ] at h
  exact h

private theorem measure_compl_eq_zero_of_eq_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s)
    (h1 : μ s = 1) : μ sᶜ = 0 := by
  rw [measure_compl hs (measure_ne_top μ s), measure_univ, h1, tsub_self]

private theorem ae_mem_interiorInterval (F : RegularValueDist) :
    ∀ᵐ x ∂F.μ, x ∈ F.interiorInterval :=
  ae_iff.mpr F.measure_compl_interiorInterval

private theorem ae_mem_prod_interiorInterval (F : RegularValueDist) :
    ∀ᵐ θ ∂(F.μ.prod F.μ), θ.1 ∈ F.interiorInterval ∧ θ.2 ∈ F.interiorInterval := by
  have hm := F.isOpen_interiorInterval.measurableSet
  have h1 : F.μ F.interiorInterval = 1 :=
    measure_eq_one_of_compl_eq_zero F.μ hm F.measure_compl_interiorInterval
  have hprod : (F.μ.prod F.μ) (F.interiorInterval ×ˢ F.interiorInterval) = 1 := by
    rw [Measure.prod_prod, h1, mul_one]
  exact ae_iff.mpr
    (measure_compl_eq_zero_of_eq_one (F.μ.prod F.μ) (hm.prod hm) hprod)

private theorem ae_mem_prod_unitOpen :
    ∀ᵐ u ∂(unitOpenMeasure.prod unitOpenMeasure),
      u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : unitOpenMeasure (Ioo (0 : ℝ) 1) = 1 := by
    rw [unitOpenMeasure, Measure.restrict_apply_self, Real.volume_Ioo]
    norm_num
  have hprod : (unitOpenMeasure.prod unitOpenMeasure) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, h1, mul_one]
  exact ae_iff.mpr
    (measure_compl_eq_zero_of_eq_one (unitOpenMeasure.prod unitOpenMeasure)
      (measurableSet_Ioo.prod measurableSet_Ioo) hprod)

private theorem ae_ne_diag_unitOpen :
    ∀ᵐ u ∂(unitOpenMeasure.prod unitOpenMeasure), u.1 ≠ u.2 := by
  rw [ae_iff]
  simp only [Classical.not_not]
  change (unitOpenMeasure.prod unitOpenMeasure) {u : ℝ × ℝ | u.1 = u.2} = 0
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hzero : ∀ x : ℝ, unitOpenMeasure {u : ℝ | x = u} = 0 := by
    intro x
    have heq : {u : ℝ | x = u} = {x} := by ext u; simp [eq_comm]
    rw [heq, unitOpenMeasure, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (by simp)
  have hzero' : ∀ x : ℝ, unitOpenMeasure {x} = 0 := fun x ↦ by
    simpa [eq_comm] using hzero x
  simp [hzero']

/-- `quantileExposure F.quantileFn` is nonnegative on `[0, 1)`. -/
theorem quantileExposure_nonneg (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ico 0 1) :
    0 ≤ quantileExposure F.quantileFn u := by
  rw [← plannedExposure_quantileFn F hu]
  exact plannedExposure_nonneg F (F.quantileFn_mem_halfOpenSupport hu)

/-- `quantileExposure F.quantileFn` is continuous on `[0, 1)`. -/
theorem continuousOn_quantileExposure (F : RegularValueDist) :
    ContinuousOn (quantileExposure F.quantileFn) (Ico 0 1) := by
  have heq : EqOn (quantileExposure F.quantileFn)
      (fun u ↦ plannedExposure F (F.quantileFn u)) (Ico 0 1) :=
    fun u hu ↦ (plannedExposure_quantileFn F hu).symm
  refine ContinuousOn.congr ?_ heq
  exact (continuousOn_plannedExposure F).comp F.continuousOn_quantileFn
    fun _ hu ↦ F.quantileFn_mem_halfOpenSupport hu

/-- `(1 - u) * quantileExposure F.quantileFn u` is integrable on `(0, 1)` under finite mean. -/
theorem integrableOn_one_sub_mul_quantileExposure (F : RegularValueDist) :
    IntegrableOn (fun u ↦ (1 - u) * quantileExposure F.quantileFn u) (Ioo 0 1) volume := by
  have hcont : ContinuousOn (fun u ↦ (1 - u) * quantileExposure F.quantileFn u) (Ioo 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((continuousOn_quantileExposure F).mono Ioo_subset_Ico_self)
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p ↦ ENNReal.ofReal ((1 - p.1) * (clampedQuantile F p.2 / (1 - p.2))))
  have hK_meas : Measurable K := by
    refine (ENNReal.measurable_ofReal.comp ?_).indicator
      (measurableSet_lt measurable_snd measurable_fst)
    exact (measurable_const.sub measurable_fst).mul
      (((measurable_clampedQuantile F).comp measurable_snd).div
        (measurable_const.sub measurable_snd))
  have hslice_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖(1 - u) * quantileExposure F.quantileFn u‖ₑ = ∫⁻ v, K (u, v) ∂unitOpenMeasure := by
    intro u hu
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have hnn := mul_nonneg h1u (quantileExposure_nonneg F ⟨hu.1.le, hu.2⟩)
    have hint : IntegrableOn (fun v ↦ F.quantileFn v / (1 - v)) (Ioo 0 u) volume := by
      have hc : ContinuousOn (fun v ↦ F.quantileFn v / (1 - v)) (Icc 0 u) :=
        (F.continuousOn_quantileFn.mono (fun v hv ↦ ⟨hv.1, hv.2.trans_lt hu.2⟩)).div
          (continuousOn_const.sub continuousOn_id) (fun v hv ↦ by linarith [hv.2, hu.2])
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnn_int : 0 ≤ᵐ[volume.restrict (Ioo 0 u)]
        fun v ↦ (1 - u) * (F.quantileFn v / (1 - v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hqv0 : 0 ≤ F.quantileFn v :=
        F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport ⟨hv.1.le, hv.2.trans hu.2⟩).1
      exact mul_nonneg h1u (div_nonneg hqv0 (by linarith [hv.2, hu.2]))
    rw [Real.enorm_eq_ofReal hnn, quantileExposure, intervalIntegral.integral_of_le hu.1.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hint.const_mul (1 - u)) hnn_int]
    have hsub : Iio u ∩ Ioo (0 : ℝ) 1 = Ioo 0 u := by
      ext v; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    have hcongr : ∀ v ∈ Ioo (0 : ℝ) 1, K (u, v) =
        (Iio u).indicator (fun v ↦ ENNReal.ofReal ((1 - u) * (F.quantileFn v / (1 - v)))) v := by
      intro v hv
      have hqv : clampedQuantile F v = F.quantileFn v :=
        piecewise_eq_of_mem _ _ _ ⟨hv.1.le, hv.2⟩
      by_cases hvu : v < u <;> simp [K, hvu, hqv]
    rw [unitOpenMeasure, setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hsub]
  have hae_eq : (fun u ↦ ‖(1 - u) * quantileExposure F.quantileFn u‖ₑ) =ᵐ[unitOpenMeasure]
      fun u ↦ ∫⁻ v, K (u, v) ∂unitOpenMeasure := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hslice_eq u hu
  change (∫⁻ u, ‖(1 - u) * quantileExposure F.quantileFn u‖ₑ ∂unitOpenMeasure) < ⊤
  rw [lintegral_congr_ae hae_eq, ← lintegral_prod _ hK_meas.aemeasurable,
    lintegral_prod_symm _ hK_meas.aemeasurable]
  have hslice_v : (fun v ↦ ∫⁻ u, K (u, v) ∂unitOpenMeasure) ≤ᵐ[unitOpenMeasure]
      fun v ↦ ‖F.quantileFn v‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hqv : clampedQuantile F v = F.quantileFn v :=
      piecewise_eq_of_mem _ _ _ ⟨hv.1.le, hv.2⟩
    have hqv_nn : 0 ≤ F.quantileFn v :=
      F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport ⟨hv.1.le, hv.2⟩).1
    have hpt : ∀ᵐ u ∂unitOpenMeasure, K (u, v) ≤ ENNReal.ofReal (F.quantileFn v) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hvu : v < u
      · simp only [K, mem_ofPred_eq, hvu, indicator_of_mem, hqv]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1v : 0 < 1 - v := sub_pos.mpr hv.2
        calc (1 - u) * (F.quantileFn v / (1 - v))
          _ ≤ (1 - v) * (F.quantileFn v / (1 - v)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hqv_nn h1v.le)
          _ = F.quantileFn v := mul_div_cancel₀ _ h1v.ne'
      · simp [K, hvu]
    calc (∫⁻ u, K (u, v) ∂unitOpenMeasure)
      _ ≤ ∫⁻ _, ENNReal.ofReal (F.quantileFn v) ∂unitOpenMeasure := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (F.quantileFn v) := by simp
      _ = ‖F.quantileFn v‖ₑ := (Real.enorm_eq_ofReal hqv_nn).symm
  exact lt_of_le_of_lt (lintegral_mono_ae hslice_v) F.integrableOn_quantileFn.2

private theorem integrable_and_integral_min_unitOpen {g : ℝ → ℝ} (hg : Measurable g)
    (hg_int : IntegrableOn (fun u ↦ (1 - u) * g u) (Ioo (0 : ℝ) 1) volume) :
    Integrable (fun p : ℝ × ℝ ↦ g (min p.1 p.2)) (unitOpenMeasure.prod unitOpenMeasure) ∧
      (∫ p : ℝ × ℝ, g (min p.1 p.2) ∂(unitOpenMeasure.prod unitOpenMeasure)) =
        2 * ∫ u in (0 : ℝ)..1, (1 - u) * g u := by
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
    · have hnlt : ¬ p.2 < p.1 := not_lt.mpr hle
      rw [min_eq_left hle]; simp [f₁, f₂, S₁, S₂, hle, hnlt]
    · have hlt : p.2 < p.1 := lt_of_not_ge hle
      rw [min_eq_right hlt.le]; simp [f₁, f₂, S₁, S₂, hle, hlt]
  have hIci_meas : ∀ u ∈ Ioo (0 : ℝ) 1, unitOpenMeasure (Ici u) = ENNReal.ofReal (1 - u) := by
    intro u hu
    rw [unitOpenMeasure, Measure.restrict_apply measurableSet_Ici]
    have hinter : Ici u ∩ Ioo (0 : ℝ) 1 = Ico u 1 := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu.1.trans_le h.1, h.2⟩⟩
    rw [hinter, Real.volume_Ico]
  have hIoi_meas : ∀ u ∈ Ioo (0 : ℝ) 1, unitOpenMeasure (Ioi u) = ENNReal.ofReal (1 - u) := by
    intro u hu
    rw [unitOpenMeasure, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Ioi u ∩ Ioo (0 : ℝ) 1 = Ioo u 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu.1.trans h.1, h.2⟩⟩
    rw [hinter, Real.volume_Ioo]
  have hf₁_int : Integrable f₁ (unitOpenMeasure.prod unitOpenMeasure) := by
    refine ⟨hf₁_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hf₁_meas.enorm.aemeasurable]
    have hae : (fun u₁ ↦ ∫⁻ u₂, ‖f₁ (u₁, u₂)‖ₑ ∂unitOpenMeasure) =ᵐ[unitOpenMeasure]
        fun u₁ ↦ ‖(1 - u₁) * g u₁‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
      have hind : (fun u₂ ↦ ‖f₁ (u₁, u₂)‖ₑ) =
          (Ici u₁).indicator (fun _ ↦ ENNReal.ofReal |g u₁|) := by
        ext u₂; by_cases h : u₁ ≤ u₂ <;> simp [f₁, S₁, h, Real.enorm_eq_ofReal_abs]
      rw [hind, lintegral_indicator_const measurableSet_Ici, hIci_meas u₁ hu₁,
        ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, Real.enorm_eq_ofReal_abs, abs_mul,
        abs_of_pos (sub_pos.mpr hu₁.2)]
    rw [lintegral_congr_ae hae]
    exact hg_int.2
  have hf₂_int : Integrable f₂ (unitOpenMeasure.prod unitOpenMeasure) := by
    refine ⟨hf₂_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hf₂_meas.enorm.aemeasurable]
    have hae : (fun u₂ ↦ ∫⁻ u₁, ‖f₂ (u₁, u₂)‖ₑ ∂unitOpenMeasure) =ᵐ[unitOpenMeasure]
        fun u₂ ↦ ‖(1 - u₂) * g u₂‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₂ hu₂
      have hind : (fun u₁ ↦ ‖f₂ (u₁, u₂)‖ₑ) =
          (Ioi u₂).indicator (fun _ ↦ ENNReal.ofReal |g u₂|) := by
        ext u₁; by_cases h : u₂ < u₁ <;> simp [f₂, S₂, h, Real.enorm_eq_ofReal_abs]
      rw [hind, lintegral_indicator_const measurableSet_Ioi, hIoi_meas u₂ hu₂,
        ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, Real.enorm_eq_ofReal_abs, abs_mul,
        abs_of_pos (sub_pos.mpr hu₂.2)]
    rw [lintegral_congr_ae hae]
    exact hg_int.2
  have hf₁_val : ∫ p, f₁ p ∂(unitOpenMeasure.prod unitOpenMeasure) =
      ∫ u in (0 : ℝ)..1, (1 - u) * g u := by
    rw [integral_prod _ hf₁_int]
    have hae : (fun u₁ ↦ ∫ u₂, f₁ (u₁, u₂) ∂unitOpenMeasure) =ᵐ[unitOpenMeasure]
        fun u₁ ↦ (1 - u₁) * g u₁ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
      have hind : (fun u₂ ↦ f₁ (u₁, u₂)) = (Ici u₁).indicator (fun _ ↦ g u₁) := by
        ext u₂; by_cases h : u₁ ≤ u₂ <;> simp [f₁, S₁, h]
      rw [hind, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, measureReal_def,
        hIci_meas u₁ hu₁, ENNReal.toReal_ofReal (sub_nonneg.mpr hu₁.2.le)]
    rw [integral_congr_ae hae, unitOpenMeasure, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hf₂_val : ∫ p, f₂ p ∂(unitOpenMeasure.prod unitOpenMeasure) =
      ∫ u in (0 : ℝ)..1, (1 - u) * g u := by
    rw [integral_prod_symm _ hf₂_int]
    have hae : (fun u₂ ↦ ∫ u₁, f₂ (u₁, u₂) ∂unitOpenMeasure) =ᵐ[unitOpenMeasure]
        fun u₂ ↦ (1 - u₂) * g u₂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₂ hu₂
      have hind : (fun u₁ ↦ f₂ (u₁, u₂)) = (Ioi u₂).indicator (fun _ ↦ g u₂) := by
        ext u₁; by_cases h : u₂ < u₁ <;> simp [f₂, S₂, h]
      rw [hind, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, measureReal_def,
        hIoi_meas u₂ hu₂, ENNReal.toReal_ofReal (sub_nonneg.mpr hu₂.2.le)]
    rw [integral_congr_ae hae, unitOpenMeasure, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  refine ⟨hdecomp ▸ hf₁_int.add hf₂_int, ?_⟩
  rw [hdecomp, integral_add hf₁_int hf₂_int, hf₁_val, hf₂_val, two_mul]

private theorem firstConcessionExposure_expectation_aux (F : RegularValueDist) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ)
    (hbdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C + D * z) :
    Integrable (fun θ ↦ Φ (firstConcessionExposure F θ)) (F.μ.prod F.μ) ∧
      ∫ θ, Φ (firstConcessionExposure F θ) ∂(F.μ.prod F.μ) =
        2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure F.quantileFn u) := by
  classical
  rcases hbdd with ⟨C, D, hCD⟩
  let C' := max C 0
  let D' := max D 0
  have hC'_nonneg : 0 ≤ C' := le_max_right _ _
  have hD'_nonneg : 0 ≤ D' := le_max_right _ _
  have hCD' : ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C' + D' * z := fun z hz ↦
    (hCD z hz).trans
      (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) hz))
  let cBeta : ℝ → ℝ := F.halfOpenSupport.piecewise (plannedExposure F) (fun _ ↦ 0)
  have hcBeta_meas : Measurable cBeta :=
    (continuousOn_plannedExposure F).measurable_piecewise continuousOn_const
      (measurableSet_halfOpenSupport F)
  let cQExp : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise (quantileExposure F.quantileFn) (fun _ ↦ 0)
  have hcQExp_meas : Measurable cQExp :=
    (continuousOn_quantileExposure F).measurable_piecewise continuousOn_const measurableSet_Ico
  have hH_meas : Measurable (fun θ : ℝ × ℝ ↦ Φ (cBeta (min θ.1 θ.2))) :=
    hΦ.comp (hcBeta_meas.comp (measurable_fst.min measurable_snd))
  have hH_ae : (fun θ : ℝ × ℝ ↦ Φ (firstConcessionExposure F θ)) =ᵐ[F.μ.prod F.μ]
      fun θ ↦ Φ (cBeta (min θ.1 θ.2)) := by
    filter_upwards [ae_mem_prod_interiorInterval F] with θ hθ
    have hmin : min θ.1 θ.2 ∈ F.halfOpenSupport :=
      ⟨le_min hθ.1.1.le hθ.2.1.le,
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hθ.1.2⟩
    simp [cBeta, firstConcessionExposure, piecewise_eq_of_mem _ _ _ hmin]
  let g : ℝ → ℝ := fun u ↦ Φ (cQExp u)
  have hg_meas : Measurable g := hΦ.comp hcQExp_meas
  have hg_int_Ioo : IntegrableOn (fun u ↦ (1 - u) * g u) (Ioo (0 : ℝ) 1) volume := by
    have hdom : IntegrableOn
        (fun u ↦ C' + D' * ((1 - u) * quantileExposure F.quantileFn u)) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).add
        ((integrableOn_one_sub_mul_quantileExposure F).const_mul D')
    refine hdom.mono' ((measurable_const.sub measurable_id).mul hg_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hcQ_eq : cQExp u = quantileExposure F.quantileFn u :=
      piecewise_eq_of_mem _ _ _ hu_Ico
    have hz_nonneg := quantileExposure_nonneg F hu_Ico
    have h1u_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have h1u_le : 1 - u ≤ 1 := by linarith [hu.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1u_nonneg]
    calc
      (1 - u) * |g u| = (1 - u) * |Φ (quantileExposure F.quantileFn u)| := by simp [g, hcQ_eq]
      _ ≤ (1 - u) * (C' + D' * quantileExposure F.quantileFn u) :=
        mul_le_mul_of_nonneg_left (hCD' _ hz_nonneg) h1u_nonneg
      _ = (1 - u) * C' + D' * ((1 - u) * quantileExposure F.quantileFn u) := by ring
      _ ≤ 1 * C' + D' * ((1 - u) * quantileExposure F.quantileFn u) :=
        add_le_add_left (mul_le_mul_of_nonneg_right h1u_le hC'_nonneg) _
      _ = C' + D' * ((1 - u) * quantileExposure F.quantileFn u) := by ring
  obtain ⟨hg_int_prod, hg_val_prod⟩ :=
    integrable_and_integral_min_unitOpen hg_meas hg_int_Ioo
  let φ := Prod.map (clampedQuantile F) (clampedQuantile F)
  have hφ_meas : Measurable φ :=
    (measurable_clampedQuantile F).prodMap (measurable_clampedQuantile F)
  have hcomp_ae : (fun u ↦ Φ (cBeta (min (φ u).1 (φ u).2))) =ᵐ[
      unitOpenMeasure.prod unitOpenMeasure] fun u ↦ g (min u.1 u.2) := by
    filter_upwards [ae_mem_prod_unitOpen] with u hu
    have hu1_Ico : u.1 ∈ Ico (0 : ℝ) 1 := ⟨hu.1.1.le, hu.1.2⟩
    have hu2_Ico : u.2 ∈ Ico (0 : ℝ) 1 := ⟨hu.2.1.le, hu.2.2⟩
    have hq1 : clampedQuantile F u.1 = F.quantileFn u.1 := piecewise_eq_of_mem _ _ _ hu1_Ico
    have hq2 : clampedQuantile F u.2 = F.quantileFn u.2 := piecewise_eq_of_mem _ _ _ hu2_Ico
    have hmin_q : min (F.quantileFn u.1) (F.quantileFn u.2) = F.quantileFn (min u.1 u.2) := by
      by_cases hle : u.1 ≤ u.2
      · rw [min_eq_left hle, min_eq_left
          (F.strictMonoOn_quantileFn.monotoneOn hu1_Ico hu2_Ico hle)]
      · have hle' : u.2 ≤ u.1 := le_of_not_ge hle
        rw [min_eq_right hle', min_eq_right
          (F.strictMonoOn_quantileFn.monotoneOn hu2_Ico hu1_Ico hle')]
    have hmin_u : min u.1 u.2 ∈ Ico (0 : ℝ) 1 :=
      ⟨le_min hu.1.1.le hu.2.1.le, (min_le_left _ _).trans_lt hu.1.2⟩
    have hmin_x : F.quantileFn (min u.1 u.2) ∈ F.halfOpenSupport :=
      F.quantileFn_mem_halfOpenSupport hmin_u
    change Φ (cBeta (min (clampedQuantile F u.1) (clampedQuantile F u.2))) =
      Φ (cQExp (min u.1 u.2))
    rw [hq1, hq2, hmin_q]
    dsimp only [cBeta, cQExp]
    rw [piecewise_eq_of_mem _ _ _ hmin_x, piecewise_eq_of_mem _ _ _ hmin_u,
      plannedExposure_quantileFn F hmin_u]
  have hH_int_map : Integrable (fun θ : ℝ × ℝ ↦ Φ (cBeta (min θ.1 θ.2)))
      ((unitOpenMeasure.prod unitOpenMeasure).map φ) := by
    rw [integrable_map_measure hH_meas.aestronglyMeasurable hφ_meas.aemeasurable]
    exact hg_int_prod.congr hcomp_ae.symm
  rw [prod_map_clampedQuantile_eq F] at hH_int_map
  have h_int_final : Integrable (fun θ ↦ Φ (firstConcessionExposure F θ)) (F.μ.prod F.μ) :=
    hH_int_map.congr hH_ae.symm
  refine ⟨h_int_final, ?_⟩
  rw [integral_congr_ae hH_ae, ← prod_map_clampedQuantile_eq F,
    integral_map hφ_meas.aemeasurable
      (by rw [prod_map_clampedQuantile_eq F]; exact hH_meas.aestronglyMeasurable),
    integral_congr_ae hcomp_ae, hg_val_prod]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_singleton 1] with u hu1 hu
  have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩
  simp [g, cQExp, piecewise_eq_of_mem _ _ _ hu_Ico]

private theorem selectedPhysicalStrategy_mem_halfOpen (G : EscalationTech) (F : RegularValueDist)
    {x : ℝ} (hx : x ∈ F.halfOpenSupport) :
    selectedPhysicalStrategy G F x ∈ G.halfOpenSupport :=
  G.invHazardClock_mem_halfOpenSupport (plannedExposure_nonneg F hx)

private theorem selectedPhysicalStrategy_nonneg (G : EscalationTech) (F : RegularValueDist)
    {x : ℝ} (hx : x ∈ F.halfOpenSupport) :
    0 ≤ selectedPhysicalStrategy G F x :=
  (selectedPhysicalStrategy_mem_halfOpen G F hx).1

private theorem strictMonoOn_selectedPhysicalStrategy (G : EscalationTech) (F : RegularValueDist) :
    StrictMonoOn (selectedPhysicalStrategy G F) F.halfOpenSupport :=
  G.strictMonoOn_invHazardClock.comp (strictMonoOn_plannedExposure F)
    (fun _ hx ↦ plannedExposure_nonneg F hx)

private theorem continuousOn_selectedPhysicalStrategy (G : EscalationTech) (F : RegularValueDist) :
    ContinuousOn (selectedPhysicalStrategy G F) F.halfOpenSupport :=
  G.continuousOn_invHazardClock.comp (continuousOn_plannedExposure F)
    (fun _ hx ↦ plannedExposure_nonneg F hx)

private theorem selectedExtendedStrategy_of_mem_halfOpen (G : EscalationTech)
    (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.halfOpenSupport) :
    selectedExtendedStrategy G F x = ENNReal.ofReal (selectedPhysicalStrategy G F x) := by
  have h1 : ¬ x < F.θMin := not_lt.mpr hx.1
  simp [selectedExtendedStrategy, toExtendedStrategy, h1, hx.2]

private theorem extSurvivalFn_selectedExtendedStrategy (G : EscalationTech) (F : RegularValueDist)
    {x : ℝ} (hx : x ∈ F.halfOpenSupport) :
    G.extSurvivalFn (selectedExtendedStrategy G F x) = Real.exp (-plannedExposure F x) := by
  rw [selectedExtendedStrategy_of_mem_halfOpen G F hx, EscalationTech.extSurvivalFn,
    if_neg ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (selectedPhysicalStrategy_nonneg G F hx),
    selectedPhysicalStrategy, G.survivalFn_invHazardClock (plannedExposure_nonneg F hx)]

private theorem measurable_selectedExtendedStrategy (G : EscalationTech) (F : RegularValueDist) :
    Measurable (selectedExtendedStrategy G F) := by
  classical
  let mid : ℝ → ℝ≥0∞ := F.halfOpenSupport.piecewise
    (fun x ↦ ENNReal.ofReal (selectedPhysicalStrategy G F x)) (fun _ ↦ ⊤)
  have hmid : Measurable mid :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_selectedPhysicalStrategy G F)).measurable_piecewise
      continuousOn_const (measurableSet_halfOpenSupport F)
  have heq : selectedExtendedStrategy G F = fun x ↦ if x < F.θMin then 0 else mid x := by
    ext x
    by_cases h1 : x < F.θMin
    · simp [selectedExtendedStrategy, toExtendedStrategy, h1]
    · have h1' : F.θMin ≤ x := not_lt.mp h1
      by_cases h2 : ENNReal.ofReal x < F.θMax
      · have hx : x ∈ F.halfOpenSupport := ⟨h1', h2⟩
        simp [selectedExtendedStrategy, toExtendedStrategy, h1, h2, mid,
          piecewise_eq_of_mem _ _ _ hx]
      · have hx : x ∉ F.halfOpenSupport := fun h ↦ h2 h.2
        simp [selectedExtendedStrategy, toExtendedStrategy, h1, h2, mid,
          piecewise_eq_of_notMem _ _ _ hx]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hmid

private theorem G_measure_ofReal_le (G : EscalationTech) {s : ℝ} (hs : 0 ≤ s) :
    G.μ {t : ℝ | ENNReal.ofReal s ≤ ENNReal.ofReal t} = ENNReal.ofReal (G.survivalFn s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hset : {t : ℝ | ENNReal.ofReal 0 ≤ ENNReal.ofReal t} = univ := by
      ext t; simp
    rw [hset, measure_univ, G.survivalFn_of_nonpos le_rfl, ENNReal.ofReal_one]
  · have hset : {t : ℝ | ENNReal.ofReal s ≤ ENNReal.ofReal t} = Ici s := by
      ext t
      simp only [mem_ofPred_eq, mem_Ici]
      refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.ofReal_le_ofReal h⟩
      by_contra ht_lt
      push Not at ht_lt
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [ENNReal.ofReal_of_nonpos ht0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
        linarith
      · exact absurd ((ENNReal.ofReal_le_ofReal_iff ht0.le).mp h) (not_le.mpr ht_lt)
    have := G.nullSingletonClass
    have hIci_eq_Ioi : G.μ (Ici s) = G.μ (Ioi s) := by
      have hunion : Ici s = {s} ∪ Ioi s := (Icc_union_Ioi_eq_Ici le_rfl).symm.trans (by simp)
      have hdisj : Disjoint ({s} : Set ℝ) (Ioi s) :=
        disjoint_singleton_left.mpr (lt_irrefl s)
      rw [hunion, measure_union hdisj measurableSet_Ioi, measure_singleton, zero_add]
    have hIoi_compl : Ioi s = (Iic s)ᶜ := compl_Iic.symm
    rw [hset, hIci_eq_Ioi, hIoi_compl, measure_compl measurableSet_Iic (measure_ne_top _ _),
      measure_univ, ← ProbabilityTheory.ofReal_cdf G.μ s, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (ProbabilityTheory.cdf_nonneg G.μ s)]
    rfl

/-- Selected equilibrium probability of peace equals the quantile functional (`main.tex`,
Appendix A, eq. `\eqref{peace1}`). -/
theorem peaceProb_eq_quantilePeaceProb (G : EscalationTech) (F : RegularValueDist) :
    peaceProb G F = quantilePeaceProb F.μ := by
  let σ := selectedExtendedStrategy G F
  have hσ_meas : Measurable σ := measurable_selectedExtendedStrategy G F
  let S : Set ((ℝ × ℝ) × ℝ) := {p | min (σ p.1.1) (σ p.1.2) ≤ ENNReal.ofReal p.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le
      ((hσ_meas.comp (measurable_fst.comp measurable_fst)).min
        (hσ_meas.comp (measurable_snd.comp measurable_fst)))
      (ENNReal.measurable_ofReal.comp measurable_snd)
  have hprod : ((F.μ.prod F.μ).prod G.μ) S =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (-firstConcessionExposure F θ)) ∂(F.μ.prod F.μ) := by
    rw [Measure.prod_apply hS_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_prod_interiorInterval F] with θ hθ
    have h1_ho : θ.1 ∈ F.halfOpenSupport := ⟨hθ.1.1.le, hθ.1.2⟩
    have h2_ho : θ.2 ∈ F.halfOpenSupport := ⟨hθ.2.1.le, hθ.2.2⟩
    have hmin_ho : min θ.1 θ.2 ∈ F.halfOpenSupport :=
      ⟨le_min h1_ho.1 h2_ho.1, (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt h1_ho.2⟩
    have hmin_σ : min (σ θ.1) (σ θ.2) =
        ENNReal.ofReal (selectedPhysicalStrategy G F (min θ.1 θ.2)) := by
      dsimp only [σ]
      rw [selectedExtendedStrategy_of_mem_halfOpen G F h1_ho,
        selectedExtendedStrategy_of_mem_halfOpen G F h2_ho]
      by_cases hle : θ.1 ≤ θ.2
      · have hτ_le := (strictMonoOn_selectedPhysicalStrategy G F).monotoneOn h1_ho h2_ho hle
        rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hτ_le)]
      · have hle' : θ.2 ≤ θ.1 := le_of_not_ge hle
        have hτ_le := (strictMonoOn_selectedPhysicalStrategy G F).monotoneOn h2_ho h1_ho hle'
        rw [min_eq_right hle', min_eq_right (ENNReal.ofReal_le_ofReal hτ_le)]
    change G.μ {t : ℝ | min (σ θ.1) (σ θ.2) ≤ ENNReal.ofReal t} = _
    rw [hmin_σ, G_measure_ofReal_le G (selectedPhysicalStrategy_nonneg G F hmin_ho),
      selectedPhysicalStrategy, G.survivalFn_invHazardClock (plannedExposure_nonneg F hmin_ho),
      firstConcessionExposure]
  have hΦ_meas : Measurable (fun z : ℝ ↦ Real.exp (-z)) :=
    Real.continuous_exp.measurable.comp measurable_neg
  have hΦ_bdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Real.exp (-z)| ≤ C + D * z := by
    refine ⟨1, 0, fun z hz ↦ ?_⟩
    rw [abs_of_pos (Real.exp_pos _), zero_mul, add_zero, Real.exp_le_one_iff]
    linarith
  obtain ⟨h_int, h_eq⟩ := firstConcessionExposure_expectation_aux F hΦ_meas hΦ_bdd
  have h_nonneg : 0 ≤ᵐ[F.μ.prod F.μ] fun θ ↦ Real.exp (-firstConcessionExposure F θ) :=
    ae_of_all _ (fun _ ↦ (Real.exp_pos _).le)
  have h_toReal : peaceProb G F =
      ∫ θ, Real.exp (-firstConcessionExposure F θ) ∂(F.μ.prod F.μ) := by
    rw [peaceProb, strategyPeaceProb, measureReal_def, hprod,
      integral_eq_lintegral_of_nonneg_ae h_nonneg h_int.aestronglyMeasurable]
  rw [h_toReal, h_eq]
  rfl

/-- Ex-ante equilibrium utility equals the quantile utility functional (`main.tex`, Appendix A,
eq. `\eqref{utility-quantile}`). -/
theorem exAnteUtility_eq_quantileUtility (G : EscalationTech) (F : RegularValueDist) :
    exAnteUtility G F = quantileUtilityFunctional F.quantileFn := by
  let σ := selectedExtendedStrategy G F
  have hσ_meas : Measurable σ := measurable_selectedExtendedStrategy G F
  have hfub₁ : exAnteUtility G F =
      ∫ θ : ℝ × ℝ, actionPayoff G θ.1 (σ θ.1) (σ θ.2) ∂(F.μ.prod F.μ) :=
    strategyExAnteUtility_eq_integral_actionPayoff G F.μ F.μ F.integrable_id hσ_meas hσ_meas
  let A : ℝ × ℝ → ℝ := fun θ ↦ actionPayoff G θ.1 (σ θ.1) (σ θ.2)
  have hA_meas : Measurable A := by
    have ha₁ : Measurable (fun θ : ℝ × ℝ ↦ σ θ.1) := hσ_meas.comp measurable_fst
    have ha₂ : Measurable (fun θ : ℝ × ℝ ↦ σ θ.2) := hσ_meas.comp measurable_snd
    have hsurv₁ : Measurable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (σ θ.1)) :=
      G.continuous_extSurvivalFn.measurable.comp ha₁
    have hsurv₂ : Measurable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (σ θ.2)) :=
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
    exact Measurable.ite (measurableSet_lt ha₁ ha₂) hsurv₁
      (Measurable.ite (measurableSet_lt ha₂ ha₁)
        ((measurable_const.add measurable_fst).mul hsurv₂)
        ((measurable_const.add (measurable_fst.div_const 2)).mul hsurv₁))
  let φ := Prod.map (clampedQuantile F) (clampedQuantile F)
  have hφ_meas : Measurable φ :=
    (measurable_clampedQuantile F).prodMap (measurable_clampedQuantile F)
  have hmap_eq : exAnteUtility G F = ∫ u, A (φ u) ∂(unitOpenMeasure.prod unitOpenMeasure) := by
    rw [hfub₁, ← prod_map_clampedQuantile_eq F,
      integral_map hφ_meas.aemeasurable
        (by rw [prod_map_clampedQuantile_eq F]; exact hA_meas.aestronglyMeasurable)]
  let cSurv : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise (quantileSurvival F.quantileFn) (fun _ ↦ 0)
  have hcSurv_meas : Measurable cSurv := by
    have hcont : ContinuousOn (quantileSurvival F.quantileFn) (Ico (0 : ℝ) 1) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_quantileExposure F).neg
    exact hcont.measurable_piecewise continuousOn_const measurableSet_Ico
  have hcSurv_bdd : ∀ u, 0 ≤ cSurv u ∧ cSurv u ≤ 1 := by
    intro u
    by_cases hu : u ∈ Ico (0 : ℝ) 1
    · simp only [cSurv, piecewise_eq_of_mem _ _ _ hu, quantileSurvival]
      exact ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (quantileExposure_nonneg F hu))⟩
    · simp [cSurv, piecewise_eq_of_notMem _ _ _ hu]
  let g₁ : ℝ × ℝ → ℝ := {u | u.1 < u.2}.indicator (fun u ↦ cSurv u.1)
  let g₂ : ℝ × ℝ → ℝ := {u | u.2 < u.1}.indicator (fun u ↦ (1 + clampedQuantile F u.1) * cSurv u.2)
  have hg₁_meas : Measurable g₁ :=
    (hcSurv_meas.comp measurable_fst).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hg₂_meas : Measurable g₂ :=
    (((measurable_const.add (measurable_clampedQuantile F)).comp measurable_fst).mul
      (hcSurv_meas.comp measurable_snd)).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hg₁_int : Integrable g₁ (unitOpenMeasure.prod unitOpenMeasure) := by
    refine Integrable.of_bound hg₁_meas.aestronglyMeasurable 1 ?_
    filter_upwards with u
    by_cases h : u.1 < u.2
    · dsimp only [g₁]
      rw [indicator_of_mem (show u ∈ {p : ℝ × ℝ | p.1 < p.2} from h),
        Real.norm_eq_abs, abs_of_nonneg (hcSurv_bdd u.1).1]
      exact (hcSurv_bdd u.1).2
    · simp [g₁, h]
  have hcq_int : Integrable (clampedQuantile F) unitOpenMeasure := by
    refine F.integrableOn_quantileFn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hu.1.le, hu.2⟩).symm
  have hg₂_int : Integrable g₂ (unitOpenMeasure.prod unitOpenMeasure) := by
    have hdom : Integrable (fun u : ℝ × ℝ ↦ 1 + clampedQuantile F u.1)
        (unitOpenMeasure.prod unitOpenMeasure) :=
      (integrable_const (1 : ℝ)).add (hcq_int.comp_fst unitOpenMeasure)
    refine hdom.mono' hg₂_meas.aestronglyMeasurable ?_
    filter_upwards [ae_mem_prod_unitOpen] with u hu
    have hu1_Ico : u.1 ∈ Ico (0 : ℝ) 1 := ⟨hu.1.1.le, hu.1.2⟩
    have hcq_eq : clampedQuantile F u.1 = F.quantileFn u.1 := piecewise_eq_of_mem _ _ _ hu1_Ico
    have hq_nn : 0 ≤ F.quantileFn u.1 :=
      F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport hu1_Ico).1
    by_cases h : u.2 < u.1
    · have hprod_nn : 0 ≤ (1 + F.quantileFn u.1) * cSurv u.2 :=
        mul_nonneg (by linarith) (hcSurv_bdd u.2).1
      dsimp only [g₂]
      rw [indicator_of_mem (show u ∈ {p : ℝ × ℝ | p.2 < p.1} from h), hcq_eq,
        Real.norm_eq_abs, abs_of_nonneg hprod_nn]
      calc (1 + F.quantileFn u.1) * cSurv u.2
        _ ≤ (1 + F.quantileFn u.1) * 1 :=
          mul_le_mul_of_nonneg_left (hcSurv_bdd u.2).2 (by linarith)
        _ = 1 + F.quantileFn u.1 := mul_one _
    · dsimp only [g₂]
      rw [indicator_of_notMem (show u ∉ {p : ℝ × ℝ | p.2 < p.1} from h), hcq_eq, norm_zero]
      linarith
  have hA_ae : (fun u ↦ A (φ u)) =ᵐ[unitOpenMeasure.prod unitOpenMeasure]
      fun u ↦ g₁ u + g₂ u := by
    filter_upwards [ae_mem_prod_unitOpen, ae_ne_diag_unitOpen] with u hu hne
    have hu1_Ico : u.1 ∈ Ico (0 : ℝ) 1 := ⟨hu.1.1.le, hu.1.2⟩
    have hu2_Ico : u.2 ∈ Ico (0 : ℝ) 1 := ⟨hu.2.1.le, hu.2.2⟩
    have hq1_ho := F.quantileFn_mem_halfOpenSupport hu1_Ico
    have hq2_ho := F.quantileFn_mem_halfOpenSupport hu2_Ico
    have hσ_eq : ∀ v (hv_Ico : v ∈ Ico (0 : ℝ) 1)
        (hq_ho : F.quantileFn v ∈ F.halfOpenSupport),
        G.extSurvivalFn (σ (F.quantileFn v)) = quantileSurvival F.quantileFn v := by
      intro v hv_Ico hq_ho
      dsimp only [σ]
      rw [extSurvivalFn_selectedExtendedStrategy G F hq_ho,
        plannedExposure_quantileFn F hv_Ico, quantileSurvival]
    have hφ1 : (φ u).1 = F.quantileFn u.1 :=
      piecewise_eq_of_mem (Ico (0 : ℝ) 1) F.quantileFn (fun _ ↦ 0) hu1_Ico
    have hφ2 : (φ u).2 = F.quantileFn u.2 :=
      piecewise_eq_of_mem (Ico (0 : ℝ) 1) F.quantileFn (fun _ ↦ 0) hu2_Ico
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq_lt : F.quantileFn u.1 < F.quantileFn u.2 :=
        F.strictMonoOn_quantileFn hu1_Ico hu2_Ico hlt
      have hτ_lt : selectedPhysicalStrategy G F (F.quantileFn u.1) <
          selectedPhysicalStrategy G F (F.quantileFn u.2) :=
        strictMonoOn_selectedPhysicalStrategy G F hq1_ho hq2_ho hq_lt
      have hσ_lt : σ (F.quantileFn u.1) < σ (F.quantileFn u.2) := by
        dsimp only [σ]
        rw [selectedExtendedStrategy_of_mem_halfOpen G F hq1_ho,
          selectedExtendedStrategy_of_mem_halfOpen G F hq2_ho]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (selectedPhysicalStrategy_nonneg G F hq1_ho)).mpr hτ_lt
      have hnlt : ¬ u.2 < u.1 := not_lt.mpr hlt.le
      dsimp only [A, g₁, g₂]
      rw [hφ1, hφ2, actionPayoff_of_lt G _ hσ_lt, hσ_eq u.1 hu1_Ico hq1_ho,
        indicator_of_mem (show u ∈ {p : ℝ × ℝ | p.1 < p.2} from hlt),
        indicator_of_notMem (show u ∉ {p : ℝ × ℝ | p.2 < p.1} from hnlt), add_zero]
      dsimp only [cSurv]
      rw [piecewise_eq_of_mem _ _ _ hu1_Ico]
    · have hq_gt : F.quantileFn u.2 < F.quantileFn u.1 :=
        F.strictMonoOn_quantileFn hu2_Ico hu1_Ico hgt
      have hτ_gt : selectedPhysicalStrategy G F (F.quantileFn u.2) <
          selectedPhysicalStrategy G F (F.quantileFn u.1) :=
        strictMonoOn_selectedPhysicalStrategy G F hq2_ho hq1_ho hq_gt
      have hσ_gt : σ (F.quantileFn u.2) < σ (F.quantileFn u.1) := by
        dsimp only [σ]
        rw [selectedExtendedStrategy_of_mem_halfOpen G F hq2_ho,
          selectedExtendedStrategy_of_mem_halfOpen G F hq1_ho]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (selectedPhysicalStrategy_nonneg G F hq2_ho)).mpr hτ_gt
      have hnlt : ¬ u.1 < u.2 := not_lt.mpr hgt.le
      dsimp only [A, g₁, g₂]
      rw [hφ1, hφ2, actionPayoff_of_gt G _ hσ_gt, hσ_eq u.2 hu2_Ico hq2_ho,
        indicator_of_notMem (show u ∉ {p : ℝ × ℝ | p.1 < p.2} from hnlt),
        indicator_of_mem (show u ∈ {p : ℝ × ℝ | p.2 < p.1} from hgt), zero_add]
      dsimp only [clampedQuantile, cSurv]
      rw [piecewise_eq_of_mem _ _ _ hu1_Ico, piecewise_eq_of_mem _ _ _ hu2_Ico]
  have hg₁_sub : ∀ u₁ ∈ Ioo (0 : ℝ) 1,
      ∫ u₂, g₁ (u₁, u₂) ∂unitOpenMeasure = quantileSurvival F.quantileFn u₁ * (1 - u₁) := by
    intro u₁ hu₁
    have hu₁_Ico : u₁ ∈ Ico (0 : ℝ) 1 := ⟨hu₁.1.le, hu₁.2⟩
    have hind : (fun u₂ ↦ g₁ (u₁, u₂)) =
        (Ioi u₁).indicator (fun _ ↦ quantileSurvival F.quantileFn u₁) := by
      ext u₂; by_cases h : u₁ < u₂ <;> simp [g₁, h, cSurv, piecewise_eq_of_mem _ _ _ hu₁_Ico]
    have hinter : Ioi u₁ ∩ Ioo (0 : ℝ) 1 = Ioo u₁ 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu₁.1.trans h.1, h.2⟩⟩
    rw [hind, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm,
      measureReal_def, unitOpenMeasure, Measure.restrict_apply measurableSet_Ioi, hinter,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hu₁.2.le)]
  have hg₂_sub : ∀ u₂ ∈ Ioo (0 : ℝ) 1,
      ∫ u₁, g₂ (u₁, u₂) ∂unitOpenMeasure =
        quantileSurvival F.quantileFn u₂ * ((1 - u₂) + ∫ v in u₂..1, F.quantileFn v) := by
    intro u₂ hu₂
    have hu₂_Ico : u₂ ∈ Ico (0 : ℝ) 1 := ⟨hu₂.1.le, hu₂.2⟩
    have hind : (fun u₁ ↦ g₂ (u₁, u₂)) = (Ioi u₂).indicator
        (fun u₁ ↦ quantileSurvival F.quantileFn u₂ * (1 + clampedQuantile F u₁)) := by
      ext u₁
      by_cases h : u₂ < u₁ <;>
        simp [g₂, h, cSurv, piecewise_eq_of_mem _ _ _ hu₂_Ico, mul_comm]
    have hinter : Ioi u₂ ∩ Ioo (0 : ℝ) 1 = Ioo u₂ 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu₂.1.trans h.1, h.2⟩⟩
    rw [hind, integral_indicator measurableSet_Ioi, unitOpenMeasure,
      Measure.restrict_restrict measurableSet_Ioi, hinter]
    have hae_q : EqOn (fun u₁ ↦ quantileSurvival F.quantileFn u₂ * (1 + clampedQuantile F u₁))
        (fun u₁ ↦ quantileSurvival F.quantileFn u₂ * (1 + F.quantileFn u₁)) (Ioo u₂ 1) := by
      intro u₁ hu₁
      have hu₁_Ico : u₁ ∈ Ico (0 : ℝ) 1 := ⟨(hu₂.1.trans hu₁.1).le, hu₁.2⟩
      simp [clampedQuantile, piecewise_eq_of_mem _ _ _ hu₁_Ico]
    rw [setIntegral_congr_fun measurableSet_Ioo hae_q, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hu₂.2.le, intervalIntegral.integral_const_mul]
    congr 1
    have hint_ν : IntervalIntegrable F.quantileFn volume u₂ 1 :=
      F.intervalIntegrable_quantileFn ⟨hu₂.1.le, hu₂.2.le⟩ ⟨zero_le_one, le_rfl⟩
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_ν,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hg₁_val : ∫ u, g₁ u ∂(unitOpenMeasure.prod unitOpenMeasure) =
      ∫ u in (0 : ℝ)..1, quantileSurvival F.quantileFn u * (1 - u) := by
    rw [integral_prod _ hg₁_int]
    have hae : (fun u₁ ↦ ∫ u₂, g₁ (u₁, u₂) ∂unitOpenMeasure) =ᵐ[unitOpenMeasure]
        fun u₁ ↦ quantileSurvival F.quantileFn u₁ * (1 - u₁) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁ using hg₁_sub u₁ hu₁
    rw [integral_congr_ae hae, unitOpenMeasure, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hg₂_val : ∫ u, g₂ u ∂(unitOpenMeasure.prod unitOpenMeasure) =
      ∫ u in (0 : ℝ)..1, quantileSurvival F.quantileFn u *
        ((1 - u) + ∫ v in u..1, F.quantileFn v) := by
    rw [integral_prod_symm _ hg₂_int]
    have hae : (fun u₂ ↦ ∫ u₁, g₂ (u₁, u₂) ∂unitOpenMeasure) =ᵐ[unitOpenMeasure]
        fun u₂ ↦ quantileSurvival F.quantileFn u₂ *
          ((1 - u₂) + ∫ v in u₂..1, F.quantileFn v) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₂ hu₂ using hg₂_sub u₂ hu₂
    rw [integral_congr_ae hae, unitOpenMeasure, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hint₁ : IntervalIntegrable
      (fun u ↦ quantileSurvival F.quantileFn u * (1 - u)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine hg₁_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁ using hg₁_sub u₁ hu₁
  have hint₂ : IntervalIntegrable
      (fun u ↦ quantileSurvival F.quantileFn u * ((1 - u) + ∫ v in u..1, F.quantileFn v))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine hg₂_int.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₂ hu₂ using hg₂_sub u₂ hu₂
  rw [hmap_eq, integral_congr_ae hA_ae, integral_add hg₁_int hg₂_int, hg₁_val, hg₂_val,
    ← intervalIntegral.integral_add hint₁ hint₂, quantileUtilityFunctional]
  refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
  ring

/-- Expectation of $\Phi(Z_F)$ under $F \otimes F$ equals
$2 \int_0^1 (1 - u)\Phi(\mathcal Z_\nu(u))\,du$ for measurable $\Phi$ of at most linear growth
(`online.tex`, Online Appendix OD). -/
theorem firstConcessionExposure_expectation_eq (F : RegularValueDist) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ)
    (hbdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C + D * z) :
    Integrable (fun θ ↦ Φ (firstConcessionExposure F θ)) (F.μ.prod F.μ) ∧
      ∫ θ, Φ (firstConcessionExposure F θ) ∂(F.μ.prod F.μ) =
        2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure F.quantileFn u) :=
  firstConcessionExposure_expectation_aux F hΦ hbdd

private theorem hasDerivAt_plannedExposure (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.interiorInterval) :
    HasDerivAt (plannedExposure F) (x * F.hazardRate x) x := by
  have hint := intervalIntegrable_mul_hazardRate F ⟨hx.1.le, hx.2⟩
  have hcont : ContinuousOn (fun z ↦ z * F.hazardRate z) F.interiorInterval :=
    continuousOn_id.mul F.continuousOn_hazardRate
  have hopen := F.isOpen_interiorInterval
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter hopen x hx) (hcont.continuousAt (hopen.mem_nhds hx))

private theorem tendsto_perturbedPlannedExposure (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.halfOpenSupport) :
    Tendsto (fun c ↦ perturbedPlannedExposure F c x) (𝓝[<] (1 : ℝ))
      (𝓝 (plannedExposure F x)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · simp [perturbedPlannedExposure, plannedExposure]
  · have hIoo_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    have hS_pos : 0 < F.survivalFn x := F.survivalFn_pos hx.2
    have hsub : Ioo F.θMin x ⊆ F.interiorInterval :=
      Ioo_subset_interior F ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1, hx.2.le⟩
    let bnd : ℝ → ℝ := fun z ↦ (x / F.survivalFn x) * F.f z
    have hbnd_int : IntervalIntegrable bnd volume F.θMin x := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
      exact (F.integrableOn_f.mono_set hsub).const_mul _
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence bnd
    · filter_upwards [hIoo_mem] with c hc
      rw [uIoc_of_le hx.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hcont : ContinuousOn (fun z ↦ z * c * F.f z / (1 - c * F.cdfFn z)) (Ioo F.θMin x) := by
        refine (((continuousOn_id.mul continuousOn_const).mul
          (F.f_continuousOn.mono hsub)).div
          (continuousOn_const.sub (continuousOn_const.mul F.continuous_cdfFn.continuousOn)) ?_)
        intro z _
        have hcdf_le : F.cdfFn z ≤ 1 := ProbabilityTheory.cdf_le_one F.μ z
        have hpos : 0 < 1 - c * F.cdfFn z := by nlinarith [hc.1, hc.2, hcdf_le]
        exact hpos.ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [hIoo_mem] with c hc
      filter_upwards [ae_ne_singleton x] with z hzx hz
      rw [uIoc_of_le hx.1] at hz
      have hz' : z ∈ F.interiorInterval := hsub ⟨hz.1, lt_of_le_of_ne hz.2 hzx⟩
      have hz_nonneg : 0 ≤ z := F.θMin_nonneg.trans hz'.1.le
      have hf_pos : 0 < F.f z := F.f_pos z hz'.1 hz'.2
      have hcdf_nonneg : 0 ≤ F.cdfFn z := ProbabilityTheory.cdf_nonneg F.μ z
      have hcdf_le : F.cdfFn z ≤ F.cdfFn x := ProbabilityTheory.monotone_cdf F.μ hz.2
      have hden_ge : F.survivalFn x ≤ 1 - c * F.cdfFn z := by
        change 1 - F.cdfFn x ≤ 1 - c * F.cdfFn z
        nlinarith [hc.1, hc.2, hcdf_nonneg, hcdf_le]
      have hden_pos : 0 < 1 - c * F.cdfFn z := hS_pos.trans_le hden_ge
      have hnum_nonneg : 0 ≤ z * c * F.f z :=
        mul_nonneg (mul_nonneg hz_nonneg hc.1.le) hf_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
      calc
        z * c * F.f z / (1 - c * F.cdfFn z) ≤ x * 1 * F.f z / F.survivalFn x := by
          have hzc : z * c ≤ x * 1 := by nlinarith [hz.2, hc.1, hc.2, hz_nonneg]
          have hnum_le : z * c * F.f z ≤ x * 1 * F.f z :=
            mul_le_mul_of_nonneg_right hzc hf_pos.le
          exact (div_le_div_of_nonneg_left hnum_nonneg hS_pos hden_ge).trans
            (div_le_div_of_nonneg_right hnum_le hS_pos.le)
        _ = bnd z := by simp [bnd]; ring
    · exact hbnd_int
    · filter_upwards [ae_ne_singleton x] with z hzx hz
      rw [uIoc_of_le hx.1] at hz
      have hz' : z ∈ F.interiorInterval := hsub ⟨hz.1, lt_of_le_of_ne hz.2 hzx⟩
      have hSz_pos : 0 < F.survivalFn z := F.survivalFn_pos hz'.2
      have hcont_c : ContinuousAt
          (fun c : ℝ ↦ z * c * F.f z / (1 - c * F.cdfFn z)) 1 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simpa [one_mul, ← survivalFn_eq_one_sub_cdfFn] using hSz_pos.ne'
      have hlim : Tendsto (fun c : ℝ ↦ z * c * F.f z / (1 - c * F.cdfFn z))
          (𝓝[<] 1) (𝓝 (z * 1 * F.f z / (1 - 1 * F.cdfFn z))) :=
        hcont_c.tendsto.mono_left nhdsWithin_le_nhds
      have htarget : z * 1 * F.f z / (1 - 1 * F.cdfFn z) = z * F.hazardRate z := by
        simp only [RegularValueDist.hazardRate, survivalFn_eq_one_sub_cdfFn]
        ring
      rwa [htarget] at hlim

private theorem perturbedPlannedExposure_nonneg_of_mem_halfOpen (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ F.halfOpenSupport) :
    0 ≤ perturbedPlannedExposure F c x := by
  rw [perturbedPlannedExposure, intervalIntegral.integral_of_le hx.1]
  refine setIntegral_nonneg_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_singleton x] with z hzx hz
  have hz' : z ∈ F.interiorInterval :=
    Ioo_subset_interior F ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1, hx.2.le⟩
      ⟨hz.1, lt_of_le_of_ne hz.2 hzx⟩
  have hz_nonneg : 0 ≤ z := F.θMin_nonneg.trans hz'.1.le
  have hf_pos : 0 < F.f z := F.f_pos z hz'.1 hz'.2
  have hcdf_le : F.cdfFn z ≤ 1 := ProbabilityTheory.cdf_le_one F.μ z
  have hden_pos : 0 < 1 - c * F.cdfFn z := by nlinarith [hc.1, hc.2, hcdf_le]
  exact div_nonneg (mul_nonneg (mul_nonneg hz_nonneg hc.1.le) hf_pos.le) hden_pos.le

private theorem tendsto_plannedExposure_quantileFn_atTop (F : RegularValueDist) :
    Tendsto (fun u ↦ plannedExposure F (F.quantileFn u)) (𝓝[<] (1 : ℝ)) atTop := by
  let x₀ := F.quantileFn (1 / 2)
  have hx₀ : x₀ ∈ F.interiorInterval :=
    F.quantileFn_mem_interiorInterval ⟨by norm_num, by norm_num⟩
  have hx₀_pos : 0 < x₀ := lt_of_le_of_lt F.θMin_nonneg hx₀.1
  have hS_lim : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc_sub : Continuous (fun u : ℝ ↦ 1 - u) := continuous_const.sub continuous_id
      simpa using (hc_sub.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.mpr (mem_Iio.mp hu)
  have hlog_atTop : Tendsto (fun u ↦ -Real.log (1 - u)) (𝓝[<] (1 : ℝ)) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hS_lim)
  have hrhs_atTop : Tendsto
      (fun u ↦ x₀ * (-Real.log (1 - u) - (-Real.log (F.survivalFn x₀))))
      (𝓝[<] (1 : ℝ)) atTop :=
    (hlog_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hx₀_pos
  refine tendsto_atTop_mono' (𝓝[<] (1 : ℝ)) ?_ hrhs_atTop
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
  set x := F.quantileFn u
  have hx₀_lt_x : x₀ < x :=
    F.strictMonoOn_quantileFn ⟨by norm_num, by norm_num⟩ ⟨by linarith [hu.1], hu.2⟩ hu.1
  have hx_int : x ∈ F.interiorInterval :=
    F.quantileFn_mem_interiorInterval ⟨by linarith [hu.1], hu.2⟩
  have hx_ho : x ∈ F.halfOpenSupport := ⟨hx_int.1.le, hx_int.2⟩
  have hint_0 : IntervalIntegrable (fun z ↦ z * F.hazardRate z) volume F.θMin x₀ :=
    intervalIntegrable_mul_hazardRate F ⟨hx₀.1.le, hx₀.2⟩
  have hint_x : IntervalIntegrable (fun z ↦ z * F.hazardRate z) volume x₀ x :=
    (intervalIntegrable_mul_hazardRate F hx_ho).mono_set
      ((uIcc_subset_Icc ⟨hx₀.1.le, hx₀_lt_x.le⟩ ⟨hx₀.1.le.trans hx₀_lt_x.le, le_rfl⟩).trans
        (uIcc_of_le hx_ho.1).symm.subset)
  have hsplit : plannedExposure F x =
      plannedExposure F x₀ + ∫ z in x₀..x, z * F.hazardRate z :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0 hint_x).symm
  have hint_hr : IntervalIntegrable F.hazardRate volume x₀ x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx₀_lt_x.le]
    exact F.continuousOn_hazardRate.mono
      (fun z hz ↦ ⟨lt_of_lt_of_le hx₀.1 hz.1,
        (ENNReal.ofReal_le_ofReal hz.2).trans_lt hx_int.2⟩)
  have hlog_int : ∫ z in x₀..x, F.hazardRate z =
      -Real.log (1 - u) - (-Real.log (F.survivalFn x₀)) := by
    have hderiv : ∀ z ∈ uIcc x₀ x,
        HasDerivAt (fun w ↦ -Real.log (F.survivalFn w)) (F.hazardRate z) z := by
      intro z hz
      rw [uIcc_of_le hx₀_lt_x.le] at hz
      have hz' : z ∈ F.interiorInterval :=
        ⟨lt_of_lt_of_le hx₀.1 hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hx_int.2⟩
      have hd_log := ((hasDerivAt_survivalFn_of_mem F hz').log (F.survivalFn_pos hz'.2).ne').neg
      have hhr_eq : F.hazardRate z = -(-F.f z / F.survivalFn z) := by
        unfold RegularValueDist.hazardRate; ring
      rw [hhr_eq]; exact hd_log
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_hr]
    have hSx : F.survivalFn x = 1 - u := by
      rw [survivalFn_eq_one_sub_cdfFn, F.cdfFn_quantileFn ⟨by linarith [hu.1], hu.2⟩]
    rw [hSx]
  have hmono : x₀ * ∫ z in x₀..x, F.hazardRate z ≤ ∫ z in x₀..x, z * F.hazardRate z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx₀_lt_x.le (hint_hr.const_mul x₀) hint_x ?_
    intro z hz
    have hz' : z ∈ F.interiorInterval :=
      ⟨lt_of_lt_of_le hx₀.1 hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hx_int.2⟩
    exact mul_le_mul_of_nonneg_right hz.1 (F.hazardRate_pos hz').le
  have hβ0 : 0 ≤ plannedExposure F x₀ := plannedExposure_nonneg F ⟨hx₀.1.le, hx₀.2⟩
  rw [hlog_int] at hmono
  linarith

private theorem exists_selectedPhysicalStrategy_eq (G : EscalationTech) (F : RegularValueDist)
    {t : ℝ} (ht : t ∈ G.halfOpenSupport) :
    ∃ x ∈ F.halfOpenSupport, selectedPhysicalStrategy G F x = t := by
  have hb_nonneg : 0 ≤ G.hazardClock t := G.hazardClock_nonneg ht
  have hev := (tendsto_plannedExposure_quantileFn_atTop F).eventually_ge_atTop (G.hazardClock t)
  obtain ⟨u, hu_ge, hu_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hq := F.quantileFn_mem_interiorInterval hu_mem
  have hcont : ContinuousOn (plannedExposure F) (Icc F.θMin (F.quantileFn u)) :=
    (continuousOn_plannedExposure F).mono
      (fun z hz ↦ ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hq.2⟩)
  have hmem_range : G.hazardClock t ∈
      Icc (plannedExposure F F.θMin) (plannedExposure F (F.quantileFn u)) := by
    rw [plannedExposure_θMin]
    exact ⟨hb_nonneg, hu_ge⟩
  obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc hq.1.le hcont hmem_range
  refine ⟨x, ⟨hx_Icc.1, (ENNReal.ofReal_le_ofReal hx_Icc.2).trans_lt hq.2⟩, ?_⟩
  rw [selectedPhysicalStrategy, hx_eq, G.invHazardClock_hazardClock ht]

private def expNegBetaMulF (F : RegularValueDist) (y : ℝ) : ℝ :=
  Real.exp (-plannedExposure F y) * F.f y

private theorem integrableOn_expNegBetaMulF (F : RegularValueDist) :
    IntegrableOn (expNegBetaMulF F) F.interiorInterval volume := by
  have hm := F.isOpen_interiorInterval.measurableSet
  have hcont : ContinuousOn (expNegBetaMulF F) F.interiorInterval :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_plannedExposure F).mono (fun _ hy ↦ ⟨hy.1.le, hy.2⟩)).neg).mul
      F.f_continuousOn
  refine F.integrableOn_f.mono' (hcont.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with y hy
  have h1 : Real.exp (-plannedExposure F y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (plannedExposure_nonneg F ⟨hy.1.le, hy.2⟩))
  have hf_pos : 0 < F.f y := F.f_pos y hy.1 hy.2
  rw [expNegBetaMulF, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hf_pos.le)]
  nlinarith

private theorem intervalIntegrable_expNegBetaMulF (F : RegularValueDist) (a b : ℝ)
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) :
    IntervalIntegrable (expNegBetaMulF F) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      ((integrableOn_expNegBetaMulF F).mono_set (Ioo_subset_interior F ha hb))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      ((integrableOn_expNegBetaMulF F).mono_set (Ioo_subset_interior F hb ha))).symm

private theorem unperturbedInterimPayoff_eq_reportFn (G : EscalationTech) (F : RegularValueDist)
    (θ : ℝ) {x : ℝ} (hx : x ∈ F.halfOpenSupport) :
    unperturbedInterimPayoff G F θ (selectedExtendedStrategy G F x)
        (selectedExtendedStrategy G F) =
      Real.exp (-plannedExposure F x) * F.survivalFn x +
        (1 + θ) * ∫ y in F.θMin..x, expNegBetaMulF F y := by
  classical
  let σ := selectedExtendedStrategy G F
  have _ := F.nullSingletonClass
  have hcBeta_meas : Measurable (F.halfOpenSupport.piecewise
      (fun y ↦ Real.exp (-plannedExposure F y)) (fun _ ↦ 0)) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_plannedExposure F).neg).measurable_piecewise
      continuousOn_const (measurableSet_halfOpenSupport F)
  let g₁ : ℝ → ℝ := (Iic x).indicator
    (fun y ↦ (1 + θ) * F.halfOpenSupport.piecewise
      (fun y ↦ Real.exp (-plannedExposure F y)) (fun _ ↦ 0) y)
  let g₂ : ℝ → ℝ := (Ioi x).indicator (fun _ ↦ Real.exp (-plannedExposure F x))
  have hg₁_int : Integrable g₁ F.μ := by
    refine Integrable.of_bound
      ((measurable_const.mul hcBeta_meas).indicator measurableSet_Iic).aestronglyMeasurable
      |1 + θ| ?_
    filter_upwards [ae_mem_interiorInterval F] with y hy
    have hy_ho : y ∈ F.halfOpenSupport := ⟨hy.1.le, hy.2⟩
    have he1 : Real.exp (-plannedExposure F y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (plannedExposure_nonneg F hy_ho))
    by_cases hyx : y ≤ x
    · simp only [g₁, mem_Iic.mpr hyx, indicator_of_mem, piecewise_eq_of_mem _ _ _ hy_ho,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) he1
    · simp [g₁, hyx]
  have hg₂_int : Integrable g₂ F.μ := (integrable_const _).indicator measurableSet_Ioi
  have hae : (fun y ↦ actionPayoff G θ (σ x) (σ y)) =ᵐ[F.μ] fun y ↦ g₁ y + g₂ y := by
    have hae_ne : ∀ᵐ y ∂F.μ, y ≠ x := ae_iff.mpr (by simp)
    filter_upwards [ae_mem_interiorInterval F, hae_ne] with y hy hyx
    have hy_ho : y ∈ F.halfOpenSupport := ⟨hy.1.le, hy.2⟩
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · have hτ_lt : selectedPhysicalStrategy G F y < selectedPhysicalStrategy G F x :=
        strictMonoOn_selectedPhysicalStrategy G F hy_ho hx hlt
      have hσ_lt : σ y < σ x := by
        dsimp only [σ]
        rw [selectedExtendedStrategy_of_mem_halfOpen G F hy_ho,
          selectedExtendedStrategy_of_mem_halfOpen G F hx]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (selectedPhysicalStrategy_nonneg G F hy_ho)).mpr hτ_lt
      rw [actionPayoff_of_gt G θ hσ_lt, extSurvivalFn_selectedExtendedStrategy G F hy_ho]
      simp [g₁, g₂, hlt.le, not_lt_of_gt hlt, piecewise_eq_of_mem _ _ _ hy_ho]
    · have hτ_gt : selectedPhysicalStrategy G F x < selectedPhysicalStrategy G F y :=
        strictMonoOn_selectedPhysicalStrategy G F hx hy_ho hgt
      have hσ_gt : σ x < σ y := by
        dsimp only [σ]
        rw [selectedExtendedStrategy_of_mem_halfOpen G F hx,
          selectedExtendedStrategy_of_mem_halfOpen G F hy_ho]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (selectedPhysicalStrategy_nonneg G F hx)).mpr hτ_gt
      rw [actionPayoff_of_lt G θ hσ_gt, extSurvivalFn_selectedExtendedStrategy G F hx]
      simp [g₁, g₂, not_le_of_gt hgt, hgt]
  rw [unperturbedInterimPayoff, integral_congr_ae hae, integral_add hg₁_int hg₂_int]
  have hval₂ : ∫ y, g₂ y ∂F.μ = Real.exp (-plannedExposure F x) * F.survivalFn x := by
    have hcompl : Ioi x = (Iic x)ᶜ := compl_Iic.symm
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm, hcompl,
      measureReal_def, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def, ← ProbabilityTheory.cdf_eq_real]
    rfl
  have hval₁ : ∫ y, g₁ y ∂F.μ = (1 + θ) * ∫ y in F.θMin..x, expNegBetaMulF F y := by
    rw [F.integral_eq_integral_f, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    have hsub : Ioo F.θMin x ⊆ F.interiorInterval :=
      Ioo_subset_interior F ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1, hx.2.le⟩
    have hset : (Iic x ∩ F.interiorInterval : Set ℝ) =ᵐ[volume] (Ioo F.θMin x : Set ℝ) := by
      have h1 : Ioo F.θMin x ⊆ Iic x ∩ F.interiorInterval := fun y hy ↦ ⟨hy.2.le, hsub hy⟩
      have h2 : Iic x ∩ F.interiorInterval ⊆ Ioc F.θMin x := fun y hy ↦ ⟨hy.2.1, hy.1⟩
      exact EventuallyLE.antisymm ((LE.le.eventuallyLE h2).trans Ioo_ae_eq_Ioc.symm.le)
        (LE.le.eventuallyLE h1)
    have hcongr : ∀ y ∈ F.interiorInterval, g₁ y * F.f y =
        (Iic x).indicator (fun y ↦ (1 + θ) * expNegBetaMulF F y) y := by
      intro y hy
      have hy_ho : y ∈ F.halfOpenSupport := ⟨hy.1.le, hy.2⟩
      by_cases hyx : y ≤ x <;>
        simp [g₁, hyx, piecewise_eq_of_mem _ _ _ hy_ho, expNegBetaMulF, mul_assoc]
    rw [setIntegral_congr_fun F.isOpen_interiorInterval.measurableSet hcongr,
      setIntegral_indicator measurableSet_Iic, inter_comm, Measure.restrict_congr_set hset]
  rw [hval₁, hval₂, add_comm]

private theorem unperturbedInterimPayoff_of_tMax_le (G : EscalationTech) (F : RegularValueDist)
    (θ : ℝ) {a : ℝ≥0∞} (ha : G.tMax ≤ a) :
    unperturbedInterimPayoff G F θ a (selectedExtendedStrategy G F) =
      (1 + θ) * ∫ y in F.interiorInterval, expNegBetaMulF F y := by
  let σ := selectedExtendedStrategy G F
  have hae : (fun y ↦ actionPayoff G θ a (σ y)) =ᵐ[F.μ]
      fun y ↦ (1 + θ) * Real.exp (-plannedExposure F y) := by
    filter_upwards [ae_mem_interiorInterval F] with y hy
    have hy_ho : y ∈ F.halfOpenSupport := ⟨hy.1.le, hy.2⟩
    have hσ_lt_a : σ y < a := by
      dsimp only [σ]
      rw [selectedExtendedStrategy_of_mem_halfOpen G F hy_ho]
      exact (selectedPhysicalStrategy_mem_halfOpen G F hy_ho).2.trans_le ha
    rw [actionPayoff_of_gt G θ hσ_lt_a]
    dsimp only [σ]
    rw [extSurvivalFn_selectedExtendedStrategy G F hy_ho]
  rw [unperturbedInterimPayoff, integral_congr_ae hae, F.integral_eq_integral_f,
    ← integral_const_mul]
  refine setIntegral_congr_fun F.isOpen_interiorInterval.measurableSet fun y _ ↦ ?_
  simp [expNegBetaMulF, mul_assoc]

/-- **Lemma OA.3 (core form)** (`\ref{FOC}`, Selected symmetric equilibrium, `online.tex`,
Online Appendix OA). -/
theorem propSelectedSymmetricEquilibrium (F : RegularValueDist) (G : EscalationTech) :
    let τ := selectedPhysicalStrategy G F
    let σ := selectedExtendedStrategy G F
    IsWildTypeSelectedStrategy G F τ ∧
      (∀ τ' : ℝ → ℝ, IsWildTypeSelectedStrategy G F τ' → EqOn τ' τ F.halfOpenSupport) ∧
      τ F.θMin = 0 ∧
      StrictMonoOn τ F.halfOpenSupport ∧
      (∀ x ∈ F.interiorInterval,
        DifferentiableAt ℝ τ x ∧ G.hazardRate (τ x) * deriv τ x = x * F.hazardRate x) ∧
      (∀ x ∈ F.halfOpenSupport,
        τ x ∈ G.halfOpenSupport ∧
          G.hazardClock (τ x) = plannedExposure F x ∧
          G.survivalFn (τ x) = Real.exp (-plannedExposure F x)) ∧
      (∀ θ ∈ F.halfOpenSupport, ∀ a : ℝ≥0∞,
        unperturbedInterimPayoff G F θ a σ ≤ unperturbedInterimPayoff G F θ (σ θ) σ) := by
  intro τ σ
  have h_sel : IsWildTypeSelectedStrategy G F τ := by
    refine ⟨fun x hx ↦ selectedPhysicalStrategy_mem_halfOpen G F hx,
      fun c hc ↦ ⟨perturbedExtendedStrategy G F c, perturbedExtendedStrategy G F c,
        isPerturbedEquilibrium_canonical G F hc⟩, ?_⟩
    intro σ₁ σ₂ heq x hx
    have hx_supp : x ∈ F.supportInterval := ⟨hx.1, hx.2.le⟩
    have hβ_lim : Tendsto (fun c ↦ perturbedPlannedExposure F c x)
        (𝓝[<] (1 : ℝ)) (𝓝[Ici (0 : ℝ)] (plannedExposure F x)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_perturbedPlannedExposure F hx, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      exact perturbedPlannedExposure_nonneg_of_mem_halfOpen F hc hx
    have hτ_lim : Tendsto (fun c ↦ perturbedPhysicalStrategy G F c x)
        (𝓝[<] (1 : ℝ)) (𝓝 (τ x)) :=
      ((G.continuousOn_invHazardClock _ (plannedExposure_nonneg F hx)).tendsto).comp hβ_lim
    have hofReal_lim : Tendsto (fun c ↦ ENNReal.ofReal (perturbedPhysicalStrategy G F c x))
        (𝓝[<] (1 : ℝ)) (𝓝 (ENNReal.ofReal (τ x))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hτ_lim
    have hev₁ : (fun c ↦ ENNReal.ofReal (perturbedPhysicalStrategy G F c x)) =ᶠ[𝓝[<] (1 : ℝ)]
        fun c ↦ σ₁ c x := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      have huniq := (eqOn_perturbedExtendedStrategy_of_isPerturbedEquilibrium G F hc (heq c hc)).1
        hx_supp
      rw [huniq, perturbedExtendedStrategy, if_neg (not_lt.mpr hx.1), if_pos hx.2.le]
    have hev₂ : (fun c ↦ ENNReal.ofReal (perturbedPhysicalStrategy G F c x)) =ᶠ[𝓝[<] (1 : ℝ)]
        fun c ↦ σ₂ c x := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      have huniq := (eqOn_perturbedExtendedStrategy_of_isPerturbedEquilibrium G F hc (heq c hc)).2
        hx_supp
      rw [huniq, perturbedExtendedStrategy, if_neg (not_lt.mpr hx.1), if_pos hx.2.le]
    exact ⟨hofReal_lim.congr' hev₁, hofReal_lim.congr' hev₂⟩
  have h_uniq : ∀ τ' : ℝ → ℝ, IsWildTypeSelectedStrategy G F τ' →
      EqOn τ' τ F.halfOpenSupport := by
    intro τ' hτ' x hx
    have hcan : ∀ c ∈ Ioo (0 : ℝ) 1,
        IsPerturbedEquilibrium G F c (perturbedExtendedStrategy G F c)
          (perturbedExtendedStrategy G F c) :=
      fun c hc ↦ isPerturbedEquilibrium_canonical G F hc
    have ht₁ := (hτ'.2.2 _ _ hcan x hx).1
    have ht₂ := (h_sel.2.2 _ _ hcan x hx).1
    have heq_ofReal : ENNReal.ofReal (τ' x) = ENNReal.ofReal (τ x) :=
      tendsto_nhds_unique ht₁ ht₂
    have h1 := congrArg ENNReal.toReal heq_ofReal
    rwa [ENNReal.toReal_ofReal (hτ'.1 x hx).1, ENNReal.toReal_ofReal (h_sel.1 x hx).1] at h1
  have h_zero : τ F.θMin = 0 := by
    simp [τ, selectedPhysicalStrategy, plannedExposure_θMin, G.invHazardClock_zero]
  have h_mono : StrictMonoOn τ F.halfOpenSupport :=
    strictMonoOn_selectedPhysicalStrategy G F
  have h_foc : ∀ x ∈ F.interiorInterval,
      DifferentiableAt ℝ τ x ∧ G.hazardRate (τ x) * deriv τ x = x * F.hazardRate x := by
    intro x hx
    have hb_pos : 0 < plannedExposure F x := plannedExposure_pos F hx
    have hd_β : HasDerivAt (plannedExposure F) (x * F.hazardRate x) x :=
      hasDerivAt_plannedExposure F hx
    have hd_H : HasDerivAt G.invHazardClock (1 / G.hazardRate (τ x)) (plannedExposure F x) :=
      G.hasDerivAt_invHazardClock hb_pos
    have hd_τ : HasDerivAt τ ((1 / G.hazardRate (τ x)) * (x * F.hazardRate x)) x :=
      hd_H.comp x hd_β
    refine ⟨hd_τ.differentiableAt, ?_⟩
    rw [hd_τ.deriv]
    have hτ_pos : 0 < τ x := by
      dsimp only [τ, selectedPhysicalStrategy]
      rw [← G.invHazardClock_zero]
      exact G.strictMonoOn_invHazardClock self_mem_Ici hb_pos.le hb_pos
    have hτ_lt : ENNReal.ofReal (τ x) < G.tMax :=
      (selectedPhysicalStrategy_mem_halfOpen G F ⟨hx.1.le, hx.2⟩).2
    have hhr_pos : 0 < G.hazardRate (τ x) :=
      div_pos (G.g_pos (τ x) hτ_pos hτ_lt) (G.survivalFn_pos hτ_lt)
    field_simp [hhr_pos.ne']
  have h_ident : ∀ x ∈ F.halfOpenSupport,
      τ x ∈ G.halfOpenSupport ∧
        G.hazardClock (τ x) = plannedExposure F x ∧
        G.survivalFn (τ x) = Real.exp (-plannedExposure F x) := by
    intro x hx
    have hb_nonneg := plannedExposure_nonneg F hx
    exact ⟨selectedPhysicalStrategy_mem_halfOpen G F hx,
      G.hazardClock_invHazardClock hb_nonneg, G.survivalFn_invHazardClock hb_nonneg⟩
  have h_br : ∀ θ ∈ F.halfOpenSupport, ∀ a : ℝ≥0∞,
      unperturbedInterimPayoff G F θ a σ ≤ unperturbedInterimPayoff G F θ (σ θ) σ := by
    intro θ hθ a
    let U : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) * F.survivalFn x +
        (1 + θ) * ∫ y in F.θMin..x, expNegBetaMulF F y
    have hU_cont_Icc : ∀ x₁ ∈ F.halfOpenSupport, ContinuousOn U (Icc F.θMin x₁) := by
      intro x₁ hx₁
      have hprim_cont : ContinuousOn (fun x ↦ ∫ y in F.θMin..x, expNegBetaMulF F y)
          (uIcc F.θMin x₁) :=
        intervalIntegral.continuousOn_primitive_interval'
          (intervalIntegrable_expNegBetaMulF F F.θMin x₁
            ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx₁.1, hx₁.2.le⟩)
          left_mem_uIcc
      rw [uIcc_of_le hx₁.1] at hprim_cont
      refine ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_plannedExposure F).mono
          (fun z hz ↦ ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hx₁.2⟩)).neg).mul
        F.continuous_survivalFn.continuousOn).add (continuousOn_const.mul hprim_cont)
    have hU_deriv : ∀ x ∈ F.interiorInterval,
        HasDerivAt U ((θ - x) * expNegBetaMulF F x) x := by
      intro x hx
      have hd_exp : HasDerivAt (fun z ↦ Real.exp (-plannedExposure F z))
          (Real.exp (-plannedExposure F x) * -(x * F.hazardRate x)) x :=
        (hasDerivAt_plannedExposure F hx).neg.exp
      have hd_surv : HasDerivAt F.survivalFn (-F.f x) x :=
        hasDerivAt_survivalFn_of_mem F hx
      have hd_term1 := hd_exp.mul hd_surv
      have hcont_int : ContinuousOn (expNegBetaMulF F) F.interiorInterval :=
        (Real.continuous_exp.comp_continuousOn
          ((continuousOn_plannedExposure F).mono (fun _ hy ↦ ⟨hy.1.le, hy.2⟩)).neg).mul
          F.f_continuousOn
      have hopen := F.isOpen_interiorInterval
      have hmeas_filt : StronglyMeasurableAtFilter (expNegBetaMulF F) (𝓝 x) :=
        hcont_int.stronglyMeasurableAtFilter hopen x hx
      have hd_int : HasDerivAt (fun z ↦ ∫ y in F.θMin..z, expNegBetaMulF F y)
          (expNegBetaMulF F x) x :=
        intervalIntegral.integral_hasDerivAt_right
          (intervalIntegrable_expNegBetaMulF F F.θMin x
            ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2.le⟩)
          hmeas_filt (hcont_int.continuousAt (hopen.mem_nhds hx))
      have hd_sum := hd_term1.add (hd_int.const_mul (1 + θ))
      have hd_eq : (θ - x) * expNegBetaMulF F x =
          Real.exp (-plannedExposure F x) * -(x * F.hazardRate x) * F.survivalFn x +
            Real.exp (-plannedExposure F x) * -F.f x +
            (1 + θ) * expNegBetaMulF F x := by
        have hS_ne : F.survivalFn x ≠ 0 := (F.survivalFn_pos hx.2).ne'
        unfold expNegBetaMulF RegularValueDist.hazardRate
        field_simp [hS_ne]
        ring
      rw [hd_eq]
      exact hd_sum
    have hU_le_of_mem : ∀ x ∈ F.halfOpenSupport, U x ≤ U θ := by
      intro x hx
      rcases le_or_gt x θ with hxθ | hθx
      · have hmono : MonotoneOn U (Icc F.θMin θ) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc F.θMin θ) (hU_cont_Icc θ hθ)
          · intro z hz
            rw [interior_Icc] at hz
            have hz' := Ioo_subset_interior F ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hθ.1, hθ.2.le⟩ hz
            exact (hU_deriv z hz').differentiableAt.differentiableWithinAt
          · intro z hz
            rw [interior_Icc] at hz
            have hz' := Ioo_subset_interior F ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hθ.1, hθ.2.le⟩ hz
            rw [(hU_deriv z hz').deriv]
            exact mul_nonneg (sub_nonneg.mpr hz.2.le)
              (mul_nonneg (Real.exp_pos _).le (F.f_pos z hz'.1 hz'.2).le)
        exact hmono ⟨hx.1, hxθ⟩ ⟨hθ.1, le_rfl⟩ hxθ
      · have hanti : AntitoneOn U (Icc θ x) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc θ x)
            ((hU_cont_Icc x hx).mono (Icc_subset_Icc_left hθ.1))
          · intro z hz
            rw [interior_Icc] at hz
            have hz' := Ioo_subset_interior F ⟨hθ.1, hθ.2.le⟩ ⟨hx.1, hx.2.le⟩ hz
            exact (hU_deriv z hz').differentiableAt.differentiableWithinAt
          · intro z hz
            rw [interior_Icc] at hz
            have hz' := Ioo_subset_interior F ⟨hθ.1, hθ.2.le⟩ ⟨hx.1, hx.2.le⟩ hz
            rw [(hU_deriv z hz').deriv]
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.1.le)
              (mul_nonneg (Real.exp_pos _).le (F.f_pos z hz'.1 hz'.2).le)
        exact hanti ⟨le_rfl, hθx.le⟩ ⟨hθx.le, le_rfl⟩ hθx.le
    rw [unperturbedInterimPayoff_eq_reportFn G F θ hθ]
    rcases lt_or_ge a G.tMax with ha_lt | ha_ge
    · have ha_ne : a ≠ ⊤ := (lt_of_lt_of_le ha_lt le_top).ne
      have ha_ho : a.toReal ∈ G.halfOpenSupport :=
        ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal ha_ne]⟩
      obtain ⟨x, hx_ho, hx_eq⟩ := exists_selectedPhysicalStrategy_eq G F ha_ho
      have ha_eq : a = σ x := by
        rw [← ENNReal.ofReal_toReal ha_ne, ← hx_eq]
        exact (selectedExtendedStrategy_of_mem_halfOpen G F hx_ho).symm
      rw [ha_eq, unperturbedInterimPayoff_eq_reportFn G F θ hx_ho]
      exact hU_le_of_mem x hx_ho
    · rw [unperturbedInterimPayoff_of_tMax_le G F θ ha_ge]
      have hm := F.isOpen_interiorInterval.measurableSet
      have hterm1_lim : Tendsto
          (fun u ↦ Real.exp (-plannedExposure F (F.quantileFn u)) *
            F.survivalFn (F.quantileFn u))
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have h1u : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hc_sub : Continuous (fun u : ℝ ↦ 1 - u) := continuous_const.sub continuous_id
          simpa using (hc_sub.tendsto 1).mono_left nhdsWithin_le_nhds
        refine squeeze_zero' ?_ ?_ h1u
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
          have hq := F.quantileFn_mem_interiorInterval hu
          exact mul_nonneg (Real.exp_pos _).le (F.survivalFn_pos hq.2).le
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
          have hq := F.quantileFn_mem_interiorInterval hu
          have hexp_le : Real.exp (-plannedExposure F (F.quantileFn u)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (plannedExposure_nonneg F ⟨hq.1.le, hq.2⟩))
          have hSu : F.survivalFn (F.quantileFn u) = 1 - u := by
            rw [survivalFn_eq_one_sub_cdfFn, F.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩]
          calc Real.exp (-plannedExposure F (F.quantileFn u)) * F.survivalFn (F.quantileFn u)
            _ ≤ 1 * F.survivalFn (F.quantileFn u) :=
              mul_le_mul_of_nonneg_right hexp_le (F.survivalFn_pos hq.2).le
            _ = 1 - u := by rw [one_mul, hSu]
      have hterm2_int : Tendsto
          (fun u ↦ ∫ y in F.θMin..F.quantileFn u, expNegBetaMulF F y)
          (𝓝[<] (1 : ℝ)) (𝓝 (∫ y in F.interiorInterval, expNegBetaMulF F y)) := by
        have heq_i : (fun u ↦ ∫ y in F.interiorInterval,
            (Ioo F.θMin (F.quantileFn u)).indicator (expNegBetaMulF F) y) =ᶠ[𝓝[<] (1 : ℝ)]
            fun u ↦ ∫ y in F.θMin..F.quantileFn u, expNegBetaMulF F y := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
          have hq := F.quantileFn_mem_interiorInterval hu
          have hsub := Ioo_subset_interior F ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hq.1.le, hq.2.le⟩
          rw [intervalIntegral.integral_of_le hq.1.le, integral_Ioc_eq_integral_Ioo,
            setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
        refine Filter.Tendsto.congr' heq_i ?_
        refine tendsto_integral_filter_of_dominated_convergence (expNegBetaMulF F) ?_ ?_
          (integrableOn_expNegBetaMulF F) ?_
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u _
          exact (integrableOn_expNegBetaMulF F).aestronglyMeasurable.indicator measurableSet_Ioo
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u _
          filter_upwards [ae_restrict_mem hm] with y hy
          have hf0 := (F.f_pos y hy.1 hy.2).le
          have hnn : 0 ≤ expNegBetaMulF F y :=
            mul_nonneg (Real.exp_pos (-plannedExposure F y)).le hf0
          by_cases hm' : y ∈ Ioo F.θMin (F.quantileFn u)
          · rw [indicator_of_mem hm', Real.norm_of_nonneg hnn]
          · simp [hm', hnn]
        · filter_upwards [ae_restrict_mem hm] with y hy
          have hcdf_lt : F.cdfFn y < 1 := F.cdfFn_lt_one hy.2
          have hcdf_nn : 0 ≤ F.cdfFn y := ProbabilityTheory.cdf_nonneg F.μ y
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hcdf_lt] with u hu
          have hlt : y < F.quantileFn u := by
            have h := F.strictMonoOn_quantileFn ⟨hcdf_nn, hcdf_lt⟩
              ⟨hcdf_nn.trans hu.1.le, hu.2⟩ hu.1
            rwa [F.quantileFn_cdfFn ⟨hy.1.le, hy.2.le⟩] at h
          exact (indicator_of_mem
            (show y ∈ Ioo F.θMin (F.quantileFn u) from ⟨hy.1, hlt⟩)
            (expNegBetaMulF F)).symm
      have hU_lim : Tendsto (fun u ↦ U (F.quantileFn u)) (𝓝[<] (1 : ℝ))
          (𝓝 ((1 + θ) * ∫ y in F.interiorInterval, expNegBetaMulF F y)) := by
        simpa [U, zero_add] using hterm1_lim.add (hterm2_int.const_mul (1 + θ))
      refine le_of_tendsto hU_lim ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      have hq := F.quantileFn_mem_interiorInterval hu
      exact hU_le_of_mem (F.quantileFn u) ⟨hq.1.le, hq.2⟩
  exact ⟨h_sel, h_uniq, h_zero, h_mono, h_foc, h_ident, h_br⟩

/-- **Observation 1 (`\ref{indie}`, Neutrality of the escalation technology).** -/
theorem obsTechnologyNeutrality (F : RegularValueDist) (G₁ G₂ : EscalationTech) :
    peaceProb G₁ F = quantilePeaceProb F.μ ∧
      peaceProb G₁ F = peaceProb G₂ F ∧
      exAnteUtility G₁ F = exAnteUtility G₂ F :=
  ⟨peaceProb_eq_quantilePeaceProb G₁ F,
    (peaceProb_eq_quantilePeaceProb G₁ F).trans (peaceProb_eq_quantilePeaceProb G₂ F).symm,
    (exAnteUtility_eq_quantileUtility G₁ F).trans (exAnteUtility_eq_quantileUtility G₂ F).symm⟩

end

end Escalation
