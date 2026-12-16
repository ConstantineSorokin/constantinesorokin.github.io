/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.QuantileFoundation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Existence and Uniqueness of the Wild-Type-Perturbed Symmetric Equilibrium

Proves that for every $c \in (0, 1)$, `perturbedExtendedStrategy G F c` is a pure-strategy
interim equilibrium of the $c$-wild-type-perturbed escalation game (`IsPerturbedEquilibrium`),
and that *every* `IsPerturbedEquilibrium` agrees with `perturbedExtendedStrategy G F c` everywhere
on `F.supportInterval` (`main.tex`, Section 3.1, and `online.tex`, Lemmas OA.2–OA.3), for general
supports $0 \le \underline\theta < \bar\theta \le \infty$ (finite mean) and $0 < \bar T \le \infty$.
-/

namespace Escalation

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Perturbed planned exposure
$\beta_{F,c}(x) = \int_{\underline\theta}^x \frac{z c f(z)}{1 - c F(z)}\,dz$
(`online.tex`, Lemma OA.3, eq. `\eqref{perturbed-survival}`). -/
def perturbedPlannedExposure (F : RegularValueDist) (c : ℝ) (x : ℝ) : ℝ :=
  ∫ z in F.θMin..x, z * c * F.f z / (1 - c * F.cdfFn z)

/-- Perturbed physical concession strategy $\tau_c(x) = H_G^{-1}(\beta_{F,c}(x))$
(`online.tex`, Lemma OA.3, eq. `\eqref{perturbed-survival}`). -/
def perturbedPhysicalStrategy (G : EscalationTech) (F : RegularValueDist) (c : ℝ) (x : ℝ) : ℝ :=
  G.invHazardClock (perturbedPlannedExposure F c x)

/-- Extended strategy `ℝ → ℝ≥0∞` for the $c$-perturbed game, clamping below $\underline\theta$
to $0$ and above $\bar\theta$ (when $\bar\theta < \infty$) to $\tau_c(\bar\theta)$. -/
def perturbedExtendedStrategy (G : EscalationTech) (F : RegularValueDist) (c : ℝ)
    (θ : ℝ) : ℝ≥0∞ :=
  if θ < F.θMin then 0
  else if ENNReal.ofReal θ ≤ F.θMax then ENNReal.ofReal (perturbedPhysicalStrategy G F c θ)
  else ENNReal.ofReal (perturbedPhysicalStrategy G F c F.θMax.toReal)

/-! ### Support geometry and `perturbedPlannedExposure` properties -/

private lemma θMin_mem_halfOpenSupport (F : RegularValueDist) :
    F.θMin ∈ F.halfOpenSupport :=
  ⟨le_rfl, F.θMin_lt_θMax⟩

private lemma θMin_mem_supportInterval (F : RegularValueDist) :
    F.θMin ∈ F.supportInterval :=
  ⟨le_rfl, F.θMin_lt_θMax.le⟩

private lemma toReal_θMax_mem_supportInterval (F : RegularValueDist) (h : F.θMax ≠ ⊤) :
    F.θMax.toReal ∈ F.supportInterval := by
  refine ⟨?_, (ENNReal.ofReal_toReal h).le⟩
  by_contra hlt
  exact not_le_of_gt F.θMin_lt_θMax
    ((ENNReal.ofReal_toReal h).symm.trans_le (ENNReal.ofReal_le_ofReal (not_le.mp hlt).le))

private lemma exists_gt_mem_interiorInterval (F : RegularValueDist) {x : ℝ}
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

private lemma Icc_subset_supportInterval (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) :
    Icc a b ⊆ F.supportInterval := fun _ hz ↦
  ⟨ha.1.trans hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans hb.2⟩

private lemma uIcc_subset_supportInterval (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) :
    uIcc a b ⊆ F.supportInterval := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab]; exact Icc_subset_supportInterval F ha hb
  · rw [uIcc_of_ge hba]; exact Icc_subset_supportInterval F hb ha

private lemma Ioo_subset_interiorInterval_of_mem (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) :
    Ioo a b ⊆ F.interiorInterval := fun _ hz ↦
  ⟨ha.1.trans_lt hz.1,
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (F.θMin_nonneg.trans (ha.1.trans hz.1.le))).mpr
      hz.2).trans_le hb.2⟩

private lemma continuousOn_supportInterval_of_Icc (F : RegularValueDist) {g : ℝ → ℝ}
    (h : ∀ M ∈ F.supportInterval, ContinuousOn g (Icc F.θMin M)) :
    ContinuousOn g F.supportInterval := by
  by_cases htop : F.θMax = ⊤
  · have hsupp : F.supportInterval = Ici F.θMin := by
      ext x; simp [RegularValueDist.supportInterval, htop]
    rw [hsupp]
    intro x hx
    have hM : x + 1 ∈ F.supportInterval := ⟨by linarith [mem_Ici.mp hx], htop ▸ le_top⟩
    refine (h (x + 1) hM x ⟨hx, (lt_add_one x).le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  · have hM := toReal_θMax_mem_supportInterval F htop
    have hsupp : F.supportInterval = Icc F.θMin F.θMax.toReal := by
      ext x
      simp only [RegularValueDist.supportInterval, mem_ofPred_eq, mem_Icc, and_congr_right_iff]
      intro _
      conv_lhs => rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg
    rw [hsupp]
    exact h F.θMax.toReal hM

private lemma one_sub_mul_cdfFn_ge (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (z : ℝ) : 1 - c ≤ 1 - c * F.cdfFn z := by
  have hcdf : F.cdfFn z ≤ 1 := ProbabilityTheory.cdf_le_one F.μ z
  nlinarith [hc.1, hc.2]

private lemma one_sub_mul_cdfFn_pos (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (z : ℝ) : 0 < 1 - c * F.cdfFn z := by
  linarith [one_sub_mul_cdfFn_ge F hc z, hc.2]

private lemma integrableOn_mul_f_of_continuousOn (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun z ↦ g z * F.f z) (Ioo a b) volume := by
  by_cases hab : a ≤ b
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hf_int : Integrable F.f (volume.restrict (Ioo a b)) :=
      F.integrableOn_f.mono_set (Ioo_subset_interiorInterval_of_mem F ha hb)
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
      (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hg_bdd : ∀ᵐ z ∂volume.restrict (Ioo a b), ‖g z‖ ≤ C :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ hC z (Ioo_subset_Icc_self hz)
    exact hf_int.bdd_mul hg_meas hg_bdd
  · rw [Ioo_eq_empty (fun hlt ↦ hab hlt.le)]
    exact integrableOn_empty

private lemma intervalIntegrable_mul_f_of_continuousOn (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) {g : ℝ → ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    IntervalIntegrable (fun z ↦ g z * F.f z) volume a b := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hg
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact integrableOn_mul_f_of_continuousOn F ha hb hg
  · rw [uIcc_of_ge hba] at hg
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (integrableOn_mul_f_of_continuousOn F hb ha hg)).symm

private lemma integrableOn_id_mul_f (F : RegularValueDist) :
    IntegrableOn (fun z ↦ z * F.f z) F.interiorInterval volume := by
  have hm := F.isOpen_interiorInterval.measurableSet
  refine ⟨(continuousOn_id.mul F.f_continuousOn).aestronglyMeasurable hm, ?_⟩
  rw [HasFiniteIntegral]
  have hf_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (F.f z))
      (volume.restrict F.interiorInterval) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (F.f_continuousOn.aemeasurable hm)
  have hcongr : (fun z ↦ ‖z * F.f z‖ₑ) =ᵐ[volume.restrict F.interiorInterval]
      fun z ↦ ENNReal.ofReal (F.f z) * ‖z‖ₑ := by
    filter_upwards [ae_restrict_mem hm] with z hz
    have hz0 : 0 ≤ z := F.θMin_nonneg.trans hz.1.le
    have hf0 : 0 ≤ F.f z := (F.f_pos z hz.1 hz.2).le
    rw [Real.enorm_eq_ofReal (mul_nonneg hz0 hf0), Real.enorm_eq_ofReal hz0,
      ENNReal.ofReal_mul hz0, mul_comm]
  rw [lintegral_congr_ae hcongr]
  have hid_meas : AEMeasurable (fun z : ℝ ↦ ‖z‖ₑ) (volume.restrict F.interiorInterval) :=
    measurable_id.enorm.aemeasurable
  have hid := F.integrable_id.2
  rw [HasFiniteIntegral, F.μ_eq_withDensity, ← RegularValueDist.interiorInterval,
    lintegral_withDensity_eq_lintegral_mul₀ hf_meas hid_meas] at hid
  simpa only [Pi.mul_apply] using hid

private def exposureIntegrand (F : RegularValueDist) (c : ℝ) (z : ℝ) : ℝ :=
  z * c * F.f z / (1 - c * F.cdfFn z)

private def perturbedMaxExposure (F : RegularValueDist) (c : ℝ) : ℝ :=
  ∫ z in F.interiorInterval, exposureIntegrand F c z

private lemma exposureIntegrand_eq_mul_f (F : RegularValueDist) (c : ℝ) (z : ℝ) :
    exposureIntegrand F c z = (z * c / (1 - c * F.cdfFn z)) * F.f z := by
  simp [exposureIntegrand, mul_div_right_comm]

private lemma continuous_exposureWeight (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun z ↦ z * c / (1 - c * F.cdfFn z)) :=
  (continuous_id.mul continuous_const).div
    (continuous_const.sub (continuous_const.mul F.continuous_cdfFn))
    (fun z ↦ (one_sub_mul_cdfFn_pos F hc z).ne')

private lemma continuousOn_exposureIntegrand (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (exposureIntegrand F c) F.interiorInterval := by
  have hcongr : exposureIntegrand F c = fun z ↦ (z * c / (1 - c * F.cdfFn z)) * F.f z := by
    ext z; exact exposureIntegrand_eq_mul_f F c z
  rw [hcongr]
  exact (continuous_exposureWeight F hc).continuousOn.mul F.f_continuousOn

private lemma exposureIntegrand_pos (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ F.interiorInterval) : 0 < exposureIntegrand F c z := by
  have hz_pos : 0 < z := lt_of_le_of_lt F.θMin_nonneg hz.1
  exact div_pos (mul_pos (mul_pos hz_pos hc.1) (F.f_pos z hz.1 hz.2))
    (one_sub_mul_cdfFn_pos F hc z)

private lemma integrableOn_exposureIntegrand (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (exposureIntegrand F c) F.interiorInterval volume := by
  have hm := F.isOpen_interiorInterval.measurableSet
  refine ((integrableOn_id_mul_f F).const_mul (c / (1 - c))).mono'
    ((continuousOn_exposureIntegrand F hc).aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  have hpos := exposureIntegrand_pos F hc hz
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  have hden := one_sub_mul_cdfFn_ge F hc z
  have hnum_nn : 0 ≤ z * c * F.f z :=
    mul_nonneg (mul_nonneg (F.θMin_nonneg.trans hz.1.le) hc.1.le) (F.f_pos z hz.1 hz.2).le
  rw [Real.norm_of_nonneg hpos.le]
  calc exposureIntegrand F c z
    _ ≤ z * c * F.f z / (1 - c) := div_le_div_of_nonneg_left hnum_nn h1c hden
    _ = c / (1 - c) * (z * F.f z) := by ring

private lemma intervalIntegrable_exposureIntegrand (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : a ∈ F.supportInterval) (hb : b ∈ F.supportInterval) :
    IntervalIntegrable (exposureIntegrand F c) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      ((integrableOn_exposureIntegrand F hc).mono_set
        (Ioo_subset_interiorInterval_of_mem F ha hb))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      ((integrableOn_exposureIntegrand F hc).mono_set
        (Ioo_subset_interiorInterval_of_mem F hb ha))).symm

private lemma perturbedPlannedExposure_θMin (F : RegularValueDist) (c : ℝ) :
    perturbedPlannedExposure F c F.θMin = 0 := by
  simp [perturbedPlannedExposure]

private lemma continuousOn_perturbedPlannedExposure (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (perturbedPlannedExposure F c) F.supportInterval := by
  refine continuousOn_supportInterval_of_Icc F fun M hM ↦ ?_
  have hint := intervalIntegrable_exposureIntegrand F hc (θMin_mem_supportInterval F) hM
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rwa [uIcc_of_le hM.1] at hcont

private lemma hasDerivAt_perturbedPlannedExposure (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ F.interiorInterval) :
    HasDerivAt (perturbedPlannedExposure F c) (exposureIntegrand F c x) x := by
  have hint := intervalIntegrable_exposureIntegrand F hc (θMin_mem_supportInterval F)
    ⟨hx.1.le, hx.2.le⟩
  have hcont := continuousOn_exposureIntegrand F hc
  have hopen := F.isOpen_interiorInterval
  have hmeas : StronglyMeasurableAtFilter (exposureIntegrand F c) (𝓝 x) volume :=
    hcont.stronglyMeasurableAtFilter hopen x hx
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (hopen.mem_nhds hx))

private lemma strictMonoOn_perturbedPlannedExposure (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (perturbedPlannedExposure F c) F.supportInterval := by
  intro x hx y hy hxy
  have h1 := intervalIntegrable_exposureIntegrand F hc (θMin_mem_supportInterval F) hx
  have h2 := intervalIntegrable_exposureIntegrand F hc hx hy
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsub := Ioo_subset_interiorInterval_of_mem F hx hy
  have hpos : 0 < ∫ z in x..y, exposureIntegrand F c z :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun z hz ↦ exposureIntegrand_pos F hc (hsub hz)) hxy
  change (∫ z in F.θMin..x, exposureIntegrand F c z) < ∫ z in F.θMin..y, exposureIntegrand F c z
  linarith

private lemma perturbedPlannedExposure_nonneg (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ F.supportInterval) :
    0 ≤ perturbedPlannedExposure F c x := by
  rw [← perturbedPlannedExposure_θMin F c]
  exact (strictMonoOn_perturbedPlannedExposure F hc).monotoneOn
    (θMin_mem_supportInterval F) hx hx.1

private lemma perturbedPlannedExposure_le_max (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ F.supportInterval) :
    perturbedPlannedExposure F c x ≤ perturbedMaxExposure F c := by
  rw [perturbedPlannedExposure, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo, perturbedMaxExposure]
  refine setIntegral_mono_set (integrableOn_exposureIntegrand F hc) ?_
    (Eventually.of_forall (Ioo_subset_interiorInterval_of_mem F (θMin_mem_supportInterval F) hx))
  filter_upwards [ae_restrict_mem F.isOpen_interiorInterval.measurableSet] with z hz
  exact (exposureIntegrand_pos F hc hz).le

private lemma perturbedPlannedExposure_lt_max (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ F.halfOpenSupport) :
    perturbedPlannedExposure F c x < perturbedMaxExposure F c := by
  obtain ⟨y, hy, hxy⟩ := exists_gt_mem_interiorInterval F hx
  exact (strictMonoOn_perturbedPlannedExposure F hc ⟨hx.1, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy).trans_le
    (perturbedPlannedExposure_le_max F hc ⟨hy.1.le, hy.2.le⟩)

private lemma perturbedMaxExposure_pos (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < perturbedMaxExposure F c := by
  rw [← perturbedPlannedExposure_θMin F c]
  exact perturbedPlannedExposure_lt_max F hc (θMin_mem_halfOpenSupport F)

private lemma tendsto_perturbedPlannedExposure_quantileFn (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun u ↦ perturbedPlannedExposure F c (F.quantileFn u))
      (𝓝[<] (1 : ℝ)) (𝓝 (perturbedMaxExposure F c)) := by
  have hm := F.isOpen_interiorInterval.measurableSet
  have heq : (fun u ↦ ∫ z in F.interiorInterval,
      (Ioo F.θMin (F.quantileFn u)).indicator (exposureIntegrand F c) z) =ᶠ[𝓝[<] (1 : ℝ)]
      fun u ↦ perturbedPlannedExposure F c (F.quantileFn u) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    have hq := F.quantileFn_mem_interiorInterval hu
    have hsub : Ioo F.θMin (F.quantileFn u) ⊆ F.interiorInterval :=
      Ioo_subset_interiorInterval_of_mem F (θMin_mem_supportInterval F) ⟨hq.1.le, hq.2.le⟩
    rw [perturbedPlannedExposure, intervalIntegral.integral_of_le hq.1.le,
      integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right hsub]
    rfl
  refine Filter.Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence (exposureIntegrand F c) ?_ ?_
    (integrableOn_exposureIntegrand F hc) ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u _
    exact (((continuousOn_exposureIntegrand F hc).aestronglyMeasurable hm).indicator
      measurableSet_Ioo)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u _
    filter_upwards [ae_restrict_mem hm] with z hz
    have hpos := (exposureIntegrand_pos F hc hz).le
    by_cases hmem : z ∈ Ioo F.θMin (F.quantileFn u) <;> simp [hmem, abs_of_nonneg hpos, hpos]
  · filter_upwards [ae_restrict_mem hm] with z hz
    have hcdf_lt : F.cdfFn z < 1 := F.cdfFn_lt_one hz.2
    have hcdf_nn : 0 ≤ F.cdfFn z := ProbabilityTheory.cdf_nonneg F.μ z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hcdf_lt] with u hu
    have hlt : z < F.quantileFn u := by
      have h := F.strictMonoOn_quantileFn ⟨hcdf_nn, hcdf_lt⟩ ⟨hcdf_nn.trans hu.1.le, hu.2⟩ hu.1
      rwa [F.quantileFn_cdfFn ⟨hz.1.le, hz.2.le⟩] at h
    exact (indicator_of_mem (show z ∈ Ioo F.θMin (F.quantileFn u) from ⟨hz.1, hlt⟩)
      (exposureIntegrand F c)).symm

private lemma exists_mem_halfOpenSupport_perturbedPlannedExposure_eq (F : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {b : ℝ} (hb : b ∈ Ico 0 (perturbedMaxExposure F c)) :
    ∃ x ∈ F.halfOpenSupport, perturbedPlannedExposure F c x = b := by
  have hev := (tendsto_order.mp (tendsto_perturbedPlannedExposure_quantileFn F hc)).1 b hb.2
  obtain ⟨u, hu_gt, hu_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hq := F.quantileFn_mem_interiorInterval hu_mem
  have hcont : ContinuousOn (perturbedPlannedExposure F c) (Icc F.θMin (F.quantileFn u)) :=
    (continuousOn_perturbedPlannedExposure F hc).mono
      (Icc_subset_supportInterval F (θMin_mem_supportInterval F) ⟨hq.1.le, hq.2.le⟩)
  have hb_mem : b ∈ Icc (perturbedPlannedExposure F c F.θMin)
      (perturbedPlannedExposure F c (F.quantileFn u)) := by
    rw [perturbedPlannedExposure_θMin]
    exact ⟨hb.1, hu_gt.le⟩
  obtain ⟨x, hx, hbx⟩ := intermediate_value_Icc hq.1.le hcont hb_mem
  exact ⟨x, ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hq.2⟩, hbx⟩

/-! ### Properties of `perturbedPhysicalStrategy` and `perturbedExtendedStrategy` -/

private lemma perturbedPhysicalStrategy_nonneg (G : EscalationTech) (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ F.supportInterval) :
    0 ≤ perturbedPhysicalStrategy G F c x :=
  G.invHazardClock_nonneg (perturbedPlannedExposure_nonneg F hc hx)

private lemma strictMonoOn_perturbedPhysicalStrategy (G : EscalationTech) (F : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (perturbedPhysicalStrategy G F c) F.supportInterval := by
  intro x hx y hy hxy
  exact G.strictMonoOn_invHazardClock
    (perturbedPlannedExposure_nonneg F hc hx)
    (perturbedPlannedExposure_nonneg F hc hy)
    (strictMonoOn_perturbedPlannedExposure F hc hx hy hxy)

private lemma perturbedExtendedStrategy_of_mem (G : EscalationTech) (F : RegularValueDist) (c : ℝ)
    {x : ℝ} (hx : x ∈ F.supportInterval) :
    perturbedExtendedStrategy G F c x =
      ENNReal.ofReal (perturbedPhysicalStrategy G F c x) := by
  unfold perturbedExtendedStrategy
  rw [if_neg (not_lt.mpr hx.1), if_pos hx.2]

private lemma monotone_perturbedExtendedStrategy (G : EscalationTech) (F : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Monotone (perturbedExtendedStrategy G F c) := by
  have hmono := (strictMonoOn_perturbedPhysicalStrategy G F hc).monotoneOn
  intro x y hxy
  unfold perturbedExtendedStrategy
  by_cases hx1 : x < F.θMin
  · rw [if_pos hx1]; exact bot_le
  · rw [if_neg hx1]
    have hy1 : ¬ y < F.θMin := fun h ↦ hx1 (lt_of_le_of_lt hxy h)
    rw [if_neg hy1]
    by_cases hx2 : ENNReal.ofReal x ≤ F.θMax
    · rw [if_pos hx2]
      by_cases hy2 : ENNReal.ofReal y ≤ F.θMax
      · rw [if_pos hy2]
        exact ENNReal.ofReal_le_ofReal (hmono ⟨not_lt.mp hx1, hx2⟩ ⟨not_lt.mp hy1, hy2⟩ hxy)
      · rw [if_neg hy2]
        have htop : F.θMax ≠ ⊤ := fun h ↦ hy2 (h ▸ le_top)
        have hM := toReal_θMax_mem_supportInterval F htop
        have hx_le : x ≤ F.θMax.toReal := by
          have h0 : 0 ≤ x := F.θMin_nonneg.trans (not_lt.mp hx1)
          simpa [ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono htop hx2
        exact ENNReal.ofReal_le_ofReal (hmono ⟨not_lt.mp hx1, hx2⟩ hM hx_le)
    · rw [if_neg hx2, if_neg (fun hy2 ↦ hx2 ((ENNReal.ofReal_le_ofReal hxy).trans hy2))]

private lemma measurable_perturbedExtendedStrategy (G : EscalationTech) (F : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Measurable (perturbedExtendedStrategy G F c) :=
  (monotone_perturbedExtendedStrategy G F hc).measurable

private lemma perturbedExtendedStrategy_eq_fromHazardAction (G : EscalationTech)
    (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    perturbedExtendedStrategy G F c θ =
      G.fromHazardAction (perturbedExtendedStrategy expTech F c θ) := by
  unfold perturbedExtendedStrategy
  by_cases h1 : θ < F.θMin
  · simp [h1, EscalationTech.fromHazardAction, G.invHazardClock_zero]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ENNReal.ofReal θ ≤ F.θMax
    · have hb : 0 ≤ perturbedPlannedExposure F c θ :=
        perturbedPlannedExposure_nonneg F hc ⟨not_lt.mp h1, h2⟩
      simp [h2, perturbedPhysicalStrategy, expTech_invHazardClock_of_nonneg hb,
        EscalationTech.fromHazardAction, hb]
    · have htop : F.θMax ≠ ⊤ := fun h ↦ h2 (h ▸ le_top)
      have hb : 0 ≤ perturbedPlannedExposure F c F.θMax.toReal :=
        perturbedPlannedExposure_nonneg F hc (toReal_θMax_mem_supportInterval F htop)
      simp [h2, perturbedPhysicalStrategy, expTech_invHazardClock_of_nonneg hb,
        EscalationTech.fromHazardAction, hb]

private lemma toHazardAction_perturbedExtendedStrategy (G : EscalationTech)
    (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    G.toHazardAction ∘ perturbedExtendedStrategy G F c =
      perturbedExtendedStrategy expTech F c := by
  ext θ
  rw [Function.comp_apply, perturbedExtendedStrategy_eq_fromHazardAction G F hc θ,
    G.toHazardAction_fromHazardAction]

private lemma expTech_perturbedExtendedStrategy_of_mem (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ F.supportInterval) :
    perturbedExtendedStrategy expTech F c x =
      ENNReal.ofReal (perturbedPlannedExposure F c x) := by
  rw [perturbedExtendedStrategy_of_mem expTech F c hx, perturbedPhysicalStrategy,
    expTech_invHazardClock_of_nonneg (perturbedPlannedExposure_nonneg F hc hx)]

private lemma strictMonoOn_expTech_perturbedExtendedStrategy (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (perturbedExtendedStrategy expTech F c) F.supportInterval := by
  intro x hx y hy hxy
  rw [expTech_perturbedExtendedStrategy_of_mem F hc hx,
    expTech_perturbedExtendedStrategy_of_mem F hc hy]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (perturbedPlannedExposure_nonneg F hc hx)).mpr
    (strictMonoOn_perturbedPlannedExposure F hc hx hy hxy)

/-! ### Quasilinear decomposition of `perturbedInterimPayoff` under `expTech` -/

private lemma expTech_strictAnti_extSurvivalFn : StrictAnti expTech.extSurvivalFn := by
  intro a b hab
  exact expTech.strictAntiOn_extSurvivalFn (show a ≤ expTech.tMax from le_top)
    (show b ≤ expTech.tMax from le_top) hab

private lemma expTech_extSurvivalFn_top : expTech.extSurvivalFn ⊤ = 0 := by
  simp [expTech_extSurvivalFn]

private lemma expTech_extSurvivalFn_zero : expTech.extSurvivalFn 0 = 1 := by
  simp [expTech_extSurvivalFn]

private lemma expTech_extSurvivalFn_pos_of_lt_top {a : ℝ≥0∞} (ha : a < ⊤) :
    0 < expTech.extSurvivalFn a :=
  expTech.extSurvivalFn_pos_iff.mpr ha

private lemma actionPayoff_top_right (G : EscalationTech) (θ : ℝ) (a : ℝ≥0∞) :
    actionPayoff G θ a ⊤ = G.extSurvivalFn a := by
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha
  · rw [actionPayoff_self, G.extSurvivalFn_eq_zero_iff.mpr le_top, mul_zero]
  · exact actionPayoff_of_lt G θ ha

private def baseActionPayoff (a b : ℝ≥0∞) : ℝ :=
  expTech.extSurvivalFn (min a b)

private def winActionWeight (a b : ℝ≥0∞) : ℝ :=
  if b < a then expTech.extSurvivalFn b
  else if a = b then (1 / 2) * expTech.extSurvivalFn a
  else 0

private lemma actionPayoff_expTech_eq_quasilinear (θ : ℝ) (a b : ℝ≥0∞) :
    actionPayoff expTech θ a b = baseActionPayoff a b + θ * winActionWeight a b := by
  unfold baseActionPayoff winActionWeight
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [actionPayoff_of_lt expTech θ hab, min_eq_left hab.le, if_neg (not_lt.mpr hab.le),
      if_neg hab.ne]
    ring
  · rw [actionPayoff_self expTech θ a, min_self, if_neg (lt_irrefl a), if_pos rfl]
    ring
  · rw [actionPayoff_of_gt expTech θ hba, min_eq_right hba.le, if_pos hba]
    ring

private lemma baseActionPayoff_mem_Icc (a b : ℝ≥0∞) :
    baseActionPayoff a b ∈ Icc 0 1 :=
  ⟨expTech.extSurvivalFn_nonneg _, expTech.extSurvivalFn_le_one _⟩

private lemma winActionWeight_mem_Icc (a b : ℝ≥0∞) :
    winActionWeight a b ∈ Icc 0 1 := by
  unfold winActionWeight
  split_ifs
  · exact ⟨expTech.extSurvivalFn_nonneg b, expTech.extSurvivalFn_le_one b⟩
  · constructor <;> linarith [expTech.extSurvivalFn_nonneg a, expTech.extSurvivalFn_le_one a]
  · exact ⟨le_rfl, zero_le_one⟩

private lemma monotone_winActionWeight (b : ℝ≥0∞) :
    Monotone (fun a ↦ winActionWeight a b) := by
  intro a₁ a₂ ha
  rcases ha.eq_or_lt with rfl | hlt
  · exact le_rfl
  · dsimp only
    by_cases hb1 : b < a₁
    · have hb2 : b < a₂ := lt_trans hb1 hlt
      simp [winActionWeight, hb1, hb2]
    · by_cases heq1 : a₁ = b
      · subst heq1
        have h0 := expTech.extSurvivalFn_nonneg a₁
        rw [winActionWeight, if_neg (lt_irrefl a₁), if_pos rfl, winActionWeight, if_pos hlt]
        linarith
      · have h0 : winActionWeight a₁ b = 0 := by
          rw [winActionWeight, if_neg hb1, if_neg heq1]
        rw [h0]
        exact (winActionWeight_mem_Icc a₂ b).1

private lemma antitone_baseActionPayoff (b : ℝ≥0∞) :
    Antitone (fun a ↦ baseActionPayoff a b) := by
  intro a₁ a₂ ha
  exact expTech.antitone_extSurvivalFn (min_le_min_right b ha)

private lemma measurable_baseActionPayoff_comp {σ : ℝ → ℝ≥0∞}
    (hσ : Measurable σ) (a : ℝ≥0∞) :
    Measurable (fun y ↦ baseActionPayoff a (σ y)) :=
  expTech.continuous_extSurvivalFn.measurable.comp (measurable_const.min hσ)

private lemma measurable_winActionWeight_comp {σ : ℝ → ℝ≥0∞}
    (hσ : Measurable σ) (a : ℝ≥0∞) :
    Measurable (fun y ↦ winActionWeight a (σ y)) := by
  unfold winActionWeight
  refine Measurable.piecewise (measurableSet_lt hσ measurable_const)
    (expTech.continuous_extSurvivalFn.measurable.comp hσ) ?_
  exact Measurable.piecewise (measurableSet_eq_fun measurable_const hσ)
    measurable_const measurable_const

private lemma integrable_baseActionPayoff (F : RegularValueDist)
    {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) (a : ℝ≥0∞) :
    Integrable (fun y ↦ baseActionPayoff a (σ y)) F.μ := by
  refine Integrable.of_bound (measurable_baseActionPayoff_comp hσ a).aestronglyMeasurable 1 ?_
  filter_upwards with y
  have hb := baseActionPayoff_mem_Icc a (σ y)
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private lemma integrable_winActionWeight (F : RegularValueDist)
    {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) (a : ℝ≥0∞) :
    Integrable (fun y ↦ winActionWeight a (σ y)) F.μ := by
  refine Integrable.of_bound (measurable_winActionWeight_comp hσ a).aestronglyMeasurable 1 ?_
  filter_upwards with y
  have hw := winActionWeight_mem_Icc a (σ y)
  rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
  exact hw.2

private def winPayoff (F : RegularValueDist) (c : ℝ) (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) : ℝ :=
  c * ∫ y, winActionWeight a (σ y) ∂F.μ

private def basePayoff (F : RegularValueDist) (c : ℝ) (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) : ℝ :=
  c * (∫ y, baseActionPayoff a (σ y) ∂F.μ) + (1 - c) * expTech.extSurvivalFn a

private lemma perturbedInterimPayoff_expTech_eq_quasilinear (F : RegularValueDist)
    (c θ : ℝ) (a : ℝ≥0∞) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    perturbedInterimPayoff expTech F c θ a σ =
      basePayoff F c σ a + θ * winPayoff F c σ a := by
  unfold perturbedInterimPayoff basePayoff winPayoff
  have hcongr : (fun y ↦ actionPayoff expTech θ a (σ y)) =
      fun y ↦ baseActionPayoff a (σ y) + θ * winActionWeight a (σ y) := by
    ext y; exact actionPayoff_expTech_eq_quasilinear θ a (σ y)
  rw [hcongr, integral_add (integrable_baseActionPayoff F hσ a)
    ((integrable_winActionWeight F hσ a).const_mul θ), integral_const_mul,
    actionPayoff_top_right]
  ring

/-! ### Helper integral split over `F.μ` at an interior cutoff -/

private lemma integral_split_at_cutoff (F : RegularValueDist) (θ : ℝ) {z : ℝ}
    (hz : z ∈ F.supportInterval) {s : ℝ → ℝ} (hs_cont : ContinuousOn s F.supportInterval)
    (hs_bdd : ∀ y ∈ F.interiorInterval, 0 ≤ s y ∧ s y ≤ 1)
    {σ : ℝ → ℝ≥0∞} (h_lt : ∀ y ∈ Ioo F.θMin z, σ y < σ z)
    (h_gt : ∀ y ∈ F.interiorInterval, z < y → σ z < σ y)
    (hsurv : ∀ y ∈ F.supportInterval, expTech.extSurvivalFn (σ y) = s y) :
    ∫ y, actionPayoff expTech θ (σ z) (σ y) ∂F.μ =
      (1 + θ) * (∫ y in F.θMin..z, s y * F.f y) + s z * (1 - F.cdfFn z) := by
  classical
  have _ := F.nullSingletonClass
  have hs_meas : Measurable ((Iic z).indicator (fun y ↦ (1 + θ) * (F.supportInterval.piecewise s
      (fun _ ↦ 0) y))) :=
    (measurable_const.mul (hs_cont.measurable_piecewise continuousOn_const
      F.isClosed_supportInterval.measurableSet)).indicator measurableSet_Iic
  let g₁ : ℝ → ℝ := (Iic z).indicator
    (fun y ↦ (1 + θ) * F.supportInterval.piecewise s (fun _ ↦ 0) y)
  let g₂ : ℝ → ℝ := (Ioi z).indicator (fun _ ↦ s z)
  have hg₁_int : Integrable g₁ F.μ := by
    refine Integrable.of_bound hs_meas.aestronglyMeasurable |1 + θ| ?_
    filter_upwards [ae_iff.mpr F.measure_compl_interiorInterval] with y hy
    have hy_supp : y ∈ F.supportInterval := ⟨hy.1.le, hy.2.le⟩
    have hb := hs_bdd y hy
    by_cases hyz : y ≤ z
    · simp only [g₁, mem_Iic.mpr hyz, indicator_of_mem, piecewise_eq_of_mem _ _ _ hy_supp,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hb.2
    · simp [g₁, hyz]
  have hg₂_int : Integrable g₂ F.μ := (integrable_const (s z)).indicator measurableSet_Ioi
  have hae : (fun y ↦ actionPayoff expTech θ (σ z) (σ y)) =ᵐ[F.μ] fun y ↦ g₁ y + g₂ y := by
    have hne : ∀ᵐ y ∂F.μ, y ≠ z := ae_iff.mpr (by simp)
    filter_upwards [ae_iff.mpr F.measure_compl_interiorInterval, hne] with y hy hyz
    have hy_supp : y ∈ F.supportInterval := ⟨hy.1.le, hy.2.le⟩
    rcases lt_or_gt_of_ne hyz with hlt | hgt
    · rw [actionPayoff_of_gt expTech θ (h_lt y ⟨hy.1, hlt⟩), hsurv y hy_supp]
      simp [g₁, g₂, hlt.le, not_lt_of_gt hlt, piecewise_eq_of_mem _ _ _ hy_supp]
    · rw [actionPayoff_of_lt expTech θ (h_gt y hy hgt), hsurv z hz]
      simp [g₁, g₂, not_le_of_gt hgt, hgt]
  rw [integral_congr_ae hae, integral_add hg₁_int hg₂_int]
  have hval₂ : ∫ y, g₂ y ∂F.μ = s z * (1 - F.cdfFn z) := by
    have hcompl : Ioi z = (Iic z)ᶜ := compl_Iic.symm
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm, hcompl,
      measureReal_def, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def, ← ProbabilityTheory.cdf_eq_real]
    rfl
  have hval₁ : ∫ y, g₁ y ∂F.μ = (1 + θ) * ∫ y in F.θMin..z, s y * F.f y := by
    rw [F.integral_eq_integral_f, intervalIntegral.integral_of_le hz.1,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    have hsub : Ioo F.θMin z ⊆ F.interiorInterval :=
      Ioo_subset_interiorInterval_of_mem F (θMin_mem_supportInterval F) hz
    have hset : (Iic z ∩ F.interiorInterval : Set ℝ) =ᵐ[volume] (Ioo F.θMin z : Set ℝ) := by
      have h1 : Ioo F.θMin z ⊆ Iic z ∩ F.interiorInterval := fun y hy ↦ ⟨hy.2.le, hsub hy⟩
      have h2 : Iic z ∩ F.interiorInterval ⊆ Ioc F.θMin z := fun y hy ↦ ⟨hy.2.1, hy.1⟩
      exact EventuallyLE.antisymm ((LE.le.eventuallyLE h2).trans Ioo_ae_eq_Ioc.symm.le)
        (LE.le.eventuallyLE h1)
    have hcongr : ∀ y ∈ F.interiorInterval, g₁ y * F.f y =
        (Iic z).indicator (fun y ↦ (1 + θ) * (s y * F.f y)) y := by
      intro y hy
      have hy_supp : y ∈ F.supportInterval := ⟨hy.1.le, hy.2.le⟩
      by_cases hyz : y ≤ z <;>
        simp [g₁, hyz, piecewise_eq_of_mem _ _ _ hy_supp, mul_assoc]
    rw [setIntegral_congr_fun F.isOpen_interiorInterval.measurableSet hcongr,
      setIntegral_indicator measurableSet_Iic, inter_comm, Measure.restrict_congr_set hset]
  rw [hval₁, hval₂]

/-! ### Canonical equilibrium existence for `expTech` and general `G` -/

private lemma canonicalInterimPayoff_expTech_eq (F : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (θ : ℝ) {x : ℝ} (hx : x ∈ F.supportInterval) :
    perturbedInterimPayoff expTech F c θ (perturbedExtendedStrategy expTech F c x)
        (perturbedExtendedStrategy expTech F c) =
      Real.exp (-perturbedPlannedExposure F c x) * (1 - c * F.cdfFn x) +
        (1 + θ) * c * ∫ y in F.θMin..x,
          Real.exp (-perturbedPlannedExposure F c y) * F.f y := by
  set σ_c := perturbedExtendedStrategy expTech F c
  set β_c := perturbedPlannedExposure F c
  have hsurv : ∀ y ∈ F.supportInterval, expTech.extSurvivalFn (σ_c y) = Real.exp (-β_c y) := by
    intro y hy
    dsimp only [σ_c]
    rw [expTech_perturbedExtendedStrategy_of_mem F hc hy, expTech_extSurvivalFn,
      if_neg ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (perturbedPlannedExposure_nonneg F hc hy)]
  have hs_cont : ContinuousOn (fun y ↦ Real.exp (-β_c y)) F.supportInterval :=
    Real.continuous_exp.comp_continuousOn (continuousOn_perturbedPlannedExposure F hc).neg
  have hs_bdd : ∀ y ∈ F.interiorInterval, 0 ≤ Real.exp (-β_c y) ∧ Real.exp (-β_c y) ≤ 1 :=
    fun y hy ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (perturbedPlannedExposure_nonneg F hc ⟨hy.1.le, hy.2.le⟩))⟩
  have hsplit := integral_split_at_cutoff F θ hx hs_cont hs_bdd (σ := σ_c)
    (fun y hy ↦ strictMonoOn_expTech_perturbedExtendedStrategy F hc ⟨hy.1.le,
      (ENNReal.ofReal_le_ofReal hy.2.le).trans hx.2⟩ hx hy.2)
    (fun y hy hgt ↦ strictMonoOn_expTech_perturbedExtendedStrategy F hc hx ⟨hy.1.le, hy.2.le⟩ hgt)
    hsurv
  unfold perturbedInterimPayoff
  rw [hsplit, actionPayoff_top_right, hsurv x hx]
  ring

private lemma isPerturbedEquilibrium_canonical_expTech (F : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    IsPerturbedEquilibrium expTech F c
      (perturbedExtendedStrategy expTech F c) (perturbedExtendedStrategy expTech F c) := by
  set σ_c := perturbedExtendedStrategy expTech F c
  set β_c := perturbedPlannedExposure F c
  set b_max := perturbedMaxExposure F c
  have hmeas := measurable_perturbedExtendedStrategy expTech F hc
  have hmin := θMin_mem_supportInterval F
  have hBR : ∀ θ ∈ F.supportInterval, ∀ a : ℝ≥0∞,
      perturbedInterimPayoff expTech F c θ a σ_c ≤
        perturbedInterimPayoff expTech F c θ (σ_c θ) σ_c := by
    intro θ hθ a
    let U : ℝ → ℝ := fun z ↦
      Real.exp (-β_c z) * (1 - c * F.cdfFn z) +
        (1 + θ) * c * ∫ y in F.θMin..z, Real.exp (-β_c y) * F.f y
    let U' : ℝ → ℝ := fun z ↦ (θ - z) * c * Real.exp (-β_c z) * F.f z
    have h_opt_report : ∀ x ∈ F.supportInterval, U x ≤ U θ := by
      intro x hx
      let M := max x θ
      have hM : M ∈ F.supportInterval := by
        dsimp [M]; rcases max_choice x θ with h | h <;> rw [h] <;> assumption
      have hint_exp : IntervalIntegrable (fun y ↦ Real.exp (-β_c y) * F.f y) volume F.θMin M :=
        intervalIntegrable_mul_f_of_continuousOn F hmin hM
          (Real.continuous_exp.comp_continuousOn
            ((continuousOn_perturbedPlannedExposure F hc).neg.mono
              (uIcc_subset_supportInterval F hmin hM)))
      have hU_cont : ContinuousOn U (Icc F.θMin M) := by
        have hsub : Icc F.θMin M ⊆ F.supportInterval := Icc_subset_supportInterval F hmin hM
        refine ((Real.continuous_exp.comp_continuousOn
          ((continuousOn_perturbedPlannedExposure F hc).mono hsub).neg).mul
          (continuous_const.sub (continuous_const.mul F.continuous_cdfFn)).continuousOn).add ?_
        refine continuousOn_const.mul ?_
        have hprim := intervalIntegral.continuousOn_primitive_interval' hint_exp left_mem_uIcc
        rwa [uIcc_of_le hM.1] at hprim
      have hU_deriv : ∀ z ∈ F.interiorInterval, HasDerivAt U (U' z) z := by
        intro z hz
        have hz_mem : z ∈ F.supportInterval := ⟨hz.1.le, hz.2.le⟩
        have hd_exp : HasDerivAt (fun w ↦ Real.exp (-β_c w))
            (Real.exp (-β_c z) * (-exposureIntegrand F c z)) z := by
          simpa [mul_comm] using ((hasDerivAt_perturbedPlannedExposure F hc hz).neg).exp
        have hd_cdf : HasDerivAt (fun w ↦ 1 - c * F.cdfFn w) (-c * F.f z) z := by
          simpa [neg_mul] using ((F.hasDerivAt_cdfFn hz).const_mul c).const_sub 1
        have hcont_int : ContinuousOn (fun y ↦ Real.exp (-β_c y) * F.f y) F.interiorInterval :=
          (Real.continuous_exp.comp_continuousOn
            ((continuousOn_perturbedPlannedExposure F hc).neg.mono
              (fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩))).mul F.f_continuousOn
        have hopen := F.isOpen_interiorInterval
        have hd_int : HasDerivAt (fun w ↦ ∫ y in F.θMin..w, Real.exp (-β_c y) * F.f y)
            (Real.exp (-β_c z) * F.f z) z :=
          intervalIntegral.integral_hasDerivAt_right
            (intervalIntegrable_mul_f_of_continuousOn F hmin hz_mem
              (Real.continuous_exp.comp_continuousOn
                ((continuousOn_perturbedPlannedExposure F hc).neg.mono
                  (uIcc_subset_supportInterval F hmin hz_mem))))
            (hcont_int.stronglyMeasurableAtFilter hopen z hz)
            (hcont_int.continuousAt (hopen.mem_nhds hz))
        refine ((hd_exp.mul hd_cdf).add (hd_int.const_mul ((1 + θ) * c))).congr_deriv ?_
        have hden : 1 - c * F.cdfFn z ≠ 0 := (one_sub_mul_cdfFn_pos F hc z).ne'
        dsimp only [U', exposureIntegrand, β_c]
        field_simp [hden]
        ring
      have hU'_int : ∀ p q, p ∈ F.supportInterval → q ∈ F.supportInterval →
          IntervalIntegrable U' volume p q := by
        intro p q hp hq
        have hcongr : U' = fun z ↦ ((θ - z) * c * Real.exp (-β_c z)) * F.f z := by
          ext z; simp [U', mul_assoc]
        rw [hcongr]
        exact intervalIntegrable_mul_f_of_continuousOn F hp hq
          (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mul
            (Real.continuous_exp.comp_continuousOn
              ((continuousOn_perturbedPlannedExposure F hc).neg.mono
                (uIcc_subset_supportInterval F hp hq))))
      rcases le_total x θ with hxθ | hθx
      · have hsubI := Ioo_subset_interiorInterval_of_mem F hx hθ
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxθ
          (hU_cont.mono (Icc_subset_Icc hx.1 (le_max_right x θ)))
          (fun z hz ↦ hU_deriv z (hsubI hz)) (hU'_int x θ hx hθ)
        have hnn : 0 ≤ ∫ z in x..θ, U' z := by
          rcases hxθ.eq_or_lt with rfl | hlt
          · simp
          · refine le_of_lt (intervalIntegral.intervalIntegral_pos_of_pos_on
              (hU'_int x θ hx hθ) (fun z hz ↦ ?_) hlt)
            exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hz.2) hc.1) (Real.exp_pos _))
              (F.f_pos z (hsubI hz).1 (hsubI hz).2)
        linarith
      · have hsubI := Ioo_subset_interiorInterval_of_mem F hθ hx
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθx
          (hU_cont.mono (Icc_subset_Icc hθ.1 (le_max_left x θ)))
          (fun z hz ↦ hU_deriv z (hsubI hz)) (hU'_int θ x hθ hx)
        have hnp : ∫ z in θ..x, U' z ≤ 0 := by
          rcases hθx.eq_or_lt with rfl | hlt
          · simp
          · have hneg : 0 < ∫ z in θ..x, -U' z :=
              intervalIntegral.intervalIntegral_pos_of_pos_on (hU'_int θ x hθ hx).neg
                (fun z hz ↦ by
                  have : U' z < 0 := mul_neg_of_neg_of_pos
                    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hz.1) hc.1)
                      (Real.exp_pos _)) (F.f_pos z (hsubI hz).1 (hsubI hz).2)
                  linarith) hlt
            rw [intervalIntegral.integral_neg] at hneg
            linarith
        linarith
    rw [canonicalInterimPayoff_expTech_eq F hc θ hθ]
    change perturbedInterimPayoff expTech F c θ a σ_c ≤ U θ
    rcases lt_or_ge a (ENNReal.ofReal b_max) with ha | ha
    · have ha_ne : a ≠ ⊤ := (lt_of_lt_of_le ha le_top).ne
      have ha_lt : a.toReal < b_max := by
        rw [← ENNReal.ofReal_toReal ha_ne] at ha
        exact (ENNReal.ofReal_lt_ofReal_iff (perturbedMaxExposure_pos F hc)).mp ha
      obtain ⟨x, hx, hbx⟩ := exists_mem_halfOpenSupport_perturbedPlannedExposure_eq F hc
        ⟨ENNReal.toReal_nonneg, ha_lt⟩
      have hσx : σ_c x = a := by
        dsimp only [σ_c]
        rw [expTech_perturbedExtendedStrategy_of_mem F hc ⟨hx.1, hx.2.le⟩, hbx,
          ENNReal.ofReal_toReal ha_ne]
      rw [← hσx, canonicalInterimPayoff_expTech_eq F hc θ ⟨hx.1, hx.2.le⟩]
      exact h_opt_report x ⟨hx.1, hx.2.le⟩
    · have hdom : perturbedInterimPayoff expTech F c θ a σ_c ≤
          c * ((1 + θ) * ∫ y in F.interiorInterval, Real.exp (-β_c y) * F.f y) +
            (1 - c) * Real.exp (-b_max) := by
        unfold perturbedInterimPayoff
        rw [actionPayoff_top_right, F.integral_eq_integral_f]
        have hcongr : ∀ y ∈ F.interiorInterval,
            actionPayoff expTech θ a (σ_c y) * F.f y =
              (1 + θ) * (Real.exp (-β_c y) * F.f y) := by
          intro y hy
          have hlt_b : β_c y < b_max := perturbedPlannedExposure_lt_max F hc ⟨hy.1.le, hy.2⟩
          have hlt_a : σ_c y < a := by
            dsimp only [σ_c]
            rw [expTech_perturbedExtendedStrategy_of_mem F hc ⟨hy.1.le, hy.2.le⟩]
            exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
              (perturbedPlannedExposure_nonneg F hc ⟨hy.1.le, hy.2.le⟩)).mpr hlt_b).trans_le ha
          rw [actionPayoff_of_gt expTech θ hlt_a]
          dsimp only [σ_c]
          rw [expTech_perturbedExtendedStrategy_of_mem F hc ⟨hy.1.le, hy.2.le⟩,
            expTech_extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (perturbedPlannedExposure_nonneg F hc ⟨hy.1.le, hy.2.le⟩)]
          ring
        rw [setIntegral_congr_fun F.isOpen_interiorInterval.measurableSet hcongr,
          integral_const_mul]
        have hsurv_le : expTech.extSurvivalFn a ≤ Real.exp (-b_max) :=
          calc expTech.extSurvivalFn a
            _ ≤ expTech.extSurvivalFn (ENNReal.ofReal b_max) := expTech.antitone_extSurvivalFn ha
            _ = Real.exp (-b_max) := by
              rw [expTech_extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal (perturbedMaxExposure_pos F hc).le]
        nlinarith [hc.2]
      have hlim_U : Tendsto (fun u ↦ U (F.quantileFn u)) (𝓝[<] (1 : ℝ))
          (𝓝 (c * ((1 + θ) * ∫ y in F.interiorInterval, Real.exp (-β_c y) * F.f y) +
            (1 - c) * Real.exp (-b_max))) := by
        have hm := F.isOpen_interiorInterval.measurableSet
        have h1 : Tendsto (fun u ↦ Real.exp (-β_c (F.quantileFn u)) *
            (1 - c * F.cdfFn (F.quantileFn u))) (𝓝[<] (1 : ℝ))
            (𝓝 (Real.exp (-b_max) * (1 - c * 1))) := by
          refine ((Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_perturbedPlannedExposure_quantileFn F hc).neg)).mul ?_
          have hcdf : Tendsto (fun u ↦ 1 - c * u) (𝓝[<] (1 : ℝ)) (𝓝 (1 - c * 1)) :=
            ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto 1).mono_left
              nhdsWithin_le_nhds
          refine hcdf.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
          rw [F.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩]
        have hint_ef : IntegrableOn (fun y ↦ Real.exp (-β_c y) * F.f y)
            F.interiorInterval volume := by
          refine F.integrableOn_f.mono'
            (((Real.continuous_exp.comp_continuousOn
              ((continuousOn_perturbedPlannedExposure F hc).neg.mono
                (fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩))).mul F.f_continuousOn).aestronglyMeasurable hm) ?_
          filter_upwards [ae_restrict_mem hm] with y hy
          have hf0 := (F.f_pos y hy.1 hy.2).le
          have he1 : Real.exp (-β_c y) ≤ 1 := Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (perturbedPlannedExposure_nonneg F hc ⟨hy.1.le, hy.2.le⟩))
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hf0)]
          nlinarith
        have h2_int : Tendsto (fun u ↦ ∫ y in F.θMin..F.quantileFn u, Real.exp (-β_c y) * F.f y)
            (𝓝[<] (1 : ℝ)) (𝓝 (∫ y in F.interiorInterval, Real.exp (-β_c y) * F.f y)) := by
          have heq_i : (fun u ↦ ∫ y in F.interiorInterval,
              (Ioo F.θMin (F.quantileFn u)).indicator
                (fun y ↦ Real.exp (-β_c y) * F.f y) y) =ᶠ[𝓝[<] (1 : ℝ)]
              fun u ↦ ∫ y in F.θMin..F.quantileFn u, Real.exp (-β_c y) * F.f y := by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
            have hq := F.quantileFn_mem_interiorInterval hu
            have hsub := Ioo_subset_interiorInterval_of_mem F hmin ⟨hq.1.le, hq.2.le⟩
            rw [intervalIntegral.integral_of_le hq.1.le, integral_Ioc_eq_integral_Ioo,
              setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
          refine Filter.Tendsto.congr' heq_i ?_
          refine tendsto_integral_filter_of_dominated_convergence
            (fun y ↦ Real.exp (-β_c y) * F.f y) ?_ ?_ hint_ef ?_
          · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u _
            exact hint_ef.aestronglyMeasurable.indicator measurableSet_Ioo
          · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u _
            filter_upwards [ae_restrict_mem hm] with y hy
            have hf0 := (F.f_pos y hy.1 hy.2).le
            by_cases hm' : y ∈ Ioo F.θMin (F.quantileFn u) <;>
              simp [hm', abs_of_nonneg hf0, mul_nonneg (Real.exp_pos (-β_c y)).le hf0]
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
              (fun y ↦ Real.exp (-β_c y) * F.f y)).symm
        have htot := h1.add (h2_int.const_mul ((1 + θ) * c))
        convert htot using 2
        ring
      have hlim_le : c * ((1 + θ) * ∫ y in F.interiorInterval, Real.exp (-β_c y) * F.f y) +
          (1 - c) * Real.exp (-b_max) ≤ U θ := by
        refine le_of_tendsto hlim_U ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
        have hq := F.quantileFn_mem_interiorInterval hu
        exact h_opt_report (F.quantileFn u) ⟨hq.1.le, hq.2.le⟩
      exact hdom.trans hlim_le
  exact ⟨hmeas, hmeas, hBR, hBR⟩

/-- Existence: $(\sigma_c, \sigma_c)$ is an equilibrium of the $c$-wild-type-perturbed game. -/
theorem isPerturbedEquilibrium_canonical (G : EscalationTech) (F : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    IsPerturbedEquilibrium G F c
      (perturbedExtendedStrategy G F c) (perturbedExtendedStrategy G F c) := by
  have hexp := isPerturbedEquilibrium_canonical_expTech F hc
  have hmeas := measurable_perturbedExtendedStrategy G F hc
  have hcomp := toHazardAction_perturbedExtendedStrategy G F hc
  have hBR : ∀ θ ∈ F.supportInterval, ∀ a : ℝ≥0∞,
      perturbedInterimPayoff G F c θ a (perturbedExtendedStrategy G F c) ≤
        perturbedInterimPayoff G F c θ (perturbedExtendedStrategy G F c θ)
          (perturbedExtendedStrategy G F c) := by
    intro θ hθ a
    rw [perturbedInterimPayoff_eq_expTech G, perturbedInterimPayoff_eq_expTech G, hcomp]
    have h := hexp.2.2.1 θ hθ (G.toHazardAction a)
    rwa [← Function.comp_apply (f := G.toHazardAction), hcomp]
  exact ⟨hmeas, hmeas, hBR, hBR⟩

/-! ### Uniqueness of the $c$-perturbed equilibrium under `expTech` -/

private lemma isPerturbedEquilibrium_symm {G : EscalationTech} {F : RegularValueDist} {c : ℝ}
    {σ₁ σ₂ : ℝ → ℝ≥0∞} (heq : IsPerturbedEquilibrium G F c σ₁ σ₂) :
    IsPerturbedEquilibrium G F c σ₂ σ₁ :=
  ⟨heq.2.1, heq.1, heq.2.2.2, heq.2.2.1⟩

private lemma monotone_winPayoff {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    Monotone (winPayoff F c σ) := by
  intro a₁ a₂ ha
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_winActionWeight F hσ a₁)
      (integrable_winActionWeight F hσ a₂) fun y ↦ monotone_winActionWeight (σ y) ha)
    hc.1.le

private lemma basePayoff_sub_ge {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) {a₁ a₂ : ℝ≥0∞}
    (ha : a₁ ≤ a₂) :
    (1 - c) * (expTech.extSurvivalFn a₁ - expTech.extSurvivalFn a₂) ≤
      basePayoff F c σ a₁ - basePayoff F c σ a₂ := by
  unfold basePayoff
  have hint : ∫ y, baseActionPayoff a₂ (σ y) ∂F.μ ≤ ∫ y, baseActionPayoff a₁ (σ y) ∂F.μ :=
    integral_mono (integrable_baseActionPayoff F hσ a₂)
      (integrable_baseActionPayoff F hσ a₁) fun y ↦ antitone_baseActionPayoff (σ y) ha
  nlinarith [hc.1]

private lemma strictAnti_basePayoff {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    StrictAnti (basePayoff F c σ) := by
  intro a₁ a₂ ha
  have hge := basePayoff_sub_ge (F := F) hc hσ ha.le
  have hsurv := expTech_strictAnti_extSurvivalFn ha
  nlinarith [hc.2]

private lemma basePayoff_zero (F : RegularValueDist) (c : ℝ)
    (σ : ℝ → ℝ≥0∞) : basePayoff F c σ 0 = 1 := by
  unfold basePayoff
  have hcongr : (fun y ↦ baseActionPayoff 0 (σ y)) = fun _ ↦ (1 : ℝ) := by
    ext y; simp [baseActionPayoff, expTech_extSurvivalFn_zero]
  rw [hcongr, integral_const, probReal_univ, smul_eq_mul, mul_one, expTech_extSurvivalFn_zero]
  ring

private lemma winPayoff_mem_Icc (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) :
    winPayoff F c σ a ∈ Icc 0 1 := by
  unfold winPayoff
  have hnonneg : 0 ≤ ∫ y, winActionWeight a (σ y) ∂F.μ :=
    integral_nonneg fun y ↦ (winActionWeight_mem_Icc a (σ y)).1
  refine ⟨mul_nonneg hc.1.le hnonneg, ?_⟩
  by_cases hint : Integrable (fun y ↦ winActionWeight a (σ y)) F.μ
  · have hle : ∫ y, winActionWeight a (σ y) ∂F.μ ≤ 1 := by
      calc ∫ y, winActionWeight a (σ y) ∂F.μ
        _ ≤ ∫ _, (1 : ℝ) ∂F.μ :=
          integral_mono hint (integrable_const 1) fun y ↦ (winActionWeight_mem_Icc a (σ y)).2
        _ = 1 := by simp [probReal_univ]
    nlinarith [hc.1, hc.2]
  · rw [integral_undef hint, mul_zero]; exact zero_le_one

private lemma monotoneOn_eq_strategy {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    MonotoneOn σ₁ F.supportInterval := by
  intro θ₁ hθ₁ θ₂ hθ₂ hθ
  by_contra! hlt
  have hbr₁ := heq.2.2.1 θ₁ hθ₁ (σ₁ θ₂)
  have hbr₂ := heq.2.2.1 θ₂ hθ₂ (σ₁ θ₁)
  rw [perturbedInterimPayoff_expTech_eq_quasilinear F c θ₁ (σ₁ θ₂) heq.2.1,
    perturbedInterimPayoff_expTech_eq_quasilinear F c θ₁ (σ₁ θ₁) heq.2.1] at hbr₁
  rw [perturbedInterimPayoff_expTech_eq_quasilinear F c θ₂ (σ₁ θ₁) heq.2.1,
    perturbedInterimPayoff_expTech_eq_quasilinear F c θ₂ (σ₁ θ₂) heq.2.1] at hbr₂
  have hW_ge : winPayoff F c σ₂ (σ₁ θ₂) ≤ winPayoff F c σ₂ (σ₁ θ₁) :=
    monotone_winPayoff hc heq.2.1 hlt.le
  have hB : basePayoff F c σ₂ (σ₁ θ₁) < basePayoff F c σ₂ (σ₁ θ₂) :=
    strictAnti_basePayoff hc heq.2.1 hlt
  rcases hθ.eq_or_lt with rfl | hθ_lt
  · exact lt_irrefl _ hlt
  · have hsum : (θ₂ - θ₁) * (winPayoff F c σ₂ (σ₁ θ₁) - winPayoff F c σ₂ (σ₁ θ₂)) ≤ 0 := by
      linarith
    have hnn : 0 ≤ (θ₂ - θ₁) * (winPayoff F c σ₂ (σ₁ θ₁) - winPayoff F c σ₂ (σ₁ θ₂)) :=
      mul_nonneg (sub_pos.mpr hθ_lt).le (sub_nonneg.mpr hW_ge)
    have hW_eq : winPayoff F c σ₂ (σ₁ θ₁) = winPayoff F c σ₂ (σ₁ θ₂) := by
      rcases mul_eq_zero.mp (le_antisymm hsum hnn) with h0 | h0 <;> linarith
    rw [hW_eq] at hbr₁
    linarith

private lemma eq_strategy_lt_top {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {θ : ℝ} (hθ : θ ∈ F.supportInterval) :
    σ₁ θ < ⊤ := by
  have hθ_nonneg : 0 ≤ θ := le_trans F.θMin_nonneg hθ.1
  by_contra! htop_ge
  have htop : σ₁ θ = ⊤ := top_le_iff.mp htop_ge
  let a : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (n : ℝ)
  let E : ℕ → Set ℝ := fun n ↦ {y : ℝ | a n ≤ σ₂ y ∧ σ₂ y < ⊤}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le measurable_const heq.2.1).inter (measurableSet_lt heq.2.1 measurable_const)
  have hE_anti : Antitone E := by
    intro m n hmn y hy
    exact ⟨le_trans (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn)) hy.1, hy.2⟩
  have hE_inter : ⋂ n, E n = ∅ := by
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, E, a, mem_ofPred_eq]
    by_cases hy : σ₂ y < ⊤
    · obtain ⟨k, hk⟩ := exists_nat_gt (σ₂ y).toReal
      refine ⟨k, fun h ↦ ?_⟩
      have hle := (ENNReal.ofReal_le_iff_le_toReal hy.ne).mp h.1
      linarith
    · exact ⟨0, fun h ↦ hy h.2⟩
  have htend_meas : Tendsto (fun n ↦ F.μ (E n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top F.μ (E 0)⟩
    rwa [hE_inter, measure_empty] at ht
  have htend_real : Tendsto (fun n ↦ F.μ.real (E n)) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
  have htend_prod : Tendsto (fun n ↦ θ * c * F.μ.real (E n)) atTop (𝓝 0) := by
    simpa using htend_real.const_mul (θ * c)
  obtain ⟨n, hn⟩ := (htend_prod.eventually (gt_mem_nhds (sub_pos.mpr hc.2))).exists
  have hB : basePayoff F c σ₂ ⊤ - basePayoff F c σ₂ (a n) ≤
      -(1 - c) * expTech.extSurvivalFn (a n) := by
    have hge := basePayoff_sub_ge (F := F) hc heq.2.1 (le_top : a n ≤ ⊤)
    rw [expTech_extSurvivalFn_top, sub_zero] at hge
    linarith
  have hW_pt : ∀ y, winActionWeight ⊤ (σ₂ y) - winActionWeight (a n) (σ₂ y) ≤
      (E n).indicator (fun _ ↦ expTech.extSurvivalFn (a n)) y := by
    intro y
    by_cases hy_top : σ₂ y = ⊤
    · have hn_not : y ∉ E n := fun h ↦ h.2.ne hy_top
      rw [indicator_of_notMem hn_not, hy_top]
      simp [winActionWeight, expTech_extSurvivalFn_top, a]
    · have hy_lt_top : σ₂ y < ⊤ := lt_top_iff_ne_top.mpr hy_top
      by_cases hy_ge : a n ≤ σ₂ y
      · have hy_mem : y ∈ E n := ⟨hy_ge, hy_lt_top⟩
        rw [indicator_of_mem hy_mem]
        have hw_top : winActionWeight ⊤ (σ₂ y) = expTech.extSurvivalFn (σ₂ y) := by
          simp [winActionWeight, hy_lt_top]
        have hw_nonneg := (winActionWeight_mem_Icc (a n) (σ₂ y)).1
        have hanti := expTech.antitone_extSurvivalFn hy_ge
        linarith
      · have hy_not : y ∉ E n := fun h ↦ hy_ge h.1
        have hy_lt : σ₂ y < a n := not_le.mp hy_ge
        rw [indicator_of_notMem hy_not]
        simp [winActionWeight, hy_lt_top, hy_lt]
  have hW_int : ∫ y, (winActionWeight ⊤ (σ₂ y) - winActionWeight (a n) (σ₂ y)) ∂F.μ ≤
      F.μ.real (E n) * expTech.extSurvivalFn (a n) := by
    calc ∫ y, (winActionWeight ⊤ (σ₂ y) - winActionWeight (a n) (σ₂ y)) ∂F.μ
      _ ≤ ∫ y, (E n).indicator (fun _ ↦ expTech.extSurvivalFn (a n)) y ∂F.μ :=
        integral_mono ((integrable_winActionWeight F heq.2.1 ⊤).sub
          (integrable_winActionWeight F heq.2.1 (a n)))
          ((integrable_const _).indicator (hE_meas n)) hW_pt
      _ = F.μ.real (E n) * expTech.extSurvivalFn (a n) := by
        rw [integral_indicator_const _ (hE_meas n), smul_eq_mul]
  have hW : winPayoff F c σ₂ ⊤ - winPayoff F c σ₂ (a n) ≤
      c * (F.μ.real (E n) * expTech.extSurvivalFn (a n)) := by
    unfold winPayoff
    rw [← mul_sub, ← integral_sub (integrable_winActionWeight F heq.2.1 ⊤)
      (integrable_winActionWeight F heq.2.1 (a n))]
    exact mul_le_mul_of_nonneg_left hW_int hc.1.le
  have hbr := heq.2.2.1 θ hθ (a n)
  rw [htop, perturbedInterimPayoff_expTech_eq_quasilinear F c θ ⊤ heq.2.1,
    perturbedInterimPayoff_expTech_eq_quasilinear F c θ (a n) heq.2.1] at hbr
  have hsurv_pos : 0 < expTech.extSurvivalFn (a n) :=
    expTech_extSurvivalFn_pos_of_lt_top ENNReal.ofReal_lt_top
  have hdiff_le : (basePayoff F c σ₂ ⊤ + θ * winPayoff F c σ₂ ⊤) -
      (basePayoff F c σ₂ (a n) + θ * winPayoff F c σ₂ (a n)) ≤
      expTech.extSurvivalFn (a n) * (θ * c * F.μ.real (E n) - (1 - c)) := by
    have hθW := mul_le_mul_of_nonneg_left hW hθ_nonneg
    nlinarith
  have hdiff_neg : expTech.extSurvivalFn (a n) * (θ * c * F.μ.real (E n) - (1 - c)) < 0 :=
    mul_neg_of_pos_of_neg hsurv_pos (by linarith)
  linarith

/-! ### Real-valued representation, no atoms, continuity, and endpoints -/

private def realStrat (σ : ℝ → ℝ≥0∞) (θ : ℝ) : ℝ :=
  (σ θ).toReal

private lemma ofReal_realStrat {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {θ : ℝ} (hθ : θ ∈ F.supportInterval) :
    ENNReal.ofReal (realStrat σ₁ θ) = σ₁ θ :=
  ENNReal.ofReal_toReal (eq_strategy_lt_top hc heq hθ).ne

private lemma realStrat_nonneg (σ : ℝ → ℝ≥0∞) (θ : ℝ) : 0 ≤ realStrat σ θ :=
  ENNReal.toReal_nonneg

private lemma monotoneOn_realStrat {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    MonotoneOn (realStrat σ₁) F.supportInterval := by
  intro x hx y hy hxy
  exact ENNReal.toReal_mono (eq_strategy_lt_top hc heq hy).ne
    (monotoneOn_eq_strategy hc heq hx hy hxy)

private lemma basePayoff_sub_ge_extSurvivalFn {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) {a₁ a₂ : ℝ≥0∞}
    (ha : a₁ ≤ a₂) :
    expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁ ≤
      basePayoff F c σ a₂ - basePayoff F c σ a₁ := by
  have hpt : ∀ d : ℝ≥0∞,
      expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁ ≤
        baseActionPayoff a₂ d - baseActionPayoff a₁ d := by
    intro d
    unfold baseActionPayoff
    rcases le_or_gt d a₁ with hd₁ | hd₁
    · rw [min_eq_right hd₁, min_eq_right (le_trans hd₁ ha), sub_self]
      linarith [expTech.antitone_extSurvivalFn ha]
    · rcases le_or_gt d a₂ with hd₂ | hd₂
      · rw [min_eq_right hd₂, min_eq_left hd₁.le]
        linarith [expTech.antitone_extSurvivalFn hd₂]
      · rw [min_eq_left hd₂.le, min_eq_left hd₁.le]
  have hint : expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁ ≤
      ∫ y, (baseActionPayoff a₂ (σ y) - baseActionPayoff a₁ (σ y)) ∂F.μ := by
    calc expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁
      _ = ∫ _, (expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁) ∂F.μ := by
        simp [probReal_univ]
      _ ≤ ∫ y, (baseActionPayoff a₂ (σ y) - baseActionPayoff a₁ (σ y)) ∂F.μ :=
        integral_mono (integrable_const _)
          ((integrable_baseActionPayoff F hσ a₂).sub
            (integrable_baseActionPayoff F hσ a₁))
          fun y ↦ hpt (σ y)
  unfold basePayoff
  rw [integral_sub (integrable_baseActionPayoff F hσ a₂)
    (integrable_baseActionPayoff F hσ a₁)] at hint
  nlinarith [hc.1]

private lemma no_bestResponse_of_opponent_atom {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {b : ℝ} (hb : 0 ≤ b) {θ : ℝ}
    (hθ : θ ∈ F.supportInterval) (hθ_pos : 0 < θ) (hσθ : σ₁ θ = ENNReal.ofReal b) :
    F.μ {y | σ₂ y = ENNReal.ofReal b} = 0 := by
  by_contra hne
  let a := ENNReal.ofReal b
  let A := {y : ℝ | σ₂ y = a}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun heq.2.1 measurable_const
  have hp_pos : 0 < F.μ.real A := ENNReal.toReal_pos hne (measure_ne_top F.μ A)
  have hsb_pos : 0 < expTech.survivalFn b := expTech.survivalFn_pos ENNReal.ofReal_lt_top
  let δ_tol := θ * c * ((1 / 2) * expTech.survivalFn b) * F.μ.real A
  have hδ_pos : 0 < δ_tol :=
    mul_pos (mul_pos (mul_pos hθ_pos hc.1) (mul_pos (by norm_num) hsb_pos)) hp_pos
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (expTech.continuous_survivalFn.continuousAt (x := b)) δ_tol hδ_pos
  let ε := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  let a_ε := ENNReal.ofReal (b + ε)
  have ha_lt : a < a_ε := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).mpr (by linarith)
  have hsurv_a : expTech.extSurvivalFn a = expTech.survivalFn b := by
    simp [a, EscalationTech.extSurvivalFn, hb]
  have hsurv_aε : expTech.extSurvivalFn a_ε = expTech.survivalFn (b + ε) := by
    simp [a_ε, EscalationTech.extSurvivalFn, show 0 ≤ b + ε by linarith]
  have hW_pt : ∀ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ≤
      winActionWeight a_ε (σ₂ y) - winActionWeight a (σ₂ y) := by
    intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have hy_eq : σ₂ y = a := hy
      rw [hy_eq]
      unfold winActionWeight
      rw [if_pos ha_lt, if_neg (lt_irrefl a), if_pos rfl, hsurv_a]
      linarith
    · rw [indicator_of_notMem hy]
      linarith [monotone_winActionWeight (σ₂ y) ha_lt.le]
  have hW_int : F.μ.real A * ((1 / 2) * expTech.survivalFn b) ≤
      ∫ y, (winActionWeight a_ε (σ₂ y) - winActionWeight a (σ₂ y)) ∂F.μ := by
    calc F.μ.real A * ((1 / 2) * expTech.survivalFn b)
      _ = ∫ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ∂F.μ := by
        rw [integral_indicator_const _ hA_meas, smul_eq_mul]
      _ ≤ ∫ y, (winActionWeight a_ε (σ₂ y) - winActionWeight a (σ₂ y)) ∂F.μ :=
        integral_mono ((integrable_const _).indicator hA_meas)
          ((integrable_winActionWeight F heq.2.1 a_ε).sub
            (integrable_winActionWeight F heq.2.1 a)) hW_pt
  have hW : δ_tol ≤ θ * (winPayoff F c σ₂ a_ε - winPayoff F c σ₂ a) := by
    unfold winPayoff δ_tol
    rw [← mul_sub, ← integral_sub (integrable_winActionWeight F heq.2.1 a_ε)
      (integrable_winActionWeight F heq.2.1 a)]
    have hcW := mul_le_mul_of_nonneg_left hW_int hc.1.le
    have hθcW := mul_le_mul_of_nonneg_left hcW hθ_pos.le
    linarith
  have hdist : dist (b + ε) b < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    dsimp only [ε]; linarith
  have hsurv_close : -δ_tol < expTech.survivalFn (b + ε) - expTech.survivalFn b := by
    have habs := hr hdist
    rw [Real.dist_eq] at habs
    linarith [abs_lt.mp habs]
  have hB : -δ_tol < basePayoff F c σ₂ a_ε - basePayoff F c σ₂ a := by
    have hge := basePayoff_sub_ge_extSurvivalFn (F := F) hc heq.2.1 ha_lt.le
    rw [hsurv_aε, hsurv_a] at hge
    linarith
  have hbr := heq.2.2.1 θ hθ a_ε
  rw [hσθ, perturbedInterimPayoff_expTech_eq_quasilinear F c θ a_ε heq.2.1,
    perturbedInterimPayoff_expTech_eq_quasilinear F c θ a heq.2.1] at hbr
  linarith

private lemma no_bestResponse_of_measure_Ioc_eq_zero {F : RegularValueDist}
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂)
    (hnull : F.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b₂} = 0)
    {θ : ℝ} (hθ : θ ∈ F.supportInterval) :
    σ₁ θ ≠ ENNReal.ofReal b₂ := by
  intro h_eq
  let b' := (b₁ + b₂) / 2
  have hb'_lo : b₁ < b' := by dsimp only [b']; linarith
  have hb'_hi : b' < b₂ := by dsimp only [b']; linarith
  have hb'_nonneg : 0 ≤ b' := by linarith
  let a' := ENNReal.ofReal b'
  let a₂ := ENNReal.ofReal b₂
  have ha'_lt : a' < a₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb'_nonneg).mpr hb'_hi
  have ha₁_lt : ENNReal.ofReal b₁ < a' :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mpr hb'_lo
  have hsub_null : F.μ {y | a' ≤ σ₂ y ∧ σ₂ y ≤ a₂} = 0 :=
    measure_mono_null
      (fun y (hy : a' ≤ σ₂ y ∧ σ₂ y ≤ a₂) ↦
        (⟨lt_of_lt_of_le ha₁_lt hy.1, hy.2⟩ : ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ a₂))
      hnull
  have hW_ae : (fun y ↦ winActionWeight a₂ (σ₂ y)) =ᵐ[F.μ]
      fun y ↦ winActionWeight a' (σ₂ y) := by
    filter_upwards [compl_mem_ae_iff.mpr hsub_null] with y hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with hlt | hgt
    · have hlt₂ : σ₂ y < a₂ := lt_trans hlt ha'_lt
      simp [winActionWeight, hlt, hlt₂]
    · have hgt' : a' < σ₂ y := lt_trans ha'_lt hgt
      unfold winActionWeight
      rw [if_neg (not_lt.mpr hgt.le), if_neg hgt.ne, if_neg (not_lt.mpr hgt'.le),
        if_neg hgt'.ne]
  have hW : winPayoff F c σ₂ a₂ = winPayoff F c σ₂ a' := by
    unfold winPayoff; rw [integral_congr_ae hW_ae]
  have hB : basePayoff F c σ₂ a₂ < basePayoff F c σ₂ a' :=
    strictAnti_basePayoff hc heq.2.1 ha'_lt
  have hbr := heq.2.2.1 θ hθ a'
  rw [h_eq, perturbedInterimPayoff_expTech_eq_quasilinear F c θ a' heq.2.1,
    perturbedInterimPayoff_expTech_eq_quasilinear F c θ a₂ heq.2.1, hW] at hbr
  linarith

private lemma exists_gt_no_bestResponse_of_measure_Ioc_eq_zero {F : RegularValueDist}
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {M : ℝ} (hM : 0 < M)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂)
    (hnull : F.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b₂} = 0) :
    ∃ ε > 0, ∀ θ ∈ F.supportInterval, θ ≤ M →
      ∀ b ∈ Ioc b₁ (b₂ + ε), σ₁ θ ≠ ENNReal.ofReal b := by
  let b' := (b₁ + b₂) / 2
  have hb'_lo : b₁ < b' := by dsimp only [b']; linarith
  have hb'_hi : b' < b₂ := by dsimp only [b']; linarith
  have hb'_nonneg : 0 ≤ b' := by linarith
  have hb₂_nonneg : 0 ≤ b₂ := le_trans hb₁ hb.le
  let a' := ENNReal.ofReal b'
  let a₂ := ENNReal.ofReal b₂
  have ha'_lt : a' < a₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb'_nonneg).mpr hb'_hi
  have ha₁_lt : ENNReal.ofReal b₁ < a' :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mpr hb'_lo
  let δ₀ := (1 - c) * (expTech.extSurvivalFn a' - expTech.extSurvivalFn a₂)
  have hδ₀_pos : 0 < δ₀ :=
    mul_pos (sub_pos.mpr hc.2) (sub_pos.mpr (expTech_strictAnti_extSurvivalFn ha'_lt))
  let ε_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let E : ℕ → Set ℝ := fun n ↦ {y : ℝ | a' ≤ σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal (b₂ + ε_seq n)}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le measurable_const heq.2.1).inter (measurableSet_le heq.2.1 measurable_const)
  have hE_anti : Antitone E := by
    intro m n hmn y hy
    refine ⟨hy.1, le_trans hy.2 (ENNReal.ofReal_le_ofReal ?_)⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact add_le_add_right (one_div_le_one_div_of_le hm_pos
      (add_le_add_left (Nat.cast_le.mpr hmn) 1)) b₂
  have hE_sub : ⋂ n, E n ⊆ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ a₂} := by
    intro y hy
    rw [mem_iInter] at hy
    refine ⟨lt_of_lt_of_le ha₁_lt (hy 0).1, ?_⟩
    have hy_ne_top : σ₂ y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hy 0).2
    rw [← ENNReal.ofReal_toReal hy_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have h_nonneg_rhs : 0 ≤ b₂ + ε_seq n := by dsimp only [ε_seq]; positivity
    have hle := (ENNReal.le_ofReal_iff_toReal_le hy_ne_top h_nonneg_rhs).mp (hy n).2
    dsimp only [ε_seq] at hle
    linarith
  have hE_null : F.μ (⋂ n, E n) = 0 := measure_mono_null hE_sub hnull
  have htend_meas : Tendsto (fun n ↦ F.μ (E n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top F.μ (E 0)⟩
    rwa [hE_null] at ht
  have htend_real : Tendsto (fun n ↦ F.μ.real (E n)) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
  have htend_prod : Tendsto (fun n ↦ M * c * F.μ.real (E n)) atTop (𝓝 0) := by
    simpa using htend_real.const_mul (M * c)
  obtain ⟨n, hn⟩ := (htend_prod.eventually (gt_mem_nhds hδ₀_pos)).exists
  refine ⟨ε_seq n, by dsimp only [ε_seq]; positivity, fun θ hθ hθM b hb_mem ↦ ?_⟩
  rcases le_or_gt b b₂ with hbb₂ | hb₂b
  · refine no_bestResponse_of_measure_Ioc_eq_zero hc heq hb₁ hb_mem.1 ?_ hθ
    exact measure_mono_null
      (fun y (hy : ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b) ↦
        (⟨hy.1, le_trans hy.2 (ENNReal.ofReal_le_ofReal hbb₂)⟩ :
          ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ a₂))
      hnull
  · intro h_eq
    let ab := ENNReal.ofReal b
    let a_hi := ENNReal.ofReal (b₂ + ε_seq n)
    have ha₂_le : a₂ ≤ ab := ENNReal.ofReal_le_ofReal hb₂b.le
    have hab_le : ab ≤ a_hi := ENNReal.ofReal_le_ofReal hb_mem.2
    have hB₁ : basePayoff F c σ₂ ab ≤ basePayoff F c σ₂ a₂ :=
      (strictAnti_basePayoff hc heq.2.1).antitone ha₂_le
    have hB₂ : δ₀ ≤ basePayoff F c σ₂ a' - basePayoff F c σ₂ a₂ :=
      basePayoff_sub_ge (F := F) hc heq.2.1 ha'_lt.le
    have hW_pt : ∀ y, winActionWeight a_hi (σ₂ y) - winActionWeight a' (σ₂ y) ≤
        (E n).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ E n
      · rw [indicator_of_mem hy]
        linarith [(winActionWeight_mem_Icc a_hi (σ₂ y)).2,
          (winActionWeight_mem_Icc a' (σ₂ y)).1]
      · rw [indicator_of_notMem hy]
        have hy' : ¬ (a' ≤ σ₂ y ∧ σ₂ y ≤ a_hi) := hy
        rw [not_and_or, not_le, not_le] at hy'
        rcases hy' with hlt | hgt
        · have hlt_hi : σ₂ y < a_hi := lt_trans hlt (lt_of_lt_of_le ha'_lt
            (le_trans ha₂_le hab_le))
          simp [winActionWeight, hlt, hlt_hi]
        · have hgt' : a' < σ₂ y := lt_of_le_of_lt (le_trans ha'_lt.le
            (le_trans ha₂_le hab_le)) hgt
          unfold winActionWeight
          rw [if_neg (not_lt.mpr hgt.le), if_neg hgt.ne, if_neg (not_lt.mpr hgt'.le),
            if_neg hgt'.ne, sub_self]
    have hW_int : ∫ y, (winActionWeight a_hi (σ₂ y) - winActionWeight a' (σ₂ y)) ∂F.μ ≤
        F.μ.real (E n) := by
      calc ∫ y, (winActionWeight a_hi (σ₂ y) - winActionWeight a' (σ₂ y)) ∂F.μ
        _ ≤ ∫ y, (E n).indicator (fun _ ↦ (1 : ℝ)) y ∂F.μ :=
          integral_mono ((integrable_winActionWeight F heq.2.1 a_hi).sub
            (integrable_winActionWeight F heq.2.1 a'))
            ((integrable_const _).indicator (hE_meas n)) hW_pt
        _ = F.μ.real (E n) := by
          rw [integral_indicator_const _ (hE_meas n), smul_eq_mul, mul_one]
    have hW_hi : winPayoff F c σ₂ a_hi - winPayoff F c σ₂ a' ≤ c * F.μ.real (E n) := by
      unfold winPayoff
      rw [← mul_sub, ← integral_sub (integrable_winActionWeight F heq.2.1 a_hi)
        (integrable_winActionWeight F heq.2.1 a')]
      exact mul_le_mul_of_nonneg_left hW_int hc.1.le
    have hW_ab : winPayoff F c σ₂ ab ≤ winPayoff F c σ₂ a_hi :=
      monotone_winPayoff hc heq.2.1 hab_le
    have hW_nonneg : 0 ≤ winPayoff F c σ₂ ab - winPayoff F c σ₂ a' := by
      linarith [monotone_winPayoff (F := F) hc heq.2.1 (le_trans ha'_lt.le ha₂_le)]
    have hθW : θ * (winPayoff F c σ₂ ab - winPayoff F c σ₂ a') ≤
        M * c * F.μ.real (E n) := by
      calc θ * (winPayoff F c σ₂ ab - winPayoff F c σ₂ a')
        _ ≤ M * (winPayoff F c σ₂ ab - winPayoff F c σ₂ a') :=
          mul_le_mul_of_nonneg_right hθM hW_nonneg
        _ ≤ M * (c * F.μ.real (E n)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM.le
        _ = M * c * F.μ.real (E n) := by ring
    have hbr := heq.2.2.1 θ hθ a'
    rw [h_eq, perturbedInterimPayoff_expTech_eq_quasilinear F c θ a' heq.2.1,
      perturbedInterimPayoff_expTech_eq_quasilinear F c θ ab heq.2.1] at hbr
    linarith

private lemma no_pos_atom_of_eq {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {b : ℝ} (hb : 0 < b) :
    F.μ {y | σ₂ y = ENNReal.ofReal b} = 0 := by
  by_contra hne
  let ab := ENNReal.ofReal b
  let A := {y : ℝ | σ₂ y = ab}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun heq.2.1 measurable_const
  have hp_pos : 0 < F.μ.real A := ENNReal.toReal_pos hne (measure_ne_top F.μ A)
  have hsurv_half_lt : expTech.survivalFn (b / 2) < 1 := by
    rw [← expTech.survivalFn_of_nonpos le_rfl]
    exact expTech.strictAntiOn_survivalFn ⟨le_rfl, le_top⟩
      ⟨le_of_lt (half_pos hb), le_top⟩ (half_pos hb)
  let θ_star := (1 - c) * (1 - expTech.survivalFn (b / 2)) / c
  have hθ_star_pos : 0 < θ_star :=
    div_pos (mul_pos (sub_pos.mpr hc.2) (sub_pos.mpr hsurv_half_lt)) hc.1
  have hθ_lb : ∀ θ ∈ F.supportInterval, b / 2 ≤ realStrat σ₁ θ → θ_star ≤ θ := by
    intro θ hθ h_half
    have hθ_nonneg : 0 ≤ θ := le_trans F.θMin_nonneg hθ.1
    have ha_ge : ENNReal.ofReal (b / 2) ≤ σ₁ θ := by
      rw [← ofReal_realStrat hc heq hθ]
      exact ENNReal.ofReal_le_ofReal h_half
    have hB_le : basePayoff F c σ₂ (σ₁ θ) ≤ c + (1 - c) * expTech.survivalFn (b / 2) := by
      have h1 : basePayoff F c σ₂ (σ₁ θ) ≤ basePayoff F c σ₂ (ENNReal.ofReal (b / 2)) :=
        (strictAnti_basePayoff hc heq.2.1).antitone ha_ge
      have h2 : basePayoff F c σ₂ (ENNReal.ofReal (b / 2)) ≤
          c + (1 - c) * expTech.survivalFn (b / 2) := by
        unfold basePayoff
        have hint : ∫ y, baseActionPayoff (ENNReal.ofReal (b / 2)) (σ₂ y) ∂F.μ ≤ 1 := by
          calc ∫ y, baseActionPayoff (ENNReal.ofReal (b / 2)) (σ₂ y) ∂F.μ
            _ ≤ ∫ _, (1 : ℝ) ∂F.μ := integral_mono
              (integrable_baseActionPayoff F heq.2.1 _) (integrable_const 1)
              fun y ↦ (baseActionPayoff_mem_Icc _ _).2
            _ = 1 := by simp [probReal_univ]
        have hsurv_half : expTech.extSurvivalFn (ENNReal.ofReal (b / 2)) =
            expTech.survivalFn (b / 2) := by
          simp [EscalationTech.extSurvivalFn, le_of_lt (half_pos hb)]
        rw [hsurv_half]; nlinarith [hc.1]
      linarith
    have hW_le : winPayoff F c σ₂ (σ₁ θ) ≤ c := by
      unfold winPayoff
      have hint : ∫ y, winActionWeight (σ₁ θ) (σ₂ y) ∂F.μ ≤ 1 := by
        calc ∫ y, winActionWeight (σ₁ θ) (σ₂ y) ∂F.μ
          _ ≤ ∫ _, (1 : ℝ) ∂F.μ := integral_mono
            (integrable_winActionWeight F heq.2.1 _) (integrable_const 1)
            fun y ↦ (winActionWeight_mem_Icc _ _).2
          _ = 1 := by simp [probReal_univ]
      nlinarith [hc.1]
    have hbr0 := heq.2.2.1 θ hθ 0
    rw [perturbedInterimPayoff_expTech_eq_quasilinear F c θ 0 heq.2.1,
      perturbedInterimPayoff_expTech_eq_quasilinear F c θ (σ₁ θ) heq.2.1,
      basePayoff_zero] at hbr0
    have hW0_nonneg : 0 ≤ θ * winPayoff F c σ₂ 0 :=
      mul_nonneg hθ_nonneg (winPayoff_mem_Icc F hc σ₂ 0).1
    have hθW_le : θ * winPayoff F c σ₂ (σ₁ θ) ≤ θ * c :=
      mul_le_mul_of_nonneg_left hW_le hθ_nonneg
    exact (div_le_iff₀ hc.1).mpr (by linarith)
  have hsb_pos : 0 < expTech.survivalFn b := expTech.survivalFn_pos ENNReal.ofReal_lt_top
  let δ_tol := θ_star * c * ((1 / 2) * expTech.survivalFn b) * F.μ.real A
  have hδ_pos : 0 < δ_tol :=
    mul_pos (mul_pos (mul_pos hθ_star_pos hc.1) (mul_pos (by norm_num) hsb_pos)) hp_pos
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (expTech.continuous_survivalFn.continuousAt (x := b)) (δ_tol / 2) (half_pos hδ_pos)
  let δ := min (b / 2) (r / 2)
  have hδ_gt : 0 < δ := lt_min (half_pos hb) (half_pos hr_pos)
  let ε := r / 2
  have hε_gt : 0 < ε := half_pos hr_pos
  have hno_mem : ∀ θ ∈ F.supportInterval, realStrat σ₁ θ ∉ Ioc (b - δ) b := by
    intro θ hθ hmem
    have h_half : b / 2 ≤ realStrat σ₁ θ := by
      have : δ ≤ b / 2 := min_le_left _ _
      linarith [hmem.1]
    have hθ_ge : θ_star ≤ θ := hθ_lb θ hθ h_half
    let a := σ₁ θ
    let a_ε := ENNReal.ofReal (b + ε)
    have ha_eq : a = ENNReal.ofReal (realStrat σ₁ θ) := (ofReal_realStrat hc heq hθ).symm
    have ha_le_ab : a ≤ ab := by rw [ha_eq]; exact ENNReal.ofReal_le_ofReal hmem.2
    have hab_lt_aε : ab < a_ε :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.le).mpr (by linarith)
    have ha_lt_aε : a < a_ε := lt_of_le_of_lt ha_le_ab hab_lt_aε
    have hsurv_ab : expTech.extSurvivalFn ab = expTech.survivalFn b := by
      simp [ab, EscalationTech.extSurvivalFn, hb.le]
    have hW_pt : ∀ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ≤
        winActionWeight a_ε (σ₂ y) - winActionWeight a (σ₂ y) := by
      intro y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        have hy_eq : σ₂ y = ab := hy
        rw [hy_eq]
        have hw_hi : winActionWeight a_ε ab = expTech.survivalFn b := by
          simp [winActionWeight, hab_lt_aε, hsurv_ab]
        have hw_lo : winActionWeight a ab ≤ (1 / 2) * expTech.survivalFn b := by
          unfold winActionWeight
          rw [if_neg (not_lt.mpr ha_le_ab)]
          split_ifs with heq_a
          · rw [heq_a, hsurv_ab]
          · linarith
        linarith
      · rw [indicator_of_notMem hy]
        linarith [monotone_winActionWeight (σ₂ y) ha_lt_aε.le]
    have hW_int : F.μ.real A * ((1 / 2) * expTech.survivalFn b) ≤
        ∫ y, (winActionWeight a_ε (σ₂ y) - winActionWeight a (σ₂ y)) ∂F.μ := by
      calc F.μ.real A * ((1 / 2) * expTech.survivalFn b)
        _ = ∫ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ∂F.μ := by
          rw [integral_indicator_const _ hA_meas, smul_eq_mul]
        _ ≤ ∫ y, (winActionWeight a_ε (σ₂ y) - winActionWeight a (σ₂ y)) ∂F.μ :=
          integral_mono ((integrable_const _).indicator hA_meas)
            ((integrable_winActionWeight F heq.2.1 a_ε).sub
              (integrable_winActionWeight F heq.2.1 a)) hW_pt
    have hW_diff_nonneg : 0 ≤ winPayoff F c σ₂ a_ε - winPayoff F c σ₂ a :=
      sub_nonneg.mpr (monotone_winPayoff hc heq.2.1 ha_lt_aε.le)
    have hW : δ_tol ≤ θ * (winPayoff F c σ₂ a_ε - winPayoff F c σ₂ a) := by
      have hcW : c * (F.μ.real A * ((1 / 2) * expTech.survivalFn b)) ≤
          winPayoff F c σ₂ a_ε - winPayoff F c σ₂ a := by
        unfold winPayoff
        rw [← mul_sub, ← integral_sub (integrable_winActionWeight F heq.2.1 a_ε)
          (integrable_winActionWeight F heq.2.1 a)]
        exact mul_le_mul_of_nonneg_left hW_int hc.1.le
      calc δ_tol
        _ ≤ θ_star * (winPayoff F c σ₂ a_ε - winPayoff F c σ₂ a) := by
          have := mul_le_mul_of_nonneg_left hcW hθ_star_pos.le
          unfold δ_tol; linarith
        _ ≤ θ * (winPayoff F c σ₂ a_ε - winPayoff F c σ₂ a) :=
          mul_le_mul_of_nonneg_right hθ_ge hW_diff_nonneg
    have hd_lo : dist (b - δ) b < r := by
      have hδ_le_r : δ ≤ r / 2 := min_le_right _ _
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_gt]
      linarith
    have hd_hi : dist (b + ε) b < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_gt]
      dsimp only [ε]; linarith
    have hsurv_lo := abs_lt.mp (by simpa [Real.dist_eq] using hr hd_lo)
    have hsurv_hi := abs_lt.mp (by simpa [Real.dist_eq] using hr hd_hi)
    have hsurv_a : expTech.extSurvivalFn a ≤ expTech.survivalFn (b - δ) := by
      rw [ha_eq]
      have h_nonneg : 0 ≤ realStrat σ₁ θ := realStrat_nonneg σ₁ θ
      have hbδ_nonneg : 0 ≤ b - δ := by
        have : δ ≤ b / 2 := min_le_left _ _
        linarith
      simp only [EscalationTech.extSurvivalFn, ENNReal.ofReal_ne_top, ↓reduceIte,
        ENNReal.toReal_ofReal h_nonneg]
      exact expTech.strictAntiOn_survivalFn.antitoneOn ⟨hbδ_nonneg, le_top⟩
        ⟨h_nonneg, le_top⟩ hmem.1.le
    have hsurv_aε : expTech.extSurvivalFn a_ε = expTech.survivalFn (b + ε) := by
      simp [a_ε, EscalationTech.extSurvivalFn, show 0 ≤ b + ε by linarith]
    have hB : -δ_tol < basePayoff F c σ₂ a_ε - basePayoff F c σ₂ a := by
      have hge := basePayoff_sub_ge_extSurvivalFn (F := F) hc heq.2.1 ha_lt_aε.le
      rw [hsurv_aε] at hge
      linarith
    have hbr := heq.2.2.1 θ hθ a_ε
    rw [perturbedInterimPayoff_expTech_eq_quasilinear F c θ a_ε heq.2.1,
      perturbedInterimPayoff_expTech_eq_quasilinear F c θ a heq.2.1] at hbr
    linarith
  have hbδ_nonneg : 0 ≤ b - δ := by
    have : δ ≤ b / 2 := min_le_left _ _
    linarith
  have hσ₁_null : F.μ {y | ENNReal.ofReal (b - δ) < σ₁ y ∧ σ₁ y ≤ ab} = 0 := by
    refine measure_mono_null (fun y hy ↦ show y ∈ F.supportIntervalᶜ from ?_)
      F.measure_compl_supportInterval
    intro hy_mem
    simp only [mem_ofPred_eq] at hy
    rw [← ofReal_realStrat hc heq hy_mem] at hy
    have hlt : b - δ < realStrat σ₁ y :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hbδ_nonneg).mp hy.1
    have hle : realStrat σ₁ y ≤ b :=
      (ENNReal.ofReal_le_ofReal_iff hb.le).mp hy.2
    exact hno_mem y hy_mem ⟨hlt, hle⟩
  have hA_sub : A ⊆ F.supportIntervalᶜ := by
    intro y hy hy_mem
    exact no_bestResponse_of_measure_Ioc_eq_zero hc (isPerturbedEquilibrium_symm heq)
      hbδ_nonneg (by linarith) hσ₁_null hy_mem hy
  exact hne (measure_mono_null hA_sub F.measure_compl_supportInterval)

private lemma measure_Ioo_ne_zero (F : RegularValueDist) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ F.supportInterval) (hx₂ : x₂ ∈ F.supportInterval) (hlt : x₁ < x₂) :
    F.μ (Ioo x₁ x₂) ≠ 0 := by
  let m := (x₁ + x₂) / 2
  have hm_in : m ∈ Ioo x₁ x₂ := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hm_supp : m ∈ Measure.support F.μ := by
    rw [F.support_eq]
    exact ⟨le_trans hx₁.1 hm_in.1.le,
      (ENNReal.ofReal_le_ofReal hm_in.2.le).trans hx₂.2⟩
  exact ((Measure.mem_support_iff_forall m).mp hm_supp (Ioo x₁ x₂)
    (Ioo_mem_nhds hm_in.1 hm_in.2)).ne'

private lemma strictMono_of_pos_realStrat {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ F.supportInterval) (hx₂ : x₂ ∈ F.supportInterval)
    (hpos : 0 < realStrat σ₁ x₁) (hlt : x₁ < x₂) :
    realStrat σ₁ x₁ < realStrat σ₁ x₂ := by
  have hle := monotoneOn_realStrat hc heq hx₁ hx₂ hlt.le
  rcases hle.lt_or_eq with h | heq_b
  · exact h
  · exfalso
    let b := realStrat σ₁ x₁
    have hsub : Ioo x₁ x₂ ⊆ {y | σ₁ y = ENNReal.ofReal b} := by
      intro y hy
      have hy_mem : y ∈ F.supportInterval :=
        ⟨le_trans hx₁.1 hy.1.le, (ENNReal.ofReal_le_ofReal hy.2.le).trans hx₂.2⟩
      have h1 := monotoneOn_realStrat hc heq hx₁ hy_mem hy.1.le
      have h2 := monotoneOn_realStrat hc heq hy_mem hx₂ hy.2.le
      have hy_eq : realStrat σ₁ y = b := by dsimp only [b]; linarith
      simp only [mem_ofPred_eq]
      rw [← ofReal_realStrat hc heq hy_mem, hy_eq]
    exact measure_Ioo_ne_zero F hx₁ hx₂ hlt
      (measure_mono_null hsub (no_pos_atom_of_eq hc (isPerturbedEquilibrium_symm heq) hpos))

/-! ### Common upper supremum, gap-freeness, and continuity -/

private def supStrat (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x ∈ F.supportInterval, σ x

private lemma supStrat_eq {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    supStrat F σ₁ = supStrat F σ₂ := by
  have hle : ∀ {s₁ s₂ : ℝ → ℝ≥0∞}, IsPerturbedEquilibrium expTech F c s₁ s₂ →
      supStrat F s₁ ≤ supStrat F s₂ := by
    intro s₁ s₂ hs
    refine iSup₂_le fun θ hθ ↦ ?_
    by_contra! hgt
    have hθ_lt_top := eq_strategy_lt_top hc hs hθ
    have hsup_lt_top : supStrat F s₂ < ⊤ := lt_trans hgt hθ_lt_top
    have hb_lt : (supStrat F s₂).toReal < realStrat s₁ θ :=
      (ENNReal.toReal_lt_toReal hsup_lt_top.ne hθ_lt_top.ne).mpr hgt
    have hnull : F.μ {y | ENNReal.ofReal (supStrat F s₂).toReal < s₂ y ∧
        s₂ y ≤ ENNReal.ofReal (realStrat s₁ θ)} = 0 := by
      refine measure_mono_null (fun y hy ↦ show y ∈ F.supportIntervalᶜ from ?_)
        F.measure_compl_supportInterval
      intro hy_mem
      have hle_sup : s₂ y ≤ supStrat F s₂ := le_iSup₂_of_le y hy_mem le_rfl
      rw [← ENNReal.ofReal_toReal hsup_lt_top.ne] at hle_sup
      exact not_le_of_gt hy.1 hle_sup
    exact no_bestResponse_of_measure_Ioc_eq_zero hc hs ENNReal.toReal_nonneg hb_lt hnull hθ
      (ofReal_realStrat hc hs hθ).symm
  exact le_antisymm (hle heq) (hle (isPerturbedEquilibrium_symm heq))

private lemma supStrat_pos {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    0 < supStrat F σ₁ := by
  rw [pos_iff_ne_zero]
  intro h0
  have h0₂ : supStrat F σ₂ = 0 := by rw [← supStrat_eq hc heq, h0]
  obtain ⟨θ, hθ_int, _⟩ := exists_gt_mem_interiorInterval F (θMin_mem_halfOpenSupport F)
  have hθ_supp : θ ∈ F.supportInterval := ⟨hθ_int.1.le, hθ_int.2.le⟩
  have hθ_pos : 0 < θ := F.θMin_nonneg.trans_lt hθ_int.1
  have hσ₁_0 : σ₁ θ = ENNReal.ofReal 0 := by
    have hle : σ₁ θ ≤ supStrat F σ₁ := le_iSup₂_of_le θ hθ_supp le_rfl
    rw [h0, nonpos_iff_eq_zero] at hle
    simp [hle]
  have hsub : F.supportInterval ⊆ {y | σ₂ y = ENNReal.ofReal 0} := by
    intro y hy
    have hle : σ₂ y ≤ supStrat F σ₂ := le_iSup₂_of_le y hy le_rfl
    rw [h0₂, nonpos_iff_eq_zero] at hle
    simp [hle]
  exact measure_Ioo_ne_zero F (θMin_mem_supportInterval F) hθ_supp hθ_int.1
    (measure_mono_null ((Ioo_subset_interiorInterval_of_mem F (θMin_mem_supportInterval F)
      hθ_supp).trans (fun _ hy ↦ hsub ⟨hy.1.le, hy.2.le⟩))
      (no_bestResponse_of_opponent_atom hc heq le_rfl hθ_supp hθ_pos hσ₁_0))

private lemma ofReal_realStrat_lt_supStrat {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {x : ℝ} (hx : x ∈ F.halfOpenSupport) :
    ENNReal.ofReal (realStrat σ₁ x) < supStrat F σ₁ := by
  have hx_supp : x ∈ F.supportInterval := ⟨hx.1, hx.2.le⟩
  rw [ofReal_realStrat hc heq hx_supp]
  have hle : σ₁ x ≤ supStrat F σ₁ := le_iSup₂_of_le x hx_supp le_rfl
  rcases hle.lt_or_eq with hlt | heq_sup
  · exact hlt
  · exfalso
    obtain ⟨x', hx', hxx'⟩ := exists_gt_mem_interiorInterval F hx
    have hx'_supp : x' ∈ F.supportInterval := ⟨hx'.1.le, hx'.2.le⟩
    have hb_pos : 0 < realStrat σ₁ x := by
      have hp := supStrat_pos hc heq
      rw [← heq_sup, ← ofReal_realStrat hc heq hx_supp] at hp
      exact ENNReal.ofReal_pos.mp hp
    have hsub : Ioo x x' ⊆ {y | σ₁ y = ENNReal.ofReal (realStrat σ₁ x)} := by
      intro y hy
      have hy_supp : y ∈ F.supportInterval :=
        ⟨hx.1.trans hy.1.le, (ENNReal.ofReal_le_ofReal hy.2.le).trans hx'.2.le⟩
      have h1 : σ₁ x ≤ σ₁ y := monotoneOn_eq_strategy hc heq hx_supp hy_supp hy.1.le
      have h2 : σ₁ y ≤ σ₁ x := (le_iSup₂_of_le y hy_supp le_rfl).trans_eq heq_sup.symm
      simp only [mem_ofPred_eq, le_antisymm h2 h1, ofReal_realStrat hc heq hx_supp]
    exact measure_Ioo_ne_zero F hx_supp hx'_supp hxx'
      (measure_mono_null hsub (no_pos_atom_of_eq hc (isPerturbedEquilibrium_symm heq) hb_pos))

private lemma image_realStrat_inter_Ioc_nonempty {F : RegularValueDist}
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {θ_hi : ℝ}
    (hθ_hi : θ_hi ∈ F.supportInterval) {b₁ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂) (hb₂ : b₂ ≤ realStrat σ₁ θ_hi) :
    ((realStrat σ₁ '' F.supportInterval) ∩ Ioc b₁ b₂).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let B := {b : ℝ | b₁ < b ∧ b ∈ realStrat σ₁ '' F.supportInterval}
  have hB_nonempty : B.Nonempty := ⟨realStrat σ₁ θ_hi, lt_of_lt_of_le hb hb₂, ⟨θ_hi, hθ_hi, rfl⟩⟩
  have hB_lb : ∀ b ∈ B, b₂ ≤ b := by
    intro b hbB
    by_contra! hlt
    have hmem : b ∈ (realStrat σ₁ '' F.supportInterval) ∩ Ioc b₁ b₂ := ⟨hbB.2, hbB.1, hlt.le⟩
    rw [hemp] at hmem
    exact hmem
  have hB_bdd : BddBelow B := ⟨b₂, hB_lb⟩
  let b_star := sInf B
  have hb₂_le_star : b₂ ≤ b_star := le_csInf hB_nonempty hB_lb
  have hb_star_le_hi : b_star ≤ realStrat σ₁ θ_hi :=
    csInf_le hB_bdd ⟨lt_of_lt_of_le hb hb₂, ⟨θ_hi, hθ_hi, rfl⟩⟩
  have hb₁_lt_star : b₁ < b_star := lt_of_lt_of_le hb hb₂_le_star
  have hb_star_pos : 0 < b_star := lt_of_le_of_lt hb₁ hb₁_lt_star
  have hσ₁_null : F.μ {y | ENNReal.ofReal b₁ < σ₁ y ∧ σ₁ y ≤ ENNReal.ofReal b_star} = 0 := by
    have hsub : {y | ENNReal.ofReal b₁ < σ₁ y ∧ σ₁ y ≤ ENNReal.ofReal b_star} ⊆
        F.supportIntervalᶜ ∪ {y | σ₁ y = ENNReal.ofReal b_star} := by
      intro y hy
      by_cases hy_mem : y ∈ F.supportInterval
      · right
        simp only [mem_ofPred_eq] at hy ⊢
        rw [← ofReal_realStrat hc heq hy_mem] at hy ⊢
        have hlt : b₁ < realStrat σ₁ y :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mp hy.1
        have hle : realStrat σ₁ y ≤ b_star :=
          (ENNReal.ofReal_le_ofReal_iff hb_star_pos.le).mp hy.2
        have hge : b_star ≤ realStrat σ₁ y :=
          csInf_le hB_bdd ⟨hlt, ⟨y, hy_mem, rfl⟩⟩
        rw [le_antisymm hle hge]
      · exact Or.inl hy_mem
    exact measure_mono_null hsub (measure_union_null F.measure_compl_supportInterval
      (no_pos_atom_of_eq hc (isPerturbedEquilibrium_symm heq) hb_star_pos))
  have hσ₂_null : F.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b_star} = 0 := by
    refine measure_mono_null (fun y hy ↦ show y ∈ F.supportIntervalᶜ from ?_)
      F.measure_compl_supportInterval
    intro hy_mem
    simp only [mem_ofPred_eq] at hy
    rw [← ofReal_realStrat hc (isPerturbedEquilibrium_symm heq) hy_mem] at hy
    have hlt : b₁ < realStrat σ₂ y :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mp hy.1
    have hle : realStrat σ₂ y ≤ b_star :=
      (ENNReal.ofReal_le_ofReal_iff hb_star_pos.le).mp hy.2
    have hnull_sub : F.μ {z | ENNReal.ofReal b₁ < σ₁ z ∧
        σ₁ z ≤ ENNReal.ofReal (realStrat σ₂ y)} = 0 :=
      measure_mono_null
        (fun z (hz : ENNReal.ofReal b₁ < σ₁ z ∧ σ₁ z ≤ ENNReal.ofReal (realStrat σ₂ y)) ↦
          (⟨hz.1, le_trans hz.2 (ENNReal.ofReal_le_ofReal hle)⟩ :
            ENNReal.ofReal b₁ < σ₁ z ∧ σ₁ z ≤ ENNReal.ofReal b_star))
        hσ₁_null
    exact no_bestResponse_of_measure_Ioc_eq_zero hc (isPerturbedEquilibrium_symm heq)
      hb₁ hlt hnull_sub hy_mem (ofReal_realStrat hc (isPerturbedEquilibrium_symm heq) hy_mem).symm
  rcases hb_star_le_hi.eq_or_lt with h_eq_hi | h_lt_hi
  · exact no_bestResponse_of_measure_Ioc_eq_zero hc heq hb₁ hb₁_lt_star hσ₂_null hθ_hi
      (by rw [← ofReal_realStrat hc heq hθ_hi, h_eq_hi])
  · let M := max θ_hi 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right θ_hi 1)
    obtain ⟨ε, hε_pos, hno⟩ := exists_gt_no_bestResponse_of_measure_Ioc_eq_zero hc heq
      hM_pos hb₁ hb₁_lt_star hσ₂_null
    let ε' := min ε ((realStrat σ₁ θ_hi - b_star) / 2)
    have hε'_pos : 0 < ε' := lt_min hε_pos (half_pos (sub_pos.mpr h_lt_hi))
    obtain ⟨b, hbB, hb_lt⟩ :=
      exists_lt_of_csInf_lt hB_nonempty (show b_star < b_star + ε' by linarith)
    obtain ⟨θ, hθ, rfl⟩ := hbB.2
    have hθ_lt_hi : θ < θ_hi := by
      by_contra! hge
      have hle_b := monotoneOn_realStrat hc heq hθ_hi hθ hge
      have hε'_le : ε' ≤ (realStrat σ₁ θ_hi - b_star) / 2 := min_le_right _ _
      linarith
    exact hno θ hθ (hθ_lt_hi.le.trans (le_max_left θ_hi 1)) (realStrat σ₁ θ)
      ⟨hbB.1, by linarith [min_le_left ε ((realStrat σ₁ θ_hi - b_star) / 2)]⟩
      (ofReal_realStrat hc heq hθ).symm

private lemma realStrat_θMin_eq_zero {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    realStrat σ₁ F.θMin = 0 := by
  have hmin := θMin_mem_supportInterval F
  rcases (realStrat_nonneg σ₁ F.θMin).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exfalso
    obtain ⟨b, ⟨⟨θ, hθ, rfl⟩, hb_mem⟩⟩ := image_realStrat_inter_Ioc_nonempty hc heq hmin
      le_rfl (half_pos hpos) (by linarith)
    have hge := monotoneOn_realStrat hc heq hmin hθ hθ.1
    linarith [hb_mem.2]

private lemma continuousOn_of_monotoneOn_of_dense_Ioc {α β : ℝ} (hαβ : α ≤ β) {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Icc α β))
    (hdense : ∀ b₁ b₂, g α ≤ b₁ → b₁ < b₂ → b₂ ≤ g β → ((g '' Icc α β) ∩ Ioc b₁ b₂).Nonempty) :
    ContinuousOn g (Icc α β) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have h_hi : ∃ δ₁ > 0, ∀ y ∈ Icc α β, y < x + δ₁ → g y < g x + ε := by
    by_cases htop : g β < g x + ε
    · exact ⟨1, one_pos, fun y hy _ ↦ lt_of_le_of_lt (hmono hy ⟨hαβ, le_rfl⟩ hy.2) htop⟩
    · push Not at htop
      have hgx_ge : g α ≤ g x := hmono ⟨le_rfl, hαβ⟩ hx hx.1
      obtain ⟨_, ⟨⟨x_hi, hx_hi, rfl⟩, hmem⟩⟩ :=
        hdense (g x) (g x + ε / 2) hgx_ge (by linarith) (by linarith)
      have hx_lt : x < x_hi := by
        by_contra! hle
        linarith [hmono hx_hi hx hle, hmem.1]
      refine ⟨x_hi - x, sub_pos.mpr hx_lt, fun y hy hy_lt ↦ ?_⟩
      linarith [hmono hy hx_hi (by linarith), hmem.2]
  have h_lo : ∃ δ₂ > 0, ∀ y ∈ Icc α β, x - δ₂ < y → g x - ε < g y := by
    by_cases hbot : g x - ε < g α
    · exact ⟨1, one_pos, fun y hy _ ↦ lt_of_lt_of_le hbot (hmono ⟨le_rfl, hαβ⟩ hy hy.1)⟩
    · push Not at hbot
      have hgx_le : g x ≤ g β := hmono hx ⟨hαβ, le_rfl⟩ hx.2
      obtain ⟨_, ⟨⟨x_lo, hx_lo, rfl⟩, hmem⟩⟩ :=
        hdense (g x - 2 * ε / 3) (g x - ε / 3) (by linarith) (by linarith) (by linarith)
      have hx_gt : x_lo < x := by
        by_contra! hge
        linarith [hmono hx hx_lo hge, hmem.2]
      refine ⟨x - x_lo, sub_pos.mpr hx_gt, fun y hy hy_gt ↦ ?_⟩
      linarith [hmono hx_lo hy (by linarith), hmem.1]
  obtain ⟨δ₁, hδ₁, h₁⟩ := h_hi
  obtain ⟨δ₂, hδ₂, h₂⟩ := h_lo
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hd := abs_lt.mp hdist
  have hd₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hd₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  exact abs_lt.mpr ⟨by linarith [h₂ y hy (by linarith)], by linarith [h₁ y hy (by linarith)]⟩

private lemma continuousOn_realStrat {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    ContinuousOn (realStrat σ₁) F.supportInterval := by
  refine continuousOn_supportInterval_of_Icc F fun M hM ↦ ?_
  have hsub := Icc_subset_supportInterval F (θMin_mem_supportInterval F) hM
  refine continuousOn_of_monotoneOn_of_dense_Ioc hM.1
    ((monotoneOn_realStrat hc heq).mono hsub) fun b₁ b₂ hb₁ hb hb₂ ↦ ?_
  rw [realStrat_θMin_eq_zero hc heq] at hb₁
  rcases hb₂.eq_or_lt with rfl | hb₂_lt
  · exact ⟨realStrat σ₁ M, ⟨M, ⟨hM.1, le_rfl⟩, rfl⟩, ⟨hb, le_rfl⟩⟩
  · obtain ⟨b, ⟨⟨θ, hθ, rfl⟩, hb_mem⟩⟩ := image_realStrat_inter_Ioc_nonempty hc heq hM hb₁ hb hb₂
    have hθM : θ ≤ M := by
      by_contra! hgt
      linarith [monotoneOn_realStrat hc heq hM hθ hgt.le, hb_mem.2]
    exact ⟨realStrat σ₁ θ, ⟨θ, ⟨hθ.1, hθM⟩, rfl⟩, hb_mem⟩

/-! ### Matching bijection on the positive escalating range and differential uniqueness -/

private def zeroTop (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) : ℝ :=
  sSup {x ∈ F.supportInterval | realStrat σ x = 0}

private lemma exists_mem_halfOpenSupport_realStrat_gt {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {b : ℝ}
    (hb : ENNReal.ofReal b < supStrat F σ₁) :
    ∃ x ∈ F.halfOpenSupport, b < realStrat σ₁ x := by
  obtain ⟨w, hbw⟩ := lt_iSup_iff.mp hb
  obtain ⟨hw, hbw⟩ := lt_iSup_iff.mp hbw
  have hw_lt := eq_strategy_lt_top hc heq hw
  have hb_lt_w : b < realStrat σ₁ w := by
    rw [← ofReal_realStrat hc heq hw] at hbw
    have hr_pos : 0 < realStrat σ₁ w := ENNReal.ofReal_pos.mp (bot_le.trans_lt hbw)
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hbw
  rcases hw.2.lt_or_eq with hlt | heq_max
  · exact ⟨w, ⟨hw.1, hlt⟩, hb_lt_w⟩
  · have htop : F.θMax ≠ ⊤ := heq_max ▸ ENNReal.ofReal_ne_top
    have hcont := continuousOn_realStrat hc heq w hw
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp hcont
      ((realStrat σ₁ w - b) / 2) (half_pos (sub_pos.mpr hb_lt_w))
    have hmin_lt_w : F.θMin < w := by
      rcases hw.1.eq_or_lt with rfl | hgt
      · exfalso; exact F.θMin_lt_θMax.ne heq_max
      · exact hgt
    let x := max F.θMin (w - r / 2)
    have hx_lt_w : x < w := max_lt hmin_lt_w (by linarith)
    have hx_half : x ∈ F.halfOpenSupport :=
      ⟨le_max_left _ _, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (F.θMin_nonneg.trans (le_max_left _ _))).mpr hx_lt_w).trans_eq heq_max⟩
    have hdist : dist x w < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt_w)]
      have : w - r / 2 ≤ x := le_max_right _ _
      linarith
    have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hr ⟨hx_half.1, hx_half.2.le⟩ hdist)
    exact ⟨x, hx_half, by linarith⟩

private lemma zeroTop_mem_and_eq_zero {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    zeroTop F σ₁ ∈ F.halfOpenSupport ∧ realStrat σ₁ (zeroTop F σ₁) = 0 := by
  let S := {x ∈ F.supportInterval | realStrat σ₁ x = 0}
  have hmin_S : F.θMin ∈ S := ⟨θMin_mem_supportInterval F, realStrat_θMin_eq_zero hc heq⟩
  have hS_nonempty : S.Nonempty := ⟨F.θMin, hmin_S⟩
  obtain ⟨x_pos, hx_pos, hb_pos⟩ := exists_mem_halfOpenSupport_realStrat_gt hc heq (b := 0)
    (by rw [ENNReal.ofReal_zero]; exact supStrat_pos hc heq)
  have hS_ub : ∀ x ∈ S, x ≤ x_pos := by
    intro x hx
    by_contra! hgt
    have hle := monotoneOn_realStrat hc heq ⟨hx_pos.1, hx_pos.2.le⟩ hx.1 hgt.le
    linarith [hx.2]
  have hS_bdd : BddAbove S := ⟨x_pos, hS_ub⟩
  have hS_closed : IsClosed S :=
    (continuousOn_realStrat hc heq).preimage_isClosed_of_isClosed
      F.isClosed_supportInterval isClosed_singleton
  have hmem : zeroTop F σ₁ ∈ S := hS_closed.csSup_mem hS_nonempty hS_bdd
  have hlt_pos : zeroTop F σ₁ < x_pos := by
    refine lt_of_le_of_ne (hS_ub _ hmem) fun h_eq ↦ ?_
    rw [← h_eq, hmem.2] at hb_pos
    exact lt_irrefl 0 hb_pos
  exact ⟨⟨hmem.1.1, (ENNReal.ofReal_le_ofReal hlt_pos.le).trans_lt hx_pos.2⟩, hmem.2⟩

private def activeSupport (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) : Set ℝ :=
  {x ∈ F.halfOpenSupport | zeroTop F σ ≤ x}

private lemma realStrat_eq_zero_of_le_zeroTop {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {x : ℝ} (hx : x ∈ Icc F.θMin (zeroTop F σ₁)) :
    realStrat σ₁ x = 0 := by
  have hz := zeroTop_mem_and_eq_zero hc heq
  have hx_mem : x ∈ F.supportInterval :=
    ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans hz.1.2.le⟩
  have hz_mem : zeroTop F σ₁ ∈ F.supportInterval := ⟨hz.1.1, hz.1.2.le⟩
  have hle := monotoneOn_realStrat hc heq hx_mem hz_mem hx.2
  exact le_antisymm (hz.2 ▸ hle) (realStrat_nonneg σ₁ x)

private lemma realStrat_pos_of_gt_zeroTop {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {x : ℝ}
    (hx : x ∈ F.supportInterval) (hgt : zeroTop F σ₁ < x) :
    0 < realStrat σ₁ x := by
  rcases (realStrat_nonneg σ₁ x).eq_or_lt with h0 | hpos
  · exfalso
    obtain ⟨x_pos, hx_pos, hb_pos⟩ := exists_mem_halfOpenSupport_realStrat_gt hc heq (b := 0)
      (by rw [ENNReal.ofReal_zero]; exact supStrat_pos hc heq)
    have hS_bdd : BddAbove {y ∈ F.supportInterval | realStrat σ₁ y = 0} := by
      refine ⟨x_pos, fun y hy ↦ ?_⟩
      by_contra! hgt'
      linarith [monotoneOn_realStrat hc heq ⟨hx_pos.1, hx_pos.2.le⟩ hy.1 hgt'.le, hy.2]
    exact not_lt.mpr (le_csSup hS_bdd ⟨hx, h0.symm⟩) hgt
  · exact hpos

private lemma strictMonoOn_realStrat_activeSupport {F : RegularValueDist}
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    StrictMonoOn (realStrat σ₁) (activeSupport F σ₁) := by
  have hz := zeroTop_mem_and_eq_zero hc heq
  intro x hx y hy hxy
  have hx_mem : x ∈ F.supportInterval := ⟨hx.1.1, hx.1.2.le⟩
  have hy_mem : y ∈ F.supportInterval := ⟨hy.1.1, hy.1.2.le⟩
  rcases hx.2.eq_or_lt with rfl | hgt
  · rw [hz.2]
    exact realStrat_pos_of_gt_zeroTop hc heq hy_mem hxy
  · exact strictMono_of_pos_realStrat hc heq hx_mem hy_mem
      (realStrat_pos_of_gt_zeroTop hc heq hx_mem hgt) hxy

private lemma zeroTop_eq_θMin_or {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    zeroTop F σ₁ = F.θMin ∨ zeroTop F σ₂ = F.θMin := by
  have hz₁ := zeroTop_mem_and_eq_zero hc heq
  have hz₂ := zeroTop_mem_and_eq_zero hc (isPerturbedEquilibrium_symm heq)
  rcases hz₁.1.1.eq_or_lt with h1 | h1
  · exact Or.inl h1.symm
  · rcases hz₂.1.1.eq_or_lt with h2 | h2
    · exact Or.inr h2.symm
    · exfalso
      let θ := (F.θMin + zeroTop F σ₁) / 2
      have hθ_lo : F.θMin < θ := by dsimp only [θ]; linarith
      have hθ_hi : θ < zeroTop F σ₁ := by dsimp only [θ]; linarith
      have hθ_mem : θ ∈ F.supportInterval :=
        ⟨hθ_lo.le, (ENNReal.ofReal_le_ofReal hθ_hi.le).trans hz₁.1.2.le⟩
      have hθ_pos : 0 < θ := lt_of_le_of_lt F.θMin_nonneg hθ_lo
      have ht₁θ : realStrat σ₁ θ = 0 :=
        realStrat_eq_zero_of_le_zeroTop hc heq ⟨hθ_lo.le, hθ_hi.le⟩
      have hσ₁θ : σ₁ θ = ENNReal.ofReal 0 := by
        rw [← ofReal_realStrat hc heq hθ_mem, ht₁θ]
      have hsub : Ioo F.θMin (zeroTop F σ₂) ⊆ {y | σ₂ y = ENNReal.ofReal 0} := by
        intro y hy
        have hy_mem : y ∈ F.supportInterval :=
          ⟨hy.1.le, (ENNReal.ofReal_le_ofReal hy.2.le).trans hz₂.1.2.le⟩
        simp only [mem_ofPred_eq]
        rw [← ofReal_realStrat hc (isPerturbedEquilibrium_symm heq) hy_mem,
          realStrat_eq_zero_of_le_zeroTop hc (isPerturbedEquilibrium_symm heq) ⟨hy.1.le, hy.2.le⟩]
      have hz₂_mem : zeroTop F σ₂ ∈ F.supportInterval := ⟨hz₂.1.1, hz₂.1.2.le⟩
      exact measure_Ioo_ne_zero F (θMin_mem_supportInterval F) hz₂_mem h2
        (measure_mono_null hsub (no_bestResponse_of_opponent_atom hc heq le_rfl hθ_mem hθ_pos hσ₁θ))

private def matchFn (F : RegularValueDist) (σ₁ σ₂ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  Function.invFunOn (realStrat σ₂) (activeSupport F σ₂) (realStrat σ₁ x)

private lemma matchFn_props {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    let m := matchFn F σ₁ σ₂
    let m_inv := matchFn F σ₂ σ₁
    (∀ x ∈ activeSupport F σ₁, m x ∈ activeSupport F σ₂ ∧ realStrat σ₂ (m x) = realStrat σ₁ x) ∧
      (∀ x ∈ activeSupport F σ₁, m_inv (m x) = x) ∧
      m (zeroTop F σ₁) = zeroTop F σ₂ ∧
      StrictMonoOn m (activeSupport F σ₁) ∧ ContinuousOn m (activeSupport F σ₁) := by
  intro m m_inv
  have heq_symm := isPerturbedEquilibrium_symm heq
  have hz₁ := zeroTop_mem_and_eq_zero hc heq
  have hz₂ := zeroTop_mem_and_eq_zero hc heq_symm
  have hsup_eq := supStrat_eq hc heq
  let R := {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < supStrat F σ₁}
  have hsurj₂ : SurjOn (realStrat σ₂) (activeSupport F σ₂) R := by
    intro b hb
    rcases hb.1.eq_or_lt with rfl | hb_pos
    · exact ⟨zeroTop F σ₂, ⟨hz₂.1, le_rfl⟩, hz₂.2⟩
    · have hb₂ : ENNReal.ofReal b < supStrat F σ₂ := hsup_eq ▸ hb.2
      obtain ⟨w, hw_half, hbw⟩ := exists_mem_halfOpenSupport_realStrat_gt hc heq_symm hb₂
      have hz_le_w : zeroTop F σ₂ ≤ w := by
        by_contra! hlt
        have h0 := realStrat_eq_zero_of_le_zeroTop hc heq_symm ⟨hw_half.1, hlt.le⟩
        linarith
      have hcont : ContinuousOn (realStrat σ₂) (Icc (zeroTop F σ₂) w) :=
        (continuousOn_realStrat hc heq_symm).mono
          (Icc_subset_supportInterval F ⟨hz₂.1.1, hz₂.1.2.le⟩ ⟨hw_half.1, hw_half.2.le⟩)
      have hb_iv : b ∈ Icc (realStrat σ₂ (zeroTop F σ₂)) (realStrat σ₂ w) := by
        rw [hz₂.2]; exact ⟨hb.1, hbw.le⟩
      obtain ⟨z, hz, hbz⟩ := intermediate_value_Icc hz_le_w hcont hb_iv
      exact ⟨z, ⟨⟨hz₂.1.1.trans hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hw_half.2⟩, hz.1⟩,
        hbz⟩
  have hinj₁ : InjOn (realStrat σ₁) (activeSupport F σ₁) :=
    (strictMonoOn_realStrat_activeSupport hc heq).injOn
  have hinj₂ : InjOn (realStrat σ₂) (activeSupport F σ₂) :=
    (strictMonoOn_realStrat_activeSupport hc heq_symm).injOn
  have hmem_R₁ : ∀ x ∈ activeSupport F σ₁, realStrat σ₁ x ∈ R :=
    fun x hx ↦ ⟨realStrat_nonneg σ₁ x, ofReal_realStrat_lt_supStrat hc heq hx.1⟩
  have h1 : ∀ x ∈ activeSupport F σ₁,
      m x ∈ activeSupport F σ₂ ∧ realStrat σ₂ (m x) = realStrat σ₁ x := fun x hx ↦
    ⟨Function.invFunOn_mem (hsurj₂ (hmem_R₁ x hx)),
      Function.invFunOn_eq (hsurj₂ (hmem_R₁ x hx))⟩
  have h2 : ∀ x ∈ activeSupport F σ₁, m_inv (m x) = x := by
    intro x hx
    obtain ⟨_, hmx_eq⟩ := h1 x hx
    change Function.invFunOn (realStrat σ₁) (activeSupport F σ₁) (realStrat σ₂ (m x)) = x
    rw [hmx_eq]
    exact hinj₁ (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  have hmx₁ : m (zeroTop F σ₁) = zeroTop F σ₂ := by
    obtain ⟨hm_mem, hm_eq⟩ := h1 (zeroTop F σ₁) ⟨hz₁.1, le_rfl⟩
    rw [hz₁.2, ← hz₂.2] at hm_eq
    exact hinj₂ hm_mem ⟨hz₂.1, le_rfl⟩ hm_eq
  have hstrict : StrictMonoOn m (activeSupport F σ₁) := by
    intro x hx y hy hxy
    obtain ⟨hmx_mem, hmx_eq⟩ := h1 x hx
    obtain ⟨hmy_mem, hmy_eq⟩ := h1 y hy
    have hlt := strictMonoOn_realStrat_activeSupport hc heq hx hy hxy
    rw [← hmx_eq, ← hmy_eq] at hlt
    by_contra! hge
    linarith [(strictMonoOn_realStrat_activeSupport hc heq_symm).monotoneOn hmy_mem hmx_mem hge]
  have hsurj₁ : SurjOn (realStrat σ₁) (activeSupport F σ₁) R := by
    intro b hb
    rcases hb.1.eq_or_lt with rfl | hb_pos
    · exact ⟨zeroTop F σ₁, ⟨hz₁.1, le_rfl⟩, hz₁.2⟩
    · obtain ⟨w, hw_half, hbw⟩ := exists_mem_halfOpenSupport_realStrat_gt hc heq hb.2
      have hz_le_w : zeroTop F σ₁ ≤ w := by
        by_contra! hlt
        have h0 := realStrat_eq_zero_of_le_zeroTop hc heq ⟨hw_half.1, hlt.le⟩
        linarith
      have hcont : ContinuousOn (realStrat σ₁) (Icc (zeroTop F σ₁) w) :=
        (continuousOn_realStrat hc heq).mono
          (Icc_subset_supportInterval F ⟨hz₁.1.1, hz₁.1.2.le⟩ ⟨hw_half.1, hw_half.2.le⟩)
      obtain ⟨x, hx, hbx⟩ := intermediate_value_Icc hz_le_w hcont
        ⟨hz₁.2 ▸ hb.1, hbw.le⟩
      exact ⟨x, ⟨⟨hz₁.1.1.trans hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hw_half.2⟩, hx.1⟩,
        hbx⟩
  have hmem_R₂ : ∀ z ∈ activeSupport F σ₂, realStrat σ₂ z ∈ R := by
    intro z hz
    refine ⟨realStrat_nonneg σ₂ z, ?_⟩
    rw [hsup_eq]
    exact ofReal_realStrat_lt_supStrat hc heq_symm hz.1
  have hcont : ContinuousOn m (activeSupport F σ₁) := by
    intro x hx
    obtain ⟨X, hX_int, hxX⟩ := exists_gt_mem_interiorInterval F hx.1
    have hX_act : X ∈ activeSupport F σ₁ := ⟨⟨hX_int.1.le, hX_int.2⟩, hx.2.trans hxX.le⟩
    have hsub_act : Icc (zeroTop F σ₁) X ⊆ activeSupport F σ₁ := fun w hw ↦
      ⟨⟨hz₁.1.1.trans hw.1, (ENNReal.ofReal_le_ofReal hw.2).trans_lt hX_int.2⟩, hw.1⟩
    have hcont_Icc : ContinuousOn m (Icc (zeroTop F σ₁) X) := by
      refine continuousOn_of_monotoneOn_of_dense_Ioc hX_act.2 (hstrict.monotoneOn.mono hsub_act)
        fun z₁ z₂ hz₁_le hz₁₂ hz₂_le ↦ ?_
      rw [hmx₁] at hz₁_le
      obtain ⟨hmX_mem, hmX_eq⟩ := h1 X hX_act
      have hz₂_act : z₂ ∈ activeSupport F σ₂ :=
        ⟨⟨hz₂.1.1.trans (hz₁_le.trans hz₁₂.le),
          (ENNReal.ofReal_le_ofReal hz₂_le).trans_lt hmX_mem.1.2⟩, hz₁_le.trans hz₁₂.le⟩
      have hx_act : m_inv z₂ ∈ activeSupport F σ₁ :=
        Function.invFunOn_mem (hsurj₁ (hmem_R₂ z₂ hz₂_act))
      have htx_eq : realStrat σ₁ (m_inv z₂) = realStrat σ₂ z₂ :=
        Function.invFunOn_eq (hsurj₁ (hmem_R₂ z₂ hz₂_act))
      obtain ⟨hm_mem, hm_eq⟩ := h1 (m_inv z₂) hx_act
      have hmz₂ : m (m_inv z₂) = z₂ := hinj₂ hm_mem hz₂_act (hm_eq.trans htx_eq)
      have hx_le_X : m_inv z₂ ≤ X := by
        by_contra! hgt
        have := hstrict hX_act hx_act hgt
        linarith
      exact ⟨z₂, ⟨m_inv z₂, ⟨hx_act.2, hx_le_X⟩, hmz₂⟩, ⟨hz₁₂, le_rfl⟩⟩
    refine (hcont_Icc x ⟨hx.2, hxX.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio X, isOpen_Iio, hxX, fun y hy ↦ ⟨hy.2.2, hy.1.le⟩⟩
  exact ⟨h1, h2, hmx₁, hstrict, hcont⟩

private lemma interimPayoff_at_opponent_type {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) (θ : ℝ) {z : ℝ}
    (hz : z ∈ F.halfOpenSupport) (hz_gt : zeroTop F σ₂ < z) :
    perturbedInterimPayoff expTech F c θ (σ₂ z) σ₂ =
      Real.exp (-realStrat σ₂ z) * (1 - c * F.cdfFn z) +
        (1 + θ) * c * ∫ y in F.θMin..z, Real.exp (-realStrat σ₂ y) * F.f y := by
  have heq_symm := isPerturbedEquilibrium_symm heq
  have hz_supp : z ∈ F.supportInterval := ⟨hz.1, hz.2.le⟩
  let s₂ : ℝ → ℝ := fun y ↦ Real.exp (-realStrat σ₂ y)
  have hsurv : ∀ y ∈ F.supportInterval, expTech.extSurvivalFn (σ₂ y) = s₂ y := by
    intro y hy
    rw [← ofReal_realStrat hc heq_symm hy, expTech_extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (realStrat_nonneg σ₂ y)]
  have hs_cont : ContinuousOn s₂ F.supportInterval :=
    Real.continuous_exp.comp_continuousOn (continuousOn_realStrat hc heq_symm).neg
  have hs_bdd : ∀ y ∈ F.interiorInterval, 0 ≤ s₂ y ∧ s₂ y ≤ 1 :=
    fun y _ ↦ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (realStrat_nonneg σ₂ y))⟩
  have h_lt : ∀ y ∈ Ioo F.θMin z, σ₂ y < σ₂ z := by
    intro y hy
    have hy_supp : y ∈ F.supportInterval :=
      ⟨hy.1.le, (ENNReal.ofReal_le_ofReal hy.2.le).trans hz.2.le⟩
    have hlt_r : realStrat σ₂ y < realStrat σ₂ z := by
      rcases le_or_gt y (zeroTop F σ₂) with hyle | hygt
      · rw [realStrat_eq_zero_of_le_zeroTop hc heq_symm ⟨hy.1.le, hyle⟩]
        exact realStrat_pos_of_gt_zeroTop hc heq_symm hz_supp hz_gt
      · exact strictMonoOn_realStrat_activeSupport hc heq_symm
          ⟨⟨hy.1.le, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
            (F.θMin_nonneg.trans hy.1.le)).mpr hy.2 |>.trans hz.2⟩, hygt.le⟩
          ⟨hz, hz_gt.le⟩ hy.2
    rw [← ofReal_realStrat hc heq_symm hy_supp, ← ofReal_realStrat hc heq_symm hz_supp]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (realStrat_nonneg σ₂ y)).mpr hlt_r
  have h_gt : ∀ y ∈ F.interiorInterval, z < y → σ₂ z < σ₂ y := by
    intro y hy hzy
    have hy_supp : y ∈ F.supportInterval := ⟨hy.1.le, hy.2.le⟩
    have hlt_r := strictMono_of_pos_realStrat hc heq_symm hz_supp hy_supp
      (realStrat_pos_of_gt_zeroTop hc heq_symm hz_supp hz_gt) hzy
    rw [← ofReal_realStrat hc heq_symm hz_supp, ← ofReal_realStrat hc heq_symm hy_supp]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (realStrat_nonneg σ₂ z)).mpr hlt_r
  have hsplit := integral_split_at_cutoff F θ hz_supp hs_cont hs_bdd h_lt h_gt hsurv
  unfold perturbedInterimPayoff
  rw [hsplit, actionPayoff_top_right, hsurv z hz_supp]
  dsimp [s₂]
  ring

private lemma hasDerivAt_realStrat {F : RegularValueDist}
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {z : ℝ}
    (hz_int : z ∈ F.interiorInterval) (hz_gt : zeroTop F σ₂ < z) :
    HasDerivAt (realStrat σ₂)
      (matchFn F σ₂ σ₁ z * c * F.f z / (1 - c * F.cdfFn z)) z := by
  have heq_symm := isPerturbedEquilibrium_symm heq
  have hz₂ := zeroTop_mem_and_eq_zero hc heq_symm
  have hm_symm := matchFn_props hc heq_symm
  have hmin := θMin_mem_supportInterval F
  have hz_mem : z ∈ F.supportInterval := ⟨hz_int.1.le, hz_int.2.le⟩
  let s₂ : ℝ → ℝ := fun w ↦ Real.exp (-realStrat σ₂ w)
  let ψ₂ : ℝ → ℝ := fun w ↦ s₂ w * (1 - c * F.cdfFn w)
  let H₂ : ℝ → ℝ := fun w ↦ c * ∫ y in F.θMin..w, s₂ y * F.f y
  let m_inv := matchFn F σ₂ σ₁
  let θ := m_inv z
  have hs₂_cont : ContinuousOn s₂ F.supportInterval :=
    Real.continuous_exp.comp_continuousOn (continuousOn_realStrat hc heq_symm).neg
  have hopen := F.isOpen_interiorInterval
  have hopen_gt : IsOpen {w : ℝ | w ∈ F.interiorInterval ∧ zeroTop F σ₂ < w} :=
    hopen.inter (isOpen_Ioi (a := zeroTop F σ₂))
  have hd_H₂ : HasDerivAt H₂ (c * (s₂ z * F.f z)) z := by
    have hcont_int : ContinuousOn (fun y ↦ s₂ y * F.f y) F.interiorInterval :=
      (hs₂_cont.mono fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩).mul F.f_continuousOn
    exact (intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_mul_f_of_continuousOn F hmin hz_mem
        (hs₂_cont.mono (uIcc_subset_supportInterval F hmin hz_mem)))
      (hcont_int.stronglyMeasurableAtFilter hopen z hz_int)
      (hcont_int.continuousAt (hopen.mem_nhds hz_int))).const_mul c
  let g : ℝ → ℝ := fun w ↦ ψ₂ w + (1 + θ) * H₂ w
  have hd_g : HasDerivAt g 0 z := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let L := c * (s₂ z * F.f z)
    have hmaps : Tendsto (fun h : ℝ ↦ z + h) (𝓝 0) (𝓝 z) := by
      have hc_add : Continuous (fun h : ℝ ↦ z + h) := continuous_const.add continuous_id
      simpa using hc_add.tendsto 0
    have h_in_open : ∀ᶠ h in 𝓝 0, z + h ∈ F.interiorInterval ∧ zeroTop F σ₂ < z + h :=
      hmaps (hopen_gt.mem_nhds ⟨hz_int, hz_gt⟩)
    have hH₂_lip : ∀ᶠ h in 𝓝 0, |H₂ (z + h) - H₂ z| ≤ (|L| + 1) * |h| := by
      have ho := Asymptotics.isLittleO_iff.mp
        (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_H₂) one_pos
      filter_upwards [ho] with h hh
      simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hh
      have htri : |H₂ (z + h) - H₂ z| - |h * L| ≤ |H₂ (z + h) - H₂ z - h * L| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, mul_comm |h| |L|] at htri
      linarith
    have hm_contAt : ContinuousAt m_inv z := by
      refine hm_symm.2.2.2.2.continuousAt ?_
      exact Filter.mem_of_superset (hopen_gt.mem_nhds ⟨hz_int, hz_gt⟩)
        fun w hw ↦ ⟨⟨hw.1.1.le, hw.1.2⟩, hw.2.le⟩
    have hm_tend : Tendsto (fun h ↦ m_inv (z + h) - m_inv z) (𝓝 0) (𝓝 0) := by
      simpa using (hm_contAt.tendsto.comp hmaps).sub_const (m_inv z)
    have hm_small : ∀ᶠ h in 𝓝 0, |m_inv (z + h) - m_inv z| < ε / (|L| + 1) := by
      have htol : 0 < ε / (|L| + 1) := div_pos hε (by positivity)
      filter_upwards [hm_tend (Metric.ball_mem_nhds 0 htol)] with h hh
      simpa [Real.dist_eq] using hh
    filter_upwards [h_in_open, hH₂_lip, hm_small] with h hzh hlip hms
    let w := z + h
    have hw_act : w ∈ activeSupport F σ₂ := ⟨⟨hzh.1.1.le, hzh.1.2⟩, hzh.2.le⟩
    have hz_act : z ∈ activeSupport F σ₂ := ⟨⟨hz_int.1.le, hz_int.2⟩, hz_gt.le⟩
    obtain ⟨hθ_act, hθ_eq⟩ := hm_symm.1 z hz_act
    obtain ⟨hθw_act, hθw_eq⟩ := hm_symm.1 w hw_act
    have hθ_mem : θ ∈ F.supportInterval := ⟨hθ_act.1.1, hθ_act.1.2.le⟩
    have hθw_mem : m_inv w ∈ F.supportInterval := ⟨hθw_act.1.1, hθw_act.1.2.le⟩
    have hw_mem : w ∈ F.supportInterval := ⟨hzh.1.1.le, hzh.1.2.le⟩
    have hσ₁_θ : σ₁ θ = σ₂ z := by
      rw [← ofReal_realStrat hc heq hθ_mem, ← ofReal_realStrat hc heq_symm hz_mem, hθ_eq]
    have hσ₁_θw : σ₁ (m_inv w) = σ₂ w := by
      rw [← ofReal_realStrat hc heq hθw_mem, ← ofReal_realStrat hc heq_symm hw_mem, hθw_eq]
    have hbr_z := heq.2.2.1 θ hθ_mem (σ₂ w)
    rw [hσ₁_θ, interimPayoff_at_opponent_type hc heq θ hw_act.1 hzh.2,
      interimPayoff_at_opponent_type hc heq θ hz_act.1 hz_gt] at hbr_z
    have hbr_w := heq.2.2.1 (m_inv w) hθw_mem (σ₂ z)
    rw [hσ₁_θw, interimPayoff_at_opponent_type hc heq (m_inv w) hz_act.1 hz_gt,
      interimPayoff_at_opponent_type hc heq (m_inv w) hw_act.1 hzh.2] at hbr_w
    have hg_upper : g w - g z ≤ 0 := by dsimp only [g, ψ₂, H₂, s₂, θ]; linarith
    have hg_lower : (m_inv z - m_inv w) * (H₂ w - H₂ z) ≤ g w - g z := by
      dsimp only [g, ψ₂, H₂, s₂, θ]; linarith
    have hg_abs : |g w - g z| ≤ |m_inv w - m_inv z| * |H₂ w - H₂ z| := by
      rw [← abs_neg (g w - g z), abs_of_nonneg (by linarith)]
      calc -(g w - g z)
        _ ≤ (m_inv w - m_inv z) * (H₂ w - H₂ z) := by linarith
        _ ≤ |(m_inv w - m_inv z) * (H₂ w - H₂ z)| := le_abs_self _
        _ = |m_inv w - m_inv z| * |H₂ w - H₂ z| := abs_mul _ _
    simp only [Real.norm_eq_abs, smul_eq_mul, mul_zero, sub_zero]
    calc |g (z + h) - g z|
      _ ≤ |m_inv (z + h) - m_inv z| * |H₂ (z + h) - H₂ z| := hg_abs
      _ ≤ (ε / (|L| + 1)) * ((|L| + 1) * |h|) :=
        mul_le_mul hms.le hlip (abs_nonneg _) (by positivity)
      _ = ε * |h| := by field_simp [show |L| + 1 ≠ 0 by positivity]
  have hd_ψ₂ : HasDerivAt ψ₂ (-(1 + θ) * (c * (s₂ z * F.f z))) z := by
    have h_eq : ψ₂ = fun w ↦ g w - (1 + θ) * H₂ w := by ext w; simp [g]
    rw [h_eq]
    exact (hd_g.sub (hd_H₂.const_mul (1 + θ))).congr_deriv (by ring)
  have hd_cdf : HasDerivAt (fun w ↦ 1 - c * F.cdfFn w) (-c * F.f z) z := by
    simpa [neg_mul] using ((F.hasDerivAt_cdfFn hz_int).const_mul c).const_sub 1
  have hden_ne : 1 - c * F.cdfFn z ≠ 0 := (one_sub_mul_cdfFn_pos F hc z).ne'
  have hd_s₂ : HasDerivAt s₂ (-(θ * c * F.f z / (1 - c * F.cdfFn z)) * s₂ z) z := by
    have hs₂_eq : s₂ = fun w ↦ ψ₂ w / (1 - c * F.cdfFn w) := by
      ext w; dsimp only [ψ₂]
      exact (mul_div_cancel_right₀ _ (one_sub_mul_cdfFn_pos F hc w).ne').symm
    rw [hs₂_eq]
    refine (hd_ψ₂.div hd_cdf hden_ne).congr_deriv ?_
    dsimp only [ψ₂]
    field_simp [hden_ne]
    ring
  have hs₂_ne : s₂ z ≠ 0 := (Real.exp_pos _).ne'
  have hd_log : HasDerivAt (fun w ↦ -Real.log (s₂ w))
      (θ * c * F.f z / (1 - c * F.cdfFn z)) z := by
    refine ((hd_s₂.log hs₂_ne).neg).congr_deriv ?_
    field_simp [hs₂_ne, hden_ne]
  have hlog_eq : (fun w ↦ -Real.log (s₂ w)) = realStrat σ₂ := by
    ext w; simp [s₂]
  rwa [hlog_eq] at hd_log

private lemma matchFn_le_id {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) {x₀ : ℝ}
    (hx₀ : x₀ ∈ activeSupport F σ₁) :
    matchFn F σ₁ σ₂ x₀ ≤ x₀ := by
  by_contra! hgt
  have heq_symm := isPerturbedEquilibrium_symm heq
  obtain ⟨hm_mem, hm_inv_left, _, hm_strict, hm_cont⟩ := matchFn_props hc heq
  obtain ⟨_, hm_right, _, hm_inv_strict, hm_inv_cont⟩ := matchFn_props hc heq_symm
  let m := matchFn F σ₁ σ₂
  let m_inv := matchFn F σ₂ σ₁
  have hx₀_supp : x₀ ∈ F.supportInterval := ⟨hx₀.1.1, hx₀.1.2.le⟩
  have hmx₀_act₂ : m x₀ ∈ activeSupport F σ₂ := (hm_mem x₀ hx₀).1
  have hmx₀_supp : m x₀ ∈ F.supportInterval := ⟨hmx₀_act₂.1.1, hmx₀_act₂.1.2.le⟩
  let f₁ : ℝ → ℝ := fun x ↦ m x * c * F.f x / (1 - c * F.cdfFn x)
  let f₂ : ℝ → ℝ := fun z ↦ m_inv z * c * F.f z / (1 - c * F.cdfFn z)
  have hf₁_int : ∀ b ∈ activeSupport F σ₁, x₀ ≤ b → IntervalIntegrable f₁ volume x₀ b := by
    intro b hb hxb
    have hb_supp : b ∈ F.supportInterval := ⟨hb.1.1, hb.1.2.le⟩
    have hcongr : f₁ = fun x ↦ (m x * c / (1 - c * F.cdfFn x)) * F.f x := by
      ext x; simp [f₁, mul_div_right_comm]
    rw [hcongr]
    refine intervalIntegrable_mul_f_of_continuousOn F hx₀_supp hb_supp ?_
    rw [uIcc_of_le hxb]
    have hsub : Icc x₀ b ⊆ activeSupport F σ₁ := fun w hw ↦
      ⟨⟨hx₀.1.1.trans hw.1, (ENNReal.ofReal_le_ofReal hw.2).trans_lt hb.1.2⟩,
        hx₀.2.trans hw.1⟩
    exact ((hm_cont.mono hsub).mul continuousOn_const).div
      (continuous_const.sub (continuous_const.mul F.continuous_cdfFn)).continuousOn
      fun x _ ↦ (one_sub_mul_cdfFn_pos F hc x).ne'
  have hf₂_int : ∀ d ∈ activeSupport F σ₂, m x₀ ≤ d →
      IntervalIntegrable f₂ volume (m x₀) d := by
    intro d hd hmd
    have hd_supp : d ∈ F.supportInterval := ⟨hd.1.1, hd.1.2.le⟩
    have hcongr : f₂ = fun z ↦ (m_inv z * c / (1 - c * F.cdfFn z)) * F.f z := by
      ext z; simp [f₂, mul_div_right_comm]
    rw [hcongr]
    refine intervalIntegrable_mul_f_of_continuousOn F hmx₀_supp hd_supp ?_
    rw [uIcc_of_le hmd]
    have hsub : Icc (m x₀) d ⊆ activeSupport F σ₂ := fun w hw ↦
      ⟨⟨hmx₀_act₂.1.1.trans hw.1, (ENNReal.ofReal_le_ofReal hw.2).trans_lt hd.1.2⟩,
        hmx₀_act₂.2.trans hw.1⟩
    exact ((hm_inv_cont.mono hsub).mul continuousOn_const).div
      (continuous_const.sub (continuous_const.mul F.continuous_cdfFn)).continuousOn
      fun z _ ↦ (one_sub_mul_cdfFn_pos F hc z).ne'
  have hgap_pos : 0 < ∫ z in x₀..m x₀, exposureIntegrand F c z :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_exposureIntegrand F hc hx₀_supp hmx₀_supp)
      (fun z hz ↦ exposureIntegrand_pos F hc
        (Ioo_subset_interiorInterval_of_mem F hx₀_supp hmx₀_supp hz))
      hgt
  by_cases hex_cross : ∃ x₁ ∈ activeSupport F σ₁, x₀ ≤ x₁ ∧ m x₁ ≤ x₁
  · obtain ⟨x₁, hx₁_act, hx₀_x₁, hmx₁_le⟩ := hex_cross
    have hsub_act : Icc x₀ x₁ ⊆ activeSupport F σ₁ := fun w hw ↦
      ⟨⟨hx₀.1.1.trans hw.1, (ENNReal.ofReal_le_ofReal hw.2).trans_lt hx₁_act.1.2⟩,
        hx₀.2.trans hw.1⟩
    let K := {x ∈ Icc x₀ x₁ | m x ≤ x}
    have hK_nonempty : K.Nonempty := ⟨x₁, ⟨hx₀_x₁, le_rfl⟩, hmx₁_le⟩
    have hK_bdd : BddBelow K := ⟨x₀, fun x hx ↦ hx.1.1⟩
    have hK_closed : IsClosed K := by
      have hsub : ContinuousOn (fun x ↦ m x - x) (Icc x₀ x₁) :=
        (hm_cont.mono hsub_act).sub continuousOn_id
      have heq_K : K = {x ∈ Icc x₀ x₁ | m x - x ≤ 0} := by ext x; simp [K]
      rw [heq_K]
      exact hsub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let x_star := sInf K
    have hx_star_K : x_star ∈ K := hK_closed.csInf_mem hK_nonempty hK_bdd
    have hx_star_act : x_star ∈ activeSupport F σ₁ := hsub_act hx_star_K.1
    have hx_star_supp : x_star ∈ F.supportInterval := ⟨hx_star_act.1.1, hx_star_act.1.2.le⟩
    have hx₀_lt_star : x₀ < x_star :=
      lt_of_le_of_ne hx_star_K.1.1 fun h_eq ↦ not_le.mpr hgt (h_eq ▸ hx_star_K.2)
    have hlt_on_Ico : ∀ x ∈ Ico x₀ x_star, x < m x := by
      intro x hx
      by_contra! hle
      exact not_lt.mpr (csInf_le hK_bdd ⟨⟨hx.1, le_trans hx.2.le hx_star_K.1.2⟩, hle⟩) hx.2
    have hm_x_star : m x_star = x_star := by
      refine le_antisymm hx_star_K.2 ?_
      by_contra! hlt
      have hcont_sub : ContinuousWithinAt (fun x ↦ x - m x) (Icc x₀ x₁) x_star :=
        continuousWithinAt_id.sub ((hm_cont.mono hsub_act) x_star hx_star_K.1)
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp hcont_sub
        ((x_star - m x_star) / 2) (by linarith)
      let x' := max x₀ (x_star - r / 2)
      have hx'_Ico : x' ∈ Ico x₀ x_star :=
        ⟨le_max_left _ _, max_lt hx₀_lt_star (by linarith)⟩
      have hx'_Icc : x' ∈ Icc x₀ x₁ := ⟨hx'_Ico.1, le_trans hx'_Ico.2.le hx_star_K.1.2⟩
      have hx'_dist : dist x' x_star < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx'_Ico.2)]
        have : x_star - r / 2 ≤ x' := le_max_right _ _
        linarith
      have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hr hx'_Icc hx'_dist)
      linarith [hlt_on_Ico x' hx'_Ico]
    have hmx₀_lt_star : m x₀ < x_star := by
      rw [← hm_x_star]
      exact hm_strict hx₀ hx_star_act hx₀_lt_star
    have hx_star_act₂ : x_star ∈ activeSupport F σ₂ := hm_x_star ▸ (hm_mem x_star hx_star_act).1
    have hftc₁ : ∫ x in x₀..x_star, f₁ x = realStrat σ₁ x_star - realStrat σ₁ x₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀_lt_star.le
        ((continuousOn_realStrat hc heq).mono (Icc_subset_supportInterval F hx₀_supp hx_star_supp))
        (fun x hx ↦ hasDerivAt_realStrat hc heq_symm
          (Ioo_subset_interiorInterval_of_mem F hx₀_supp hx_star_supp hx)
          (lt_of_le_of_lt hx₀.2 hx.1))
        (hf₁_int x_star hx_star_act hx₀_lt_star.le)
    have hftc₂ : ∫ z in m x₀..x_star, f₂ z = realStrat σ₂ x_star - realStrat σ₂ (m x₀) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmx₀_lt_star.le
        ((continuousOn_realStrat hc heq_symm).mono
          (Icc_subset_supportInterval F hmx₀_supp hx_star_supp))
        (fun z hz ↦ hasDerivAt_realStrat hc heq
          (Ioo_subset_interiorInterval_of_mem F hmx₀_supp hx_star_supp hz)
          (lt_of_le_of_lt hmx₀_act₂.2 hz.1))
        (hf₂_int x_star hx_star_act₂ hmx₀_lt_star.le)
    have hle₁ : ∫ x in x₀..x_star, exposureIntegrand F c x ≤ ∫ x in x₀..x_star, f₁ x := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hx₀_lt_star.le
        (intervalIntegrable_exposureIntegrand F hc hx₀_supp hx_star_supp)
        (hf₁_int x_star hx_star_act hx₀_lt_star.le) fun x hx ↦ ?_
      have hx_in := Ioo_subset_interiorInterval_of_mem F hx₀_supp hx_star_supp hx
      have hxm : x ≤ m x := (hlt_on_Ico x ⟨hx.1.le, hx.2⟩).le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxm hc.1.le)
          (F.f_pos x hx_in.1 hx_in.2).le) (one_sub_mul_cdfFn_pos F hc x).le
    have hle₂ : ∫ z in m x₀..x_star, f₂ z ≤ ∫ z in m x₀..x_star, exposureIntegrand F c z := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hmx₀_lt_star.le
        (hf₂_int x_star hx_star_act₂ hmx₀_lt_star.le)
        (intervalIntegrable_exposureIntegrand F hc hmx₀_supp hx_star_supp) fun z hz ↦ ?_
      have hz_in := Ioo_subset_interiorInterval_of_mem F hmx₀_supp hx_star_supp hz
      have hz_act₂ : z ∈ activeSupport F σ₂ :=
        ⟨⟨hmx₀_act₂.1.1.trans hz.1.le,
          (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hx_star_act₂.1.2⟩,
          hmx₀_act₂.2.trans hz.1.le⟩
      have hw_gt : x₀ < m_inv z := by
        rw [← hm_inv_left x₀ hx₀]
        exact hm_inv_strict hmx₀_act₂ hz_act₂ hz.1
      have hw_lt : m_inv z < x_star := by
        have hm_inv_star : m_inv x_star = x_star := by
          have h_inv : m_inv (m x_star) = x_star := hm_inv_left x_star hx_star_act
          rwa [hm_x_star] at h_inv
        rw [← hm_inv_star]
        exact hm_inv_strict hz_act₂ hx_star_act₂ hz.2
      have hw_le : m_inv z ≤ z :=
        (hlt_on_Ico (m_inv z) ⟨hw_gt.le, hw_lt⟩).le.trans_eq (hm_right z hz_act₂)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_le hc.1.le)
          (F.f_pos z hz_in.1 hz_in.2).le) (one_sub_mul_cdfFn_pos F hc z).le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exposureIntegrand F hc hx₀_supp hmx₀_supp)
      (intervalIntegrable_exposureIntegrand F hc hmx₀_supp hx_star_supp)
    have h_eq₀ : realStrat σ₂ (m x₀) = realStrat σ₁ x₀ := (hm_mem x₀ hx₀).2
    have h_eq_star : realStrat σ₂ x_star = realStrat σ₁ x_star := by
      have h : realStrat σ₂ (m x_star) = realStrat σ₁ x_star := (hm_mem x_star hx_star_act).2
      rwa [hm_x_star] at h
    linarith
  · -- Tail-bound contradiction when `w < m w` for all `w ∈ activeSupport F σ₁` with `x₀ ≤ w`
    push Not at hex_cross
    have hcdf_mx₀_lt : F.cdfFn (m x₀) < 1 := F.cdfFn_lt_one hmx₀_act₂.1.2
    have hcdf_mx₀_nn : 0 ≤ F.cdfFn (m x₀) := ProbabilityTheory.cdf_nonneg F.μ (m x₀)
    let δ := ∫ z in x₀..m x₀, exposureIntegrand F c z
    have htail_ev : ∀ᶠ u in 𝓝[<] (1 : ℝ),
        perturbedMaxExposure F c - perturbedPlannedExposure F c (F.quantileFn u) < δ := by
      have ht := (tendsto_const_nhds (x := perturbedMaxExposure F c)).sub
        (tendsto_perturbedPlannedExposure_quantileFn F hc)
      rw [sub_self] at ht
      exact (tendsto_order.mp ht).2 δ hgap_pos
    obtain ⟨u, hu_tail, hu_Ioo⟩ := (htail_ev.and (Ioo_mem_nhdsLT hcdf_mx₀_lt)).exists
    let x := F.quantileFn u
    have hx_int : x ∈ F.interiorInterval :=
      F.quantileFn_mem_interiorInterval ⟨lt_of_le_of_lt hcdf_mx₀_nn hu_Ioo.1, hu_Ioo.2⟩
    have hmx₀_lt_x : m x₀ < x := by
      have h := F.strictMonoOn_quantileFn ⟨hcdf_mx₀_nn, hcdf_mx₀_lt⟩
        ⟨hcdf_mx₀_nn.trans hu_Ioo.1.le, hu_Ioo.2⟩ hu_Ioo.1
      rwa [F.quantileFn_cdfFn hmx₀_supp] at h
    have hx₀_lt_x : x₀ < x := lt_trans hgt hmx₀_lt_x
    have hx_act : x ∈ activeSupport F σ₁ :=
      ⟨⟨hx_int.1.le, hx_int.2⟩, hx₀.2.trans hx₀_lt_x.le⟩
    have hx_supp : x ∈ F.supportInterval := ⟨hx_int.1.le, hx_int.2.le⟩
    have hx_lt_mx : x < m x := hex_cross x hx_act hx₀_lt_x.le
    have hmx_act₂ : m x ∈ activeSupport F σ₂ := (hm_mem x hx_act).1
    have hmx_supp : m x ∈ F.supportInterval := ⟨hmx_act₂.1.1, hmx_act₂.1.2.le⟩
    have hmx₀_lt_mx : m x₀ < m x := lt_trans hmx₀_lt_x hx_lt_mx
    have hftc₁ : ∫ w in x₀..x, f₁ w = realStrat σ₁ x - realStrat σ₁ x₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀_lt_x.le
        ((continuousOn_realStrat hc heq).mono (Icc_subset_supportInterval F hx₀_supp hx_supp))
        (fun w hw ↦ hasDerivAt_realStrat hc heq_symm
          (Ioo_subset_interiorInterval_of_mem F hx₀_supp hx_supp hw)
          (lt_of_le_of_lt hx₀.2 hw.1))
        (hf₁_int x hx_act hx₀_lt_x.le)
    have hftc₂ : ∫ z in m x₀..m x, f₂ z = realStrat σ₂ (m x) - realStrat σ₂ (m x₀) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmx₀_lt_mx.le
        ((continuousOn_realStrat hc heq_symm).mono
          (Icc_subset_supportInterval F hmx₀_supp hmx_supp))
        (fun z hz ↦ hasDerivAt_realStrat hc heq
          (Ioo_subset_interiorInterval_of_mem F hmx₀_supp hmx_supp hz)
          (lt_of_le_of_lt hmx₀_act₂.2 hz.1))
        (hf₂_int (m x) hmx_act₂ hmx₀_lt_mx.le)
    have hle₁ : ∫ w in x₀..x, exposureIntegrand F c w ≤ ∫ w in x₀..x, f₁ w := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hx₀_lt_x.le
        (intervalIntegrable_exposureIntegrand F hc hx₀_supp hx_supp)
        (hf₁_int x hx_act hx₀_lt_x.le) fun w hw ↦ ?_
      have hw_in := Ioo_subset_interiorInterval_of_mem F hx₀_supp hx_supp hw
      have hw_act : w ∈ activeSupport F σ₁ :=
        ⟨⟨hw_in.1.le, hw_in.2⟩, hx₀.2.trans hw.1.le⟩
      have hwm : w ≤ m w := (hex_cross w hw_act hw.1.le).le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwm hc.1.le)
          (F.f_pos w hw_in.1 hw_in.2).le) (one_sub_mul_cdfFn_pos F hc w).le
    have hle₂ : ∫ z in m x₀..m x, f₂ z ≤ ∫ z in m x₀..m x, exposureIntegrand F c z := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hmx₀_lt_mx.le
        (hf₂_int (m x) hmx_act₂ hmx₀_lt_mx.le)
        (intervalIntegrable_exposureIntegrand F hc hmx₀_supp hmx_supp) fun z hz ↦ ?_
      have hz_in := Ioo_subset_interiorInterval_of_mem F hmx₀_supp hmx_supp hz
      have hz_act₂ : z ∈ activeSupport F σ₂ :=
        ⟨⟨hz_in.1.le, hz_in.2⟩, hmx₀_act₂.2.trans hz.1.le⟩
      have hw_gt : x₀ < m_inv z := by
        rw [← hm_inv_left x₀ hx₀]
        exact hm_inv_strict hmx₀_act₂ hz_act₂ hz.1
      have hw_act : m_inv z ∈ activeSupport F σ₁ := by
        have hm_inv_mx : m_inv (m x) = x := hm_inv_left x hx_act
        have hw_lt : m_inv z < x := hm_inv_mx ▸ hm_inv_strict hz_act₂ hmx_act₂ hz.2
        exact ⟨⟨hx₀.1.1.trans hw_gt.le, (ENNReal.ofReal_le_ofReal hw_lt.le).trans_lt hx_int.2⟩,
          hx₀.2.trans hw_gt.le⟩
      have hw_le : m_inv z ≤ z :=
        (hex_cross (m_inv z) hw_act hw_gt.le).le.trans_eq (hm_right z hz_act₂)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_le hc.1.le)
          (F.f_pos z hz_in.1 hz_in.2).le) (one_sub_mul_cdfFn_pos F hc z).le
    have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exposureIntegrand F hc hx₀_supp hmx₀_supp)
      (intervalIntegrable_exposureIntegrand F hc hmx₀_supp hx_supp)
    have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exposureIntegrand F hc hmx₀_supp hx_supp)
      (intervalIntegrable_exposureIntegrand F hc hx_supp hmx_supp)
    have htail_split := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exposureIntegrand F hc (θMin_mem_supportInterval F) hx_supp)
      (intervalIntegrable_exposureIntegrand F hc hx_supp hmx_supp)
    have hmx_le_max := perturbedPlannedExposure_le_max F hc hmx_supp
    have h_eq₀ : realStrat σ₂ (m x₀) = realStrat σ₁ x₀ := (hm_mem x₀ hx₀).2
    have h_eq_x : realStrat σ₂ (m x) = realStrat σ₁ x := (hm_mem x hx_act).2
    change perturbedPlannedExposure F c x + (∫ z in x..m x, exposureIntegrand F c z) =
      perturbedPlannedExposure F c (m x) at htail_split
    change perturbedMaxExposure F c - perturbedPlannedExposure F c x < δ at hu_tail
    change δ + (∫ z in m x₀..x, exposureIntegrand F c z) =
      ∫ z in x₀..x, exposureIntegrand F c z at hsplit₁
    linarith

private lemma eqOn_perturbedExtendedStrategy_expTech
    (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {σ₁ σ₂ : ℝ → ℝ≥0∞} (heq : IsPerturbedEquilibrium expTech F c σ₁ σ₂) :
    EqOn σ₁ (perturbedExtendedStrategy expTech F c) F.supportInterval ∧
      EqOn σ₂ (perturbedExtendedStrategy expTech F c) F.supportInterval := by
  have h_one : ∀ {s₁ s₂ : ℝ → ℝ≥0∞}, IsPerturbedEquilibrium expTech F c s₁ s₂ →
      EqOn s₁ (perturbedExtendedStrategy expTech F c) F.supportInterval := by
    intro s₁ s₂ hs
    have hs_symm := isPerturbedEquilibrium_symm hs
    obtain ⟨hm_mem, hm_inv_left, hmx₁, _, _⟩ := matchFn_props hc hs
    have hm_eq : ∀ x ∈ activeSupport F s₁, matchFn F s₁ s₂ x = x := by
      intro x hx
      have hle₁ : matchFn F s₁ s₂ x ≤ x := matchFn_le_id hc hs hx
      have hle₂ : matchFn F s₂ s₁ (matchFn F s₁ s₂ x) ≤ matchFn F s₁ s₂ x :=
        matchFn_le_id hc hs_symm (hm_mem x hx).1
      rw [hm_inv_left x hx] at hle₂
      exact le_antisymm hle₁ hle₂
    have hz₁ := zeroTop_mem_and_eq_zero hc hs
    have hz₁_min : zeroTop F s₁ = F.θMin := by
      have h_eq₁₂ : zeroTop F s₂ = zeroTop F s₁ := by
        rw [← hmx₁]
        exact hm_eq (zeroTop F s₁) ⟨hz₁.1, le_rfl⟩
      rcases zeroTop_eq_θMin_or hc hs with h1 | h2
      · exact h1
      · exact h_eq₁₂.symm.trans h2
    have hhalf_eq : ∀ x ∈ F.halfOpenSupport,
        realStrat s₁ x = perturbedPlannedExposure F c x := by
      intro x hx
      have hx_supp : x ∈ F.supportInterval := ⟨hx.1, hx.2.le⟩
      have hftc : ∫ w in F.θMin..x, exposureIntegrand F c w =
          realStrat s₁ x - realStrat s₁ F.θMin := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          ((continuousOn_realStrat hc hs).mono
            (Icc_subset_supportInterval F (θMin_mem_supportInterval F) hx_supp))
          (fun w hw ↦ ?_)
          (intervalIntegrable_exposureIntegrand F hc (θMin_mem_supportInterval F) hx_supp)
        have hw_int := Ioo_subset_interiorInterval_of_mem F (θMin_mem_supportInterval F) hx_supp hw
        have hw_gt : zeroTop F s₁ < w := hz₁_min.symm ▸ hw.1
        have hd := hasDerivAt_realStrat hc hs_symm hw_int hw_gt
        rw [hm_eq w ⟨⟨hw_int.1.le, hw_int.2⟩, hw_gt.le⟩] at hd
        exact hd
      rw [realStrat_θMin_eq_zero hc hs, sub_zero] at hftc
      exact hftc.symm
    have hsupp_eq : ∀ x ∈ F.supportInterval,
        realStrat s₁ x = perturbedPlannedExposure F c x := by
      intro x hx
      rcases hx.2.lt_or_eq with hlt | heq_max
      · exact hhalf_eq x ⟨hx.1, hlt⟩
      · have hmin_lt_x : F.θMin < x := by
          rcases hx.1.eq_or_lt with rfl | hgt
          · exfalso; exact F.θMin_lt_θMax.ne heq_max
          · exact hgt
        have hne_bot : (𝓝[<] x).NeBot := nhdsLT_neBot x
        have ht₁ : Tendsto (realStrat s₁) (𝓝[<] x) (𝓝 (realStrat s₁ x)) := by
          refine ((continuousOn_realStrat hc hs x hx).mono_of_mem_nhdsWithin ?_).tendsto
          filter_upwards [Ioo_mem_nhdsLT hmin_lt_x] with w hw
          exact ⟨hw.1.le, (ENNReal.ofReal_le_ofReal hw.2.le).trans hx.2⟩
        have ht₂ : Tendsto (perturbedPlannedExposure F c) (𝓝[<] x)
            (𝓝 (perturbedPlannedExposure F c x)) := by
          refine ((continuousOn_perturbedPlannedExposure F hc x hx).mono_of_mem_nhdsWithin
            ?_).tendsto
          filter_upwards [Ioo_mem_nhdsLT hmin_lt_x] with w hw
          exact ⟨hw.1.le, (ENNReal.ofReal_le_ofReal hw.2.le).trans hx.2⟩
        have hev : realStrat s₁ =ᶠ[𝓝[<] x] perturbedPlannedExposure F c := by
          filter_upwards [Ioo_mem_nhdsLT hmin_lt_x] with w hw
          exact hhalf_eq w ⟨hw.1.le,
            ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (F.θMin_nonneg.trans hw.1.le)).mpr
              hw.2).trans_eq heq_max⟩
        exact tendsto_nhds_unique ht₁ (ht₂.congr' hev.symm)
    intro x hx
    rw [← ofReal_realStrat hc hs hx, hsupp_eq x hx,
      expTech_perturbedExtendedStrategy_of_mem F hc hx]
  exact ⟨h_one heq, h_one (isPerturbedEquilibrium_symm heq)⟩

/-- Uniqueness: every equilibrium $(\sigma_1, \sigma_2)$ of the $c$-wild-type-perturbed game agrees
pointwise on `F.supportInterval` with `perturbedExtendedStrategy G F c`. -/
theorem eqOn_perturbedExtendedStrategy_of_isPerturbedEquilibrium
    (G : EscalationTech) (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {σ₁ σ₂ : ℝ → ℝ≥0∞} (heq : IsPerturbedEquilibrium G F c σ₁ σ₂) :
    EqOn σ₁ (perturbedExtendedStrategy G F c) F.supportInterval ∧
      EqOn σ₂ (perturbedExtendedStrategy G F c) F.supportInterval := by
  let β₁ := G.toHazardAction ∘ σ₁
  let β₂ := G.toHazardAction ∘ σ₂
  have heq_exp : IsPerturbedEquilibrium expTech F c β₁ β₂ := by
    refine ⟨G.measurable_toHazardAction.comp heq.1,
      G.measurable_toHazardAction.comp heq.2.1, ?_, ?_⟩
    · intro θ hθ b
      have hbr := heq.2.2.1 θ hθ (G.fromHazardAction b)
      rw [perturbedInterimPayoff_eq_expTech G, perturbedInterimPayoff_eq_expTech G,
        G.toHazardAction_fromHazardAction] at hbr
      exact hbr
    · intro θ hθ b
      have hbr := heq.2.2.2 θ hθ (G.fromHazardAction b)
      rw [perturbedInterimPayoff_eq_expTech G, perturbedInterimPayoff_eq_expTech G,
        G.toHazardAction_fromHazardAction] at hbr
      exact hbr
  obtain ⟨hβ₁, hβ₂⟩ := eqOn_perturbedExtendedStrategy_expTech F hc heq_exp
  have hrec : ∀ {s : ℝ → ℝ≥0∞},
      EqOn (G.toHazardAction ∘ s) (perturbedExtendedStrategy expTech F c) F.supportInterval →
      EqOn s (perturbedExtendedStrategy G F c) F.supportInterval := by
    intro s hs x hx
    have hbx := hs hx
    have hlt_tMax : s x < G.tMax := by
      by_contra hge
      rw [not_lt] at hge
      have htop : G.toHazardAction (s x) = ⊤ := by
        simp [EscalationTech.toHazardAction, not_lt.mpr hge]
      rw [Function.comp_apply, htop, expTech_perturbedExtendedStrategy_of_mem F hc hx] at hbx
      exact ENNReal.top_ne_ofReal hbx
    calc s x
      _ = G.fromHazardAction (G.toHazardAction (s x)) :=
          (G.fromHazardAction_toHazardAction hlt_tMax.le).symm
      _ = G.fromHazardAction (perturbedExtendedStrategy expTech F c x) :=
          congrArg G.fromHazardAction hbx
      _ = perturbedExtendedStrategy G F c x :=
          (perturbedExtendedStrategy_eq_fromHazardAction G F hc x).symm
  exact ⟨hrec hβ₁, hrec hβ₂⟩

end

end Escalation
