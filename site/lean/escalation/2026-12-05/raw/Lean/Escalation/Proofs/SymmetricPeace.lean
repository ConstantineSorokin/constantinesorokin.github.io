/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.MathEcon.ValueDistribution.TailIntegral
import Escalation.Proofs.SymmetricEquilibrium
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Information Accuracy, Planned Exposure, and Extremal Peace Bounds

Proves (`main.tex`, Section 2.3 & Appendix B; `online.tex`, Online Appendices OD & OE):
* **Inequality `(OD.1)`** (`propPlannedExposureOrdering`, `\eqref{mps-dcx}`);
* **Theorem 1(i)** (`thmInformationPeace`, `\ref{thm:info}` / `\ref{mps}`);
* **Proposition OE.1** (`corPeaceBounds`, `\ref{maxminsp}`).
-/

namespace Escalation

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### 1. Convex Antitone Test-Function Bounds -/

private theorem phi_deriv_and_lip_bounds {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ 1 Φ)
    (hΦdec : Antitone Φ) (hΦcx : ConvexOn ℝ univ Φ) :
    Differentiable ℝ Φ ∧
      Continuous (deriv Φ) ∧
      (∀ z : ℝ, 0 ≤ z → 0 ≤ -deriv Φ z ∧ -deriv Φ z ≤ -deriv Φ 0) ∧
      (∀ z₁ z₂ : ℝ, 0 ≤ z₁ → 0 ≤ z₂ → |Φ z₁ - Φ z₂| ≤ (-deriv Φ 0) * |z₁ - z₂|) ∧
      (∀ z : ℝ, 0 ≤ z → |Φ z| ≤ |Φ 0| + (-deriv Φ 0) * z) := by
  have hdiff : Differentiable ℝ Φ := hΦc.differentiable one_ne_zero
  have hdcont : Continuous (deriv Φ) := hΦc.continuous_deriv le_rfl
  have hdmono : Monotone (deriv Φ) :=
    monotoneOn_univ.mp (hΦcx.monotoneOn_deriv fun x _ ↦ hdiff x)
  have hdnonpos : ∀ z : ℝ, deriv Φ z ≤ 0 := fun _ ↦ hΦdec.deriv_nonpos
  have hdbdd : ∀ z : ℝ, 0 ≤ z → 0 ≤ -deriv Φ z ∧ -deriv Φ z ≤ -deriv Φ 0 :=
    fun z hz ↦ ⟨neg_nonneg.mpr (hdnonpos z), neg_le_neg (hdmono hz)⟩
  have hlip : ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → 0 ≤ z₂ →
      |Φ z₁ - Φ z₂| ≤ (-deriv Φ 0) * |z₁ - z₂| := by
    intro z₁ z₂ hz₁ hz₂
    have hftc : ∫ t in z₂..z₁, deriv Φ t = Φ z₁ - Φ z₂ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hdiff t).hasDerivAt) (hdcont.intervalIntegrable z₂ z₁)
    rw [← hftc, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (le_min hz₂ hz₁).trans (uIoc_subset_uIcc ht).1
    have hb := hdbdd t ht0
    rw [Real.norm_eq_abs, abs_of_nonpos (hdnonpos t)]
    exact hb.2
  have hlin : ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ |Φ 0| + (-deriv Φ 0) * z := by
    intro z hz
    have h1 := hlip z 0 hz le_rfl
    rw [sub_zero, abs_of_nonneg hz] at h1
    linarith [abs_sub_abs_le_abs_sub (Φ z) (Φ 0)]
  exact ⟨hdiff, hdcont, hdbdd, hlip, hlin⟩

/-! ### 2. Bounded Quantile-Exposure Helpers -/

private def peaceUnitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure peaceUnitMeasure :=
  ⟨by rw [peaceUnitMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private theorem intervalIntegrable_and_bound_div_one_sub {g : ℝ → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ v : ℝ, |g v| ≤ B) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun v ↦ g v / (1 - v)) volume 0 u ∧
      (1 - u) * |∫ v in (0 : ℝ)..u, g v / (1 - v)| ≤ B := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hmeas : Measurable (fun v ↦ g v / (1 - v)) :=
    hg.div (measurable_const.sub measurable_id)
  have hpt : ∀ v ∈ Icc (0 : ℝ) u, ‖g v / (1 - v)‖ ≤ B / (1 - u) := by
    intro v hv
    have h1v : 0 < 1 - v := by linarith [hv.2, hu.2]
    have h1le : 1 - u ≤ 1 - v := by linarith [hv.2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1v]
    exact (div_le_div_of_nonneg_right (hbdd v) h1v.le).trans
      (div_le_div_of_nonneg_left hB h1u h1le)
  have hint : IntervalIntegrable (fun v ↦ g v / (1 - v)) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
    refine (integrableOn_const (C := B / (1 - u))
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact hpt v ⟨hv.1.le, hv.2⟩
  refine ⟨hint, ?_⟩
  have hnorm : ‖∫ v in (0 : ℝ)..u, g v / (1 - v)‖ ≤ B / (1 - u) * |u - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_
    rw [uIoc_of_le hu.1] at hv
    exact hpt v ⟨hv.1.le, hv.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hnorm
  calc
    (1 - u) * |∫ v in (0 : ℝ)..u, g v / (1 - v)|
        ≤ (1 - u) * (B / (1 - u) * u) := mul_le_mul_of_nonneg_left hnorm h1u.le
    _ = B * u := by field_simp [h1u.ne']
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hu.2.le hB
    _ = B := mul_one B

private theorem quantileExposure_props_of_bdd {ν : ℝ → ℝ} (hν : Measurable ν) {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ v : ℝ, ν v ∈ Icc 0 M) :
    (∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ quantileExposure ν u) ∧
      MonotoneOn (quantileExposure ν) (Ico (0 : ℝ) 1) ∧
      ContinuousOn (quantileExposure ν) (Ico (0 : ℝ) 1) ∧
      (∀ u ∈ Ico (0 : ℝ) 1, (1 - u) * quantileExposure ν u ≤ M) := by
  have habs : ∀ v : ℝ, |ν v| ≤ M := fun v ↦ by
    rw [abs_of_nonneg (hbdd v).1]; exact (hbdd v).2
  have hnonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ quantileExposure ν u := by
    intro u hu
    rw [quantileExposure]
    refine intervalIntegral.integral_nonneg hu.1 fun v hv ↦ ?_
    exact div_nonneg (hbdd v).1 (by linarith [hv.2, hu.2])
  have hmono : MonotoneOn (quantileExposure ν) (Ico (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hle
    have hi₁ := (intervalIntegrable_and_bound_div_one_sub hν hM habs hu₁).1
    have hi₂ := (intervalIntegrable_and_bound_div_one_sub hν hM habs hu₂).1
    have hi₁₂ : IntervalIntegrable (fun v ↦ ν v / (1 - v)) volume u₁ u₂ :=
      hi₂.mono_set ((uIcc_subset_Icc ⟨hu₁.1, hle⟩ ⟨hu₁.1.trans hle, le_rfl⟩).trans
        (uIcc_of_le hu₂.1).symm.subset)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₁₂
    have hpos : 0 ≤ ∫ v in u₁..u₂, ν v / (1 - v) :=
      intervalIntegral.integral_nonneg hle fun v hv ↦
        div_nonneg (hbdd v).1 (by linarith [hv.2, hu₂.2])
    change quantileExposure ν u₁ ≤ quantileExposure ν u₂
    unfold quantileExposure
    linarith
  have hcont : ContinuousOn (quantileExposure ν) (Ico (0 : ℝ) 1) := by
    intro u hu
    let u₁ := (u + 1) / 2
    have hu_lt : u < u₁ := by dsimp [u₁]; linarith [hu.2]
    have hu₁ : u₁ ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [u₁]; linarith [hu.1, hu.2],
      by dsimp [u₁]; linarith [hu.2]⟩
    have hi₁ := (intervalIntegrable_and_bound_div_one_sub hν hM habs hu₁).1
    have hc₁ : ContinuousOn (quantileExposure ν) (uIcc 0 u₁) :=
      intervalIntegral.continuousOn_primitive_interval' hi₁ left_mem_uIcc
    rw [uIcc_of_le hu₁.1] at hc₁
    refine (hc₁ u ⟨hu.1, hu_lt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio u₁, isOpen_Iio, hu_lt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
  have hmul : ∀ u ∈ Ico (0 : ℝ) 1, (1 - u) * quantileExposure ν u ≤ M := by
    intro u hu
    have hb := (intervalIntegrable_and_bound_div_one_sub hν hM habs hu).2
    rwa [← quantileExposure, abs_of_nonneg (hnonneg u hu)] at hb
  exact ⟨hnonneg, hmono, hcont, hmul⟩

private theorem intervalIntegrable_div_one_sub_of_integrableOn {g : ℝ → ℝ} (hg : Measurable g)
    (hint : IntegrableOn g (Ioo (0 : ℝ) 1) volume) {a b : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun v ↦ g v / (1 - v)) volume a b := by
  have hmeas : Measurable (fun v ↦ g v / (1 - v)) :=
    hg.div (measurable_const.sub measurable_id)
  have haux : ∀ {x y : ℝ}, x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → x ≤ y →
      IntervalIntegrable (fun v ↦ g v / (1 - v)) volume x y := by
    intro x y hx hy hxy
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hxy]
    have hsub : Ioo x y ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hx.1 hy.2.le
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    refine (((hint.mono_set hsub).norm).const_mul (1 / (1 - y))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have h1v : 0 < 1 - v := by linarith [hv.2, hy.2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1v, ← Real.norm_eq_abs]
    calc
      ‖g v‖ / (1 - v) ≤ ‖g v‖ / (1 - y) :=
        div_le_div_of_nonneg_left (norm_nonneg _) h1y (by linarith [hv.2])
      _ = 1 / (1 - y) * ‖g v‖ := by ring
  rcases le_total a b with hab | hba
  · exact haux ha hb hab
  · exact (haux hb ha hba).symm

private theorem quantileExposure_props_of_integrableOn {ν : ℝ → ℝ} (hν : Measurable ν)
    (hnn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ ν v) (hint : IntegrableOn ν (Ioo (0 : ℝ) 1) volume) :
    (∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ quantileExposure ν u) ∧
      MonotoneOn (quantileExposure ν) (Ico (0 : ℝ) 1) ∧
      ContinuousOn (quantileExposure ν) (Ico (0 : ℝ) 1) ∧
      IntegrableOn (fun u ↦ (1 - u) * quantileExposure ν u) (Ioo (0 : ℝ) 1) volume := by
  have hnonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ quantileExposure ν u := by
    intro u hu
    rw [quantileExposure, intervalIntegral.integral_of_le hu.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun v hv ↦
      div_nonneg (hnn v ⟨hv.1, hv.2.trans_le hu.2.le⟩) (by linarith [hv.2, hu.2])
  have hmono : MonotoneOn (quantileExposure ν) (Ico (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hle
    have hi₁ :=
      intervalIntegrable_div_one_sub_of_integrableOn hν hint ⟨le_rfl, zero_lt_one⟩ hu₁
    have hi₁₂ := intervalIntegrable_div_one_sub_of_integrableOn hν hint hu₁ hu₂
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₁₂
    have hpos : 0 ≤ ∫ v in u₁..u₂, ν v / (1 - v) := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun v hv ↦
        div_nonneg (hnn v ⟨hu₁.1.trans_lt hv.1, hv.2.trans_le hu₂.2.le⟩)
          (by linarith [hv.2, hu₂.2])
    change quantileExposure ν u₁ ≤ quantileExposure ν u₂
    unfold quantileExposure
    linarith
  have hcont : ContinuousOn (quantileExposure ν) (Ico (0 : ℝ) 1) := by
    intro u hu
    let u₁ := (u + 1) / 2
    have hu_lt : u < u₁ := by dsimp [u₁]; linarith [hu.2]
    have hu₁ : u₁ ∈ Ico (0 : ℝ) 1 :=
      ⟨by dsimp [u₁]; linarith [hu.1, hu.2], by dsimp [u₁]; linarith [hu.2]⟩
    have hi₁ :=
      intervalIntegrable_div_one_sub_of_integrableOn hν hint ⟨le_rfl, zero_lt_one⟩ hu₁
    have hc₁ : ContinuousOn (quantileExposure ν) (uIcc 0 u₁) :=
      intervalIntegral.continuousOn_primitive_interval' hi₁ left_mem_uIcc
    rw [uIcc_of_le hu₁.1] at hc₁
    refine (hc₁ u ⟨hu.1, hu_lt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio u₁, isOpen_Iio, hu_lt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
  have hmul_int :
      IntegrableOn (fun u ↦ (1 - u) * quantileExposure ν u) (Ioo (0 : ℝ) 1) volume := by
    have hc_prod : ContinuousOn (fun u ↦ (1 - u) * quantileExposure ν u) (Ioo 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul (hcont.mono Ioo_subset_Ico_self)
    refine ⟨hc_prod.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 < p.1}.indicator
      (fun p ↦ ENNReal.ofReal ((1 - p.1) * (ν p.2 / (1 - p.2))))
    have hK_meas : Measurable K := by
      refine (ENNReal.measurable_ofReal.comp ?_).indicator
        (measurableSet_lt measurable_snd measurable_fst)
      exact (measurable_const.sub measurable_fst).mul
        ((hν.comp measurable_snd).div (measurable_const.sub measurable_snd))
    have hslice_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
        ‖(1 - u) * quantileExposure ν u‖ₑ = ∫⁻ v, K (u, v) ∂peaceUnitMeasure := by
      intro u hu
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
      have hnn_prod := mul_nonneg h1u (hnonneg u ⟨hu.1.le, hu.2⟩)
      have hint_u : IntegrableOn (fun v ↦ ν v / (1 - v)) (Ioo 0 u) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mp
          (intervalIntegrable_div_one_sub_of_integrableOn hν hint
            ⟨le_rfl, zero_lt_one⟩ ⟨hu.1.le, hu.2⟩)
      have hnn_int : 0 ≤ᵐ[volume.restrict (Ioo 0 u)]
          fun v ↦ (1 - u) * (ν v / (1 - v)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact mul_nonneg h1u
          (div_nonneg (hnn v ⟨hv.1, hv.2.trans hu.2⟩) (by linarith [hv.2, hu.2]))
      rw [Real.enorm_eq_ofReal hnn_prod, quantileExposure,
        intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hint_u.const_mul (1 - u)) hnn_int]
      have hsub : Iio u ∩ Ioo (0 : ℝ) 1 = Ioo 0 u := by
        ext v; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
      have hcongr : ∀ v ∈ Ioo (0 : ℝ) 1, K (u, v) =
          (Iio u).indicator (fun v ↦ ENNReal.ofReal ((1 - u) * (ν v / (1 - v)))) v := by
        intro v _
        by_cases hvu : v < u <;> simp [K, hvu]
      rw [peaceUnitMeasure, setLIntegral_congr_fun measurableSet_Ioo hcongr,
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hsub]
    have hae_eq : (fun u ↦ ‖(1 - u) * quantileExposure ν u‖ₑ) =ᵐ[peaceUnitMeasure]
        fun u ↦ ∫⁻ v, K (u, v) ∂peaceUnitMeasure := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hslice_eq u hu
    change (∫⁻ u, ‖(1 - u) * quantileExposure ν u‖ₑ ∂peaceUnitMeasure) < ⊤
    rw [lintegral_congr_ae hae_eq, ← lintegral_prod _ hK_meas.aemeasurable,
      lintegral_prod_symm _ hK_meas.aemeasurable]
    have hslice_v : (fun v ↦ ∫⁻ u, K (u, v) ∂peaceUnitMeasure) ≤ᵐ[peaceUnitMeasure]
        fun v ↦ ‖ν v‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hνv_nn : 0 ≤ ν v := hnn v hv
      have hpt : ∀ᵐ u ∂peaceUnitMeasure, K (u, v) ≤ ENNReal.ofReal (ν v) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
        by_cases hvu : v < u
        · simp only [K, mem_ofPred_eq, hvu, indicator_of_mem]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1v : 0 < 1 - v := sub_pos.mpr hv.2
          calc (1 - u) * (ν v / (1 - v))
            _ ≤ (1 - v) * (ν v / (1 - v)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hνv_nn h1v.le)
            _ = ν v := mul_div_cancel₀ _ h1v.ne'
        · simp [K, hvu]
      calc (∫⁻ u, K (u, v) ∂peaceUnitMeasure)
        _ ≤ ∫⁻ _, ENNReal.ofReal (ν v) ∂peaceUnitMeasure := lintegral_mono_ae hpt
        _ = ENNReal.ofReal (ν v) := by simp
        _ = ‖ν v‖ₑ := (Real.enorm_eq_ofReal hνv_nn).symm
    exact lt_of_le_of_lt (lintegral_mono_ae hslice_v) hint.2
  exact ⟨hnonneg, hmono, hcont, hmul_int⟩

/-! ### 3. Auxiliary Kernel $A_k$ and Double-Fubini Derivative Identity -/

private def clampedKernel (k : ℝ → ℝ) : ℝ → ℝ :=
  (Ico (0 : ℝ) 1).piecewise k (fun _ ↦ 0)

private def tailKernelInt (k : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u in v..1, (1 - u) * clampedKernel k u

private def auxKernelA (k : ℝ → ℝ) (v : ℝ) : ℝ :=
  if v < 1 then tailKernelInt k v / (1 - v) else 0

private def auxKernelADeriv (k : ℝ → ℝ) (v : ℝ) : ℝ :=
  -k v + tailKernelInt k v / (1 - v) ^ 2

private theorem auxKernelA_props {k : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hk_cont : ContinuousOn k (Ico (0 : ℝ) 1))
    (hk_anti : AntitoneOn k (Ico (0 : ℝ) 1))
    (hk_bdd : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ k u ∧ k u ≤ L) :
    ContinuousOn (auxKernelA k) (Icc (0 : ℝ) 1) ∧
      auxKernelA k 1 = 0 ∧
      ContinuousOn (auxKernelADeriv k) (Ioo (0 : ℝ) 1) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt (auxKernelA k) (auxKernelADeriv k v) v) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, auxKernelADeriv k v ≤ -(1 / 2) * k v ∧
        auxKernelADeriv k v ≤ 0 ∧ |auxKernelADeriv k v| ≤ L) := by
  let g : ℝ → ℝ := fun u ↦ (1 - u) * clampedKernel k u
  have hg_meas : Measurable g :=
    (measurable_const.sub measurable_id).mul
      (hk_cont.measurable_piecewise continuousOn_const measurableSet_Ico)
  have hg_bdd : ∀ u : ℝ, ‖g u‖ ≤ L := by
    intro u
    by_cases hu : u ∈ Ico (0 : ℝ) 1
    · simp only [g, clampedKernel, piecewise_eq_of_mem _ _ _ hu, Real.norm_eq_abs]
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
      rw [abs_of_nonneg (mul_nonneg h1u (hk_bdd u hu).1)]
      calc
        (1 - u) * k u ≤ 1 * L :=
          mul_le_mul (by linarith [hu.1]) (hk_bdd u hu).2 (hk_bdd u hu).1 zero_le_one
        _ = L := one_mul L
    · simp [g, clampedKernel, piecewise_eq_of_notMem _ _ _ hu, hL]
  have hg_iv : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := L)).mono_fun' hg_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall hg_bdd
  have hIk_eq : ∀ v : ℝ,
      tailKernelInt k v = (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..v, g u := by
    intro v
    have h := intervalIntegral.integral_add_adjacent_intervals (hg_iv 0 v) (hg_iv v 1)
    dsimp [tailKernelInt, g] at h ⊢
    linarith
  have hIk_cont : Continuous (tailKernelInt k) := by
    have hprim : Continuous (fun v ↦ ∫ u in (0 : ℝ)..v, g u) :=
      intervalIntegral.continuous_primitive hg_iv 0
    have hfun : tailKernelInt k = fun v ↦ (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..v, g u :=
      funext hIk_eq
    rw [hfun]
    exact continuous_const.sub hprim
  have hIk_bounds : ∀ v ∈ Ico (0 : ℝ) 1,
      0 ≤ tailKernelInt k v ∧ tailKernelInt k v ≤ k v * ((1 - v) ^ 2 / 2) := by
    intro v hv
    have h0 : 0 ≤ tailKernelInt k v := by
      refine intervalIntegral.integral_nonneg hv.2.le fun u hu ↦ ?_
      by_cases hu1 : u < 1
      · have hu_mem : u ∈ Ico (0 : ℝ) 1 := ⟨hv.1.trans hu.1, hu1⟩
        simp only [clampedKernel, piecewise_eq_of_mem _ _ _ hu_mem]
        exact mul_nonneg (by linarith) (hk_bdd u hu_mem).1
      · have hu_eq : u = 1 := le_antisymm hu.2 (not_lt.mp hu1)
        simp [hu_eq]
    have hlin_int : ∫ u in v..(1 : ℝ), (1 - u) = (1 - v) ^ 2 / 2 := by
      have hd : ∀ u ∈ uIcc v (1 : ℝ),
          HasDerivAt (fun w ↦ -(1 - w) ^ 2 / 2) (1 - u) u := by
        intro u _
        have h1 : HasDerivAt (fun w ↦ 1 - w) (-1) u := (hasDerivAt_id' u).const_sub 1
        have h2 : HasDerivAt (fun w ↦ -((1 - w) * (1 - w)) / 2)
            (-((-1) * (1 - u) + (1 - u) * (-1)) / 2) u :=
          (h1.mul h1).neg.div_const 2
        have hfun : (fun w : ℝ ↦ -(1 - w) ^ 2 / 2) = fun w ↦ -((1 - w) * (1 - w)) / 2 := by
          ext w; ring
        have hval : -((-1) * (1 - u) + (1 - u) * (-1)) / 2 = 1 - u := by ring
        rwa [← hfun, hval] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable v 1)]
      ring
    have hle : tailKernelInt k v ≤ ∫ u in v..(1 : ℝ), (1 - u) * k v := by
      refine intervalIntegral.integral_mono_on hv.2.le (hg_iv v 1)
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable v 1) ?_
      intro u hu
      by_cases hu1 : u < 1
      · have hu_mem : u ∈ Ico (0 : ℝ) 1 := ⟨hv.1.trans hu.1, hu1⟩
        simp only [clampedKernel, piecewise_eq_of_mem _ _ _ hu_mem]
        exact mul_le_mul_of_nonneg_left (hk_anti hv hu_mem hu.1) (by linarith)
      · have hu_eq : u = 1 := le_antisymm hu.2 (not_lt.mp hu1)
        simp [hu_eq]
    rw [intervalIntegral.integral_mul_const, hlin_int, mul_comm] at hle
    exact ⟨h0, hle⟩
  have hA1 : auxKernelA k 1 = 0 := by simp [auxKernelA]
  have hA_cont : ContinuousOn (auxKernelA k) (Icc (0 : ℝ) 1) := by
    intro v hv
    rcases hv.2.eq_or_lt with rfl | hv_lt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨2 * ε / (L + 1), div_pos (by linarith) (by linarith), fun w hw hdist ↦ ?_⟩
      rw [hA1, Real.dist_eq, sub_zero]
      rcases hw.2.eq_or_lt with rfl | hw_lt
      · simp [hA1, hε]
      · have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1, hw_lt⟩
        have hIb := hIk_bounds w hw_Ico
        have h1w : 0 < 1 - w := sub_pos.mpr hw_lt
        have hAw_nn : 0 ≤ auxKernelA k w := by
          simp only [auxKernelA, if_pos hw_lt]
          exact div_nonneg hIb.1 h1w.le
        have hAw_le : auxKernelA k w ≤ (L + 1) * (1 - w) / 2 := by
          simp only [auxKernelA, if_pos hw_lt]
          have hkw : k w ≤ L + 1 := by linarith [(hk_bdd w hw_Ico).2]
          calc
            tailKernelInt k w / (1 - w) ≤ (k w * ((1 - w) ^ 2 / 2)) / (1 - w) :=
              div_le_div_of_nonneg_right hIb.2 h1w.le
            _ = k w * (1 - w) / 2 := by field_simp [h1w.ne']
            _ ≤ (L + 1) * (1 - w) / 2 := by nlinarith
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos h1w] at hdist
        rw [abs_of_nonneg hAw_nn]
        have hlt' : (L + 1) * (1 - w) < 2 * ε :=
          (lt_div_iff₀' (by linarith : (0 : ℝ) < L + 1)).mp hdist
        linarith
    · have hc_at : ContinuousAt (fun w ↦ tailKernelInt k w / (1 - w)) v :=
        hIk_cont.continuousAt.div (continuousAt_const.sub continuousAt_id)
          (sub_pos.mpr hv_lt).ne'
      have hev : auxKernelA k =ᶠ[𝓝 v] fun w ↦ tailKernelInt k w / (1 - w) := by
        filter_upwards [Iio_mem_nhds hv_lt] with w hw
        simp [auxKernelA, show w < 1 from hw]
      exact (hc_at.congr hev.symm).continuousWithinAt
  have hA'_cont : ContinuousOn (auxKernelADeriv k) (Ioo (0 : ℝ) 1) := by
    refine (hk_cont.mono Ioo_subset_Ico_self).neg.add ?_
    exact hIk_cont.continuousOn.div ((continuousOn_const.sub continuousOn_id).pow 2)
      fun v hv ↦ pow_ne_zero 2 (sub_pos.mpr hv.2).ne'
  have hA_deriv : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt (auxKernelA k) (auxKernelADeriv k v) v := by
    intro v hv
    have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have hg_cont_Ioo : ContinuousOn g (Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.congr
        (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).mul
          (hk_cont.mono Ioo_subset_Ico_self)) fun u hu ↦ ?_
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      dsimp only [g, clampedKernel]
      rw [piecewise_eq_of_mem _ _ _ hu_Ico]
      rfl
    have hd_prim : HasDerivAt (fun w ↦ ∫ u in (0 : ℝ)..w, g u) ((1 - v) * k v) v := by
      have hval : g v = (1 - v) * k v := by
        dsimp only [g, clampedKernel]
        rw [piecewise_eq_of_mem _ _ _ hv_Ico]
      rw [← hval]
      exact intervalIntegral.integral_hasDerivAt_right (hg_iv 0 v)
        (hg_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo v hv)
        (hg_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hv))
    have hd_Ik : HasDerivAt (tailKernelInt k) (-((1 - v) * k v)) v := by
      have hfun : tailKernelInt k = fun w ↦ (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..w, g u :=
        funext hIk_eq
      rw [hfun]
      exact hd_prim.const_sub (∫ u in (0 : ℝ)..1, g u)
    have h1v : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    have hd_div : HasDerivAt (fun w ↦ tailKernelInt k w / (1 - w))
        ((-((1 - v) * k v) * (1 - v) - tailKernelInt k v * -1) / (1 - v) ^ 2) v :=
      hd_Ik.div ((hasDerivAt_id' v).const_sub 1) h1v
    have halg : (-((1 - v) * k v) * (1 - v) - tailKernelInt k v * -1) / (1 - v) ^ 2 =
        auxKernelADeriv k v := by
      unfold auxKernelADeriv
      field_simp [h1v]
      ring
    rw [halg] at hd_div
    refine hd_div.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hv.2] with w hw
    simp [auxKernelA, show w < 1 from hw]
  have hA'_bdd : ∀ v ∈ Ioo (0 : ℝ) 1, auxKernelADeriv k v ≤ -(1 / 2) * k v ∧
      auxKernelADeriv k v ≤ 0 ∧ |auxKernelADeriv k v| ≤ L := by
    intro v hv
    have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have hIb := hIk_bounds v hv_Ico
    have hkb := hk_bdd v hv_Ico
    have h1v : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    have hsq_pos : 0 < (1 - v) ^ 2 := sq_pos_of_pos (sub_pos.mpr hv.2)
    have hdiv_nn : 0 ≤ tailKernelInt k v / (1 - v) ^ 2 := div_nonneg hIb.1 hsq_pos.le
    have hdiv_le : tailKernelInt k v / (1 - v) ^ 2 ≤ k v / 2 := by
      calc
        tailKernelInt k v / (1 - v) ^ 2 ≤ (k v * ((1 - v) ^ 2 / 2)) / (1 - v) ^ 2 :=
          div_le_div_of_nonneg_right hIb.2 hsq_pos.le
        _ = k v / 2 := by field_simp [h1v]
    have hle_half : auxKernelADeriv k v ≤ -(1 / 2) * k v := by
      unfold auxKernelADeriv; linarith
    have hle_zero : auxKernelADeriv k v ≤ 0 := by linarith [hkb.1]
    have hge_negL : -L ≤ auxKernelADeriv k v := by
      unfold auxKernelADeriv; linarith [hkb.2, hdiv_nn]
    refine ⟨hle_half, hle_zero, ?_⟩
    rw [abs_of_nonpos hle_zero]
    linarith
  exact ⟨hA_cont, hA1, hA'_cont, hA_deriv, hA'_bdd⟩

private theorem double_fubini_exposure_deriv {k Δν : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hk_cont : ContinuousOn k (Ico (0 : ℝ) 1))
    (hk_anti : AntitoneOn k (Ico (0 : ℝ) 1))
    (hk_bdd : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ k u ∧ k u ≤ L)
    (hΔν_meas : Measurable Δν) (hΔν_int : Integrable Δν peaceUnitMeasure) :
    ∫ u, (1 - u) * (-k u) * (∫ v in (0 : ℝ)..u, Δν v / (1 - v)) ∂peaceUnitMeasure =
      ∫ v, auxKernelADeriv k v * (∫ s in (0 : ℝ)..v, Δν s) ∂peaceUnitMeasure := by
  obtain ⟨hA_cont, hA1, hA'_cont, hA_deriv, hA'_bdd⟩ :=
    auxKernelA_props hL hk_cont hk_anti hk_bdd
  have hae_prod : ∀ᵐ p ∂(peaceUnitMeasure.prod peaceUnitMeasure),
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    have h1 : peaceUnitMeasure (Ioo (0 : ℝ) 1) = 1 := by
      rw [peaceUnitMeasure, Measure.restrict_apply_self, Real.volume_Ioo]; norm_num
    have hp : (peaceUnitMeasure.prod peaceUnitMeasure) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
      rw [Measure.prod_prod, h1, mul_one]
    rw [ae_iff]
    change (peaceUnitMeasure.prod peaceUnitMeasure) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ = 0
    rw [measure_compl (measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _),
      measure_univ, hp, tsub_self]
  have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ L * ‖Δν p.2‖)
      (peaceUnitMeasure.prod peaceUnitMeasure) :=
    (hΔν_int.norm.comp_snd peaceUnitMeasure).const_mul L
  -- First Fubini swap: swap u and v in ∫_0^1 (1 - u) k(u) (∫_0^u Δν(v)/(1-v) dv) du
  let kc := clampedKernel k
  have hkc_meas : Measurable kc :=
    hk_cont.measurable_piecewise continuousOn_const measurableSet_Ico
  let T : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst
  let H₁ : ℝ × ℝ → ℝ := T.indicator fun p ↦ (1 - p.1) * kc p.1 * (Δν p.2 / (1 - p.2))
  have hH₁_meas : Measurable H₁ :=
    (((measurable_const.sub measurable_fst).mul (hkc_meas.comp measurable_fst)).mul
      ((hΔν_meas.comp measurable_snd).div (measurable_const.sub measurable_snd))).indicator hT_meas
  have hH₁_int : Integrable H₁ (peaceUnitMeasure.prod peaceUnitMeasure) := by
    refine hdom_prod.mono' hH₁_meas.aestronglyMeasurable ?_
    filter_upwards [hae_prod] with p hp
    by_cases hlt : p.2 < p.1
    · have hp1_Ico : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.1.le, hp.1.2⟩
      have h1p1 : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
      have h1p2 : 0 < 1 - p.2 := sub_pos.mpr hp.2.2
      have hrat : (1 - p.1) / (1 - p.2) ≤ 1 :=
        (div_le_one h1p2).mpr (by linarith)
      simp only [H₁, T, indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.2 < q.1} from hlt), kc,
        clampedKernel, piecewise_eq_of_mem _ _ _ hp1_Ico, Real.norm_eq_abs]
      rw [show (1 - p.1) * k p.1 * (Δν p.2 / (1 - p.2)) =
        ((1 - p.1) / (1 - p.2)) * k p.1 * Δν p.2 by ring]
      rw [abs_mul, abs_mul, abs_of_pos (div_pos h1p1 h1p2), abs_of_nonneg (hk_bdd p.1 hp1_Ico).1]
      have hprod1 : (1 - p.1) / (1 - p.2) * k p.1 ≤ L := by
        calc
          (1 - p.1) / (1 - p.2) * k p.1 ≤ 1 * L :=
            mul_le_mul hrat (hk_bdd p.1 hp1_Ico).2 (hk_bdd p.1 hp1_Ico).1 zero_le_one
          _ = L := one_mul L
      exact mul_le_mul_of_nonneg_right hprod1 (abs_nonneg _)
    · simp [H₁, T, hlt, mul_nonneg hL (abs_nonneg _)]
  have hfub₁_lhs : ∫ p, H₁ p ∂(peaceUnitMeasure.prod peaceUnitMeasure) =
      ∫ u, (1 - u) * k u * (∫ v in (0 : ℝ)..u, Δν v / (1 - v)) ∂peaceUnitMeasure := by
    rw [integral_prod _ hH₁_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hind : (fun v ↦ H₁ (u, v)) =
        (Iio u).indicator (fun v ↦ (1 - u) * k u * (Δν v / (1 - v))) := by
      ext v
      by_cases h : v < u <;>
        simp [H₁, T, h, kc, clampedKernel, piecewise_eq_of_mem _ _ _ hu_Ico]
    have hinter : Iio u ∩ Ioo (0 : ℝ) 1 = Ioo 0 u := by
      ext v; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    rw [hind, integral_indicator measurableSet_Iio, peaceUnitMeasure,
      Measure.restrict_restrict measurableSet_Iio, hinter, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_const_mul]
  have hfub₁_rhs : ∫ p, H₁ p ∂(peaceUnitMeasure.prod peaceUnitMeasure) =
      ∫ v, auxKernelA k v * Δν v ∂peaceUnitMeasure := by
    rw [integral_prod_symm _ hH₁_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hind : (fun u ↦ H₁ (u, v)) =
        (Ioi v).indicator (fun u ↦ (Δν v / (1 - v)) * ((1 - u) * kc u)) := by
      ext u
      by_cases h : v < u
      · simp only [H₁, T, indicator_of_mem (show (u, v) ∈ {q : ℝ × ℝ | q.2 < q.1} from h),
          indicator_of_mem (mem_Ioi.mpr h)]
        ring
      · simp [H₁, T, h]
    have hinter : Ioi v ∩ Ioo (0 : ℝ) 1 = Ioo v 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hv.1.trans h.1, h.2⟩⟩
    rw [hind, integral_indicator measurableSet_Ioi, peaceUnitMeasure,
      Measure.restrict_restrict measurableSet_Ioi, hinter, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv.2.le, intervalIntegral.integral_const_mul]
    simp only [auxKernelA, if_pos hv.2, tailKernelInt, kc]
    ring
  -- Second Fubini + FTC swap: -∫_0^1 A(s) Δν(s) ds = ∫_0^1 A'(v) Γ(v) dv
  let A'c : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise (auxKernelADeriv k) (fun _ ↦ 0)
  have hA'c_meas : Measurable A'c :=
    hA'_cont.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hA'c_bdd : ∀ v : ℝ, |A'c v| ≤ L := by
    intro v
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · simp [A'c, piecewise_eq_of_mem _ _ _ hv, (hA'_bdd v hv).2.2]
    · simp [A'c, piecewise_eq_of_notMem _ _ _ hv, hL]
  let H₂ : ℝ × ℝ → ℝ := T.indicator fun p ↦ A'c p.1 * Δν p.2
  have hH₂_meas : Measurable H₂ :=
    ((hA'c_meas.comp measurable_fst).mul (hΔν_meas.comp measurable_snd)).indicator hT_meas
  have hH₂_int : Integrable H₂ (peaceUnitMeasure.prod peaceUnitMeasure) := by
    refine hdom_prod.mono' hH₂_meas.aestronglyMeasurable ?_
    filter_upwards with p
    by_cases hlt : p.2 < p.1
    · simp only [H₂, T, indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.2 < q.1} from hlt),
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hA'c_bdd p.1) (abs_nonneg _)
    · simp [H₂, T, hlt, mul_nonneg hL (abs_nonneg _)]
  have hfub₂_lhs : ∫ p, H₂ p ∂(peaceUnitMeasure.prod peaceUnitMeasure) =
      ∫ v, auxKernelADeriv k v * (∫ s in (0 : ℝ)..v, Δν s) ∂peaceUnitMeasure := by
    rw [integral_prod _ hH₂_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hind : (fun s ↦ H₂ (v, s)) =
        (Iio v).indicator (fun s ↦ auxKernelADeriv k v * Δν s) := by
      ext s
      by_cases h : s < v <;>
        simp [H₂, T, h, A'c, piecewise_eq_of_mem _ _ _ hv]
    have hinter : Iio v ∩ Ioo (0 : ℝ) 1 = Ioo 0 v := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hv.2⟩⟩
    rw [hind, integral_indicator measurableSet_Iio, peaceUnitMeasure,
      Measure.restrict_restrict measurableSet_Iio, hinter, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv.1.le, intervalIntegral.integral_const_mul]
  have hfub₂_rhs : ∫ p, H₂ p ∂(peaceUnitMeasure.prod peaceUnitMeasure) =
      -∫ s, auxKernelA k s * Δν s ∂peaceUnitMeasure := by
    rw [integral_prod_symm _ hH₂_int, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hind : (fun v ↦ H₂ (v, s)) = (Ioi s).indicator (fun v ↦ Δν s * A'c v) := by
      ext v
      by_cases h : s < v
      · simp only [H₂, T, indicator_of_mem (show (v, s) ∈ {q : ℝ × ℝ | q.2 < q.1} from h),
          indicator_of_mem (mem_Ioi.mpr h), mul_comm]
      · simp [H₂, T, h]
    have hinter : Ioi s ∩ Ioo (0 : ℝ) 1 = Ioo s 1 := by
      ext v; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩
    have hA'c_iv : IntervalIntegrable A'c volume s 1 := by
      refine (intervalIntegrable_const (c := L)).mono_fun' hA'c_meas.aestronglyMeasurable ?_
      exact Eventually.of_forall fun v ↦ show ‖A'c v‖ ≤ L by
        rw [Real.norm_eq_abs]; exact hA'c_bdd v
    have hftc : ∫ v in s..(1 : ℝ), A'c v = auxKernelA k 1 - auxKernelA k s := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le
        (hA_cont.mono (Icc_subset_Icc_left hs.1.le)) (fun v hv ↦ ?_) hA'c_iv
      have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hv.1, hv.2⟩
      simp only [A'c, piecewise_eq_of_mem _ _ _ hv_Ioo]
      exact hA_deriv v hv_Ioo
    rw [hind, integral_indicator measurableSet_Ioi, peaceUnitMeasure,
      Measure.restrict_restrict measurableSet_Ioi, hinter, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_const_mul,
      hftc, hA1, zero_sub]
    ring
  -- Combine both Fubini identities
  have hneg : ∫ u, (1 - u) * (-k u) * (∫ v in (0 : ℝ)..u, Δν v / (1 - v)) ∂peaceUnitMeasure =
      -∫ u, (1 - u) * k u * (∫ v in (0 : ℝ)..u, Δν v / (1 - v)) ∂peaceUnitMeasure := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
  rw [hneg, ← hfub₁_lhs, hfub₁_rhs, ← hfub₂_rhs, hfub₂_lhs]

/-! ### 4. Unified Quantile-Path Monotonicity Theorem -/

/-- **Unified quantile-path monotonicity theorem** for general measurable, nonnegative,
finite-mean quantile functions on $(0, 1)$ under cumulative quantile dominance
$\int_0^u (\nu_1(v) - \nu_0(v))\,dv \le 0$ (`main.tex`, Appendix B, Lemma 5; `online.tex`, Online
Appendix OD). -/
theorem quantilePath_le_and_lt {ν₀ ν₁ : ℝ → ℝ}
    (hmeas₀ : Measurable ν₀) (hmeas₁ : Measurable ν₁)
    (hnn₀ : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ ν₀ v) (hnn₁ : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ ν₁ v)
    (hint₀ : IntegrableOn ν₀ (Ioo (0 : ℝ) 1) volume)
    (hint₁ : IntegrableOn ν₁ (Ioo (0 : ℝ) 1) volume)
    (hcum : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, (ν₁ v - ν₀ v) ≤ 0)
    {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ 1 Φ) (hΦdec : Antitone Φ) (hΦcx : ConvexOn ℝ univ Φ) :
    IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure ν₀ u)) (Ioo (0 : ℝ) 1) volume ∧
      IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure ν₁ u)) (Ioo (0 : ℝ) 1) volume ∧
      (2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure ν₀ u) ≤
        2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure ν₁ u)) ∧
      ((∃ u₀ ∈ Ioo (0 : ℝ) 1, ∫ v in (0 : ℝ)..u₀, (ν₁ v - ν₀ v) < 0) →
        (∀ z : ℝ, deriv Φ z < 0) →
        2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure ν₀ u) <
          2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure ν₁ u)) := by
  obtain ⟨hΦ_diff, hΦ'_cont, hΦ'_bdd, hΦ_lip, hΦ_lin⟩ :=
    phi_deriv_and_lip_bounds hΦc hΦdec hΦcx
  let L := -deriv Φ 0
  have hL : 0 ≤ L := (hΦ'_bdd 0 le_rfl).1
  obtain ⟨hZ₀_nn, _, hcZ₀, hZ₀_int⟩ := quantileExposure_props_of_integrableOn hmeas₀ hnn₀ hint₀
  obtain ⟨hZ₁_nn, _, hcZ₁, hZ₁_int⟩ := quantileExposure_props_of_integrableOn hmeas₁ hnn₁ hint₁
  let Δν : ℝ → ℝ := fun v ↦ ν₁ v - ν₀ v
  have hΔν_meas : Measurable Δν := hmeas₁.sub hmeas₀
  have hΔν_int : IntegrableOn Δν (Ioo (0 : ℝ) 1) volume := hint₁.sub hint₀
  let Z₀ : ℝ → ℝ := quantileExposure ν₀
  let Z₁ : ℝ → ℝ := quantileExposure ν₁
  let ΔZ : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, Δν v / (1 - v)
  have hΔZ_eq : ∀ u ∈ Ico (0 : ℝ) 1, ΔZ u = Z₁ u - Z₀ u := by
    intro u hu
    have h0_iv :=
      intervalIntegrable_div_one_sub_of_integrableOn hmeas₀ hint₀ ⟨le_rfl, zero_lt_one⟩ hu
    have h1_iv :=
      intervalIntegrable_div_one_sub_of_integrableOn hmeas₁ hint₁ ⟨le_rfl, zero_lt_one⟩ hu
    dsimp only [ΔZ, Z₁, Z₀, quantileExposure, Δν]
    rw [← intervalIntegral.integral_sub h1_iv h0_iv]
    exact intervalIntegral.integral_congr fun v _ ↦ by ring
  let B : ℝ → ℝ := fun u ↦ (1 - u) * Z₀ u + (1 - u) * Z₁ u
  have hB_int : Integrable B peaceUnitMeasure := hZ₀_int.add hZ₁_int
  have hΔZ_bound : ∀ u ∈ Ico (0 : ℝ) 1, (1 - u) * |ΔZ u| ≤ B u := by
    intro u hu
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    rw [hΔZ_eq u hu]
    calc
      (1 - u) * |Z₁ u - Z₀ u| ≤ (1 - u) * (|Z₁ u| + |Z₀ u|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) h1u
      _ = (1 - u) * Z₀ u + (1 - u) * Z₁ u := by
        rw [abs_of_nonneg (hZ₁_nn u hu), abs_of_nonneg (hZ₀_nn u hu)]; ring
  let ZΞ : ℝ → ℝ → ℝ := fun ξ u ↦ Z₀ u + ξ * ΔZ u
  let νΞ : ℝ → ℝ → ℝ := fun ξ v ↦ (1 - ξ) * ν₀ v + ξ * ν₁ v
  have hZΞ_eq : ∀ ξ : ℝ, ∀ u ∈ Ico (0 : ℝ) 1, ZΞ ξ u = quantileExposure (νΞ ξ) u := by
    intro ξ u hu
    have h0_iv :=
      intervalIntegrable_div_one_sub_of_integrableOn hmeas₀ hint₀ ⟨le_rfl, zero_lt_one⟩ hu
    have hΔ_iv :=
      intervalIntegrable_div_one_sub_of_integrableOn hΔν_meas hΔν_int ⟨le_rfl, zero_lt_one⟩ hu
    dsimp only [ZΞ, Z₀, ΔZ, quantileExposure, νΞ]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h0_iv
      (hΔ_iv.const_mul ξ)]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp [Δν]
    ring
  have hνΞ_props : ∀ ξ ∈ Icc (0 : ℝ) 1, Measurable (νΞ ξ) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ νΞ ξ v) ∧ IntegrableOn (νΞ ξ) (Ioo (0 : ℝ) 1) volume := by
    intro ξ hξ
    refine ⟨(hmeas₀.const_mul (1 - ξ)).add (hmeas₁.const_mul ξ),
      fun v hv ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hξ.2) (hnn₀ v hv))
        (mul_nonneg hξ.1 (hnn₁ v hv)),
      (hint₀.const_mul (1 - ξ)).add (hint₁.const_mul ξ)⟩
  let F : ℝ → ℝ → ℝ := fun ξ u ↦ (1 - u) * Φ (ZΞ ξ u)
  let F' : ℝ → ℝ → ℝ := fun ξ u ↦ (1 - u) * deriv Φ (ZΞ ξ u) * ΔZ u
  have hcΔZ : ContinuousOn ΔZ (Ico (0 : ℝ) 1) :=
    (hcZ₁.sub hcZ₀).congr fun u hu ↦ hΔZ_eq u hu
  have hF_meas : ∀ ξ : ℝ, AEStronglyMeasurable (F ξ) peaceUnitMeasure := by
    intro ξ
    have hcF : ContinuousOn (F ξ) (Ioo (0 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).mul
        (hΦ_diff.continuous.comp_continuousOn
          ((hcZ₀.add (continuousOn_const.mul hcΔZ)).mono Ioo_subset_Ico_self))
    exact hcF.aestronglyMeasurable measurableSet_Ioo
  have hF_int : ∀ ξ ∈ Icc (0 : ℝ) 1, Integrable (F ξ) peaceUnitMeasure := by
    intro ξ hξ
    obtain ⟨hmξ, hnnξ, hintξ⟩ := hνΞ_props ξ hξ
    obtain ⟨hZnn, _, _, _⟩ := quantileExposure_props_of_integrableOn hmξ hnnξ hintξ
    refine ((integrable_const |Φ 0|).add (hB_int.const_mul L)).mono' (hF_meas ξ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have hZ_le_B : (1 - u) * quantileExposure (νΞ ξ) u ≤ B u := by
      rw [← hZΞ_eq ξ u hu_Ico]
      dsimp only [ZΞ, B]
      rw [hΔZ_eq u hu_Ico, show (1 - u) * Z₀ u + (1 - u) * Z₁ u = (1 - u) * (Z₀ u + Z₁ u) by ring]
      have h0 : 0 ≤ Z₀ u := hZ₀_nn u hu_Ico
      have h1 : 0 ≤ Z₁ u := hZ₁_nn u hu_Ico
      exact mul_le_mul_of_nonneg_left (by nlinarith [hξ.1, hξ.2]) h1u
    simp only [F, hZΞ_eq ξ u hu_Ico, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1u]
    calc
      (1 - u) * |Φ (quantileExposure (νΞ ξ) u)|
          ≤ (1 - u) * (|Φ 0| + L * quantileExposure (νΞ ξ) u) :=
        mul_le_mul_of_nonneg_left (hΦ_lin _ (hZnn u hu_Ico)) h1u
      _ = (1 - u) * |Φ 0| + L * ((1 - u) * quantileExposure (νΞ ξ) u) := by ring
      _ ≤ 1 * |Φ 0| + L * B u := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hZ_le_B hL)
      _ = |Φ 0| + L * B u := by ring
  have hint_Φ₀ :
      IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure ν₀ u)) (Ioo (0 : ℝ) 1) volume := by
    refine (hF_int 0 ⟨le_rfl, zero_le_one⟩).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp [F, hZΞ_eq 0 u ⟨hu.1.le, hu.2⟩, νΞ]
  have hint_Φ₁ :
      IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure ν₁ u)) (Ioo (0 : ℝ) 1) volume := by
    refine (hF_int 1 ⟨zero_le_one, le_rfl⟩).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp [F, hZΞ_eq 1 u ⟨hu.1.le, hu.2⟩, νΞ]
  let Q : ℝ → ℝ := fun ξ ↦ ∫ u, F ξ u ∂peaceUnitMeasure
  have hQ_endpoints : (2 * Q 0 = 2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure ν₀ u)) ∧
      (2 * Q 1 = 2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure ν₁ u)) := by
    constructor
    · congr 1
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← peaceUnitMeasure]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp [F, hZΞ_eq 0 u ⟨hu.1.le, hu.2⟩, νΞ]
    · congr 1
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← peaceUnitMeasure]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp [F, hZΞ_eq 1 u ⟨hu.1.le, hu.2⟩, νΞ]
  have hQ_cont : ContinuousOn Q (Icc (0 : ℝ) 1) := by
    let MB : ℝ := ∫ u, B u ∂peaceUnitMeasure
    have hMB_nn : 0 ≤ MB := integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      exact (mul_nonneg (sub_nonneg.mpr hu.2.le) (abs_nonneg _)).trans (hΔZ_bound u hu_Ico))
    rw [Metric.continuousOn_iff]
    intro ξ₁ hξ₁ ε hε
    refine ⟨ε / (L * MB + 1), div_pos hε (by nlinarith), fun ξ₂ hξ₂ hdist ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub (hF_int ξ₂ hξ₂) (hF_int ξ₁ hξ₁), ← Real.norm_eq_abs]
    have hpt_le : ∀ᵐ u ∂peaceUnitMeasure, ‖F ξ₂ u - F ξ₁ u‖ ≤ L * |ξ₂ - ξ₁| * B u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      obtain ⟨hm₁, hnn₁', hint₁'⟩ := hνΞ_props ξ₁ hξ₁
      obtain ⟨hm₂, hnn₂', hint₂'⟩ := hνΞ_props ξ₂ hξ₂
      have hz₁ : 0 ≤ ZΞ ξ₁ u := by
        rw [hZΞ_eq ξ₁ u hu_Ico]
        exact (quantileExposure_props_of_integrableOn hm₁ hnn₁' hint₁').1 u hu_Ico
      have hz₂ : 0 ≤ ZΞ ξ₂ u := by
        rw [hZΞ_eq ξ₂ u hu_Ico]
        exact (quantileExposure_props_of_integrableOn hm₂ hnn₂' hint₂').1 u hu_Ico
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
      rw [Real.norm_eq_abs]
      calc
        |F ξ₂ u - F ξ₁ u| = (1 - u) * |Φ (ZΞ ξ₂ u) - Φ (ZΞ ξ₁ u)| := by
          dsimp [F]; rw [← mul_sub, abs_mul, abs_of_nonneg h1u]
        _ ≤ (1 - u) * (L * |ZΞ ξ₂ u - ZΞ ξ₁ u|) :=
          mul_le_mul_of_nonneg_left (hΦ_lip _ _ hz₂ hz₁) h1u
        _ = L * |ξ₂ - ξ₁| * ((1 - u) * |ΔZ u|) := by
          have hsub : ZΞ ξ₂ u - ZΞ ξ₁ u = (ξ₂ - ξ₁) * ΔZ u := by dsimp [ZΞ]; ring
          rw [hsub, abs_mul]; ring
        _ ≤ L * |ξ₂ - ξ₁| * B u :=
          mul_le_mul_of_nonneg_left (hΔZ_bound u hu_Ico) (mul_nonneg hL (abs_nonneg _))
    have hint_le : ‖∫ u, (F ξ₂ u - F ξ₁ u) ∂peaceUnitMeasure‖ ≤
        ∫ u, (L * |ξ₂ - ξ₁| * B u) ∂peaceUnitMeasure :=
      norm_integral_le_of_norm_le (hB_int.const_mul (L * |ξ₂ - ξ₁|)) hpt_le
    rw [integral_const_mul] at hint_le
    change ‖∫ u, (F ξ₂ u - F ξ₁ u) ∂peaceUnitMeasure‖ ≤ L * |ξ₂ - ξ₁| * MB at hint_le
    rw [Real.dist_eq] at hdist
    have hlt' : (L * MB + 1) * |ξ₂ - ξ₁| < ε :=
      (lt_div_iff₀' (by nlinarith : (0 : ℝ) < L * MB + 1)).mp hdist
    nlinarith [abs_nonneg (ξ₂ - ξ₁)]
  let Γ : ℝ → ℝ := fun v ↦ ∫ s in (0 : ℝ)..v, Δν s
  have hΔν_iv01 : IntervalIntegrable Δν volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hΔν_int
  have hΓ_cont : ContinuousOn Γ (Icc (0 : ℝ) 1) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hΔν_iv01 left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at hp
  have hQ_deriv : ∀ ξ₀ ∈ Ioo (0 : ℝ) 1,
      let k := fun u ↦ -deriv Φ (ZΞ ξ₀ u)
      HasDerivAt Q (∫ v, auxKernelADeriv k v * Γ v ∂peaceUnitMeasure) ξ₀ := by
    intro ξ₀ hξ₀ k
    have hξ₀_Icc : ξ₀ ∈ Icc (0 : ℝ) 1 := ⟨hξ₀.1.le, hξ₀.2.le⟩
    obtain ⟨hm₀, hnn₀', hint₀'⟩ := hνΞ_props ξ₀ hξ₀_Icc
    obtain ⟨hZnn₀, hZmono₀, hZcont₀, _⟩ :=
      quantileExposure_props_of_integrableOn hm₀ hnn₀' hint₀'
    have hk_cont : ContinuousOn k (Ico (0 : ℝ) 1) := by
      refine (hΦ'_cont.comp_continuousOn ?_).neg
      exact hZcont₀.congr fun u hu ↦ (hZΞ_eq ξ₀ u hu)
    have hk_anti : AntitoneOn k (Ico (0 : ℝ) 1) := by
      intro u₁ hu₁ u₂ hu₂ hle
      dsimp only [k]
      rw [hZΞ_eq ξ₀ u₁ hu₁, hZΞ_eq ξ₀ u₂ hu₂]
      have hdmono : Monotone (deriv Φ) :=
        monotoneOn_univ.mp (hΦcx.monotoneOn_deriv fun x _ ↦ hΦ_diff x)
      exact neg_le_neg (hdmono (hZmono₀ hu₁ hu₂ hle))
    have hk_bdd : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ k u ∧ k u ≤ L := by
      intro u hu
      dsimp only [k]
      rw [hZΞ_eq ξ₀ u hu]
      exact hΦ'_bdd _ (hZnn₀ u hu)
    have hF'_meas : AEStronglyMeasurable (F' ξ₀) peaceUnitMeasure := by
      have hcF' : ContinuousOn (fun u ↦ (1 - u) * (-k u) * ΔZ u) (Ioo (0 : ℝ) 1) :=
        ((continuousOn_const.sub continuousOn_id).mul
          (hk_cont.neg.mono Ioo_subset_Ico_self)).mul (hcΔZ.mono Ioo_subset_Ico_self)
      refine (hcF'.aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      simp [F', k]
    have h_bound : ∀ᵐ u ∂peaceUnitMeasure, ∀ ξ ∈ Ioo (0 : ℝ) 1, ‖F' ξ u‖ ≤ L * B u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu ξ hξ
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      obtain ⟨hmξ, hnnξ, hintξ⟩ := hνΞ_props ξ ⟨hξ.1.le, hξ.2.le⟩
      have hz : 0 ≤ ZΞ ξ u := by
        rw [hZΞ_eq ξ u hu_Ico]
        exact (quantileExposure_props_of_integrableOn hmξ hnnξ hintξ).1 u hu_Ico
      have hd_b := hΦ'_bdd (ZΞ ξ u) hz
      rw [Real.norm_eq_abs]
      calc
        |F' ξ u| = |-deriv Φ (ZΞ ξ u)| * ((1 - u) * |ΔZ u|) := by
          dsimp [F']
          rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hu.2), abs_neg]
          ring
        _ ≤ L * B u := by
          rw [abs_of_nonneg hd_b.1]
          exact mul_le_mul hd_b.2 (hΔZ_bound u hu_Ico)
            (mul_nonneg (sub_pos.mpr hu.2).le (abs_nonneg _)) hL
    have h_diff : ∀ᵐ u ∂peaceUnitMeasure, ∀ ξ ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun w ↦ F w u) (F' ξ u) ξ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _ ξ _
      have hdZ : HasDerivAt (fun w ↦ ZΞ w u) (ΔZ u) ξ := by
        have h1 : HasDerivAt (fun w ↦ Z₀ u + w * ΔZ u) (0 + 1 * ΔZ u) ξ :=
          (hasDerivAt_const ξ (Z₀ u)).add ((hasDerivAt_id' ξ).mul_const (ΔZ u))
        simpa only [ZΞ, zero_add, one_mul] using h1
      have hdΦ : HasDerivAt (fun w ↦ Φ (ZΞ w u)) (deriv Φ (ZΞ ξ u) * ΔZ u) ξ :=
        (hΦ_diff (ZΞ ξ u)).hasDerivAt.comp ξ hdZ
      simpa only [F, F', mul_assoc] using hdΦ.const_mul (1 - u)
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds hξ₀) (Eventually.of_forall hF_meas) (hF_int ξ₀ hξ₀_Icc)
      hF'_meas h_bound (hB_int.const_mul L) h_diff).2
    have hrew : ∫ u, F' ξ₀ u ∂peaceUnitMeasure =
        ∫ v, auxKernelADeriv k v * Γ v ∂peaceUnitMeasure := by
      have hcongr : ∫ u, F' ξ₀ u ∂peaceUnitMeasure =
          ∫ u, (1 - u) * (-k u) * ΔZ u ∂peaceUnitMeasure :=
        integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp [F', k]; ring)
      rw [hcongr]
      exact double_fubini_exposure_deriv hL hk_cont hk_anti hk_bdd hΔν_meas hΔν_int
    rwa [hrew] at hdom
  -- Weak and strict monotonicity of Q on [0, 1]
  have hQ_le : 2 * Q 0 ≤ 2 * Q 1 := by
    have hmonoQ : MonotoneOn Q (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hQ_cont ?_ ?_
      · intro ξ hξ
        rw [interior_Icc] at hξ
        exact (hQ_deriv ξ hξ).differentiableAt.differentiableWithinAt
      · intro ξ hξ
        rw [interior_Icc] at hξ
        let k := fun u ↦ -deriv Φ (ZΞ ξ u)
        rw [(hQ_deriv ξ hξ).deriv]
        obtain ⟨hmξ, hnnξ, hintξ⟩ := hνΞ_props ξ ⟨hξ.1.le, hξ.2.le⟩
        obtain ⟨hZnn, hZmono, hZcont, _⟩ :=
          quantileExposure_props_of_integrableOn hmξ hnnξ hintξ
        have hk_cont : ContinuousOn k (Ico (0 : ℝ) 1) :=
          (hΦ'_cont.comp_continuousOn (hZcont.congr fun u hu ↦ hZΞ_eq ξ u hu)).neg
        have hk_anti : AntitoneOn k (Ico (0 : ℝ) 1) := fun u₁ hu₁ u₂ hu₂ hle ↦ by
          dsimp only [k]; rw [hZΞ_eq ξ u₁ hu₁, hZΞ_eq ξ u₂ hu₂]
          exact neg_le_neg (monotoneOn_univ.mp
            (hΦcx.monotoneOn_deriv fun x _ ↦ hΦ_diff x) (hZmono hu₁ hu₂ hle))
        have hk_bdd : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ k u ∧ k u ≤ L := fun u hu ↦ by
          dsimp only [k]; rw [hZΞ_eq ξ u hu]; exact hΦ'_bdd _ (hZnn u hu)
        obtain ⟨_, _, _, _, hA'b⟩ := auxKernelA_props hL hk_cont hk_anti hk_bdd
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact mul_nonneg_of_nonpos_of_nonpos (hA'b v hv).2.1 (hcum v ⟨hv.1.le, hv.2.le⟩)
    exact mul_le_mul_of_nonneg_left
      (hmonoQ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one) zero_le_two
  refine ⟨hint_Φ₀, hint_Φ₁, by rw [← hQ_endpoints.1, ← hQ_endpoints.2]; exact hQ_le,
    fun hstrict hΦ'_neg ↦ ?_⟩
  obtain ⟨u₀, hu₀, hΓu₀⟩ := hstrict
  have hQ_lt : 2 * Q 0 < 2 * Q 1 := by
    have hstrictQ : StrictMonoOn Q (Icc (0 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hQ_cont fun ξ hξ ↦ ?_
      rw [interior_Icc] at hξ
      let k := fun u ↦ -deriv Φ (ZΞ ξ u)
      rw [(hQ_deriv ξ hξ).deriv]
      obtain ⟨hmξ, hnnξ, hintξ⟩ := hνΞ_props ξ ⟨hξ.1.le, hξ.2.le⟩
      obtain ⟨hZnn, hZmono, hZcont, _⟩ :=
        quantileExposure_props_of_integrableOn hmξ hnnξ hintξ
      have hk_cont : ContinuousOn k (Ico (0 : ℝ) 1) :=
        (hΦ'_cont.comp_continuousOn (hZcont.congr fun u hu ↦ hZΞ_eq ξ u hu)).neg
      have hk_anti : AntitoneOn k (Ico (0 : ℝ) 1) := fun u₁ hu₁ u₂ hu₂ hle ↦ by
        dsimp only [k]; rw [hZΞ_eq ξ u₁ hu₁, hZΞ_eq ξ u₂ hu₂]
        exact neg_le_neg (monotoneOn_univ.mp
          (hΦcx.monotoneOn_deriv fun x _ ↦ hΦ_diff x) (hZmono hu₁ hu₂ hle))
      have hk_bdd : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ k u ∧ k u ≤ L := fun u hu ↦ by
        dsimp only [k]; rw [hZΞ_eq ξ u hu]; exact hΦ'_bdd _ (hZnn u hu)
      obtain ⟨_, _, hA'_cont, _, hA'b⟩ := auxKernelA_props hL hk_cont hk_anti hk_bdd
      let h : ℝ → ℝ := fun v ↦ auxKernelADeriv k v * Γ v
      have hh_cont : ContinuousOn h (Ioo (0 : ℝ) 1) :=
        hA'_cont.mul (hΓ_cont.mono Ioo_subset_Icc_self)
      have hh_nn : 0 ≤ᵐ[peaceUnitMeasure] h := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact mul_nonneg_of_nonpos_of_nonpos (hA'b v hv).2.1 (hcum v ⟨hv.1.le, hv.2.le⟩)
      let MΓ : ℝ := ∫ s in (0 : ℝ)..1, ‖Δν s‖
      have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume := by
        refine Integrable.of_bound (hh_cont.aestronglyMeasurable measurableSet_Ioo) (L * MΓ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have hΓb : |Γ v| ≤ MΓ := by
          have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := Δν) hv.1.le
          rw [Real.norm_eq_abs] at hn
          have hm : ∫ s in (0 : ℝ)..v, ‖Δν s‖ ≤ MΓ := by
            rw [intervalIntegral.integral_of_le hv.1.le,
              show MΓ = ∫ s in (0 : ℝ)..1, ‖Δν s‖ from rfl,
              intervalIntegral.integral_of_le zero_le_one,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            exact setIntegral_mono_set hΔν_int.norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans hv.2⟩)
          exact hn.trans hm
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hA'b v hv).2.2 hΓb (abs_nonneg _) hL
      have hku₀ : 0 < k u₀ := neg_pos.mpr (hΦ'_neg (ZΞ ξ u₀))
      have hA'u₀ : auxKernelADeriv k u₀ < 0 :=
        lt_of_le_of_lt (hA'b u₀ hu₀).1 (by linarith)
      have hhu₀ : 0 < h u₀ := mul_pos_of_neg_of_neg hA'u₀ hΓu₀
      have hnhds : {v : ℝ | 0 < h v} ∈ 𝓝 u₀ :=
        (isOpen_lt continuous_const continuous_id).mem_nhds hhu₀ |>
          (hh_cont.continuousAt (isOpen_Ioo.mem_nhds hu₀)).preimage_mem_nhds
      obtain ⟨l, r, hlr, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hu₀) hnhds)
      rw [peaceUnitMeasure, setIntegral_pos_iff_support_of_nonneg_ae hh_nn hh_int]
      have hsub_supp : Ioo l r ⊆ Function.support h ∩ Ioo (0 : ℝ) 1 :=
        fun v hv ↦ ⟨(hsub hv).2.ne', (hsub hv).1⟩
      have hvol : 0 < volume (Ioo l r) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlr.1.trans hlr.2))
      exact lt_of_lt_of_le hvol (measure_mono hsub_supp)
    exact mul_lt_mul_of_pos_left
      (hstrictQ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one) zero_lt_two
  rw [← hQ_endpoints.1, ← hQ_endpoints.2]
  exact hQ_lt

/-! ### 5. Clamped Quantile Bridge, Inequality `(OD.1)`, and Theorem 1(i) -/

private theorem measurable_quantileFn (F : RegularValueDist) : Measurable F.quantileFn := by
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
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact (ProbabilityTheory.cdf_le_one F.μ x).trans_lt hgt1
          simp [RegularValueDist.quantileFn, quantile, h0, h1, hempty]
  rw [heq]
  exact Measurable.ite measurableSet_Ico hf₁ hf₂

private def clampedQ (a b : ℝ) (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then a else if 1 ≤ u then b else quantile μ u

private theorem clampedQ_props {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hab : a ≤ b) (hsupp : μ (Icc a b)ᶜ = 0) :
    Monotone (clampedQ a b μ) ∧
      (∀ u : ℝ, clampedQ a b μ u ∈ Icc a b) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, clampedQ a b μ u = quantile μ u) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        quantileExposure (clampedQ a b μ) u = quantileExposure (quantile μ) u) ∧
      (∀ Φ : ℝ → ℝ,
        ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (clampedQ a b μ) u) =
          ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u)) ∧
      (∫ v in (0 : ℝ)..1, clampedQ a b μ v = ∫ x, x ∂μ) := by
  have hsupp_Ici : μ (Ici a)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr Icc_subset_Ici_self) hsupp
  have hmono : Monotone (clampedQ a b μ) := by
    intro u₁ u₂ hle
    dsimp only [clampedQ]
    by_cases h10 : u₁ ≤ 0
    · rw [if_pos h10]
      by_cases h20 : u₂ ≤ 0
      · rw [if_pos h20]
      · rw [if_neg h20]
        by_cases h21 : 1 ≤ u₂
        · rw [if_pos h21]; exact hab
        · rw [if_neg h21]
          exact (quantile_mem_Icc hab hsupp ⟨lt_of_not_ge h20, lt_of_not_ge h21⟩).1
    · rw [if_neg h10]
      have h20 : ¬ u₂ ≤ 0 := fun h ↦ h10 (hle.trans h)
      rw [if_neg h20]
      by_cases h11 : 1 ≤ u₁
      · rw [if_pos h11, if_pos (h11.trans hle)]
      · rw [if_neg h11]
        by_cases h21 : 1 ≤ u₂
        · rw [if_pos h21]
          exact (quantile_mem_Icc hab hsupp ⟨lt_of_not_ge h10, lt_of_not_ge h11⟩).2
        · rw [if_neg h21]
          exact monotoneOn_quantile hsupp_Ici
            ⟨lt_of_not_ge h10, lt_of_not_ge h11⟩ ⟨lt_of_not_ge h20, lt_of_not_ge h21⟩ hle
  have hmem : ∀ u : ℝ, clampedQ a b μ u ∈ Icc a b := by
    intro u
    dsimp only [clampedQ]
    by_cases h0 : u ≤ 0
    · rw [if_pos h0]; exact ⟨le_rfl, hab⟩
    · rw [if_neg h0]
      by_cases h1 : 1 ≤ u
      · rw [if_pos h1]; exact ⟨hab, le_rfl⟩
      · rw [if_neg h1]; exact quantile_mem_Icc hab hsupp ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩
  have heq : ∀ u ∈ Ioo (0 : ℝ) 1, clampedQ a b μ u = quantile μ u := fun u hu ↦ by
    simp [clampedQ, not_le_of_gt hu.1, not_le_of_gt hu.2]
  have hZeq : ∀ u ∈ Icc (0 : ℝ) 1,
      quantileExposure (clampedQ a b μ) u = quantileExposure (quantile μ) u := by
    intro u hu
    rw [quantileExposure, quantileExposure, intervalIntegral.integral_of_le hu.1,
      intervalIntegral.integral_of_le hu.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
      rw [heq v ⟨hv.1, hv.2.trans_le hu.2⟩]
  have hΦeq : ∀ Φ : ℝ → ℝ,
      ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (clampedQ a b μ) u) =
        ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u) := by
    intro Φ
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [hZeq u ⟨hu.1.le, hu.2.le⟩]
  have hmean : ∫ v in (0 : ℝ)..1, clampedQ a b μ v = ∫ x, x ∂μ := by
    have hid : Integrable (fun x : ℝ ↦ x) μ := by
      have hrest : μ.restrict (Icc a b) = μ := Measure.restrict_eq_self_of_ae_mem hsupp
      rw [← hrest]
      exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_eq_integral_quantile hsupp_Ici hid,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ heq v hv
  exact ⟨hmono, hmem, heq, hZeq, hΦeq, hmean⟩

private theorem expNeg_props :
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
    have hd : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (Real.exp (-z) * -1) z :=
      ((hasDerivAt_id' z).neg).exp
    rw [hd.deriv]
    linarith [Real.exp_pos (-z)]

/-- **Inequality `(OD.1)` (core global `Φ` form)** (`\eqref{mps-dcx}`, Symmetric planned-exposure
ordering; `online.tex`, Online Appendix OD). -/
theorem propPlannedExposureOrdering (F₀ F₁ : RegularValueDist)
    (hmps : IsMeanPreservingSpread F₀.μ F₁.μ)
    (Φ : ℝ → ℝ) (hΦc : ContDiff ℝ 1 Φ) (hΦdec : Antitone Φ) (hΦcx : ConvexOn ℝ univ Φ) :
    Integrable (fun θ ↦ Φ (firstConcessionExposure F₀ θ)) (F₀.μ.prod F₀.μ) ∧
      Integrable (fun θ ↦ Φ (firstConcessionExposure F₁ θ)) (F₁.μ.prod F₁.μ) ∧
      (∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) ≤
        ∫ θ, Φ (firstConcessionExposure F₁ θ) ∂(F₁.μ.prod F₁.μ)) ∧
      (IsNontrivialComparison F₀.μ F₁.μ → (∀ z : ℝ, deriv Φ z < 0) →
        ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) <
          ∫ θ, Φ (firstConcessionExposure F₁ θ) ∂(F₁.μ.prod F₁.μ)) := by
  obtain ⟨hΦ_diff, _, _, _, hΦ_lin⟩ := phi_deriv_and_lip_bounds hΦc hΦdec hΦcx
  have hΦ_meas : Measurable Φ := hΦ_diff.continuous.measurable
  have hΦ_bdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C + D * z :=
    ⟨|Φ 0|, -deriv Φ 0, hΦ_lin⟩
  obtain ⟨hint₀, hexp₀⟩ := firstConcessionExposure_expectation_eq F₀ hΦ_meas hΦ_bdd
  obtain ⟨hint₁, hexp₁⟩ := firstConcessionExposure_expectation_eq F₁ hΦ_meas hΦ_bdd
  have hnn₀ : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ F₀.quantileFn v := fun v hv ↦
    F₀.θMin_nonneg.trans (F₀.quantileFn_mem_halfOpenSupport ⟨hv.1.le, hv.2⟩).1
  have hnn₁ : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ F₁.quantileFn v := fun v hv ↦
    F₁.θMin_nonneg.trans (F₁.quantileFn_mem_halfOpenSupport ⟨hv.1.le, hv.2⟩).1
  have hcum : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, (F₁.quantileFn v - F₀.quantileFn v) ≤ 0 :=
    (convexOrder_quantile_characterization F₀.measure_compl_Ici_zero F₁.measure_compl_Ici_zero
      F₀.integrable_id F₁.integrable_id hmps).2
  obtain ⟨_, _, hle, hlt⟩ := quantilePath_le_and_lt
    (measurable_quantileFn F₀) (measurable_quantileFn F₁) hnn₀ hnn₁
    F₀.integrableOn_quantileFn F₁.integrableOn_quantileFn hcum hΦc hΦdec hΦcx
  refine ⟨hint₀, hint₁, by rw [hexp₀, hexp₁]; exact hle, fun hnt hΦ'_neg ↦ ?_⟩
  obtain ⟨u₀, hu₀, hneg⟩ := exists_strict_neg_cumul_of_nontrivial
    F₀.measure_compl_Ici_zero F₁.measure_compl_Ici_zero
    F₀.integrable_id F₁.integrable_id hmps hnt
  rw [hexp₀, hexp₁]
  exact hlt ⟨u₀, hu₀, hneg⟩ hΦ'_neg

/-- **Theorem 1(i) (core `IsNontrivialComparison` form)** (`\ref{thm:info}`, alias `\ref{mps}`;
`main.tex`, Section 2.3, proved in Appendix B). -/
theorem thmInformationPeace (F₀ F₁ : RegularValueDist) (G : EscalationTech)
    (hmps : IsMeanPreservingSpread F₀.μ F₁.μ) :
    peaceProb G F₀ ≤ peaceProb G F₁ ∧
      (IsNontrivialComparison F₀.μ F₁.μ → peaceProb G F₀ < peaceProb G F₁) := by
  let Φ : ℝ → ℝ := fun z ↦ Real.exp (-z)
  obtain ⟨hΦc, hΦdec, hΦcx, hΦ'_neg⟩ := expNeg_props
  obtain ⟨_, _, hle, hlt⟩ := propPlannedExposureOrdering F₀ F₁ hmps Φ hΦc hΦdec hΦcx
  have hΦ_bdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C + D * z := by
    refine ⟨1, 0, fun z hz ↦ ?_⟩
    simp only [Φ, zero_mul, add_zero, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hΦ_meas : Measurable Φ := Real.continuous_exp.measurable.comp measurable_neg
  have hp₀ : peaceProb G F₀ = ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) := by
    rw [peaceProb_eq_quantilePeaceProb G F₀,
      (firstConcessionExposure_expectation_eq F₀ hΦ_meas hΦ_bdd).2]
    rfl
  have hp₁ : peaceProb G F₁ = ∫ θ, Φ (firstConcessionExposure F₁ θ) ∂(F₁.μ.prod F₁.μ) := by
    rw [peaceProb_eq_quantilePeaceProb G F₁,
      (firstConcessionExposure_expectation_eq F₁ hΦ_meas hΦ_bdd).2]
    rfl
  rw [hp₀, hp₁]
  exact ⟨hle, fun hnt ↦ hlt hnt hΦ'_neg⟩

/-! ### 6. Extremal Peace Evaluations and Proposition OE.1 -/

private theorem integral_one_sub_rpow (a b r : ℝ) (hr : 0 ≤ r) :
    ∫ u in a..b, (1 - u) ^ (1 + r) = ((1 - a) ^ (2 + r) - (1 - b) ^ (2 + r)) / (2 + r) := by
  have hr2 : (2 : ℝ) + r ≠ 0 := by linarith
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun w ↦ -(1 - w) ^ (2 + r) / (2 + r)) ((1 - u) ^ (1 + r)) u := by
    intro u _
    have h1 : HasDerivAt (fun w ↦ 1 - w) (-1) u := (hasDerivAt_id' u).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (2 + r)) ((2 + r) * (1 - u) ^ (2 + r - 1)) (1 - u) :=
      Real.hasDerivAt_rpow_const (Or.inr (by linarith))
    have h3 := (h2.comp u h1).neg.div_const (2 + r)
    have halg : -((2 + r) * (1 - u) ^ (2 + r - 1) * -1) / (2 + r) = (1 - u) ^ (1 + r) := by
      rw [show (2 : ℝ) + r - 1 = 1 + r by ring]
      field_simp [hr2]
    rwa [halg] at h3
  have hcont : Continuous (fun u : ℝ ↦ (1 - u) ^ (1 + r)) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)]
  ring

private theorem integral_const_div_one_sub {a b : ℝ} (hab : a ≤ b) (hb1 : b < 1) (c : ℝ) :
    ∫ v in a..b, c / (1 - v) = c * (Real.log (1 - a) - Real.log (1 - b)) := by
  have hd : ∀ v ∈ uIcc a b, HasDerivAt (fun w ↦ -c * Real.log (1 - w)) (c / (1 - v)) v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    have hv1 : 0 < 1 - v := by linarith [hv.2, hb1]
    have h1 : HasDerivAt (fun w ↦ 1 - w) (-1) v := (hasDerivAt_id' v).const_sub 1
    have h2 := (h1.log hv1.ne').const_mul (-c)
    have halg : -c * (-1 / (1 - v)) = c / (1 - v) := by ring
    rwa [halg] at h2
  have hcont : ContinuousOn (fun v ↦ c / (1 - v)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun v hv ↦ (by linarith [hv.2, hb1] : (0 : ℝ) < 1 - v).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  ring

private theorem quantilePeaceFunctional_const {m : ℝ} (hm : 0 ≤ m) :
    quantilePeaceFunctional (fun _ ↦ m) = 2 / (2 + m) := by
  have hcongr : ∫ u in (0 : ℝ)..1, (1 - u) * quantileSurvival (fun _ ↦ m) u =
      ∫ u in (0 : ℝ)..1, (1 - u) ^ (1 + m) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hZ : quantileExposure (fun _ ↦ m) u = -m * Real.log (1 - u) := by
      rw [quantileExposure, integral_const_div_one_sub hu.1.le hu.2 m]
      simp
    simp only [quantileSurvival, hZ]
    rw [show -(-m * Real.log (1 - u)) = Real.log (1 - u) * m by ring,
      ← Real.rpow_def_of_pos h1u m]
    have hpow := Real.rpow_add h1u 1 m
    rw [Real.rpow_one] at hpow
    exact hpow.symm
  rw [quantilePeaceFunctional, hcongr, integral_one_sub_rpow 0 1 m hm, sub_zero, sub_self,
    Real.one_rpow, Real.zero_rpow (by linarith : (2 : ℝ) + m ≠ 0)]
  ring

private theorem quantilePeaceFunctional_twoStep {θMin θMax π : ℝ} (h0 : 0 ≤ θMin)
    (hlt : θMin < θMax) (hπ : π ∈ Icc (0 : ℝ) 1) :
    quantilePeaceFunctional (fun u ↦ if u < 1 - π then θMin else θMax) =
      (1 - π ^ (2 + θMin)) * (2 / (2 + θMin)) + π ^ (2 + θMin) * (2 / (2 + θMax)) := by
  let ν : ℝ → ℝ := fun u ↦ if u < 1 - π then θMin else θMax
  have hMax0 : 0 ≤ θMax := h0.trans hlt.le
  have hν_mono : Monotone ν := by
    intro u₁ u₂ hle
    dsimp only [ν]
    by_cases h₂ : u₂ < 1 - π
    · rw [if_pos (hle.trans_lt h₂), if_pos h₂]
    · rw [if_neg h₂]
      split_ifs <;> linarith
  have hν_bdd : ∀ v : ℝ, ν v ∈ Icc 0 θMax := fun v ↦ by
    dsimp only [ν]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨hZnn, _, hZcont, _⟩ := quantileExposure_props_of_bdd hν_mono.measurable hMax0 hν_bdd
  let g : ℝ → ℝ := fun u ↦ (1 - u) * quantileSurvival ν u
  have hg_iv : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable g volume a b := by
    intro a b ha hb
    have hg_cont : ContinuousOn g (Ioo (0 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).mul
        (Real.continuous_exp.comp_continuousOn ((hZcont.mono Ioo_subset_Ico_self).neg))
    have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume := by
      refine Integrable.of_bound (hg_cont.aestronglyMeasurable measurableSet_Ioo) 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hsurv_le : quantileSurvival ν u ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hZnn u hu_Ico))
      have hsurv_nn : 0 ≤ quantileSurvival ν u := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_pos.mpr hu.2).le hsurv_nn)]
      nlinarith [hu.1]
    have h01 : IntervalIntegrable g volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg_int
    exact h01.mono_set ((uIcc_subset_Icc ha hb).trans (uIcc_of_le zero_le_one).symm.subset)
  have hc_mem : 1 - π ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hπ.2], by linarith [hπ.1]⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_iv 0 (1 - π) ⟨le_rfl, zero_le_one⟩ hc_mem)
    (hg_iv (1 - π) 1 hc_mem ⟨zero_le_one, le_rfl⟩)
  have hpart1 : 2 * ∫ u in (0 : ℝ)..(1 - π), g u =
      (1 - π ^ (2 + θMin)) * (2 / (2 + θMin)) := by
    rcases hc_mem.1.eq_or_lt with h1π | h1π_pos
    · have hπ1 : π = 1 := by linarith
      rw [← h1π, intervalIntegral.integral_same, mul_zero, hπ1, Real.one_rpow, sub_self, zero_mul]
    · have hcongr : ∫ u in (0 : ℝ)..(1 - π), g u =
          ∫ u in (0 : ℝ)..(1 - π), (1 - u) ^ (1 + θMin) := by
        rw [intervalIntegral.integral_of_le hc_mem.1, intervalIntegral.integral_of_le hc_mem.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hu1 : u < 1 := hu.2.trans_le hc_mem.2
        have h1u : 0 < 1 - u := sub_pos.mpr hu1
        have hZ : quantileExposure ν u = -θMin * Real.log (1 - u) := by
          have heq : ∫ v in (0 : ℝ)..u, ν v / (1 - v) = ∫ v in (0 : ℝ)..u, θMin / (1 - v) := by
            rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
            simp [ν, if_pos (hv.2.trans hu.2)]
          rw [quantileExposure, heq, integral_const_div_one_sub hu.1.le hu1 θMin]
          simp
        dsimp only [g, quantileSurvival]
        rw [hZ, show -(-θMin * Real.log (1 - u)) = Real.log (1 - u) * θMin by ring,
          ← Real.rpow_def_of_pos h1u θMin]
        have hpow := Real.rpow_add h1u 1 θMin
        rw [Real.rpow_one] at hpow
        exact hpow.symm
      rw [hcongr, integral_one_sub_rpow 0 (1 - π) θMin h0, sub_zero, Real.one_rpow,
        show 1 - (1 - π) = π by ring]
      ring
  have hpart2 : 2 * ∫ u in (1 - π)..(1 : ℝ), g u =
      π ^ (2 + θMin) * (2 / (2 + θMax)) := by
    rcases hπ.1.eq_or_lt with hπ0 | hπ_pos
    · rw [← hπ0, sub_zero, intervalIntegral.integral_same, mul_zero,
        Real.zero_rpow (by linarith : (2 : ℝ) + θMin ≠ 0), zero_mul]
    · have hcongr : ∫ u in (1 - π)..(1 : ℝ), g u =
          ∫ u in (1 - π)..(1 : ℝ), π ^ (θMin - θMax) * (1 - u) ^ (1 + θMax) := by
        rw [intervalIntegral.integral_of_le hc_mem.2, intervalIntegral.integral_of_le hc_mem.2,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hu0 : 0 ≤ u := hc_mem.1.trans hu.1.le
        have h1u : 0 < 1 - u := sub_pos.mpr hu.2
        have hZ_iv := (intervalIntegrable_and_bound_div_one_sub hν_mono.measurable hMax0
          (fun v ↦ by rw [abs_of_nonneg (hν_bdd v).1]; exact (hν_bdd v).2) ⟨hu0, hu.2⟩).1
        have hZ1_iv : IntervalIntegrable (fun v ↦ ν v / (1 - v)) volume 0 (1 - π) :=
          hZ_iv.mono_set ((uIcc_subset_Icc ⟨le_rfl, hu0⟩ ⟨hc_mem.1, hu.1.le⟩).trans
            (uIcc_of_le hu0).symm.subset)
        have hZ2_iv : IntervalIntegrable (fun v ↦ ν v / (1 - v)) volume (1 - π) u :=
          hZ_iv.mono_set ((uIcc_subset_Icc ⟨hc_mem.1, hu.1.le⟩ ⟨hu0, le_rfl⟩).trans
            (uIcc_of_le hu0).symm.subset)
        have hZ_split := intervalIntegral.integral_add_adjacent_intervals hZ1_iv hZ2_iv
        have hZ1 : ∫ v in (0 : ℝ)..(1 - π), ν v / (1 - v) = -θMin * Real.log π := by
          have heq : ∫ v in (0 : ℝ)..(1 - π), ν v / (1 - v) =
              ∫ v in (0 : ℝ)..(1 - π), θMin / (1 - v) := by
            rw [intervalIntegral.integral_of_le hc_mem.1, intervalIntegral.integral_of_le hc_mem.1,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by simp [ν, if_pos hv.2]
          rw [heq, integral_const_div_one_sub hc_mem.1 (by linarith : 1 - π < 1) θMin,
            show 1 - (1 - π) = π by ring]
          simp
        have hZ2 : ∫ v in (1 - π)..u, ν v / (1 - v) =
            θMax * (Real.log π - Real.log (1 - u)) := by
          have heq : ∫ v in (1 - π)..u, ν v / (1 - v) =
              ∫ v in (1 - π)..u, θMax / (1 - v) := by
            rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
              simp [ν, if_neg (not_lt.mpr hv.1.le)]
          rw [heq, integral_const_div_one_sub hu.1.le hu.2 θMax,
            show 1 - (1 - π) = π by ring]
        have hZ : quantileExposure ν u =
            -θMin * Real.log π + θMax * (Real.log π - Real.log (1 - u)) := by
          rw [quantileExposure, ← hZ_split, hZ1, hZ2]
        dsimp only [g, quantileSurvival]
        rw [hZ, show -(-θMin * Real.log π + θMax * (Real.log π - Real.log (1 - u))) =
            Real.log π * (θMin - θMax) + Real.log (1 - u) * θMax by ring,
          Real.exp_add, ← Real.rpow_def_of_pos hπ_pos (θMin - θMax),
          ← Real.rpow_def_of_pos h1u θMax]
        have hpow := Real.rpow_add h1u 1 θMax
        rw [Real.rpow_one] at hpow
        calc
          (1 - u) * (π ^ (θMin - θMax) * (1 - u) ^ θMax)
              = π ^ (θMin - θMax) * ((1 - u) * (1 - u) ^ θMax) := by ring
          _ = π ^ (θMin - θMax) * (1 - u) ^ (1 + θMax) := by rw [← hpow]
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_one_sub_rpow (1 - π) 1 θMax hMax0, show 1 - (1 - π) = π by ring, sub_self,
        Real.zero_rpow (by linarith : (2 : ℝ) + θMax ≠ 0), sub_zero]
      have hpow_π : π ^ (θMin - θMax) * π ^ (2 + θMax) = π ^ (2 + θMin) := by
        rw [← Real.rpow_add hπ_pos, show θMin - θMax + (2 + θMax) = 2 + θMin by ring]
      calc
        2 * (π ^ (θMin - θMax) * (π ^ (2 + θMax) / (2 + θMax)))
            = (π ^ (θMin - θMax) * π ^ (2 + θMax)) * (2 / (2 + θMax)) := by ring
        _ = π ^ (2 + θMin) * (2 / (2 + θMax)) := by rw [hpow_π]
  rw [quantilePeaceFunctional, ← hsplit, mul_add, hpart1, hpart2]

/-- **Proposition OE.1** (`\ref{maxminsp}`, Bounds on the probability of peace; `online.tex`,
Online Appendix OE). -/
theorem corPeaceBounds (θMin θMax : ℝ) (h0 : 0 ≤ θMin) (hlt : θMin < θMax)
    (μ_F : Measure ℝ) [IsProbabilityMeasure μ_F] (hsupp : μ_F (Icc θMin θMax)ᶜ = 0) :
    let m := ∫ x, x ∂μ_F
    let π := (m - θMin) / (θMax - θMin)
    2 / (2 + m) ≤ quantilePeaceProb μ_F ∧
      quantilePeaceProb μ_F ≤
        (1 - π ^ (2 + θMin)) * (2 / (2 + θMin)) + π ^ (2 + θMin) * (2 / (2 + θMax)) ∧
      (∀ (F : RegularValueDist) (G : EscalationTech),
        F.μ = μ_F → peaceProb G F = quantilePeaceProb μ_F) := by
  intro m π
  have hMax0 : 0 ≤ θMax := h0.trans hlt.le
  obtain ⟨hν_mono, hν_mem, _, _, hΦeq_F, hν_mean⟩ := clampedQ_props hlt.le hsupp
  let νF := clampedQ θMin θMax μ_F
  have hν_bdd : ∀ v : ℝ, νF v ∈ Icc 0 θMax := fun v ↦
    ⟨h0.trans (hν_mem v).1, (hν_mem v).2⟩
  have hν_iv : ∀ a b : ℝ, IntervalIntegrable νF volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := θMax)).mono_fun'
      hν_mono.measurable.aestronglyMeasurable ?_
    exact Eventually.of_forall fun v ↦ show ‖νF v‖ ≤ θMax by
      rw [Real.norm_eq_abs, abs_of_nonneg (hν_bdd v).1]; exact (hν_bdd v).2
  have hm_eq : ∫ v in (0 : ℝ)..1, νF v = m := hν_mean
  have hm_mem : m ∈ Icc θMin θMax := by
    rw [← hm_eq]
    refine ⟨?_, ?_⟩
    · have hle : ∫ _ in (0 : ℝ)..1, θMin ≤ ∫ v in (0 : ℝ)..1, νF v :=
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (hν_iv 0 1)
          fun v _ ↦ (hν_mem v).1
      simpa using hle
    · have hle : ∫ v in (0 : ℝ)..1, νF v ≤ ∫ _ in (0 : ℝ)..1, θMax :=
        intervalIntegral.integral_mono_on zero_le_one (hν_iv 0 1) intervalIntegrable_const
          fun v _ ↦ (hν_mem v).2
      simpa using hle
  have hm0 : 0 ≤ m := h0.trans hm_mem.1
  have hπ_mem : π ∈ Icc (0 : ℝ) 1 := by
    have hdiff : 0 < θMax - θMin := sub_pos.mpr hlt
    exact ⟨div_nonneg (sub_nonneg.mpr hm_mem.1) hdiff.le,
      (div_le_one hdiff).mpr (by linarith [hm_mem.2])⟩
  let Φ : ℝ → ℝ := fun z ↦ Real.exp (-z)
  obtain ⟨hΦc, hΦdec, hΦcx, _⟩ := expNeg_props
  have hqp_eq : quantilePeaceProb μ_F = quantilePeaceFunctional νF := by
    unfold quantilePeaceProb quantilePeaceFunctional quantileSurvival
    rw [hΦeq_F Φ]
  -- 1. Lower bound via ν_low := fun _ ↦ m
  have hlow : 2 / (2 + m) ≤ quantilePeaceProb μ_F := by
    have hcum_low : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, (νF v - m) ≤ 0 := by
      intro u hu
      let I₁ := ∫ v in (0 : ℝ)..u, νF v
      let I₂ := ∫ v in u..(1 : ℝ), νF v
      have h1 : I₁ ≤ u * νF u := by
        have hle := intervalIntegral.integral_mono_on hu.1 (hν_iv 0 u) intervalIntegrable_const
          fun v hv ↦ hν_mono hv.2
        simpa [I₁] using hle
      have h2 : (1 - u) * νF u ≤ I₂ := by
        have hle := intervalIntegral.integral_mono_on hu.2 intervalIntegrable_const (hν_iv u 1)
          fun v hv ↦ hν_mono hv.1
        simpa [I₂] using hle
      have hsum : I₁ + I₂ = m := by
        simpa [I₁, I₂, hm_eq] using
          intervalIntegral.integral_add_adjacent_intervals (hν_iv 0 u) (hν_iv u 1)
      have hprod1 : (1 - u) * I₁ ≤ (1 - u) * (u * νF u) :=
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu.2)
      have hprod2 : u * ((1 - u) * νF u) ≤ u * I₂ :=
        mul_le_mul_of_nonneg_left h2 hu.1
      have hI₁_le : I₁ ≤ u * m := by
        calc
          I₁ = (1 - u) * I₁ + u * I₁ := by ring
          _ ≤ (1 - u) * (u * νF u) + u * I₁ := add_le_add_left hprod1 _
          _ = u * ((1 - u) * νF u) + u * I₁ := by ring
          _ ≤ u * I₂ + u * I₁ := add_le_add_left hprod2 _
          _ = u * (I₁ + I₂) := by ring
          _ = u * m := by rw [hsum]
      rw [intervalIntegral.integral_sub (hν_iv 0 u) intervalIntegrable_const]
      change I₁ - ∫ _ in (0 : ℝ)..u, m ≤ 0
      have hconst : ∫ _ in (0 : ℝ)..u, m = u * m := by simp
      linarith
    have hνF_int : IntegrableOn νF (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hν_iv 0 1)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ m) (Ioo (0 : ℝ) 1) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hle := (quantilePath_le_and_lt measurable_const hν_mono.measurable
      (fun _ _ ↦ hm0) (fun v _ ↦ (hν_bdd v).1) hconst_int hνF_int hcum_low hΦc hΦdec hΦcx).2.2.1
    rw [← quantilePeaceFunctional_const hm0, hqp_eq]
    exact hle
  -- 2. Upper bound via ν_high := fun u ↦ if u < 1 - π then θMin else θMax
  have hhigh : quantilePeaceProb μ_F ≤
      (1 - π ^ (2 + θMin)) * (2 / (2 + θMin)) + π ^ (2 + θMin) * (2 / (2 + θMax)) := by
    let νH : ℝ → ℝ := fun u ↦ if u < 1 - π then θMin else θMax
    have hνH_mono : Monotone νH := by
      intro u₁ u₂ hle
      dsimp only [νH]
      by_cases h₂ : u₂ < 1 - π
      · rw [if_pos (hle.trans_lt h₂), if_pos h₂]
      · rw [if_neg h₂]; split_ifs <;> linarith
    have hνH_bdd : ∀ v : ℝ, νH v ∈ Icc 0 θMax := fun v ↦ by
      dsimp only [νH]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hνH_iv : ∀ a b : ℝ, IntervalIntegrable νH volume a b := by
      intro a b
      refine (intervalIntegrable_const (c := θMax)).mono_fun'
        hνH_mono.measurable.aestronglyMeasurable ?_
      exact Eventually.of_forall fun v ↦ show ‖νH v‖ ≤ θMax by
        rw [Real.norm_eq_abs, abs_of_nonneg (hνH_bdd v).1]; exact (hνH_bdd v).2
    have hc_mem : 1 - π ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hπ_mem.2], by linarith [hπ_mem.1]⟩
    have hνH_mean : ∫ v in (0 : ℝ)..1, νH v = m := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hνH_iv 0 (1 - π)) (hνH_iv (1 - π) 1)]
      have hp1 : ∫ v in (0 : ℝ)..(1 - π), νH v = (1 - π) * θMin := by
        rw [intervalIntegral.integral_of_le hc_mem.1, integral_Ioc_eq_integral_Ioo]
        have heq : ∫ v in Ioo (0 : ℝ) (1 - π), νH v = ∫ _ in Ioo (0 : ℝ) (1 - π), θMin :=
          setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by simp [νH, if_pos hv.2]
        rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc_mem.1]
        simp
      have hp2 : ∫ v in (1 - π)..(1 : ℝ), νH v = π * θMax := by
        rw [intervalIntegral.integral_of_le hc_mem.2, integral_Ioc_eq_integral_Ioo]
        have heq : ∫ v in Ioo (1 - π) (1 : ℝ), νH v = ∫ _ in Ioo (1 - π) (1 : ℝ), θMax :=
          setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
            simp [νH, if_neg (not_lt.mpr hv.1.le)]
        rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc_mem.2]
        simp [show 1 - (1 - π) = π by ring]
      have hdiff : θMax - θMin ≠ 0 := (sub_pos.mpr hlt).ne'
      rw [hp1, hp2]
      dsimp only [π]
      field_simp [hdiff]
      ring
    have hcum_high : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, (νH v - νF v) ≤ 0 := by
      intro u hu
      rcases le_total u (1 - π) with hle_c | hge_c
      · rw [intervalIntegral.integral_of_le hu.1, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_nonpos measurableSet_Ioo fun v hv ↦ ?_
        have hlt_c : v < 1 - π := hv.2.trans_le hle_c
        simp only [νH, if_pos hlt_c, sub_nonpos]
        exact (hν_mem v).1
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((hνH_iv 0 u).sub (hν_iv 0 u)) ((hνH_iv u 1).sub (hν_iv u 1))
        have htot : ∫ v in (0 : ℝ)..1, (νH v - νF v) = 0 := by
          rw [intervalIntegral.integral_sub (hνH_iv 0 1) (hν_iv 0 1), hνH_mean, hm_eq, sub_self]
        rw [htot] at hsplit
        have htail : 0 ≤ ∫ v in u..(1 : ℝ), (νH v - νF v) := by
          rw [intervalIntegral.integral_of_le hu.2, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_nonneg measurableSet_Ioo fun v hv ↦ ?_
          have hnlt_c : ¬ v < 1 - π := not_lt.mpr (hge_c.trans hv.1.le)
          simp only [νH, if_neg hnlt_c, sub_nonneg]
          exact (hν_mem v).2
        linarith
    have hνF_int : IntegrableOn νF (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hν_iv 0 1)
    have hνH_int : IntegrableOn νH (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hνH_iv 0 1)
    have hle := (quantilePath_le_and_lt hν_mono.measurable hνH_mono.measurable
      (fun v _ ↦ (hν_bdd v).1) (fun v _ ↦ (hνH_bdd v).1) hνF_int hνH_int
      hcum_high hΦc hΦdec hΦcx).2.2.1
    rw [hqp_eq, ← quantilePeaceFunctional_twoStep h0 hlt hπ_mem]
    exact hle
  refine ⟨hlow, hhigh, fun F G hμ ↦ ?_⟩
  rw [peaceProb_eq_quantilePeaceProb G F, hμ]

end

end Escalation
