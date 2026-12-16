/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.AsymPeaceFormula
import Escalation.Proofs.GlobalPeace
import Escalation.Proofs.SufficientConditions
import Escalation.Proofs.SymmetricPeace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Local One-Sided Robustness at Symmetry, First-Order Comparison, and Contraction Reversal

Proves Theorem 3(i) (`\ref{onesided}`; `main.tex`, Section 2.3 & Appendix D) and its Online
Appendix OD companions (`online.tex`, Online Appendix OD):
* **Lemma OD.2** (`lemmaOnesidedHalfComparison_core`, `\ref{onesided-half}`): first-order
  comparison of one-sided and two-sided effects (`\eqref{onesided-half-identity}` and
  `\eqref{onesided-half-general}`);
* **Remark OD.3** (`remOnesidedReverse_part1_core` and `remOnesidedReverse_uniform23`,
  `\ref{rem:onesided-reverse}`): behavior under small mean-preserving contractions ($\eta < 0$) and
  the uniform-on-$[2, 3]$ polynomial witness when $\underline\theta > 0$;
* **Theorem 3(i)** (`thmLocalOnesidedPartOne`, `\ref{onesided}`): local one-sided spreads at
  symmetry strictly raise the selected probability of peace without Assumption 2.
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Interval

/-! ## 1. Perturbed `RegularValueDist` Family, Moments of `δ`, and Measure Invariance -/

private theorem integrableOn_mul_f_and_mean (F : RegularValueDist) :
    IntegrableOn (fun x ↦ x * F.f x) F.interiorInterval volume ∧
      ∫ x in F.interiorInterval, x * F.f x = F.mean := by
  have hm := F.isOpen_interiorInterval.measurableSet
  have hcont : ContinuousOn (fun x ↦ x * F.f x) F.interiorInterval :=
    continuousOn_id.mul F.f_continuousOn
  refine ⟨⟨hcont.aestronglyMeasurable hm, ?_⟩, (F.integral_eq_integral_f (fun x ↦ x)).symm⟩
  rw [HasFiniteIntegral]
  have hd_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (F.f x))
      (volume.restrict F.interiorInterval) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (F.f_continuousOn.aemeasurable hm)
  have hid := F.integrable_id.hasFiniteIntegral
  rw [HasFiniteIntegral, F.μ_eq_withDensity, ← RegularValueDist.interiorInterval,
    lintegral_withDensity_eq_lintegral_mul₀ hd_meas continuous_enorm.measurable.aemeasurable] at hid
  have hcongr : (fun x ↦ ‖x * F.f x‖ₑ) =ᵐ[volume.restrict F.interiorInterval]
      ((fun x ↦ ENNReal.ofReal (F.f x)) * fun x ↦ ‖x‖ₑ) := by
    filter_upwards [ae_restrict_mem hm] with x hx
    simp only [Pi.mul_apply]
    have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx.1 hx.2).le
    rw [Real.enorm_eq_ofReal hx_nn, Real.enorm_eq_ofReal (mul_nonneg hx_nn hf_nn),
      ← ENNReal.ofReal_mul hf_nn, mul_comm]
  rwa [lintegral_congr_ae hcongr]

private theorem integrableOn_survivalFn_and_mul_le_tail (F : RegularValueDist) :
    IntegrableOn F.survivalFn F.interiorInterval volume ∧
      (∀ x ∈ F.halfOpenSupport,
        x * F.survivalFn x ≤ ∫ y in {y : ℝ | x < y ∧ ENNReal.ofReal y < F.θMax}, y * F.f y) ∧
      (∀ x ∈ F.halfOpenSupport, x * F.survivalFn x ≤ F.mean) := by
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨hxf_int, hxf_mean⟩ := integrableOn_mul_f_and_mean F
  have htail : ∀ x ∈ F.halfOpenSupport,
      x * F.survivalFn x ≤ ∫ y in {y : ℝ | x < y ∧ ENNReal.ofReal y < F.θMax}, y * F.f y := by
    intro x hx
    let U := {y : ℝ | x < y ∧ ENNReal.ofReal y < F.θMax}
    have hU_meas : MeasurableSet U :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hU_sub : U ⊆ F.interiorInterval := fun y hy ↦ ⟨hx.1.trans_lt hy.1, hy.2⟩
    rw [F.survivalFn_eq_setIntegral_upper hx.1, ← integral_const_mul]
    refine setIntegral_mono_on ((F.integrableOn_f.mono_set hU_sub).const_mul x)
      (hxf_int.mono_set hU_sub) hU_meas fun y hy ↦ ?_
    exact mul_le_mul_of_nonneg_right hy.1.le (F.f_pos y (hx.1.trans_lt hy.1) hy.2).le
  have hmean : ∀ x ∈ F.halfOpenSupport, x * F.survivalFn x ≤ F.mean := by
    intro x hx
    let U := {y : ℝ | x < y ∧ ENNReal.ofReal y < F.θMax}
    have hU_sub : U ⊆ F.interiorInterval := fun y hy ↦ ⟨hx.1.trans_lt hy.1, hy.2⟩
    have hnn : 0 ≤ᵐ[volume.restrict F.interiorInterval] fun y ↦ y * F.f y := by
      filter_upwards [ae_restrict_mem hm] with y hy
      exact mul_nonneg (F.θMin_nonneg.trans hy.1.le) (F.f_pos y hy.1 hy.2).le
    exact (htail x hx).trans ((setIntegral_mono_set hxf_int hnn hU_sub.eventuallyLE).trans_eq
      hxf_mean)
  have hS_int : IntegrableOn F.survivalFn F.interiorInterval volume := by
    classical
    refine ⟨F.continuous_survivalFn.continuousOn.aestronglyMeasurable hm, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let mI := volume.restrict F.interiorInterval
    let cf := F.interiorInterval.piecewise F.f (fun _ ↦ 0)
    have hfc : ContinuousOn F.f F.interiorInterval := F.f_continuousOn
    have hcf_meas : Measurable cf := hfc.measurable_piecewise continuousOn_const hm
    let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.1 < p.2}.indicator
      (fun p ↦ ENNReal.ofReal (cf p.2))
    have hK_meas : Measurable K :=
      (ENNReal.measurable_ofReal.comp (hcf_meas.comp measurable_snd)).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    have hslice_x : ∀ x ∈ F.interiorInterval, ‖F.survivalFn x‖ₑ = ∫⁻ y, K (x, y) ∂mI := by
      intro x hx
      have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
      let U := {y : ℝ | x < y ∧ ENNReal.ofReal y < F.θMax}
      have hU_sub : U ⊆ F.interiorInterval := fun y hy ↦ ⟨hx.1.trans hy.1, hy.2⟩
      have hU_eq : Ioi x ∩ F.interiorInterval = U := by
        ext y; simp only [mem_inter_iff, mem_Ioi, RegularValueDist.interiorInterval, mem_ofPred_eq,
          U]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hx.1.trans h.1, h.2⟩⟩
      have hU_meas : MeasurableSet U := hU_eq ▸ measurableSet_Ioi.inter hm
      have hnn_f : 0 ≤ᵐ[volume.restrict U] F.f := by
        filter_upwards [ae_restrict_mem hU_meas] with y hy
        exact (F.f_pos y (hx.1.trans hy.1) hy.2).le
      rw [Real.enorm_eq_ofReal hS_nn, F.survivalFn_eq_setIntegral_upper hx.1.le,
        ofReal_integral_eq_lintegral_ofReal (F.integrableOn_f.mono_set hU_sub) hnn_f]
      have hcongr : ∀ y ∈ F.interiorInterval, K (x, y) =
          (Ioi x).indicator (fun y ↦ ENNReal.ofReal (F.f y)) y := by
        intro y hy
        by_cases hxy : x < y <;> simp [K, hxy, cf, piecewise_eq_of_mem _ _ _ hy]
      rw [setLIntegral_congr_fun hm hcongr, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hU_eq]
    have hae_x : (fun x ↦ ‖F.survivalFn x‖ₑ) =ᵐ[mI] fun x ↦ ∫⁻ y, K (x, y) ∂mI := by
      filter_upwards [ae_restrict_mem hm] with x hx using hslice_x x hx
    change (∫⁻ x, ‖F.survivalFn x‖ₑ ∂mI) < ⊤
    rw [lintegral_congr_ae hae_x, ← lintegral_prod _ hK_meas.aemeasurable,
      lintegral_prod_symm _ hK_meas.aemeasurable]
    have hslice_y : (fun y ↦ ∫⁻ x, K (x, y) ∂mI) ≤ᵐ[mI] fun y ↦ ‖y * F.f y‖ₑ := by
      filter_upwards [ae_restrict_mem hm] with y hy
      have hy_nn : 0 ≤ y := F.θMin_nonneg.trans hy.1.le
      have hf_nn : 0 ≤ F.f y := (F.f_pos y hy.1 hy.2).le
      have hind : ∀ x ∈ F.interiorInterval, K (x, y) =
          (Iio y).indicator (fun _ ↦ ENNReal.ofReal (F.f y)) x := by
        intro x _
        by_cases hxy : x < y <;> simp [K, hxy, cf, piecewise_eq_of_mem _ _ _ hy]
      have hset : Iio y ∩ F.interiorInterval = Ioo F.θMin y := by
        ext x; simp only [mem_inter_iff, mem_Iio, RegularValueDist.interiorInterval, mem_ofPred_eq,
          mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩,
          fun h ↦ ⟨h.2, h.1, (ENNReal.ofReal_le_ofReal h.2.le).trans_lt hy.2⟩⟩
      rw [setLIntegral_congr_fun hm hind, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hset, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, mul_comm,
        ← ENNReal.ofReal_mul (sub_pos.mpr hy.1).le, Real.enorm_eq_ofReal (mul_nonneg hy_nn hf_nn)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (sub_le_self y F.θMin_nonneg) hf_nn)
    exact lt_of_le_of_lt (lintegral_mono_ae hslice_y) hxf_int.2
  exact ⟨hS_int, htail, hmean⟩

private theorem perturbedDensity_aux (F : RegularValueDist) (δ : ℝ → ℝ)
    (hδ_cont : ContinuousOn δ F.interiorInterval) {K : ℝ} (hK : 0 ≤ K)
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hδ_zero : ∫ x in F.interiorInterval, δ x = 0)
    (η : ℝ) (hη : |η| < 1 / (4 * (K + 1))) :
    (∀ x, F.θMin < x → ENNReal.ofReal x < F.θMax → 0 < F.f x + η * δ x) ∧
      IsProbabilityMeasure (perturbedDensityMeasure F δ η) ∧
      Integrable id (perturbedDensityMeasure F δ η) := by
  let S := F.interiorInterval
  have hS_meas : MeasurableSet S := F.isOpen_interiorInterval.measurableSet
  have hK1 : 0 < K + 1 := by linarith
  have hηK : |η| * K ≤ 1 / 4 := by
    calc |η| * K ≤ (1 / (4 * (K + 1))) * (K + 1) :=
          mul_le_mul hη.le (by linarith) hK (by positivity)
      _ = 1 / 4 := by field_simp [hK1.ne']
  let f_η : ℝ → ℝ := fun x ↦ F.f x + η * δ x
  have hf_cont : ContinuousOn f_η S := F.f_continuousOn.add (continuousOn_const.mul hδ_cont)
  have hf_bounds : ∀ x ∈ S, (3 / 4 : ℝ) * F.f x ≤ f_η x ∧ f_η x ≤ (5 / 4 : ℝ) * F.f x := by
    intro x hx
    have hf_pos := F.f_pos x hx.1 hx.2
    have habs : |η * δ x| ≤ (1 / 4 : ℝ) * F.f x := by
      rw [abs_mul]
      calc |η| * |δ x| ≤ |η| * (K * F.f x) :=
            mul_le_mul_of_nonneg_left (hδ_bdd x hx) (abs_nonneg _)
        _ = (|η| * K) * F.f x := by ring
        _ ≤ (1 / 4 : ℝ) * F.f x := mul_le_mul_of_nonneg_right hηK hf_pos.le
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by dsimp [f_η]; linarith, by dsimp [f_η]; linarith⟩
  have hf_pos : ∀ x, F.θMin < x → ENNReal.ofReal x < F.θMax → 0 < f_η x := by
    intro x hx1 hx2
    linarith [(hf_bounds x ⟨hx1, hx2⟩).1, F.f_pos x hx1 hx2]
  have hδ_int : IntegrableOn δ S volume := by
    refine (F.integrableOn_f.const_mul K).mono' (hδ_cont.aestronglyMeasurable hS_meas) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    rw [Real.norm_eq_abs]; exact hδ_bdd x hx
  have hf_int : IntegrableOn f_η S volume := F.integrableOn_f.add (hδ_int.const_mul η)
  have hf_nn : 0 ≤ᵐ[volume.restrict S] f_η := by
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    exact show 0 ≤ f_η x from (hf_pos x hx.1 hx.2).le
  have hf_prob : ∫ x in S, f_η x = 1 := by
    change ∫ x in S, (F.f x + η * δ x) = 1
    rw [integral_add F.integrableOn_f (hδ_int.const_mul η), integral_const_mul,
      F.integral_f_eq_one, hδ_zero, mul_zero, add_zero]
  obtain ⟨hxf_int, _⟩ := integrableOn_mul_f_and_mean F
  have hxf_η_int : IntegrableOn (fun x ↦ x * f_η x) S volume := by
    refine (hxf_int.const_mul (5 / 4 : ℝ)).mono'
      ((continuousOn_id.mul hf_cont).aestronglyMeasurable hS_meas) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
    have hfη_nn : 0 ≤ f_η x := (hf_pos x hx.1 hx.2).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx_nn hfη_nn)]
    calc x * f_η x ≤ x * ((5 / 4 : ℝ) * F.f x) :=
          mul_le_mul_of_nonneg_left (hf_bounds x hx).2 hx_nn
      _ = (5 / 4 : ℝ) * (x * F.f x) := by ring
  refine ⟨hf_pos, ⟨?_⟩, measurable_id.aestronglyMeasurable, ?_⟩
  · rw [perturbedDensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, hf_prob, ENNReal.ofReal_one]
  · rw [HasFiniteIntegral, perturbedDensityMeasure]
    dsimp only [id_eq]
    have hd_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (f_η x)) (volume.restrict S) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hf_cont.aemeasurable hS_meas)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hd_meas continuous_enorm.measurable.aemeasurable]
    have hcongr : ((fun x ↦ ENNReal.ofReal (f_η x)) * fun x ↦ ‖x‖ₑ) =ᵐ[volume.restrict S]
        fun x ↦ ‖x * f_η x‖ₑ := by
      filter_upwards [ae_restrict_mem hS_meas] with x hx
      simp only [Pi.mul_apply]
      have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
      have hfη_nn : 0 ≤ f_η x := (hf_pos x hx.1 hx.2).le
      rw [Real.enorm_eq_ofReal hx_nn, Real.enorm_eq_ofReal (mul_nonneg hx_nn hfη_nn),
        ← ENNReal.ofReal_mul hfη_nn, mul_comm]
    rw [lintegral_congr_ae hcongr]
    exact hxf_η_int.hasFiniteIntegral

private def mkPerturbedDist (F : RegularValueDist) (δ : ℝ → ℝ)
    (hδ_cont : ContinuousOn δ F.interiorInterval) {K : ℝ} (hK : 0 ≤ K)
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hδ_zero : ∫ x in F.interiorInterval, δ x = 0)
    (η : ℝ) (hη : |η| < 1 / (4 * (K + 1))) : RegularValueDist where
  μ := perturbedDensityMeasure F δ η
  θMin := F.θMin
  θMax := F.θMax
  f := fun x ↦ F.f x + η * δ x
  isProb := (perturbedDensity_aux F δ hδ_cont hK hδ_bdd hδ_zero η hη).2.1
  θMin_nonneg := F.θMin_nonneg
  θMin_lt_θMax := F.θMin_lt_θMax
  integrable_id := (perturbedDensity_aux F δ hδ_cont hK hδ_bdd hδ_zero η hη).2.2
  μ_eq_withDensity := rfl
  f_continuousOn := F.f_continuousOn.add (continuousOn_const.mul hδ_cont)
  f_pos := (perturbedDensity_aux F δ hδ_cont hK hδ_bdd hδ_zero η hη).1

private theorem putOption_integral_eq_cdfFn_integral (G₀ : RegularValueDist) {t : ℝ}
    (ht : G₀.θMin ≤ t) :
    ∫ x, max (t - x) 0 ∂G₀.μ = ∫ y in G₀.θMin..t, G₀.cdfFn y := by
  have hφ_cont : Continuous (fun x ↦ max (t - x) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  have hφ_int : Integrable (fun x ↦ max (t - x) 0) G₀.μ := by
    refine (integrable_const (max (t - G₀.θMin) 0)).mono' hφ_cont.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr G₀.measure_compl_interiorInterval] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max_right 0 (sub_le_sub_left hx.1.le t)
  rcases ht.eq_or_lt with rfl | hlt
  · rw [intervalIntegral.integral_same]
    have hae : (fun x ↦ max (G₀.θMin - x) 0) =ᵐ[G₀.μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_iff.mpr G₀.measure_compl_interiorInterval] with x hx
      exact max_eq_right (by linarith [hx.1])
    simp [integral_congr_ae hae]
  · let mY := volume.restrict (Ioo G₀.θMin t)
    let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun _ ↦ 1)
    have hK_meas : Measurable K :=
      measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)
    have hslice_x : ∀ x ∈ G₀.interiorInterval,
        ENNReal.ofReal (max (t - x) 0) = ∫⁻ y, K (x, y) ∂mY := by
      intro x hx
      have hind : ∀ y ∈ Ioo G₀.θMin t, K (x, y) = (Ici x).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
        intro y _; by_cases hxy : x ≤ y <;> simp [K, hxy]
      rw [setLIntegral_congr_fun measurableSet_Ioo hind, lintegral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, lintegral_const, one_mul,
        Measure.restrict_apply_univ]
      rcases le_or_gt x t with hxt | htx
      · have hset : Ici x ∩ Ioo G₀.θMin t = Ico x t := by
          ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
          exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hx.1.trans_le h.1, h.2⟩⟩
        rw [hset, Real.volume_Ico, max_eq_left (sub_nonneg.mpr hxt)]
      · have hset : Ici x ∩ Ioo G₀.θMin t = ∅ := by
          ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_empty_iff_false, iff_false,
            not_and]
          intro hxy _ hyt; linarith
        rw [hset, measure_empty, max_eq_right (by linarith), ENNReal.ofReal_zero]
    have hslice_y : ∀ y ∈ Ioo G₀.θMin t, ∫⁻ x, K (x, y) ∂G₀.μ = ENNReal.ofReal (G₀.cdfFn y) := by
      intro y _
      have hind : (fun x ↦ K (x, y)) = (Iic y).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; by_cases hxy : x ≤ y <;> simp [K, hxy]
      rw [hind, lintegral_indicator measurableSet_Iic, lintegral_const, one_mul,
        Measure.restrict_apply_univ]
      exact (ProbabilityTheory.ofReal_cdf G₀.μ y).symm
    have hae_x : (fun x ↦ ENNReal.ofReal (max (t - x) 0)) =ᵐ[G₀.μ] fun x ↦ ∫⁻ y, K (x, y) ∂mY := by
      filter_upwards [ae_iff.mpr G₀.measure_compl_interiorInterval] with x hx using hslice_x x hx
    have hnn_lhs : 0 ≤ᵐ[G₀.μ] fun x ↦ max (t - x) 0 :=
      Eventually.of_forall fun _ ↦ le_max_right _ _
    have hcdf_int : IntegrableOn G₀.cdfFn (Ioo G₀.θMin t) volume :=
      G₀.continuous_cdfFn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnn_rhs : 0 ≤ᵐ[mY] G₀.cdfFn :=
      Eventually.of_forall fun y ↦ ProbabilityTheory.cdf_nonneg G₀.μ y
    have hofReal : ENNReal.ofReal (∫ x, max (t - x) 0 ∂G₀.μ) =
        ENNReal.ofReal (∫ y in Ioo G₀.θMin t, G₀.cdfFn y) := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int hnn_lhs, lintegral_congr_ae hae_x,
        ← lintegral_prod _ hK_meas.aemeasurable, lintegral_prod_symm _ hK_meas.aemeasurable,
        setLIntegral_congr_fun measurableSet_Ioo hslice_y,
        ofReal_integral_eq_lintegral_ofReal hcdf_int hnn_rhs]
    have htr := congrArg ENNReal.toReal hofReal
    have hlhs_nn : 0 ≤ ∫ x, max (t - x) 0 ∂G₀.μ :=
      integral_nonneg (f := fun x ↦ max (t - x) 0) (fun _ ↦ le_max_right _ _)
    rw [ENNReal.toReal_ofReal hlhs_nn,
      ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hnn_rhs),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le] at htr
    exact htr

private theorem support_eq_implies_endpoints {F₁ F₂ : RegularValueDist} (hμ : F₁.μ = F₂.μ) :
    F₁.θMin = F₂.θMin ∧ F₁.θMax = F₂.θMax := by
  have hsupp : F₁.supportInterval = F₂.supportInterval := by
    rw [← F₁.support_eq, ← F₂.support_eq, hμ]
  have hm₁ : F₁.θMin ∈ F₂.supportInterval := hsupp ▸ ⟨le_rfl, F₁.θMin_lt_θMax.le⟩
  have hm₂ : F₂.θMin ∈ F₁.supportInterval := hsupp.symm ▸ ⟨le_rfl, F₂.θMin_lt_θMax.le⟩
  have hmin : F₁.θMin = F₂.θMin := le_antisymm hm₂.1 hm₁.1
  refine ⟨hmin, ?_⟩
  have hiff : ∀ x ≥ F₁.θMin, ENNReal.ofReal x ≤ F₁.θMax ↔ ENNReal.ofReal x ≤ F₂.θMax := by
    intro x hx
    have hmem := Set.ext_iff.mp hsupp x
    simp only [RegularValueDist.supportInterval, mem_ofPred_eq, ← hmin] at hmem
    exact ⟨fun h ↦ (hmem.mp ⟨hx, h⟩).2, fun h ↦ (hmem.mpr ⟨hx, h⟩).2⟩
  by_cases h1 : F₁.θMax = ⊤
  · by_cases h2 : F₂.θMax = ⊤
    · rw [h1, h2]
    · let x := max F₁.θMin F₂.θMax.toReal + 1
      have hx_ge : F₁.θMin ≤ x := by dsimp [x]; linarith [le_max_left F₁.θMin F₂.θMax.toReal]
      have hx_gt : F₂.θMax.toReal < x := by
        dsimp [x]; linarith [le_max_right F₁.θMin F₂.θMax.toReal]
      have hle2 : ENNReal.ofReal x ≤ F₂.θMax := (hiff x hx_ge).mp (h1 ▸ le_top)
      rw [← ENNReal.ofReal_toReal h2] at hle2
      exact absurd ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle2)
        (not_le_of_gt hx_gt)
  · by_cases h2 : F₂.θMax = ⊤
    · let x := max F₁.θMin F₁.θMax.toReal + 1
      have hx_ge : F₁.θMin ≤ x := by dsimp [x]; linarith [le_max_left F₁.θMin F₁.θMax.toReal]
      have hx_gt : F₁.θMax.toReal < x := by
        dsimp [x]; linarith [le_max_right F₁.θMin F₁.θMax.toReal]
      have hle1 : ENNReal.ofReal x ≤ F₁.θMax := (hiff x hx_ge).mpr (h2 ▸ le_top)
      rw [← ENNReal.ofReal_toReal h1] at hle1
      exact absurd ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle1)
        (not_le_of_gt hx_gt)
    · have h1_ge : F₁.θMin ≤ F₁.θMax.toReal := by
        by_contra hlt
        exact not_le_of_gt F₁.θMin_lt_θMax
          ((ENNReal.ofReal_toReal h1).symm.trans_le (ENNReal.ofReal_le_ofReal (not_le.mp hlt).le))
      have h2_ge : F₁.θMin ≤ F₂.θMax.toReal := by
        rw [hmin]
        by_contra hlt
        exact not_le_of_gt F₂.θMin_lt_θMax
          ((ENNReal.ofReal_toReal h2).symm.trans_le (ENNReal.ofReal_le_ofReal (not_le.mp hlt).le))
      have hle12 : F₁.θMax ≤ F₂.θMax := by
        rw [← ENNReal.ofReal_toReal h1]
        exact (hiff F₁.θMax.toReal h1_ge).mp (ENNReal.ofReal_toReal h1).le
      have hle21 : F₂.θMax ≤ F₁.θMax := by
        rw [← ENNReal.ofReal_toReal h2]
        exact (hiff F₂.θMax.toReal h2_ge).mpr (ENNReal.ofReal_toReal h2).le
      exact le_antisymm hle12 hle21

private theorem tendsto_nhdsLT_one_of_seq' {α : Type*} [TopologicalSpace α] {f : ℝ → α} {y : α}
    (hseq : ∀ c_seq : ℕ → ℝ, (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) →
      Tendsto c_seq atTop (𝓝 1) → Tendsto (fun n ↦ f (c_seq n)) atTop (𝓝 y)) :
    Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 y) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (Ioo_mem_nhdsLT zero_lt_one))
  rw [← tendsto_add_atTop_iff_nat N]
  exact hseq (fun n ↦ u (n + N)) (fun n ↦ hN (n + N) (Nat.le_add_left N n))
    ((tendsto_nhdsWithin_iff.mp hu).1.comp (tendsto_add_atTop_nat N))

private theorem comparableUpperTails_transfer_and_neutrality {F₁ F₁' F₂ : RegularValueDist}
    (hμ : F₁'.μ = F₁.μ) (htail : HasComparableUpperTails F₁ F₂) :
    F₁'.θMin = F₁.θMin ∧ F₁'.θMax = F₁.θMax ∧
      HasComparableUpperTails F₁' F₂ ∧
      HasConvergentMatchingShift F₁'.quantileFn F₂.quantileFn ∧
      ∀ G : EscalationTech,
        IsAsymWildTypeSelectedProfile G F₁' F₂
          (asymSelectedPhysicalStrategy₁ G F₁' F₂)
          (asymSelectedPhysicalStrategy₂ G F₁' F₂) ∧
        (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
          (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁' F₂ c (s₁ c) (s₂ c)) →
          Tendsto (fun c ↦ perturbedStrategyPeaceProb G F₁'.μ F₂.μ c (s₁ c) (s₂ c))
            (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F₁' F₂))) ∧
        asymPeaceProb G F₁' F₂ = asymPeaceProb expTech F₁ F₂ ∧
        peaceProb G F₁' = peaceProb expTech F₁ := by
  obtain ⟨hmin, hmax⟩ := support_eq_implies_endpoints hμ
  have hQ : F₁'.quantileFn = F₁.quantileFn := by
    unfold RegularValueDist.quantileFn; rw [hμ]
  have hS : F₁'.survivalFn = F₁.survivalFn := by
    unfold RegularValueDist.survivalFn; rw [hμ]
  have htail' : HasComparableUpperTails F₁' F₂ := by
    obtain ⟨hmax12, x₀, hx₀_gt, hx₀_lt, hint⟩ := htail
    refine ⟨hmax.trans hmax12, x₀, ?_, hmax ▸ hx₀_lt, ?_⟩
    · rwa [hQ]
    · rwa [hS, hmax]
  have hconv : HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn :=
    ((lemmaLimitMatching F₁ F₂).2.2.2.1 htail.1).mpr htail
  have hconv' : HasConvergentMatchingShift F₁'.quantileFn F₂.quantileFn := hQ ▸ hconv
  refine ⟨hmin, hmax, htail', hconv', fun G ↦ ?_⟩
  have hL2 := (lemmaLimitMatching F₁' F₂).2.2.2.2.1 hconv'
  have hsel := (hL2.2 G).2.2.2.2.2.2.1
  have hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn
      (matchingShift F₁.quantileFn F₂.quantileFn) := by
    obtain ⟨c_seq₀, hc₀_mem, hc₀_lim, hc₀_lt⟩ :=
      show ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto s atTop (𝓝 1) ∧
          Tendsto s atTop (𝓝[<] (1 : ℝ)) by
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
        refine ⟨fun n ↦ 1 - 1 / ((n : ℝ) + 2), fun n ↦ ?_, by simpa using tendsto_const_nhds.sub h0,
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub h0,
            Eventually.of_forall fun n ↦ ?_⟩⟩
        · have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hd)).mpr hd],
            by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
        · have hd : (0 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          exact sub_lt_self 1 (div_pos zero_lt_one hd)
    exact ((lemmaLimitMatching F₁ F₂).1 c_seq₀ _ hc₀_mem hc₀_lim
      (((lemmaLimitMatching F₁ F₂).2.2.2.2.1 hconv).1.comp hc₀_lt)).1
  have hadm' : IsAdmissibleShift F₁'.quantileFn F₂.quantileFn
      (matchingShift F₁'.quantileFn F₂.quantileFn) := by rwa [hQ]
  have hshift_eq' : shiftedPeaceProb G F₁' F₂ (matchingShift F₁'.quantileFn F₂.quantileFn) =
      asymPeaceProb G F₁' F₂ :=
    (lemmaDisasterFormula F₁' F₂ _ hadm' G expTech).2.2.2.1 hconv' rfl
  have hshift_eq : shiftedPeaceProb expTech F₁ F₂ (matchingShift F₁.quantileFn F₂.quantileFn) =
      asymPeaceProb expTech F₁ F₂ :=
    (lemmaDisasterFormula F₁ F₂ _ hadm expTech expTech).2.2.2.1 hconv rfl
  have hasym_eq : asymPeaceProb G F₁' F₂ = asymPeaceProb expTech F₁ F₂ := by
    rw [← hshift_eq', ← hshift_eq, shiftedPeaceProb_eq_integral_Ioo,
      shiftedPeaceProb_eq_integral_Ioo, hQ]
  have hsym_eq : peaceProb G F₁' = peaceProb expTech F₁ := by
    rw [peaceProb_eq_quantilePeaceProb, peaceProb_eq_quantilePeaceProb, hμ]
  refine ⟨hsel, fun s₁ s₂ hs ↦ ?_, hasym_eq, hsym_eq⟩
  rw [← hshift_eq']
  refine tendsto_nhdsLT_one_of_seq' fun c_seq hc_mem hc_lim ↦ ?_
  have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
  exact ((((lemmaLimitMatching F₁' F₂).1 c_seq _ hc_mem hc_lim
    (hL2.1.comp hc_lt)).2 G).2.2.2.2.2 s₁ s₂ hs).2.2.2

private theorem convex_neg_part_lintegral_lt_top (G₀ : RegularValueDist) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) :
    ∫⁻ x, ENNReal.ofReal (-φ x) ∂G₀.μ < ⊤ := by
  have hφ_cont : Continuous φ := hφ.locallyLipschitz.continuous
  obtain ⟨x₀, _, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hφ_cont.continuousOn
  let C₀ := |φ x₀| + |φ 0|
  let C₁ := |φ 1 - φ 0|
  have hdom : Integrable (fun x : ℝ ↦ C₀ + C₁ * x) G₀.μ :=
    (integrable_const C₀).add (G₀.integrable_id.const_mul C₁)
  have hpt : ∀ x : ℝ, 0 ≤ x → -φ x ≤ C₀ + C₁ * x := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · have hge : φ x₀ ≤ φ x := hx₀_min ⟨hx, hx1⟩
      have h1 : -φ x ≤ |φ x₀| := by linarith [neg_abs_le (φ x₀)]
      have h2 : 0 ≤ |φ 0| + C₁ * x := add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hx)
      dsimp [C₀]; linarith
    · have hx_pos : 0 < x := zero_lt_one.trans hx1
      have hp : 0 ≤ 1 - x⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx1.le)
      have hq : 0 ≤ x⁻¹ := inv_nonneg.mpr hx_pos.le
      have hpq : (1 - x⁻¹) + x⁻¹ = 1 := sub_add_cancel 1 x⁻¹
      have hcomb : (1 - x⁻¹) • (0 : ℝ) + x⁻¹ • x = 1 := by
        simp only [smul_eq_mul, mul_zero, zero_add, inv_mul_cancel₀ hx_pos.ne']
      have hcx := hφ.2 (mem_univ 0) (mem_univ x) hp hq hpq
      rw [hcomb] at hcx
      simp only [smul_eq_mul] at hcx
      have hmul := mul_le_mul_of_nonneg_left hcx hx_pos.le
      have hsimp : x * ((1 - x⁻¹) * φ 0 + x⁻¹ * φ x) = (x - 1) * φ 0 + φ x := by
        field_simp [hx_pos.ne']
      rw [hsimp] at hmul
      have hge : φ 0 + (φ 1 - φ 0) * x ≤ φ x := by linarith
      have h1 : -(φ 1 - φ 0) * x ≤ C₁ * x :=
        mul_le_mul_of_nonneg_right (neg_le_abs (φ 1 - φ 0)) hx_pos.le
      have h2 : -φ 0 ≤ |φ 0| := neg_le_abs (φ 0)
      dsimp [C₀]; linarith [abs_nonneg (φ x₀)]
  have hae : (fun x ↦ ENNReal.ofReal (-φ x)) ≤ᵐ[G₀.μ]
      fun x ↦ ENNReal.ofReal (C₀ + C₁ * x) := by
    filter_upwards [ae_iff.mpr G₀.measure_compl_Ici_zero] with x hx
    exact ENNReal.ofReal_le_ofReal (hpt x hx)
  exact lt_of_le_of_lt (lintegral_mono_ae hae) hdom.lintegral_lt_top

private theorem lintegral_perturbed_le_and_ge (F : RegularValueDist) (δ : ℝ → ℝ)
    (hδ_cont : ContinuousOn δ F.interiorInterval) {K : ℝ} (hK : 0 ≤ K)
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    {η : ℝ} (hη : |η| < 1 / (4 * (K + 1))) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (3 / 4) * ∫⁻ x, g x ∂F.μ ≤
        ∫⁻ x, g x ∂perturbedDensityMeasure F δ η ∧
      ∫⁻ x, g x ∂perturbedDensityMeasure F δ η ≤
        ENNReal.ofReal (5 / 4) * ∫⁻ x, g x ∂F.μ := by
  let S := F.interiorInterval
  have hS_meas : MeasurableSet S := F.isOpen_interiorInterval.measurableSet
  have hK1 : 0 < K + 1 := by linarith
  have hηK : |η| * K ≤ 1 / 4 := by
    calc |η| * K ≤ (1 / (4 * (K + 1))) * (K + 1) :=
          mul_le_mul hη.le (by linarith) hK (by positivity)
      _ = 1 / 4 := by field_simp [hK1.ne']
  have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (F.f x)) (volume.restrict S) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (F.f_continuousOn.aemeasurable hS_meas)
  have hfη_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (F.f x + η * δ x)) (volume.restrict S) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((F.f_continuousOn.add (continuousOn_const.mul hδ_cont)).aemeasurable hS_meas)
  rw [F.μ_eq_withDensity, ← RegularValueDist.interiorInterval, perturbedDensityMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hf_meas hg.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hfη_meas hg.aemeasurable,
    ← lintegral_const_mul'' _ (hf_meas.mul hg.aemeasurable),
    ← lintegral_const_mul'' _ (hf_meas.mul hg.aemeasurable)]
  refine ⟨lintegral_mono_ae ?_, lintegral_mono_ae ?_⟩
  · filter_upwards [ae_restrict_mem hS_meas] with x hx
    simp only [Pi.mul_apply, ← mul_assoc]
    gcongr
    have hf_pos := F.f_pos x hx.1 hx.2
    have habs : |η * δ x| ≤ (1 / 4 : ℝ) * F.f x := by
      rw [abs_mul]
      calc |η| * |δ x| ≤ |η| * (K * F.f x) :=
            mul_le_mul_of_nonneg_left (hδ_bdd x hx) (abs_nonneg _)
        _ = (|η| * K) * F.f x := by ring
        _ ≤ (1 / 4 : ℝ) * F.f x := mul_le_mul_of_nonneg_right hηK hf_pos.le
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp habs).1])
  · filter_upwards [ae_restrict_mem hS_meas] with x hx
    simp only [Pi.mul_apply, ← mul_assoc]
    gcongr
    have hf_pos := F.f_pos x hx.1 hx.2
    have habs : |η * δ x| ≤ (1 / 4 : ℝ) * F.f x := by
      rw [abs_mul]
      calc |η| * |δ x| ≤ |η| * (K * F.f x) :=
            mul_le_mul_of_nonneg_left (hδ_bdd x hx) (abs_nonneg _)
        _ = (|η| * K) * F.f x := by ring
        _ ≤ (1 / 4 : ℝ) * F.f x := mul_le_mul_of_nonneg_right hηK hf_pos.le
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp habs).2])

private theorem localDirection_props (F : RegularValueDist) (δ : ℝ → ℝ)
    (hδ : IsLocalOnesidedDirection F δ)
    (hmps_pos : ∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
      let μ_η := perturbedDensityMeasure F δ η
      IsProbabilityMeasure μ_η ∧ IsMeanPreservingSpread F.μ μ_η ∧
        IsNontrivialComparison F.μ μ_η) :
    let D := directionCdfShift F δ
    let M : ℝ → ℝ := fun x ↦ ∫ y in F.θMin..x, D y
    (0 < F.θMin →
      IntegrableOn (fun x ↦ D x / (x ^ 2 * F.survivalFn x)) F.interiorInterval volume) ∧
    ∃ (K : ℝ) (ηBar : ℝ) (F_can : ℝ → RegularValueDist),
      0 ≤ K ∧ 0 < ηBar ∧ ηBar ≤ 1 / (4 * (K + 1)) ∧
      (∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x) ∧
      IntegrableOn δ F.interiorInterval volume ∧
      (∫ x in F.interiorInterval, δ x = 0) ∧
      IntegrableOn (fun x ↦ x * δ x) F.interiorInterval volume ∧
      (∫ x in F.interiorInterval, x * δ x = 0) ∧
      D F.θMin = 0 ∧
      ContinuousOn D F.supportInterval ∧
      (∀ x ∈ F.interiorInterval, HasDerivAt D (δ x) x) ∧
      (∀ x ∈ F.supportInterval, |D x| ≤ K * F.cdfFn x ∧ |D x| ≤ K * F.survivalFn x) ∧
      (∀ x ∈ F.supportInterval, 0 ≤ M x) ∧
      ContinuousOn M F.supportInterval ∧
      (∀ x ∈ F.interiorInterval, HasDerivAt M (D x) x) ∧
      (∃ x₀ ∈ F.interiorInterval, 0 < M x₀) ∧
      (∀ η ∈ Ioo (-ηBar) ηBar,
        (F_can η).μ = perturbedDensityMeasure F δ η ∧
          (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
          (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
          HasComparableUpperTails (F_can η) F ∧
          ∀ x ∈ F.supportInterval,
            (F_can η).cdfFn x = F.cdfFn x + η * D x ∧
              (F_can η).survivalFn x = F.survivalFn x - η * D x) ∧
      (F_can 0).μ = F.μ ∧
      (∀ η ∈ Ioo (-ηBar) 0,
        let μ_η := perturbedDensityMeasure F δ η
        IsProbabilityMeasure μ_η ∧ IsMeanPreservingSpread μ_η F.μ ∧
          IsNontrivialComparison μ_η F.μ) := by
  intro D M
  obtain ⟨hδ_cont, K, hK, hδ_bdd⟩ := hδ
  obtain ⟨η₁, hη₁, hmps⟩ := hmps_pos
  have hm := F.isOpen_interiorInterval.measurableSet
  have hK1 : 0 < K + 1 := by linarith
  let ηBar := min η₁ (1 / (4 * (K + 1)))
  have hηBar_pos : 0 < ηBar := lt_min hη₁ (by positivity)
  have hηBar_le1 : ηBar ≤ η₁ := min_le_left _ _
  have hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)) := min_le_right _ _
  have hδ_int : IntegrableOn δ F.interiorInterval volume := by
    refine (F.integrableOn_f.const_mul K).mono' (hδ_cont.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs]; exact hδ_bdd x hx
  obtain ⟨hxf_int, _⟩ := integrableOn_mul_f_and_mean F
  have hxδ_int : IntegrableOn (fun x ↦ x * δ x) F.interiorInterval volume := by
    refine (hxf_int.const_mul K).mono'
      ((continuousOn_id.mul hδ_cont).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx_nn]
    calc x * |δ x| ≤ x * (K * F.f x) := mul_le_mul_of_nonneg_left (hδ_bdd x hx) hx_nn
      _ = K * (x * F.f x) := by ring
  let η_star := ηBar / 2
  have hη_star_pos : 0 < η_star := half_pos hηBar_pos
  have hη_star_mem1 : η_star ∈ Ioo (0 : ℝ) η₁ :=
    ⟨hη_star_pos, (half_lt_self hηBar_pos).trans_le hηBar_le1⟩
  have hη_star_ltK : |η_star| < 1 / (4 * (K + 1)) := by
    rw [abs_of_pos hη_star_pos]
    exact (half_lt_self hηBar_pos).trans_le hηBar_leK
  -- Deduce `∫ δ = 0` from `IsProbabilityMeasure (perturbedDensityMeasure F δ η_star)`
  have hδ_zero : ∫ x in F.interiorInterval, δ x = 0 := by
    have hprob := (hmps η_star hη_star_mem1).1.measure_univ
    rw [perturbedDensityMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hprob
    have hηK : η_star * K ≤ 1 / 4 := by
      calc η_star * K ≤ (1 / (4 * (K + 1))) * (K + 1) :=
            mul_le_mul ((half_lt_self hηBar_pos).trans_le hηBar_leK).le (by linarith) hK
              (by positivity)
        _ = 1 / 4 := by field_simp [hK1.ne']
    have hfη_nn : 0 ≤ᵐ[volume.restrict F.interiorInterval] fun x ↦ F.f x + η_star * δ x := by
      filter_upwards [ae_restrict_mem hm] with x hx
      have hf_pos := F.f_pos x hx.1 hx.2
      have habs : |η_star * δ x| ≤ (1 / 4 : ℝ) * F.f x := by
        rw [abs_mul, abs_of_pos hη_star_pos]
        calc η_star * |δ x| ≤ η_star * (K * F.f x) :=
              mul_le_mul_of_nonneg_left (hδ_bdd x hx) hη_star_pos.le
          _ = (η_star * K) * F.f x := by ring
          _ ≤ (1 / 4 : ℝ) * F.f x := mul_le_mul_of_nonneg_right hηK hf_pos.le
      change 0 ≤ F.f x + η_star * δ x
      linarith [(abs_le.mp habs).1]
    have hfη_int : IntegrableOn (fun x ↦ F.f x + η_star * δ x) F.interiorInterval volume :=
      F.integrableOn_f.add (hδ_int.const_mul η_star)
    rw [← ofReal_integral_eq_lintegral_ofReal hfη_int hfη_nn] at hprob
    have htr := congrArg ENNReal.toReal hprob
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hfη_nn), ENNReal.toReal_one,
      integral_add F.integrableOn_f (hδ_int.const_mul η_star), F.integral_f_eq_one,
      integral_const_mul] at htr
    have hmul0 : η_star * ∫ x in F.interiorInterval, δ x = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hη_star_pos.ne'
  -- Total family `F_can : ℝ → RegularValueDist`
  classical
  let F_can : ℝ → RegularValueDist := fun η ↦
    if h : |η| < 1 / (4 * (K + 1)) then
      mkPerturbedDist F δ hδ_cont hK hδ_bdd hδ_zero η h
    else F
  have hF_can_eq : ∀ η ∈ Ioo (-ηBar) ηBar, ∃ h : |η| < 1 / (4 * (K + 1)),
      F_can η = mkPerturbedDist F δ hδ_cont hK hδ_bdd hδ_zero η h := by
    intro η hη
    have habs : |η| < 1 / (4 * (K + 1)) := (abs_lt.mpr hη).trans_le hηBar_leK
    exact ⟨habs, dif_pos habs⟩
  have hF_can_zero_μ : (F_can 0).μ = F.μ := by
    obtain ⟨_, heq⟩ := hF_can_eq 0 ⟨by linarith, hηBar_pos⟩
    rw [heq]
    change perturbedDensityMeasure F δ 0 = F.μ
    rw [perturbedDensityMeasure, F.μ_eq_withDensity, ← RegularValueDist.interiorInterval]
    congr 1; ext x; simp
  -- Equal mean `∫ x * δ x = 0` via `F_can η_star`
  have hxδ_zero : ∫ x in F.interiorInterval, x * δ x = 0 := by
    obtain ⟨_, heq_star⟩ := hF_can_eq η_star ⟨by linarith, half_lt_self hηBar_pos⟩
    have hmps_star : ConvexOrder F.μ (F_can η_star).μ := by
      rw [heq_star]; exact (hmps η_star hη_star_mem1).2.1
    have h1 : ∫ x, x ∂F.μ ≤ ∫ x, x ∂(F_can η_star).μ := by
      have h := hmps_star (fun x ↦ x) (convexOn_id convex_univ)
      rw [upperExpectation_eq_coe_integral_of_integrable _ _ F.integrable_id,
        upperExpectation_eq_coe_integral_of_integrable _ _ (F_can η_star).integrable_id] at h
      exact EReal.coe_le_coe_iff.mp h
    have h2 : ∫ x, (-x) ∂F.μ ≤ ∫ x, (-x) ∂(F_can η_star).μ := by
      have h := hmps_star (fun x ↦ -x) ⟨convex_univ, fun x _ y _ p q _ _ _ ↦ by
        simp only [smul_eq_mul]; linarith⟩
      have hi1 : Integrable (fun x ↦ -x) F.μ := F.integrable_id.neg
      have hi2 : Integrable (fun x ↦ -x) (F_can η_star).μ := (F_can η_star).integrable_id.neg
      rw [upperExpectation_eq_coe_integral_of_integrable _ _ hi1,
        upperExpectation_eq_coe_integral_of_integrable _ _ hi2] at h
      exact EReal.coe_le_coe_iff.mp h
    rw [integral_neg, integral_neg, neg_le_neg_iff] at h2
    have hmean_eq : ∫ x, x ∂(F_can η_star).μ = ∫ x, x ∂F.μ := le_antisymm h2 h1
    rw [(F_can η_star).integral_eq_integral_f, F.integral_eq_integral_f] at hmean_eq
    have hf_star : (F_can η_star).interiorInterval = F.interiorInterval ∧
        (F_can η_star).f = fun x ↦ F.f x + η_star * δ x := by
      rw [heq_star]; exact ⟨rfl, rfl⟩
    rw [hf_star.1, hf_star.2] at hmean_eq
    have hrew : (fun x ↦ x * (F.f x + η_star * δ x)) =
        fun x ↦ x * F.f x + η_star * (x * δ x) := by ext x; ring
    rw [hrew, integral_add hxf_int (hxδ_int.const_mul η_star), integral_const_mul] at hmean_eq
    have hmul0 : η_star * ∫ x in F.interiorInterval, x * δ x = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hη_star_pos.ne'
  -- Properties of `D` and CDF/survival shifts on `F.supportInterval`
  have hcdf_surv_shift : ∀ η ∈ Ioo (-ηBar) ηBar, ∀ x ∈ F.supportInterval,
      (F_can η).cdfFn x = F.cdfFn x + η * D x ∧
        (F_can η).survivalFn x = F.survivalFn x - η * D x := by
    intro η hη x hx
    obtain ⟨_, heq⟩ := hF_can_eq η hη
    have hx' : x ∈ (F_can η).supportInterval := by rw [heq]; exact hx
    have hsub : Ioo F.θMin x ⊆ F.interiorInterval := fun z hz ↦
      ⟨hz.1, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (F.θMin_nonneg.trans hz.1.le)).mpr
        hz.2).trans_le hx.2⟩
    have hf_iv : IntervalIntegrable F.f volume F.θMin x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mpr (F.integrableOn_f.mono_set hsub)
    have hδ_iv : IntervalIntegrable δ volume F.θMin x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mpr (hδ_int.mono_set hsub)
    have hcdf : (F_can η).cdfFn x = F.cdfFn x + η * D x := by
      rw [(F_can η).cdfFn_eq_integral hx', F.cdfFn_eq_integral hx]
      have hmin_eq : (F_can η).θMin = F.θMin := by rw [heq]; rfl
      have hf_eq : (F_can η).f = fun z ↦ F.f z + η * δ z := by rw [heq]; rfl
      rw [hmin_eq, hf_eq, intervalIntegral.integral_add hf_iv (hδ_iv.const_mul η),
        intervalIntegral.integral_const_mul]
      rfl
    refine ⟨hcdf, ?_⟩
    change 1 - (F_can η).cdfFn x = (1 - F.cdfFn x) - η * D x
    rw [hcdf]; ring
  have hD_min : D F.θMin = 0 := intervalIntegral.integral_same
  have hD_cont : ContinuousOn D F.supportInterval := by
    have hηs : η_star ∈ Ioo (-ηBar) ηBar := ⟨by linarith, half_lt_self hηBar_pos⟩
    refine (((F_can η_star).continuous_cdfFn.sub F.continuous_cdfFn).div_const
      η_star).continuousOn.congr fun x hx ↦ ?_
    have h := (hcdf_surv_shift η_star hηs x hx).1
    simp only [Pi.sub_apply]
    field_simp [hη_star_pos.ne']
    linarith
  have hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt D (δ x) x := by
    intro x hx
    have hηs : η_star ∈ Ioo (-ηBar) ηBar := ⟨by linarith, half_lt_self hηBar_pos⟩
    obtain ⟨_, heq⟩ := hF_can_eq η_star hηs
    have hx' : x ∈ (F_can η_star).interiorInterval := by rw [heq]; exact hx
    have hd1 := (F_can η_star).hasDerivAt_cdfFn hx'
    have hf_eq : (F_can η_star).f x = F.f x + η_star * δ x := by rw [heq]; rfl
    rw [hf_eq] at hd1
    have hd2 := F.hasDerivAt_cdfFn hx
    have hd := (hd1.sub hd2).div_const η_star
    have hval : (F.f x + η_star * δ x - F.f x) / η_star = δ x := by
      field_simp [hη_star_pos.ne']; ring
    rw [hval] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [F.isOpen_interiorInterval.mem_nhds hx] with y hy
    have h := (hcdf_surv_shift η_star hηs y ⟨hy.1.le, hy.2.le⟩).1
    simp only [Pi.sub_apply]
    field_simp [hη_star_pos.ne']
    linarith
  have hD_bounds : ∀ x ∈ F.supportInterval,
      |D x| ≤ K * F.cdfFn x ∧ |D x| ≤ K * F.survivalFn x := by
    intro x hx
    have hsub_lo : Ioo F.θMin x ⊆ F.interiorInterval := fun z hz ↦
      ⟨hz.1, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (F.θMin_nonneg.trans hz.1.le)).mpr
        hz.2).trans_le hx.2⟩
    have hlo : |D x| ≤ K * F.cdfFn x := by
      rw [F.cdfFn_eq_integral hx]
      dsimp only [D, directionCdfShift]
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((F.integrableOn_f.mono_set hsub_lo).const_mul K) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [Real.norm_eq_abs]
      exact hδ_bdd z (hsub_lo hz)
    let U := {z : ℝ | x < z ∧ ENNReal.ofReal z < F.θMax}
    have hU_sub : U ⊆ F.interiorInterval := fun z hz ↦ ⟨hx.1.trans_lt hz.1, hz.2⟩
    have hU_meas : MeasurableSet U :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hsplit_δ : (∫ z in Ioo F.θMin x, δ z) + ∫ z in U, δ z =
        ∫ z in F.interiorInterval, δ z := by
      let L := Iic x ∩ F.interiorInterval
      have hL_sub : L ⊆ F.interiorInterval := inter_subset_right
      have hdisj : Disjoint L U :=
        Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1.1 hz2.1
      have hunion : L ∪ U = F.interiorInterval := by
        ext z
        simp only [L, U, RegularValueDist.interiorInterval, mem_union, mem_inter_iff, mem_Iic,
          mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.right fun hz ↦ ⟨hx.1.trans_lt hz.1, hz.2⟩,
          fun hz ↦ (le_or_gt z x).imp (fun h ↦ ⟨h, hz⟩) (fun h ↦ ⟨h, hz.2⟩)⟩
      have hL_int_eq : ∫ z in Ioo F.θMin x, δ z = ∫ z in L, δ z := by
        by_cases hlt : ENNReal.ofReal x < F.θMax
        · have hL_eq : L = Ioc F.θMin x := by
            ext z
            simp only [L, RegularValueDist.interiorInterval, mem_inter_iff, mem_Iic,
              mem_ofPred_eq, mem_Ioc]
            exact ⟨fun hz ↦ ⟨hz.2.1, hz.1⟩, fun hz ↦ ⟨hz.2, hz.1,
              (ENNReal.ofReal_le_ofReal hz.2).trans_lt hlt⟩⟩
          rw [hL_eq, integral_Ioc_eq_integral_Ioo]
        · have hL_eq : L = Ioo F.θMin x := by
            ext z
            simp only [L, RegularValueDist.interiorInterval, mem_inter_iff, mem_Iic,
              mem_ofPred_eq, mem_Ioo]
            refine ⟨fun hz ↦ ⟨hz.2.1, hz.1.lt_of_ne ?_⟩,
              fun hz ↦ ⟨hz.2.le, hz.1, (hsub_lo hz).2⟩⟩
            rintro rfl
            exact hlt hz.2.2
          rw [hL_eq]
      rw [hL_int_eq, ← setIntegral_union hdisj hU_meas (hδ_int.mono_set hL_sub)
        (hδ_int.mono_set hU_sub), hunion]
    have hD_upper : D x = -∫ z in U, δ z := by
      dsimp only [D, directionCdfShift]
      rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
      linarith [hsplit_δ, hδ_zero]
    have hhi : |D x| ≤ K * F.survivalFn x := by
      rw [hD_upper, abs_neg, F.survivalFn_eq_setIntegral_upper hx.1, ← integral_const_mul,
        ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((F.integrableOn_f.mono_set hU_sub).const_mul K) ?_
      filter_upwards [ae_restrict_mem hU_meas] with z hz
      rw [Real.norm_eq_abs]
      exact hδ_bdd z (hU_sub hz)
    exact ⟨hlo, hhi⟩
  -- Properties of `M`
  have hD_iv : ∀ x ∈ F.supportInterval, IntervalIntegrable D volume F.θMin x := by
    intro x hx
    have hsub : uIcc F.θMin x ⊆ F.supportInterval := by
      rw [uIcc_of_le hx.1]
      exact fun y hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans hx.2⟩
    exact (hD_cont.mono hsub).intervalIntegrable
  have hM_nn : ∀ x ∈ F.supportInterval, 0 ≤ M x := by
    intro x hx
    have hηs : η_star ∈ Ioo (-ηBar) ηBar := ⟨by linarith, half_lt_self hηBar_pos⟩
    obtain ⟨_, heq⟩ := hF_can_eq η_star hηs
    have hmps_star : ConvexOrder F.μ (F_can η_star).μ := by
      rw [heq]; exact (hmps η_star hη_star_mem1).2.1
    let φ : ℝ → ℝ := fun z ↦ max (x - z) 0
    have hφ_cx : ConvexOn ℝ univ φ := by
      refine ⟨convex_univ, fun a _ b _ p q hp hq hpq ↦ ?_⟩
      simp only [φ, smul_eq_mul]
      refine max_le ?_ (add_nonneg (mul_nonneg hp (le_max_right _ _))
        (mul_nonneg hq (le_max_right _ _)))
      have hlin : x - (p * a + q * b) = p * (x - a) + q * (x - b) := by
        linear_combination x * hpq.symm
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
    have hφ_int : ∀ G₀ : RegularValueDist, Integrable φ G₀.μ := fun G₀ ↦ by
      refine (integrable_const (max (x - G₀.θMin) 0)).mono'
        (((continuous_const.sub continuous_id).max continuous_const).aestronglyMeasurable) ?_
      filter_upwards [ae_iff.mpr G₀.measure_compl_interiorInterval] with z hz
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max_right 0 (sub_le_sub_left hz.1.le x)
    have hle := hmps_star φ hφ_cx
    rw [upperExpectation_eq_coe_integral_of_integrable _ _ (hφ_int F),
      upperExpectation_eq_coe_integral_of_integrable _ _ (hφ_int (F_can η_star)),
      EReal.coe_le_coe_iff] at hle
    have hmin_eq : (F_can η_star).θMin = F.θMin := by rw [heq]; rfl
    rw [putOption_integral_eq_cdfFn_integral F hx.1,
      putOption_integral_eq_cdfFn_integral (F_can η_star) (hmin_eq ▸ hx.1), hmin_eq] at hle
    have hcongr : ∫ y in F.θMin..x, (F_can η_star).cdfFn y =
        (∫ y in F.θMin..x, F.cdfFn y) + η_star * M x := by
      have h1 : IntervalIntegrable F.cdfFn volume F.θMin x :=
        F.continuous_cdfFn.intervalIntegrable F.θMin x
      have h2 : IntervalIntegrable (fun y ↦ η_star * D y) volume F.θMin x :=
        (hD_iv x hx).const_mul η_star
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      exact (hcdf_surv_shift η_star hηs y ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans hx.2⟩).1
    rw [hcongr] at hle
    have hmul_nn : 0 ≤ η_star * M x := by linarith
    exact nonneg_of_mul_nonneg_right hmul_nn hη_star_pos
  have hM_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt M (D x) x := by
    intro x hx
    have hint := hD_iv x ⟨hx.1.le, hx.2.le⟩
    have hnhds := F.isOpen_interiorInterval.mem_nhds hx
    have hD_cont_int : ContinuousOn D F.interiorInterval :=
      hD_cont.mono fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hD_cont_int.stronglyMeasurableAtFilter F.isOpen_interiorInterval x hx)
      (hD_cont_int.continuousAt hnhds)
  have hM_cont : ContinuousOn M F.supportInterval := by
    intro x hx
    have hsub : uIcc F.θMin x ⊆ F.supportInterval := by
      rw [uIcc_of_le hx.1]
      exact fun y hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans hx.2⟩
    by_cases htop : ENNReal.ofReal x < F.θMax
    · by_cases hmax : F.θMax = ⊤
      · let r := x + 1
        have hr_supp : r ∈ F.supportInterval := ⟨by dsimp [r]; linarith [hx.1], hmax ▸ le_top⟩
        have hprim := intervalIntegral.continuousOn_primitive_interval' (hD_iv r hr_supp)
          left_mem_uIcc
        rw [uIcc_of_le hr_supp.1] at hprim
        refine (hprim x ⟨hx.1, (lt_add_one x).le⟩).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨Iio r, isOpen_Iio, lt_add_one x, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
      · let r := F.θMax.toReal
        have hr_supp : r ∈ F.supportInterval := by
          refine ⟨hx.1.trans ?_, (ENNReal.ofReal_toReal hmax).le⟩
          by_contra hlt
          exact not_le_of_gt htop
            ((ENNReal.ofReal_toReal hmax).symm.trans_le
              (ENNReal.ofReal_le_ofReal (not_le.mp hlt).le))
        have hxr : x ≤ r := by
          by_contra hlt
          exact not_le_of_gt htop
            ((ENNReal.ofReal_toReal hmax).symm.trans_le
              (ENNReal.ofReal_le_ofReal (not_le.mp hlt).le))
        have hsupp_eq : F.supportInterval = Icc F.θMin r := by
          ext y; simp only [RegularValueDist.supportInterval, mem_ofPred_eq, mem_Icc, r]
          refine ⟨fun hy ↦ ⟨hy.1, ?_⟩,
            fun hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_eq (ENNReal.ofReal_toReal hmax)⟩⟩
          rcases le_or_gt 0 y with hy0 | hy0
          · simpa [ENNReal.toReal_ofReal hy0] using ENNReal.toReal_mono hmax hy.2
          · exact hy0.le.trans ENNReal.toReal_nonneg
        have hprim := intervalIntegral.continuousOn_primitive_interval' (hD_iv r hr_supp)
          left_mem_uIcc
        rw [uIcc_of_le hr_supp.1, ← hsupp_eq] at hprim
        exact hprim x hx
    · have hmax : F.θMax ≠ ⊤ := fun h ↦ htop (h ▸ ENNReal.ofReal_lt_top)
      let r := F.θMax.toReal
      have hsupp_eq : F.supportInterval = Icc F.θMin r := by
        ext y; simp only [RegularValueDist.supportInterval, mem_ofPred_eq, mem_Icc, r]
        refine ⟨fun hy ↦ ⟨hy.1, ?_⟩,
          fun hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_eq (ENNReal.ofReal_toReal hmax)⟩⟩
        rcases le_or_gt 0 y with hy0 | hy0
        · simpa [ENNReal.toReal_ofReal hy0] using ENNReal.toReal_mono hmax hy.2
        · exact hy0.le.trans ENNReal.toReal_nonneg
      have hr_supp : r ∈ F.supportInterval := by
        rw [hsupp_eq]
        exact ⟨hx.1.trans ((Set.ext_iff.mp hsupp_eq x).mp hx).2, le_rfl⟩
      have hprim := intervalIntegral.continuousOn_primitive_interval' (hD_iv r hr_supp)
        left_mem_uIcc
      rw [uIcc_of_le hr_supp.1, ← hsupp_eq] at hprim
      exact hprim x hx
  have hM_pos : ∃ x₀ ∈ F.interiorInterval, 0 < M x₀ := by
    by_contra hno
    push Not at hno
    have hM_zero : ∀ x ∈ F.interiorInterval, M x = 0 :=
      fun x hx ↦ le_antisymm (hno x hx) (hM_nn x ⟨hx.1.le, hx.2.le⟩)
    have hD_zero_int : ∀ x ∈ F.interiorInterval, D x = 0 := by
      intro x hx
      have hd1 := hM_deriv x hx
      have hd0 : HasDerivAt M 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [F.isOpen_interiorInterval.mem_nhds hx] with y hy using hM_zero y hy)
      exact hd1.unique hd0
    have hηs : η_star ∈ Ioo (-ηBar) ηBar := ⟨by linarith, half_lt_self hηBar_pos⟩
    obtain ⟨_, heq⟩ := hF_can_eq η_star hηs
    have hcdf_eq : cdf (F_can η_star).μ = cdf F.μ := by
      refine StieltjesFunction.ext fun x ↦ ?_
      change (F_can η_star).cdfFn x = F.cdfFn x
      have hmin_eq : (F_can η_star).θMin = F.θMin := by rw [heq]; rfl
      have hmax_eq : (F_can η_star).θMax = F.θMax := by rw [heq]; rfl
      rcases le_or_gt x F.θMin with hle | hgt
      · rw [(F_can η_star).cdfFn_of_le_θMin (hmin_eq ▸ hle), F.cdfFn_of_le_θMin hle]
      · by_cases hlt : ENNReal.ofReal x < F.θMax
        · rw [(hcdf_surv_shift η_star hηs x ⟨hgt.le, hlt.le⟩).1, hD_zero_int x ⟨hgt, hlt⟩,
            mul_zero, add_zero]
        · have hge := not_lt.mp hlt
          rw [(F_can η_star).cdfFn_of_θMax_le (hmax_eq ▸ hge), F.cdfFn_of_θMax_le hge]
    have hμ_eq : (F_can η_star).μ = F.μ := Measure.eq_of_cdf _ _ hcdf_eq
    have hμ_eq' : perturbedDensityMeasure F δ η_star = F.μ := by
      rw [← hμ_eq, heq]; rfl
    have hnt := (hmps η_star hη_star_mem1).2.2
    unfold IsNontrivialComparison at hnt
    rw [hμ_eq'] at hnt
    simp at hnt
  -- Comparable upper tails for `F_can η`
  have htails : ∀ η ∈ Ioo (-ηBar) ηBar, HasComparableUpperTails (F_can η) F := by
    intro η hη
    obtain ⟨habs, heq⟩ := hF_can_eq η hη
    have hmax_eq : (F_can η).θMax = F.θMax := by rw [heq]; rfl
    refine ⟨hmax_eq, ?_⟩
    let q₁ := (F_can η).quantileFn (1 / 2)
    let q₂ := F.quantileFn (1 / 2)
    have hq₁ : q₁ ∈ F.interiorInterval := by
      have h := (F_can η).quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [show (F_can η).interiorInterval = F.interiorInterval by rw [heq]; rfl] at h
    have hq₂ : q₂ ∈ F.interiorInterval :=
      F.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    let m := max q₁ q₂
    have hm_int : m ∈ F.interiorInterval := by
      dsimp only [m]
      rcases max_choice q₁ q₂ with h | h <;> rw [h]
      · exact hq₁
      · exact hq₂
    have hex_x₀ : ∃ x₀ : ℝ, m < x₀ ∧ ENNReal.ofReal x₀ < F.θMax := by
      by_cases htop : F.θMax = ⊤
      · exact ⟨m + 1, lt_add_one m, htop ▸ ENNReal.ofReal_lt_top⟩
      · let r := F.θMax.toReal
        have hr_eq : ENNReal.ofReal r = F.θMax := ENNReal.ofReal_toReal htop
        have hlt : m < r := by
          by_contra hge
          exact not_le_of_gt hm_int.2
            (hr_eq.symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hge)))
        have hm_nn : 0 ≤ m := F.θMin_nonneg.trans hm_int.1.le
        have htr_nn : 0 ≤ r := ENNReal.toReal_nonneg
        refine ⟨(m + r) / 2, by linarith, ?_⟩
        rw [← hr_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mpr (by linarith)
    obtain ⟨x₀, hx₀_gt, hx₀_lt⟩ := hex_x₀
    have hx₀_pos : 0 < x₀ := (F.θMin_nonneg.trans_lt hm_int.1).trans hx₀_gt
    refine ⟨x₀, hx₀_gt, hmax_eq ▸ hx₀_lt, ?_⟩
    let U := {x : ℝ | x₀ < x ∧ ENNReal.ofReal x < (F_can η).θMax}
    have hU_meas : MeasurableSet U :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hU_sub_Ioi : U ⊆ Ioi x₀ := fun _ hx ↦ hx.1
    let C_log := |Real.log (3 / 4)| + |Real.log (5 / 4)|
    have hdom : IntegrableOn (fun x ↦ C_log * x ^ (-2 : ℝ)) U volume :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx₀_pos).mono_set
        hU_sub_Ioi).const_mul C_log
    have hcont_U : ContinuousOn
        (fun x ↦ |Real.log ((F_can η).survivalFn x / F.survivalFn x)| / x ^ 2) U := by
      refine (continuous_abs.comp_continuousOn
        (ContinuousOn.log
          ((F_can η).continuous_survivalFn.continuousOn.div
            F.continuous_survivalFn.continuousOn fun x hx ↦
              (F.survivalFn_pos (hmax_eq ▸ hx.2)).ne')
          fun x hx ↦ (div_pos ((F_can η).survivalFn_pos hx.2)
            (F.survivalFn_pos (hmax_eq ▸ hx.2))).ne')).div
        (continuousOn_id.pow 2) fun x hx ↦ pow_ne_zero 2 (hx₀_pos.trans hx.1).ne'
    refine hdom.mono' (hcont_U.aestronglyMeasurable hU_meas) ?_
    filter_upwards [ae_restrict_mem hU_meas] with x hx
    have hx_int : x ∈ F.interiorInterval :=
      ⟨(hm_int.1.trans hx₀_gt).trans hx.1, hmax_eq ▸ hx.2⟩
    have hSx_pos : 0 < F.survivalFn x := F.survivalFn_pos hx_int.2
    have hsurv_eq := (hcdf_surv_shift η hη x ⟨hx_int.1.le, hx_int.2.le⟩).2
    have hηK : |η| * K ≤ 1 / 4 := by
      calc |η| * K ≤ (1 / (4 * (K + 1))) * (K + 1) :=
            mul_le_mul habs.le (by linarith) hK (by positivity)
        _ = 1 / 4 := by field_simp [hK1.ne']
    have hηD : |η * D x| ≤ (1 / 4 : ℝ) * F.survivalFn x := by
      rw [abs_mul]
      calc |η| * |D x| ≤ |η| * (K * F.survivalFn x) :=
            mul_le_mul_of_nonneg_left (hD_bounds x ⟨hx_int.1.le, hx_int.2.le⟩).2 (abs_nonneg _)
        _ = (|η| * K) * F.survivalFn x := by ring
        _ ≤ (1 / 4 : ℝ) * F.survivalFn x := mul_le_mul_of_nonneg_right hηK hSx_pos.le
    have hrat_lo : 3 / 4 ≤ (F_can η).survivalFn x / F.survivalFn x := by
      rw [hsurv_eq, le_div_iff₀ hSx_pos]
      linarith [(abs_le.mp hηD).2]
    have hrat_hi : (F_can η).survivalFn x / F.survivalFn x ≤ 5 / 4 := by
      rw [hsurv_eq, div_le_iff₀ hSx_pos]
      linarith [(abs_le.mp hηD).1]
    have hlog_lo : Real.log (3 / 4) ≤ Real.log ((F_can η).survivalFn x / F.survivalFn x) :=
      Real.log_le_log (by norm_num) hrat_lo
    have hlog_hi : Real.log ((F_can η).survivalFn x / F.survivalFn x) ≤ Real.log (5 / 4) :=
      Real.log_le_log (lt_of_lt_of_le (by norm_num) hrat_lo) hrat_hi
    have hlog_abs : |Real.log ((F_can η).survivalFn x / F.survivalFn x)| ≤ C_log := by
      rw [abs_le]
      exact ⟨by dsimp [C_log]
                linarith [neg_abs_le (Real.log (3 / 4)), abs_nonneg (Real.log (5 / 4))],
        by dsimp [C_log]; linarith [le_abs_self (Real.log (5 / 4)), abs_nonneg (Real.log (3 / 4))]⟩
    have hx_pos : 0 < x := hx₀_pos.trans hx.1
    have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg x)), hrpow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hlog_abs (inv_nonneg.mpr (sq_nonneg x))
  -- Negative-`η` contraction properties (`η ∈ Ioo (-ηBar) 0`)
  have hneg_props : ∀ η ∈ Ioo (-ηBar) 0,
      let μ_η := perturbedDensityMeasure F δ η
      IsProbabilityMeasure μ_η ∧ IsMeanPreservingSpread μ_η F.μ ∧
        IsNontrivialComparison μ_η F.μ := by
    intro η hη
    have hη_sym : η ∈ Ioo (-ηBar) ηBar := ⟨hη.1, hη.2.trans hηBar_pos⟩
    have hnη_sym : -η ∈ Ioo (-ηBar) ηBar := ⟨by linarith [hη.2, hηBar_pos], by linarith [hη.1]⟩
    have hnη_pos : -η ∈ Ioo (0 : ℝ) η₁ :=
      ⟨neg_pos.mpr hη.2, (neg_lt_iff_pos_add'.mpr (by linarith [hη.1])).trans_le hηBar_le1⟩
    obtain ⟨habs_neg, heq_neg⟩ := hF_can_eq η hη_sym
    obtain ⟨habs_pos, heq_pos⟩ := hF_can_eq (-η) hnη_sym
    have hprob_neg : IsProbabilityMeasure (perturbedDensityMeasure F δ η) := by
      have h := (F_can η).isProb
      rwa [show (F_can η).μ = perturbedDensityMeasure F δ η by rw [heq_neg]; rfl] at h
    have hmps_neg : ConvexOrder (perturbedDensityMeasure F δ η) F.μ := by
      intro φ hφ
      have hφ_cont : Continuous φ := hφ.locallyLipschitz.continuous
      by_cases htop : ∫⁻ x, ENNReal.ofReal (φ x) ∂F.μ = ⊤
      · rw [upperExpectation_eq_top_of_lintegral_ofReal_eq_top φ F.μ htop]
        exact le_top
      · have hpos_lt : ∫⁻ x, ENNReal.ofReal (φ x) ∂F.μ < ⊤ := lt_top_iff_ne_top.mpr htop
        have hneg_lt : ∫⁻ x, ENNReal.ofReal (-φ x) ∂F.μ < ⊤ :=
          convex_neg_part_lintegral_lt_top F hφ
        have hint_of_bounds : ∀ G₀ : RegularValueDist,
            (∫⁻ x, ENNReal.ofReal (φ x) ∂G₀.μ) < ⊤ → Integrable φ G₀.μ := by
          intro G₀ hposG
          have hnegG := convex_neg_part_lintegral_lt_top G₀ hφ
          refine ⟨hφ_cont.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_enorm]
          have hle : (fun x ↦ ‖φ x‖ₑ) ≤
              fun x ↦ ENNReal.ofReal (φ x) + ENNReal.ofReal (-φ x) := by
            intro x
            dsimp only
            rw [Real.enorm_eq_ofReal_abs]
            rcases le_total 0 (φ x) with h0 | h0
            · rw [abs_of_nonneg h0, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h0), add_zero]
            · rw [abs_of_nonpos h0, ENNReal.ofReal_of_nonpos h0, zero_add]
          have hsum_lt : (∫⁻ x, (ENNReal.ofReal (φ x) + ENNReal.ofReal (-φ x)) ∂G₀.μ) < ⊤ := by
            have hm1 : Measurable fun x ↦ ENNReal.ofReal (φ x) :=
              ENNReal.measurable_ofReal.comp hφ_cont.measurable
            rw [lintegral_add_left hm1]
            exact ENNReal.add_lt_top.mpr ⟨hposG, hnegG⟩
          exact lt_of_le_of_lt (lintegral_mono hle) hsum_lt
        have hintF : Integrable φ F.μ := hint_of_bounds F hpos_lt
        have hb_neg := (lintegral_perturbed_le_and_ge F δ hδ_cont hK hδ_bdd habs_neg
          (ENNReal.measurable_ofReal.comp hφ_cont.measurable)).2
        have hb_pos := (lintegral_perturbed_le_and_ge F δ hδ_cont hK hδ_bdd habs_pos
          (ENNReal.measurable_ofReal.comp hφ_cont.measurable)).2
        have hint_neg : Integrable φ (F_can η).μ := hint_of_bounds (F_can η) (by
          rw [show (F_can η).μ = perturbedDensityMeasure F δ η by rw [heq_neg]; rfl]
          exact lt_of_le_of_lt hb_neg (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpos_lt))
        have hint_pos : Integrable φ (F_can (-η)).μ := hint_of_bounds (F_can (-η)) (by
          rw [show (F_can (-η)).μ = perturbedDensityMeasure F δ (-η) by rw [heq_pos]; rfl]
          exact lt_of_le_of_lt hb_pos (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpos_lt))
        have hμ_neg_eq : (F_can η).μ = perturbedDensityMeasure F δ η := by rw [heq_neg]; rfl
        have hμ_pos_eq : (F_can (-η)).μ = perturbedDensityMeasure F δ (-η) := by
          rw [heq_pos]; rfl
        rw [← hμ_neg_eq, upperExpectation_eq_coe_integral_of_integrable φ _ hint_neg,
          upperExpectation_eq_coe_integral_of_integrable φ _ hintF, EReal.coe_le_coe_iff]
        have hcx_pos := (hmps (-η) hnη_pos).2.1 φ hφ
        rw [← hμ_pos_eq, upperExpectation_eq_coe_integral_of_integrable φ _ hintF,
          upperExpectation_eq_coe_integral_of_integrable φ _ hint_pos,
          EReal.coe_le_coe_iff] at hcx_pos
        have hsum : ∫ x, φ x ∂(F_can η).μ + ∫ x, φ x ∂(F_can (-η)).μ = 2 * ∫ x, φ x ∂F.μ := by
          rw [(F_can η).integral_eq_integral_f, (F_can (-η)).integral_eq_integral_f,
            F.integral_eq_integral_f]
          have hi1 : (F_can η).interiorInterval = F.interiorInterval ∧
              (F_can η).f = fun x ↦ F.f x + η * δ x := by rw [heq_neg]; exact ⟨rfl, rfl⟩
          have hi2 : (F_can (-η)).interiorInterval = F.interiorInterval ∧
              (F_can (-η)).f = fun x ↦ F.f x + (-η) * δ x := by rw [heq_pos]; exact ⟨rfl, rfl⟩
          rw [hi1.1, hi1.2, hi2.1, hi2.2]
          have hint1 :
              IntegrableOn (fun x ↦ φ x * (F.f x + η * δ x)) F.interiorInterval volume := by
            have h := hint_neg
            rw [hμ_neg_eq, perturbedDensityMeasure] at h
            have hfη_m : AEMeasurable (fun x ↦ ENNReal.ofReal (F.f x + η * δ x))
                (volume.restrict F.interiorInterval) :=
              ENNReal.measurable_ofReal.comp_aemeasurable
                ((F.f_continuousOn.add (continuousOn_const.mul hδ_cont)).aemeasurable hm)
            have h' := (integrable_withDensity_iff_integrable_smul₀' hfη_m
              (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h
            refine IntegrableOn.congr_fun h' (fun x hx ↦ ?_) hm
            have hf_pos : 0 ≤ F.f x + η * δ x := by
              have hp := (perturbedDensity_aux F δ hδ_cont hK hδ_bdd hδ_zero η habs_neg).1
                x hx.1 hx.2
              exact hp.le
            rw [smul_eq_mul, ENNReal.toReal_ofReal hf_pos, mul_comm]
          have hint2 :
              IntegrableOn (fun x ↦ φ x * (F.f x + (-η) * δ x)) F.interiorInterval volume := by
            have h := hint_pos
            rw [hμ_pos_eq, perturbedDensityMeasure] at h
            have hfη_m : AEMeasurable (fun x ↦ ENNReal.ofReal (F.f x + (-η) * δ x))
                (volume.restrict F.interiorInterval) :=
              ENNReal.measurable_ofReal.comp_aemeasurable
                ((F.f_continuousOn.add (continuousOn_const.mul hδ_cont)).aemeasurable hm)
            have h' := (integrable_withDensity_iff_integrable_smul₀' hfη_m
              (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h
            refine IntegrableOn.congr_fun h' (fun x hx ↦ ?_) hm
            have hf_pos : 0 ≤ F.f x + (-η) * δ x := by
              have hp := (perturbedDensity_aux F δ hδ_cont hK hδ_bdd hδ_zero (-η) habs_pos).1
                x hx.1 hx.2
              exact hp.le
            rw [smul_eq_mul, ENNReal.toReal_ofReal hf_pos, mul_comm]
          rw [← integral_add hint1 hint2, ← integral_const_mul]
          refine setIntegral_congr_fun hm fun x _ ↦ by ring
        linarith
    have hnt_neg : IsNontrivialComparison (perturbedDensityMeasure F δ η) F.μ := by
      by_contra htriv
      unfold IsNontrivialComparison at htriv
      have hzero_vol : volume {u ∈ Ioo (0 : ℝ) 1 |
          quantile (perturbedDensityMeasure F δ η) u ≠ quantile F.μ u} = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp htriv)
      have hae_q : quantile (F_can η).μ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quantile F.μ := by
        rw [show (F_can η).μ = perturbedDensityMeasure F δ η by rw [heq_neg]; rfl,
          Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
        have hset : {u : ℝ | ¬(u ∈ Ioo (0 : ℝ) 1 →
            quantile (perturbedDensityMeasure F δ η) u = quantile F.μ u)} =
            {u ∈ Ioo (0 : ℝ) 1 |
              quantile (perturbedDensityMeasure F δ η) u ≠ quantile F.μ u} := by
          ext u; simp [and_assoc]
        rwa [hset]
      have hmap1 := map_quantile_eq (F_can η).measure_compl_Ici_θMin
      have hmap2 := map_quantile_eq F.measure_compl_Ici_θMin
      have hμ_eq : (F_can η).μ = F.μ :=
        hmap1.symm.trans ((Measure.map_congr hae_q).trans hmap2)
      have hD_zero : ∀ x ∈ F.supportInterval, D x = 0 := by
        intro x hx
        have hc := (hcdf_surv_shift η hη_sym x hx).1
        have heq_cdf : (F_can η).cdfFn x = F.cdfFn x := by
          unfold RegularValueDist.cdfFn; rw [hμ_eq]
        rw [heq_cdf] at hc
        have hmul0 : η * D x = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left hη.2.ne
      obtain ⟨x₀, hx₀, hMx₀⟩ := hM_pos
      have hMx₀_zero : M x₀ = 0 := by
        dsimp only [M]
        rw [intervalIntegral.integral_of_le hx₀.1.le, integral_Ioc_eq_integral_Ioo]
        have h0 : EqOn D (fun _ ↦ 0) (Ioo F.θMin x₀) := fun y hy ↦
          hD_zero y ⟨hy.1.le, (ENNReal.ofReal_le_ofReal hy.2.le).trans hx₀.2.le⟩
        rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
      linarith
    exact ⟨hprob_neg, hmps_neg, hnt_neg⟩
  -- Integrability of `D x / (x ^ 2 * F.survivalFn x)` when `0 < F.θMin`
  have hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ D x / (x ^ 2 * F.survivalFn x)) F.interiorInterval volume := by
    intro hθ_pos
    have hsub : F.interiorInterval ⊆ Ioi F.θMin := fun _ hx ↦ hx.1
    have hdom : IntegrableOn (fun x ↦ K * x ^ (-2 : ℝ)) F.interiorInterval volume :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hθ_pos).mono_set
        hsub).const_mul K
    have hcont_on : ContinuousOn (fun x ↦ D x / (x ^ 2 * F.survivalFn x)) F.interiorInterval :=
      (hD_cont.mono fun x hx ↦ ⟨hx.1.le, hx.2.le⟩).div
        ((continuousOn_id.pow 2).mul F.continuous_survivalFn.continuousOn)
        fun x hx ↦ mul_ne_zero (pow_ne_zero 2 (hθ_pos.trans hx.1).ne')
          (F.survivalFn_pos hx.2).ne'
    refine hdom.mono' (hcont_on.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx_pos : 0 < x := hθ_pos.trans hx.1
    have hSx_pos : 0 < F.survivalFn x := F.survivalFn_pos hx.2
    have hDb := (hD_bounds x ⟨hx.1.le, hx.2.le⟩).2
    have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hx_pos) hSx_pos), hrpow]
    calc |D x| / (x ^ 2 * F.survivalFn x)
        ≤ (K * F.survivalFn x) / (x ^ 2 * F.survivalFn x) :=
          div_le_div_of_nonneg_right hDb (mul_pos (sq_pos_of_pos hx_pos) hSx_pos).le
      _ = K * (x ^ 2)⁻¹ := by field_simp [hSx_pos.ne', (sq_pos_of_pos hx_pos).ne']
  refine ⟨hD_atom_int, K, ηBar, F_can, hK, hηBar_pos, hηBar_leK, hδ_bdd, hδ_int, hδ_zero,
    hxδ_int, hxδ_zero, hD_min, hD_cont, hD_deriv, hD_bounds, hM_nn, hM_cont, hM_deriv, hM_pos,
    fun η hη ↦ ?_, hF_can_zero_μ, hneg_props⟩
  obtain ⟨_, heq⟩ := hF_can_eq η hη
  refine ⟨by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl,
    htails η hη, hcdf_surv_shift η hη⟩

/-! ## 2. Symmetric Two-Sided First Variation (`d₂ > 0`) -/

private theorem interior_sub_supp (G₀ : RegularValueDist) :
    G₀.interiorInterval ⊆ G₀.supportInterval :=
  fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩

private theorem interior_sub_ho (G₀ : RegularValueDist) :
    G₀.interiorInterval ⊆ G₀.halfOpenSupport :=
  fun _ hx ↦ ⟨hx.1.le, hx.2⟩

private theorem hasDerivAt_survivalFn (G₀ : RegularValueDist) {x : ℝ}
    (hx : x ∈ G₀.interiorInterval) :
    HasDerivAt G₀.survivalFn (-G₀.f x) x :=
  ((hasDerivAt_const x (1 : ℝ)).sub (G₀.hasDerivAt_cdfFn hx)).congr_deriv (by ring)

private theorem exists_gt_mem_interiorInterval (G₀ : RegularValueDist) {x : ℝ}
    (hx : x ∈ G₀.halfOpenSupport) :
    ∃ x₁ ∈ G₀.interiorInterval, x < x₁ := by
  have hcdf_nn : 0 ≤ G₀.cdfFn x := ProbabilityTheory.cdf_nonneg G₀.μ x
  have hcdf_lt : G₀.cdfFn x < 1 := G₀.cdfFn_lt_one hx.2
  let u₀ := (G₀.cdfFn x + 1) / 2
  have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
  refine ⟨G₀.quantileFn u₀, G₀.quantileFn_mem_interiorInterval hu₀, ?_⟩
  have h1 := G₀.strictMonoOn_quantileFn (a := G₀.cdfFn x) (b := u₀)
    ⟨hcdf_nn, hcdf_lt⟩ ⟨hu₀.1.le, hu₀.2⟩ (by dsimp [u₀]; linarith)
  rwa [G₀.quantileFn_cdfFn ⟨hx.1, hx.2.le⟩] at h1

private theorem continuousOn_primitive_halfOpenSupport (G₀ : RegularValueDist) {g : ℝ → ℝ}
    (hg : ∀ x₁ ∈ G₀.interiorInterval, IntervalIntegrable g volume G₀.θMin x₁) :
    ContinuousOn (fun x ↦ ∫ t in G₀.θMin..x, g t) G₀.halfOpenSupport := by
  intro x hx
  obtain ⟨x₁, hx₁, hlt⟩ := exists_gt_mem_interiorInterval G₀ hx
  have hprim := intervalIntegral.continuousOn_primitive_interval' (hg x₁ hx₁) left_mem_uIcc
  rw [uIcc_of_le hx₁.1.le] at hprim
  refine (hprim x ⟨hx.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio x₁, isOpen_Iio, hlt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩

private theorem plannedExposure_props (G₀ : RegularValueDist) :
    plannedExposure G₀ G₀.θMin = 0 ∧
      MonotoneOn (plannedExposure G₀) G₀.halfOpenSupport ∧
      (∀ x ∈ G₀.halfOpenSupport, 0 ≤ plannedExposure G₀ x) ∧
      ContinuousOn (plannedExposure G₀) G₀.halfOpenSupport := by
  have h0 : plannedExposure G₀ G₀.θMin = 0 := intervalIntegral.integral_same
  have hmono : MonotoneOn (plannedExposure G₀) G₀.halfOpenSupport := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · unfold plannedExposure
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_hazardRate G₀ hx)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr ?_)]
      · have hnn : 0 ≤ ∫ z in x..y, z * G₀.hazardRate z := by
          rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_nonneg measurableSet_Ioo fun z hz ↦ ?_
          have hz_int : z ∈ G₀.interiorInterval :=
            ⟨hx.1.trans_lt hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hy.2⟩
          exact mul_nonneg (G₀.θMin_nonneg.trans hz_int.1.le) (G₀.hazardRate_pos hz_int).le
        linarith
      · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1).mp
          (intervalIntegrable_mul_hazardRate G₀ hy)).mono_set (Ioo_subset_Ioo_left hx.1)
  have hnn : ∀ x ∈ G₀.halfOpenSupport, 0 ≤ plannedExposure G₀ x := fun x hx ↦
    h0 ▸ hmono ⟨le_rfl, G₀.θMin_lt_θMax⟩ hx hx.1
  exact ⟨h0, hmono, hnn, continuousOn_primitive_halfOpenSupport G₀ fun x₁ hx₁ ↦
    intervalIntegrable_mul_hazardRate G₀ ⟨hx₁.1.le, hx₁.2⟩⟩

private theorem upperTail_integral_eq_of_hasDerivAt (F : RegularValueDist)
    {W w : ℝ → ℝ} {s : ℝ} (hs : s ∈ F.halfOpenSupport)
    (hW_cont : ContinuousOn W {x : ℝ | s ≤ x ∧ ENNReal.ofReal x < F.θMax})
    (hW_deriv : ∀ x ∈ {x : ℝ | s < x ∧ ENNReal.ofReal x < F.θMax}, HasDerivAt W (-w x) x)
    (hw_int : IntegrableOn w {x : ℝ | s < x ∧ ENNReal.ofReal x < F.θMax} volume)
    (hW_bound : ∃ C ≥ 0, ∀ x ∈ {x : ℝ | s < x ∧ ENNReal.ofReal x < F.θMax},
      |W x| ≤ C * F.survivalFn x) :
    ∫ x in {x : ℝ | s < x ∧ ENNReal.ofReal x < F.θMax}, w x = W s := by
  let U := {x : ℝ | s < x ∧ ENNReal.ofReal x < F.θMax}
  have hU_meas : MeasurableSet U :=
    measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  obtain ⟨C, _, hW_bdd⟩ := hW_bound
  let u_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hu_mem : ∀ n, u_seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨by dsimp [u_seq]; linarith [(div_lt_one (zero_lt_one.trans hd)).mpr hd],
      by dsimp [u_seq]; linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
  have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
  let r_seq : ℕ → ℝ := fun n ↦ F.quantileFn (u_seq n)
  have hr_int : ∀ n, r_seq n ∈ F.interiorInterval := fun n ↦
    F.quantileFn_mem_interiorInterval (hu_mem n)
  have hsurv_r : ∀ n, F.survivalFn (r_seq n) = 1 / ((n : ℝ) + 2) := fun n ↦ by
    have hcdf := F.cdfFn_quantileFn ⟨(hu_mem n).1.le, (hu_mem n).2⟩
    change 1 - F.cdfFn (r_seq n) = _
    rw [hcdf]; dsimp [u_seq]; ring
  have hev_gt : ∀ x ∈ F.halfOpenSupport, ∀ᶠ n in atTop, x < r_seq n := by
    intro x hx
    have h1_pos : 0 < 1 - F.cdfFn x := sub_pos.mpr (F.cdfFn_lt_one hx.2)
    filter_upwards [hinv_lim.eventually (gt_mem_nhds h1_pos)] with n hn
    have hlt_u : F.cdfFn x < u_seq n := by dsimp [u_seq]; linarith
    have hq := F.strictMonoOn_quantileFn (a := F.cdfFn x) (b := u_seq n)
      ⟨ProbabilityTheory.cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩
      ⟨(hu_mem n).1.le, (hu_mem n).2⟩ hlt_u
    rwa [F.quantileFn_cdfFn ⟨hx.1, hx.2.le⟩] at hq
  let f_seq : ℕ → ℝ → ℝ := fun n ↦ (Ioo s (r_seq n)).indicator w
  have hf_meas : ∀ n, AEStronglyMeasurable (f_seq n) (volume.restrict U) := fun n ↦
    hw_int.aestronglyMeasurable.indicator measurableSet_Ioo
  have hf_bound : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖f_seq n x‖ ≤ ‖w x‖ := fun _ ↦
    Eventually.of_forall fun x ↦ norm_indicator_le_norm_self w x
  have hf_lim : ∀ᵐ x ∂volume.restrict U, Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (w x)) := by
    filter_upwards [ae_restrict_mem hU_meas] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_gt x ⟨hs.1.trans hx.1.le, hx.2⟩] with n hn
    exact (indicator_of_mem (show x ∈ Ioo s (r_seq n) from ⟨hx.1, hn⟩) w).symm
  have hint_lim : Tendsto (fun n ↦ ∫ x in U, f_seq n x) atTop (𝓝 (∫ x in U, w x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x‖) hf_meas hw_int.norm hf_bound hf_lim
  have hftc_ev : (fun n ↦ ∫ x in U, f_seq n x) =ᶠ[atTop] fun n ↦ W s - W (r_seq n) := by
    filter_upwards [hev_gt s hs] with n hsn
    have hsub_U : Ioo s (r_seq n) ⊆ U := fun x hx ↦
      ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt (hr_int n).2⟩
    have hIcc_sub : [[s, r_seq n]] ⊆ {x : ℝ | s ≤ x ∧ ENNReal.ofReal x < F.θMax} := by
      rw [uIcc_of_le hsn.le]
      exact fun x hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt (hr_int n).2⟩
    have hw_iv : IntervalIntegrable (fun x ↦ -w x) volume s (r_seq n) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsn.le).mpr (hw_int.mono_set hsub_U)).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hW_cont.mono hIcc_sub)
      (fun x hx ↦ by
        rw [min_eq_left hsn.le, max_eq_right hsn.le] at hx
        exact (hW_deriv x (hsub_U hx)).hasDerivWithinAt) hw_iv
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hsn.le,
      integral_Ioc_eq_integral_Ioo] at hftc
    dsimp only [f_seq]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_U]
    linarith
  have hW_lim : Tendsto (fun n ↦ W (r_seq n)) atTop (𝓝 0) := by
    have hC_lim : Tendsto (fun n : ℕ ↦ C * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv_lim.const_mul C
    refine squeeze_zero_norm' ?_ hC_lim
    filter_upwards [hev_gt s hs] with n hsn
    rw [Real.norm_eq_abs, ← hsurv_r n]
    exact hW_bdd (r_seq n) ⟨hsn, (hr_int n).2⟩
  have hrhs_lim : Tendsto (fun n ↦ W s - W (r_seq n)) atTop (𝓝 (W s)) := by
    simpa using tendsto_const_nhds.sub hW_lim
  exact tendsto_nhds_unique (hint_lim.congr' hftc_ev) hrhs_lim

private theorem upperTriangle_fubini (F : RegularValueDist) {g h : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict F.interiorInterval))
    (hh_meas : AEStronglyMeasurable h (volume.restrict F.interiorInterval))
    (hg_loc : ∀ t ∈ F.interiorInterval, IntegrableOn g (Ioo F.θMin t) volume)
    (hdom : IntegrableOn (fun t ↦ (∫ s in Ioo F.θMin t, |g s|) * |h t|)
      F.interiorInterval volume) :
    ∫ s in F.interiorInterval,
        g s * (∫ t in {t : ℝ | s < t ∧ ENNReal.ofReal t < F.θMax}, h t) =
      ∫ t in F.interiorInterval, (∫ s in F.θMin..t, g s) * h t := by
  let S := F.interiorInterval
  have hm : MeasurableSet S := F.isOpen_interiorInterval.measurableSet
  let mS := volume.restrict S
  let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ g p.1 * h p.2)
  have hK_meas : AEStronglyMeasurable K (mS.prod mS) :=
    (hg_meas.comp_fst.mul hh_meas.comp_snd).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hIio_inter : ∀ t ∈ S, Iio t ∩ S = Ioo F.θMin t := fun t ht ↦ by
    ext s
    simp only [S, RegularValueDist.interiorInterval, mem_inter_iff, mem_Iio, mem_ofPred_eq, mem_Ioo]
    exact ⟨fun hs ↦ ⟨hs.2.1, hs.1⟩,
      fun hs ↦ ⟨hs.2, hs.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt ht.2⟩⟩
  have hIoi_inter : ∀ s ∈ S, Ioi s ∩ S = {t : ℝ | s < t ∧ ENNReal.ofReal t < F.θMax} :=
    fun s hs ↦ by
      ext t
      simp only [S, RegularValueDist.interiorInterval, mem_inter_iff, mem_Ioi, mem_ofPred_eq]
      exact ⟨fun ht ↦ ⟨ht.1, ht.2.2⟩, fun ht ↦ ⟨ht.1, hs.1.trans ht.1, ht.2⟩⟩
  have hK_int : Integrable K (mS.prod mS) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hm] with t ht
      have hfun : (fun s ↦ K (s, t)) = (Iio t).indicator (fun s ↦ g s * h t) := by
        ext s; by_cases hst : s < t <;> simp [K, hst]
      rw [hfun, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, hIio_inter t ht]
      exact (hg_loc t ht).mul_const (h t)
    · refine IntegrableOn.congr_fun hdom (fun t ht ↦ ?_) hm
      have hfun : (fun s ↦ ‖K (s, t)‖) = (Iio t).indicator (fun s ↦ |g s| * |h t|) := by
        ext s
        by_cases hst : s < t
        · simp [K, hst, Real.norm_eq_abs]
        · simp [K, hst]
      rw [hfun, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        hIio_inter t ht, integral_mul_const]
  have hswap := integral_integral_swap (μ := mS) (ν := mS) (f := fun s t ↦ K (s, t)) hK_int
  have hlhs : ∫ s, (∫ t, K (s, t) ∂mS) ∂mS =
      ∫ s in S, g s * (∫ t in {t : ℝ | s < t ∧ ENNReal.ofReal t < F.θMax}, h t) := by
    refine setIntegral_congr_fun hm fun s hs ↦ ?_
    have hfun : (fun t ↦ K (s, t)) = (Ioi s).indicator (fun t ↦ g s * h t) := by
      ext t; by_cases hst : s < t <;> simp [K, hst]
    rw [hfun, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hIoi_inter s hs, integral_const_mul]
  have hrhs : ∫ t, (∫ s, K (s, t) ∂mS) ∂mS =
      ∫ t in S, (∫ s in F.θMin..t, g s) * h t := by
    refine setIntegral_congr_fun hm fun t ht ↦ ?_
    have hfun : (fun s ↦ K (s, t)) = (Iio t).indicator (fun s ↦ g s * h t) := by
      ext s; by_cases hst : s < t <;> simp [K, hst]
    rw [hfun, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hIio_inter t ht, integral_mul_const, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo]
  exact hlhs.symm.trans (hswap.trans hrhs)

private theorem peaceProb_and_tail_type_formulas (G₀ : RegularValueDist) :
    IntegrableOn (fun x ↦ G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x))
      G₀.interiorInterval volume ∧
    IntegrableOn (fun x ↦ x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x))
      G₀.interiorInterval volume ∧
    peaceProb expTech G₀ =
      2 * ∫ x in G₀.interiorInterval,
        G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) ∧
    1 - peaceProb expTech G₀ =
      ∫ x in G₀.interiorInterval,
        x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) ∧
    (∀ s ∈ G₀.halfOpenSupport,
      ∫ x in {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax},
          x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) =
        G₀.survivalFn s ^ 2 * Real.exp (-plannedExposure G₀ s) -
          2 * ∫ x in {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax},
            G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x)) ∧
    (∀ s ∈ G₀.halfOpenSupport,
      ∫ x in {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax}, G₀.survivalFn x * G₀.f x =
        G₀.survivalFn s ^ 2 / 2) := by
  classical
  have hm := G₀.isOpen_interiorInterval.measurableSet
  obtain ⟨hβ0, _, hβ_nn, hβ_cont⟩ := plannedExposure_props G₀
  obtain ⟨hxf_int, _⟩ := integrableOn_mul_f_and_mean G₀
  have hβ_cont_int : ContinuousOn (plannedExposure G₀) G₀.interiorInterval :=
    hβ_cont.mono (interior_sub_ho G₀)
  have hint1 : IntegrableOn
      (fun x ↦ G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x))
      G₀.interiorInterval volume := by
    refine G₀.integrableOn_f.mono'
      ((G₀.continuous_survivalFn.continuousOn.mul G₀.f_continuousOn |>.mul
        (Real.continuous_exp.comp_continuousOn hβ_cont_int.neg)).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hS_pos : 0 ≤ G₀.survivalFn x := (G₀.survivalFn_pos hx.2).le
    have hS_le : G₀.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg G₀.μ x)
    have hf_nn : 0 ≤ G₀.f x := (G₀.f_pos x hx.1 hx.2).le
    have hexp_le : Real.exp (-plannedExposure G₀ x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hS_pos hf_nn) (Real.exp_pos _).le)]
    calc G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x)
        ≤ 1 * G₀.f x * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hS_le hf_nn) hexp_le
          (Real.exp_pos _).le (mul_nonneg zero_le_one hf_nn)
      _ = G₀.f x := by ring
  have hint2 : IntegrableOn
      (fun x ↦ x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x))
      G₀.interiorInterval volume := by
    refine hxf_int.mono'
      (((continuousOn_id.mul G₀.continuous_survivalFn.continuousOn).mul G₀.f_continuousOn |>.mul
        (Real.continuous_exp.comp_continuousOn hβ_cont_int.neg)).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx_nn : 0 ≤ x := G₀.θMin_nonneg.trans hx.1.le
    have hS_pos : 0 ≤ G₀.survivalFn x := (G₀.survivalFn_pos hx.2).le
    have hS_le : G₀.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg G₀.μ x)
    have hf_nn : 0 ≤ G₀.f x := (G₀.f_pos x hx.1 hx.2).le
    have hexp_le : Real.exp (-plannedExposure G₀ x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hx_nn hS_pos) hf_nn) (Real.exp_pos _).le)]
    calc x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x)
        ≤ x * 1 * G₀.f x * 1 := by
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg hx_nn zero_le_one) hf_nn)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le hx_nn) hf_nn
      _ = x * G₀.f x := by ring
  have hpeace : peaceProb expTech G₀ =
      2 * ∫ x in G₀.interiorInterval,
        G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) := by
    let φ : ℝ → ℝ := G₀.interiorInterval.piecewise
      (fun x ↦ G₀.survivalFn x * Real.exp (-plannedExposure G₀ x)) (fun _ ↦ 0)
    have hφ_meas : Measurable φ :=
      (G₀.continuous_survivalFn.continuousOn.mul
        (Real.continuous_exp.comp_continuousOn hβ_cont_int.neg)).measurable_piecewise
        continuousOn_const hm
    have hφ_int : Integrable φ G₀.μ := by
      refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 ?_
      filter_upwards with x
      by_cases hx : x ∈ G₀.interiorInterval
      · simp only [φ, piecewise_eq_of_mem _ _ _ hx]
        have hS_pos : 0 ≤ G₀.survivalFn x := (G₀.survivalFn_pos hx.2).le
        have hS_le : G₀.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg G₀.μ x)
        have hexp_le : Real.exp (-plannedExposure G₀ x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
        rw [Real.norm_of_nonneg (mul_nonneg hS_pos (Real.exp_pos _).le)]
        calc G₀.survivalFn x * Real.exp (-plannedExposure G₀ x)
            ≤ 1 * 1 := mul_le_mul hS_le hexp_le (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      · simp [φ, piecewise_eq_of_notMem _ _ _ hx]
    have htype : ∫ x, φ x ∂G₀.μ =
        ∫ x in G₀.interiorInterval,
          G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) := by
      rw [G₀.integral_eq_integral_f φ]
      refine setIntegral_congr_fun hm fun x hx ↦ ?_
      simp only [φ, piecewise_eq_of_mem _ _ _ hx]; ring
    have hquant : ∫ x, φ x ∂G₀.μ =
        ∫ u in (0 : ℝ)..1, (1 - u) * quantileSurvival G₀.quantileFn u := by
      rw [integral_eq_integral_quantile G₀.measure_compl_Ici_θMin hφ_int,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      change φ (G₀.quantileFn u) = (1 - u) * quantileSurvival G₀.quantileFn u
      have hq_int := G₀.quantileFn_mem_interiorInterval hu
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      simp only [φ, piecewise_eq_of_mem _ _ _ hq_int, quantileSurvival]
      rw [plannedExposure_quantileFn G₀ hu_Ico]
      have hS_q : G₀.survivalFn (G₀.quantileFn u) = 1 - u := by
        change 1 - G₀.cdfFn (G₀.quantileFn u) = 1 - u
        rw [G₀.cdfFn_quantileFn hu_Ico]
      rw [hS_q]
    rw [peaceProb_eq_quantilePeaceProb]
    unfold quantilePeaceProb quantilePeaceFunctional
    change 2 * ∫ u in (0 : ℝ)..1, (1 - u) * quantileSurvival G₀.quantileFn u = _
    rw [← hquant, htype]
  have htail_comb : ∀ s ∈ G₀.halfOpenSupport,
      ∫ x in {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax},
          (2 + x) * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) =
        G₀.survivalFn s ^ 2 * Real.exp (-plannedExposure G₀ s) := by
    intro s hs
    let U := {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax}
    have hU_sub : U ⊆ G₀.interiorInterval := fun x hx ↦ ⟨hs.1.trans_lt hx.1, hx.2⟩
    have hsub_ho : {x : ℝ | s ≤ x ∧ ENNReal.ofReal x < G₀.θMax} ⊆ G₀.halfOpenSupport :=
      fun x hx ↦ ⟨hs.1.trans hx.1, hx.2⟩
    have hw_eq : EqOn (fun x ↦ (2 + x) * G₀.survivalFn x * G₀.f x *
          Real.exp (-plannedExposure G₀ x))
        (fun x ↦ 2 * (G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x)) +
          x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x)) U :=
      fun x _ ↦ by ring
    have hw_int : IntegrableOn (fun x ↦ (2 + x) * G₀.survivalFn x * G₀.f x *
        Real.exp (-plannedExposure G₀ x)) U volume :=
      IntegrableOn.congr_fun
        (((hint1.mono_set hU_sub).const_mul 2).add (hint2.mono_set hU_sub))
        (fun x hx ↦ (hw_eq hx).symm)
        (measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
    refine upperTail_integral_eq_of_hasDerivAt G₀ (W := fun x ↦
        G₀.survivalFn x ^ 2 * Real.exp (-plannedExposure G₀ x)) hs
      ((G₀.continuous_survivalFn.continuousOn.pow 2).mul
        (Real.continuous_exp.comp_continuousOn (hβ_cont.mono hsub_ho).neg))
      (fun x hx ↦ ?_) hw_int ⟨1, zero_le_one, fun x hx ↦ ?_⟩
    · have hx_int := hU_sub hx
      have hS2_deriv := (hasDerivAt_survivalFn G₀ hx_int).pow 2
      have hexp_deriv : HasDerivAt (fun z ↦ Real.exp (-plannedExposure G₀ z))
          (Real.exp (-plannedExposure G₀ x) * (-(x * G₀.hazardRate x))) x :=
        (hasDerivAt_plannedExposure G₀ hx_int).neg.exp
      refine (hS2_deriv.mul hexp_deriv).congr_deriv ?_
      have hSx_ne : G₀.survivalFn x ≠ 0 := (G₀.survivalFn_pos hx_int.2).ne'
      dsimp only [RegularValueDist.hazardRate, Pi.pow_apply]
      field_simp [hSx_ne]
      ring
    · have hx_int := hU_sub hx
      have hS_pos : 0 ≤ G₀.survivalFn x := (G₀.survivalFn_pos hx_int.2).le
      have hS_le : G₀.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg G₀.μ x)
      have hexp_le : Real.exp (-plannedExposure G₀ x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx_int.1.le, hx_int.2⟩))
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), one_mul, sq]
      calc G₀.survivalFn x * G₀.survivalFn x * Real.exp (-plannedExposure G₀ x)
          ≤ 1 * G₀.survivalFn x * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hS_le hS_pos)
            hexp_le (Real.exp_pos _).le (mul_nonneg zero_le_one hS_pos)
        _ = G₀.survivalFn x := by ring
  have htail_dis : ∀ s ∈ G₀.halfOpenSupport,
      ∫ x in {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax},
          x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) =
        G₀.survivalFn s ^ 2 * Real.exp (-plannedExposure G₀ s) -
          2 * ∫ x in {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax},
            G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) := by
    intro s hs
    let U := {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax}
    have hU_sub : U ⊆ G₀.interiorInterval := fun x hx ↦ ⟨hs.1.trans_lt hx.1, hx.2⟩
    have hU_meas : MeasurableSet U :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hc := htail_comb s hs
    have hsplit : ∫ x in U, (2 + x) * G₀.survivalFn x * G₀.f x *
          Real.exp (-plannedExposure G₀ x) =
        2 * (∫ x in U, G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x)) +
          ∫ x in U, x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) := by
      rw [← integral_const_mul, ← integral_add ((hint1.mono_set hU_sub).const_mul 2)
        (hint2.mono_set hU_sub)]
      exact setIntegral_congr_fun hU_meas fun x _ ↦ by ring
    linarith
  have hdis0 : 1 - peaceProb expTech G₀ =
      ∫ x in G₀.interiorInterval,
        x * G₀.survivalFn x * G₀.f x * Real.exp (-plannedExposure G₀ x) := by
    have ht0 := htail_dis G₀.θMin ⟨le_rfl, G₀.θMin_lt_θMax⟩
    have hS0 : G₀.survivalFn G₀.θMin = 1 := by
      change 1 - G₀.cdfFn G₀.θMin = 1
      rw [G₀.cdfFn_of_le_θMin le_rfl, sub_zero]
    rw [hS0, hβ0] at ht0
    norm_num at ht0
    change ∫ x in G₀.interiorInterval, _ = 1 - 2 * ∫ x in G₀.interiorInterval, _ at ht0
    linarith [hpeace]
  have htail_S2 : ∀ s ∈ G₀.halfOpenSupport,
      ∫ x in {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax}, G₀.survivalFn x * G₀.f x =
        G₀.survivalFn s ^ 2 / 2 := by
    intro s hs
    let U := {x : ℝ | s < x ∧ ENNReal.ofReal x < G₀.θMax}
    have hU_sub : U ⊆ G₀.interiorInterval := fun x hx ↦ ⟨hs.1.trans_lt hx.1, hx.2⟩
    have hU_meas : MeasurableSet U :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hw_int : IntegrableOn (fun x ↦ G₀.survivalFn x * G₀.f x) U volume := by
      refine (G₀.integrableOn_f.mono_set hU_sub).mono'
        (((G₀.continuous_survivalFn.continuousOn.mul G₀.f_continuousOn).mono
          hU_sub).aestronglyMeasurable hU_meas) ?_
      filter_upwards [ae_restrict_mem hU_meas] with x hx
      have hx_int := hU_sub hx
      have hS_pos : 0 ≤ G₀.survivalFn x := (G₀.survivalFn_pos hx_int.2).le
      have hS_le : G₀.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg G₀.μ x)
      have hf_nn : 0 ≤ G₀.f x := (G₀.f_pos x hx_int.1 hx_int.2).le
      rw [Real.norm_of_nonneg (mul_nonneg hS_pos hf_nn)]
      exact (mul_le_mul_of_nonneg_right hS_le hf_nn).trans_eq (one_mul _)
    refine upperTail_integral_eq_of_hasDerivAt G₀ (W := fun x ↦ G₀.survivalFn x ^ 2 / 2) hs
      ((G₀.continuous_survivalFn.continuousOn.pow 2).div_const 2)
      (fun x hx ↦ ?_) hw_int ⟨1, zero_le_one, fun x hx ↦ ?_⟩
    · have hx_int := hU_sub hx
      refine (((hasDerivAt_survivalFn G₀ hx_int).pow 2).div_const 2).congr_deriv ?_
      ring
    · have hx_int := hU_sub hx
      have hS_pos : 0 ≤ G₀.survivalFn x := (G₀.survivalFn_pos hx_int.2).le
      have hS_le : G₀.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg G₀.μ x)
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two), one_mul, sq]
      calc G₀.survivalFn x * G₀.survivalFn x / 2
          ≤ 1 * G₀.survivalFn x / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS_le hS_pos) zero_le_two
        _ ≤ G₀.survivalFn x := by linarith
  exact ⟨hint1, hint2, hpeace, hdis0, htail_dis, htail_S2⟩

private theorem perturbed_f_surv_bounds (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x) :
    ∀ η ∈ Ioo (-ηBar) ηBar, ∀ x ∈ F.interiorInterval,
      (3 / 4 : ℝ) * F.f x ≤ (F_can η).f x ∧ (F_can η).f x ≤ (5 / 4 : ℝ) * F.f x ∧
      (3 / 4 : ℝ) * F.survivalFn x ≤ (F_can η).survivalFn x ∧
      (F_can η).survivalFn x ≤ (5 / 4 : ℝ) * F.survivalFn x := by
  intro η hη x hx
  have hK1 : 0 < K + 1 := by linarith
  have habs : |η| < 1 / (4 * (K + 1)) := (abs_lt.mpr hη).trans_le hηBar_leK
  have hηK : |η| * K ≤ 1 / 4 := by
    calc |η| * K ≤ (1 / (4 * (K + 1))) * (K + 1) :=
          mul_le_mul habs.le (by linarith) hK (by positivity)
      _ = 1 / 4 := by field_simp [hK1.ne']
  have hf_pos := F.f_pos x hx.1 hx.2
  have hS_pos := F.survivalFn_pos hx.2
  have hfc := (hF_can η hη).2.2.2.1
  have hsc := ((hF_can η hη).2.2.2.2.2 x ⟨hx.1.le, hx.2.le⟩).2
  have habs_f : |η * δ x| ≤ (1 / 4 : ℝ) * F.f x := by
    rw [abs_mul]
    calc |η| * |δ x| ≤ |η| * (K * F.f x) :=
          mul_le_mul_of_nonneg_left (hδ_bdd x hx) (abs_nonneg _)
      _ = (|η| * K) * F.f x := by ring
      _ ≤ (1 / 4 : ℝ) * F.f x := mul_le_mul_of_nonneg_right hηK hf_pos.le
  have habs_S : |η * directionCdfShift F δ x| ≤ (1 / 4 : ℝ) * F.survivalFn x := by
    rw [abs_mul]
    calc |η| * |directionCdfShift F δ x| ≤ |η| * (K * F.survivalFn x) :=
          mul_le_mul_of_nonneg_left (hD_bounds x ⟨hx.1.le, hx.2.le⟩).2 (abs_nonneg _)
      _ = (|η| * K) * F.survivalFn x := by ring
      _ ≤ (1 / 4 : ℝ) * F.survivalFn x := mul_le_mul_of_nonneg_right hηK hS_pos.le
  rw [hfc, hsc]
  exact ⟨by linarith [(abs_le.mp habs_f).1], by linarith [(abs_le.mp habs_f).2],
    by linarith [(abs_le.mp habs_S).2], by linarith [(abs_le.mp habs_S).1]⟩

private theorem plannedExposure_perturbed_deriv (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let β_η_deriv : ℝ → ℝ → ℝ := fun η x ↦
      ∫ t in F.θMin..x,
        t * ((δ t * (F_can η).survivalFn t + (F_can η).f t * D t) / (F_can η).survivalFn t ^ 2)
    ∀ x ∈ F.interiorInterval,
      (∀ η ∈ Ioo (-ηBar) ηBar, plannedExposure F x / 2 ≤ plannedExposure (F_can η) x ∧
        HasDerivAt (fun η' ↦ plannedExposure (F_can η') x) (β_η_deriv η x) η ∧
        |β_η_deriv η x| ≤ 5 * K * plannedExposure F x) ∧
      plannedExposure (F_can 0) x = plannedExposure F x ∧
      β_η_deriv 0 x = x * d x - ∫ t in F.θMin..x, d t := by
  intro D d β_η_deriv x hx
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  have hd_cont : ContinuousOn d F.halfOpenSupport :=
    (hD_cont.mono fun y hy ↦ ⟨hy.1, hy.2.le⟩).div
      F.continuous_survivalFn.continuousOn fun y hy ↦ (F.survivalFn_pos hy.2).ne'
  have hd_min : d F.θMin = 0 := by dsimp [d, D]; rw [hD_min, zero_div]
  have hd_deriv : ∀ y ∈ F.interiorInterval,
      HasDerivAt d ((δ y * F.survivalFn y + F.f y * D y) / F.survivalFn y ^ 2) y := fun y hy ↦
    ((hD_deriv y hy).div (hasDerivAt_survivalFn F hy) (F.survivalFn_pos hy.2).ne').congr_deriv
      (by ring)
  have hsub_int : Ioo F.θMin x ⊆ F.interiorInterval := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
  have hsub_supp : Ioo F.θMin x ⊆ F.supportInterval := hsub_int.trans (interior_sub_supp F)
  have hmul_haz_int : IntegrableOn (fun t ↦ t * F.hazardRate t) (Ioo F.θMin x) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp
      (intervalIntegrable_mul_hazardRate F ⟨hx.1.le, hx.2⟩)
  have hβ_eq_set : ∀ η ∈ Ioo (-ηBar) ηBar, plannedExposure (F_can η) x =
      ∫ t in Ioo F.θMin x,
        t * ((F.f t + η * δ t) / (F.survivalFn t - η * D t)) := by
    intro η hη
    unfold plannedExposure RegularValueDist.hazardRate
    rw [(hF_can η hη).2.1, intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [(hF_can η hη).2.2.2.1, ((hF_can η hη).2.2.2.2.2 t (hsub_supp ht)).2]
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  have h0_eq : plannedExposure (F_can 0) x = plannedExposure F x := by
    rw [hβ_eq_set 0 h0_mem]
    unfold plannedExposure RegularValueDist.hazardRate
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp
  have hmain : ∀ η ∈ Ioo (-ηBar) ηBar,
      plannedExposure F x / 2 ≤ plannedExposure (F_can η) x ∧
        HasDerivAt (fun η' ↦ plannedExposure (F_can η') x) (β_η_deriv η x) η ∧
        |β_η_deriv η x| ≤ 5 * K * plannedExposure F x := by
    intro η hη
    have hx_ho_η : x ∈ (F_can η).halfOpenSupport := by
      unfold RegularValueDist.halfOpenSupport
      rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
      exact ⟨hx.1.le, hx.2⟩
    let Φ : ℝ → ℝ → ℝ := fun η' t ↦
      t * ((F.f t + η' * δ t) / (F.survivalFn t - η' * D t))
    let Φ' : ℝ → ℝ → ℝ := fun η' t ↦
      t * ((δ t * (F.survivalFn t - η' * D t) + (F.f t + η' * δ t) * D t) /
        (F.survivalFn t - η' * D t) ^ 2)
    have hΦ_int : Integrable (Φ η) (volume.restrict (Ioo F.θMin x)) := by
      have hiv := intervalIntegrable_mul_hazardRate (F_can η) hx_ho_η
      rw [(hF_can η hη).2.1, intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le] at hiv
      refine IntegrableOn.congr_fun hiv (fun t ht ↦ ?_) measurableSet_Ioo
      dsimp only [Φ, RegularValueDist.hazardRate]
      rw [(hF_can η hη).2.2.2.1, ((hF_can η hη).2.2.2.2.2 t (hsub_supp ht)).2]
    have hlo : plannedExposure F x / 2 ≤ plannedExposure (F_can η) x := by
      rw [hβ_eq_set η hη]
      unfold plannedExposure
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo, ← integral_div]
      refine setIntegral_mono_on (hmul_haz_int.div_const 2) hΦ_int measurableSet_Ioo fun t ht ↦ ?_
      have ht_int := hsub_int ht
      have ht_nn : 0 ≤ t := F.θMin_nonneg.trans ht_int.1.le
      have hfb := hf_surv_bounds η hη t ht_int
      have hfc := (hF_can η hη).2.2.2.1
      have hsc := ((hF_can η hη).2.2.2.2.2 t (hsub_supp ht)).2
      have hS_pos := F.survivalFn_pos ht_int.2
      have hSη_pos : 0 < F.survivalFn t - η * D t := by linarith [hfb.2.2.1, hsc]
      dsimp only [Φ, RegularValueDist.hazardRate]
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht_nn
      rw [div_div, div_le_div_iff₀ (mul_pos hS_pos zero_lt_two) hSη_pos]
      have hf_ge : (3 / 4 : ℝ) * F.f t ≤ F.f t + η * δ t := by
        have h1 := hfb.1; rwa [hfc] at h1
      have hS_le : F.survivalFn t - η * D t ≤ (5 / 4 : ℝ) * F.survivalFn t := by
        have h2 := hfb.2.2.2; rwa [hsc] at h2
      nlinarith [F.f_pos t ht_int.1 ht_int.2]
    have hnhds_η : Ioo (-ηBar) ηBar ∈ 𝓝 η := isOpen_Ioo.mem_nhds hη
    have hpt_bound : ∀ η' ∈ Ioo (-ηBar) ηBar, ∀ t ∈ Ioo F.θMin x,
        ‖Φ' η' t‖ ≤ 5 * K * (t * F.hazardRate t) := by
      intro η' hη' t ht
      have ht_int := hsub_int ht
      have ht_nn : 0 ≤ t := F.θMin_nonneg.trans ht_int.1.le
      have hS_pos := F.survivalFn_pos ht_int.2
      have hf_pos := F.f_pos t ht_int.1 ht_int.2
      have hfb := hf_surv_bounds η' hη' t ht_int
      have hfc := (hF_can η' hη').2.2.2.1
      have hsc := ((hF_can η' hη').2.2.2.2.2 t (hsub_supp ht)).2
      have hSη_ge : (3 / 4 : ℝ) * F.survivalFn t ≤ F.survivalFn t - η' * D t := by
        have h := hfb.2.2.1; rwa [hsc] at h
      have hSη_le : F.survivalFn t - η' * D t ≤ (5 / 4 : ℝ) * F.survivalFn t := by
        have h := hfb.2.2.2; rwa [hsc] at h
      have hfη_nn : 0 ≤ F.f t + η' * δ t := by
        have h := hfb.1; rw [hfc] at h; linarith
      have hfη_le : F.f t + η' * δ t ≤ (5 / 4 : ℝ) * F.f t := by
        have h := hfb.2.1; rwa [hfc] at h
      have hSη_pos : 0 < F.survivalFn t - η' * D t := by linarith
      have hnum_abs : |δ t * (F.survivalFn t - η' * D t) + (F.f t + η' * δ t) * D t| ≤
          (5 / 2 : ℝ) * K * F.f t * F.survivalFn t := by
        calc |δ t * (F.survivalFn t - η' * D t) + (F.f t + η' * δ t) * D t|
            ≤ |δ t * (F.survivalFn t - η' * D t)| + |(F.f t + η' * δ t) * D t| := abs_add_le _ _
          _ = |δ t| * (F.survivalFn t - η' * D t) + (F.f t + η' * δ t) * |D t| := by
              rw [abs_mul, abs_mul, abs_of_pos hSη_pos, abs_of_nonneg hfη_nn]
          _ ≤ (K * F.f t) * ((5 / 4 : ℝ) * F.survivalFn t) +
                ((5 / 4 : ℝ) * F.f t) * (K * F.survivalFn t) :=
              add_le_add (mul_le_mul (hδ_bdd t ht_int) hSη_le hSη_pos.le (mul_nonneg hK hf_pos.le))
                (mul_le_mul hfη_le (hD_bounds t (hsub_supp ht)).2 (abs_nonneg _)
                  (mul_nonneg (by norm_num) hf_pos.le))
          _ = (5 / 2 : ℝ) * K * F.f t * F.survivalFn t := by ring
      have hden_ge : ((3 / 4 : ℝ) * F.survivalFn t) ^ 2 ≤ (F.survivalFn t - η' * D t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hSη_ge 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nn, abs_div,
        abs_of_pos (sq_pos_of_pos hSη_pos)]
      dsimp only [RegularValueDist.hazardRate]
      calc t * (|δ t * (F.survivalFn t - η' * D t) + (F.f t + η' * δ t) * D t| /
            (F.survivalFn t - η' * D t) ^ 2)
          ≤ t * (((5 / 2 : ℝ) * K * F.f t * F.survivalFn t) /
            (((3 / 4 : ℝ) * F.survivalFn t) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ ht_nn
            exact div_le_div₀ (by positivity) hnum_abs (by positivity) hden_ge
        _ = (40 / 9 : ℝ) * K * (t * (F.f t / F.survivalFn t)) := by
            field_simp [hS_pos.ne']; ring
        _ ≤ 5 * K * (t * (F.f t / F.survivalFn t)) := by
            have hprod_nn : 0 ≤ K * (t * (F.f t / F.survivalFn t)) := by positivity
            nlinarith
    have hΦ_meas : ∀ η' ∈ Ioo (-ηBar) ηBar,
        AEStronglyMeasurable (Φ η') (volume.restrict (Ioo F.θMin x)) := by
      intro η' hη'
      have hcont : ContinuousOn (Φ η') (Ioo F.θMin x) := by
        refine continuousOn_id.mul ((F.f_continuousOn.mono hsub_int |>.add
          (continuousOn_const.mul (hδ_cont.mono hsub_int))).div
          (F.continuous_survivalFn.continuousOn.mono hsub_int |>.sub
            (continuousOn_const.mul (hD_cont.mono hsub_supp)))
          fun t ht ↦ ?_)
        have ht_int := hsub_int ht
        have hfb := hf_surv_bounds η' hη' t ht_int
        have hsc := ((hF_can η' hη').2.2.2.2.2 t (hsub_supp ht)).2
        have hpos : 0 < F.survivalFn t - η' * D t := by
          linarith [hfb.2.2.1, hsc, F.survivalFn_pos ht_int.2]
        exact hpos.ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hΦ'_meas : AEStronglyMeasurable (Φ' η) (volume.restrict (Ioo F.θMin x)) := by
      have hcont : ContinuousOn (Φ' η) (Ioo F.θMin x) := by
        refine continuousOn_id.mul ((((hδ_cont.mono hsub_int).mul
          (F.continuous_survivalFn.continuousOn.mono hsub_int |>.sub
            (continuousOn_const.mul (hD_cont.mono hsub_supp)))).add
          ((F.f_continuousOn.mono hsub_int |>.add
            (continuousOn_const.mul (hδ_cont.mono hsub_int))).mul
            (hD_cont.mono hsub_supp))).div
          ((F.continuous_survivalFn.continuousOn.mono hsub_int |>.sub
            (continuousOn_const.mul (hD_cont.mono hsub_supp))).pow 2)
          fun t ht ↦ ?_)
        have ht_int := hsub_int ht
        have hfb := hf_surv_bounds η hη t ht_int
        have hsc := ((hF_can η hη).2.2.2.2.2 t (hsub_supp ht)).2
        have hpos : 0 < F.survivalFn t - η * D t := by
          linarith [hfb.2.2.1, hsc, F.survivalFn_pos ht_int.2]
        exact pow_ne_zero 2 hpos.ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hΦ_diff : ∀ᵐ t ∂volume.restrict (Ioo F.θMin x),
        ∀ η' ∈ Ioo (-ηBar) ηBar, HasDerivAt (fun z ↦ Φ z t) (Φ' η' t) η' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht η' hη'
      have ht_int := hsub_int ht
      have hfb := hf_surv_bounds η' hη' t ht_int
      have hsc := ((hF_can η' hη').2.2.2.2.2 t (hsub_supp ht)).2
      have hSη_ne : F.survivalFn t - η' * D t ≠ 0 := by
        have hpos : 0 < F.survivalFn t - η' * D t := by
          linarith [hfb.2.2.1, hsc, F.survivalFn_pos ht_int.2]
        exact hpos.ne'
      have hnum_d : HasDerivAt (fun z ↦ F.f t + z * δ t) (δ t) η' :=
        ((hasDerivAt_const η' (F.f t)).add ((hasDerivAt_id η').mul_const (δ t))).congr_deriv
          (by ring)
      have hden_d : HasDerivAt (fun z ↦ F.survivalFn t - z * D t) (-D t) η' :=
        ((hasDerivAt_const η' (F.survivalFn t)).sub
          ((hasDerivAt_id η').mul_const (D t))).congr_deriv (by ring)
      exact ((hnum_d.div hden_d hSη_ne).const_mul t).congr_deriv
        (by dsimp only [Φ', Pi.add_apply, Pi.sub_apply]; ring)
    obtain ⟨_, hderiv_Ioo⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds_η
      (eventually_of_mem hnhds_η hΦ_meas) hΦ_int hΦ'_meas
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht η' hη'
          exact hpt_bound η' hη' t ht)
      (hmul_haz_int.const_mul (5 * K)) hΦ_diff
    have hderiv_eq_β : ∫ t in Ioo F.θMin x, Φ' η t = β_η_deriv η x := by
      dsimp only [β_η_deriv]
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [Φ']
      rw [(hF_can η hη).2.2.2.1, ((hF_can η hη).2.2.2.2.2 t (hsub_supp ht)).2]
    rw [hderiv_eq_β] at hderiv_Ioo
    have hderiv_β : HasDerivAt (fun η' ↦ plannedExposure (F_can η') x) (β_η_deriv η x) η :=
      hderiv_Ioo.congr_of_eventuallyEq (eventually_of_mem hnhds_η hβ_eq_set)
    have hb_abs : |β_η_deriv η x| ≤ 5 * K * plannedExposure F x := by
      rw [← hderiv_eq_β, ← Real.norm_eq_abs]
      have hle := norm_integral_le_of_norm_le (hmul_haz_int.const_mul (5 * K)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hpt_bound η hη t ht)
      rw [integral_const_mul] at hle
      unfold plannedExposure
      rwa [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    exact ⟨hlo, hderiv_β, hb_abs⟩
  have hibp : β_η_deriv 0 x = x * d x - ∫ t in F.θMin..x, d t := by
    have hcongr0 : β_η_deriv 0 x =
        ∫ t in F.θMin..x,
          t * ((δ t * F.survivalFn t + F.f t * D t) / F.survivalFn t ^ 2) := by
      dsimp only [β_η_deriv]
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht_supp : t ∈ F.supportInterval :=
        ⟨ht.1.le, (ENNReal.ofReal_le_ofReal ht.2).trans hx.2.le⟩
      have hfc := (hF_can 0 h0_mem).2.2.2.1
      have hsc := ((hF_can 0 h0_mem).2.2.2.2.2 t ht_supp).2
      simp [hfc, hsc]
    rw [hcongr0]
    have hv_cont : ContinuousOn d [[F.θMin, x]] := by
      rw [uIcc_of_le hx.1.le]
      exact hd_cont.mono fun t ht ↦ ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
    have hd'_iv : IntervalIntegrable
        (fun t ↦ (δ t * F.survivalFn t + F.f t * D t) / F.survivalFn t ^ 2)
        volume F.θMin x := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
      have hSx_pos := F.survivalFn_pos hx.2
      have hdom : IntegrableOn (fun t ↦ (2 * K / F.survivalFn x) * F.f t)
          (Ioo F.θMin x) volume :=
        (F.integrableOn_f.mono_set hsub_int).const_mul _
      have hcont : ContinuousOn
          (fun t ↦ (δ t * F.survivalFn t + F.f t * D t) / F.survivalFn t ^ 2)
          (Ioo F.θMin x) :=
        (((hδ_cont.mono hsub_int).mul (F.continuous_survivalFn.continuousOn.mono hsub_int)).add
          ((F.f_continuousOn.mono hsub_int).mul (hD_cont.mono hsub_supp))).div
          ((F.continuous_survivalFn.continuousOn.mono hsub_int).pow 2)
          fun t ht ↦ pow_ne_zero 2 (F.survivalFn_pos (hsub_int ht).2).ne'
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_int := hsub_int ht
      have hSt_pos := F.survivalFn_pos ht_int.2
      have hf_pos := F.f_pos t ht_int.1 ht_int.2
      have hSt_ge : F.survivalFn x ≤ F.survivalFn t :=
        sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hSt_pos)]
      have hnum : |δ t * F.survivalFn t + F.f t * D t| ≤ 2 * K * F.f t * F.survivalFn t := by
        calc |δ t * F.survivalFn t + F.f t * D t|
            ≤ |δ t| * F.survivalFn t + F.f t * |D t| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_pos hSt_pos, abs_of_pos hf_pos]
          _ ≤ (K * F.f t) * F.survivalFn t + F.f t * (K * F.survivalFn t) :=
              add_le_add (mul_le_mul_of_nonneg_right (hδ_bdd t ht_int) hSt_pos.le)
                (mul_le_mul_of_nonneg_left (hD_bounds t (hsub_supp ht)).2 hf_pos.le)
          _ = 2 * K * F.f t * F.survivalFn t := by ring
      calc |δ t * F.survivalFn t + F.f t * D t| / F.survivalFn t ^ 2
          ≤ (2 * K * F.f t * F.survivalFn t) / F.survivalFn t ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = 2 * K * F.f t / F.survivalFn t := by field_simp [hSt_pos.ne']
        _ ≤ 2 * K * F.f t / F.survivalFn x :=
            div_le_div_of_nonneg_left (by positivity) hSx_pos hSt_ge
        _ = (2 * K / F.survivalFn x) * F.f t := by ring
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t : ℝ ↦ t) continuousOn_id hv_cont (fun t _ ↦ hasDerivAt_id t)
      (fun t ht ↦ by
        rw [min_eq_left hx.1.le, max_eq_right hx.1.le] at ht
        exact hd_deriv t (hsub_int ht))
      intervalIntegrable_const hd'_iv
    rw [hparts, hd_min, mul_zero, sub_zero]
    simp only [one_mul]
  exact ⟨hmain, h0_eq, hibp⟩

private theorem peaceProb_perturbed_deriv_raw (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x) :
    let D := directionCdfShift F δ
    let Theta_F : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
        F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
    HasDerivAt (fun η ↦ peaceProb expTech (F_can η))
      (2 * ∫ x in F.interiorInterval, D x * Theta_F x / F.survivalFn x) 0 := by
  intro D Theta_F
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨_, _, hβ_nn, hβ_cont⟩ := plannedExposure_props F
  obtain ⟨hint1_F, _, _, _, _, _⟩ := peaceProb_and_tail_type_formulas F
  obtain ⟨hxf_int, _⟩ := integrableOn_mul_f_and_mean F
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  have hβ_diff_and_bounds := plannedExposure_perturbed_deriv F δ hδ_cont hK hηBar_pos hηBar_leK
    hδ_bdd hD_min hD_cont hD_deriv hD_bounds hF_can
  let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
  have hd_cont : ContinuousOn d F.halfOpenSupport :=
    (hD_cont.mono fun x hx ↦ ⟨hx.1, hx.2.le⟩).div
      F.continuous_survivalFn.continuousOn fun x hx ↦ (F.survivalFn_pos hx.2).ne'
  have hd_bdd : ∀ x ∈ F.halfOpenSupport, |d x| ≤ K := by
    intro x hx
    have hS_pos := F.survivalFn_pos hx.2
    rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
    exact (hD_bounds x ⟨hx.1, hx.2.le⟩).2
  let β_η_deriv : ℝ → ℝ → ℝ := fun η x ↦
    ∫ t in F.θMin..x,
      t * ((δ t * (F_can η).survivalFn t + (F_can η).f t * D t) / (F_can η).survivalFn t ^ 2)
  let I_rad := Ioo (-ηBar / 2) (ηBar / 2)
  have hI_rad_nhds : I_rad ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (half_pos hηBar_pos)
  have hI_rad_sub : I_rad ⊆ Ioo (-ηBar) ηBar :=
    Ioo_subset_Ioo (by linarith) (half_lt_self hηBar_pos).le
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  let g_sym : ℝ → ℝ → ℝ := fun η x ↦
    (F_can η).survivalFn x * (F_can η).f x * Real.exp (-plannedExposure (F_can η) x)
  let g_sym' : ℝ → ℝ → ℝ := fun η x ↦
    (-D x * (F_can η).f x + (F_can η).survivalFn x * δ x -
      (F_can η).survivalFn x * (F_can η).f x * β_η_deriv η x) *
      Real.exp (-plannedExposure (F_can η) x)
  have hexp_bound_2 : ∀ z : ℝ, 0 ≤ z → z * Real.exp (-z / 2) ≤ 2 := by
    intro z _
    have h1 : 1 + z / 2 ≤ Real.exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (Real.exp_pos (-z / 2)).le)
    have hprod : Real.exp (z / 2) * (2 * Real.exp (-z / 2)) = 2 := by
      calc Real.exp (z / 2) * (2 * Real.exp (-z / 2))
          = 2 * (Real.exp (z / 2) * Real.exp (-z / 2)) := by ring
        _ = 2 * Real.exp (z / 2 + (-z / 2)) := by rw [← Real.exp_add]
        _ = 2 * Real.exp 0 := by congr 2; ring
        _ = 2 := by simp
    rw [hprod] at hmul
    have h2 : 0 ≤ 2 * Real.exp (-z / 2) := by positivity
    nlinarith
  have hg_sym_meas : ∀ η ∈ Ioo (-ηBar) ηBar,
      AEStronglyMeasurable (g_sym η) (volume.restrict F.interiorInterval) := by
    intro η hη
    obtain ⟨hint1_η, _, _, _, _, _⟩ := peaceProb_and_tail_type_formulas (F_can η)
    have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
      unfold RegularValueDist.interiorInterval
      rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
    rw [hint_eq] at hint1_η
    exact hint1_η.aestronglyMeasurable
  have hg_sym0_int : Integrable (g_sym 0) (volume.restrict F.interiorInterval) := by
    obtain ⟨hint1_0, _, _, _, _, _⟩ := peaceProb_and_tail_type_formulas (F_can 0)
    have hint_eq : (F_can 0).interiorInterval = F.interiorInterval := by
      unfold RegularValueDist.interiorInterval
      rw [(hF_can 0 h0_mem).2.1, (hF_can 0 h0_mem).2.2.1]
    rwa [hint_eq] at hint1_0
  have hg_sym'0_eq : ∀ x ∈ F.interiorInterval,
      g_sym' 0 x =
        (-D x * F.f x + F.survivalFn x * δ x - x * F.f x * D x) *
          Real.exp (-plannedExposure F x) +
        (∫ t in F.θMin..x, d t) * (F.survivalFn x * F.f x * Real.exp (-plannedExposure F x)) := by
    intro x hx
    have hfc := (hF_can 0 h0_mem).2.2.2.1
    have hsc := ((hF_can 0 h0_mem).2.2.2.2.2 x ⟨hx.1.le, hx.2.le⟩).2
    obtain ⟨_, hβ0_eq, hβ'0_eq⟩ := hβ_diff_and_bounds x hx
    have hS_ne : F.survivalFn x ≠ 0 := (F.survivalFn_pos hx.2).ne'
    dsimp only [g_sym', d, β_η_deriv, D] at hβ'0_eq ⊢
    rw [hβ0_eq, hβ'0_eq, hfc, hsc]
    simp only [zero_mul, add_zero, sub_zero]
    field_simp [hS_ne]
    ring
  have hg_sym'0_meas : AEStronglyMeasurable (g_sym' 0) (volume.restrict F.interiorInterval) := by
    have hcont_int_d : ContinuousOn (fun x ↦ ∫ t in F.θMin..x, d t) F.interiorInterval :=
      (continuousOn_primitive_halfOpenSupport F fun x₁ hx₁ ↦ by
        refine (hd_cont.mono ?_).intervalIntegrable
        rw [uIcc_of_le hx₁.1.le]
        exact fun y hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt hx₁.2⟩).mono
        (interior_sub_ho F)
    have hD_ci := hD_cont.mono (interior_sub_supp F)
    have hβ_ci := hβ_cont.mono (interior_sub_ho F)
    have hcont_rhs : ContinuousOn
        (fun x ↦ (-D x * F.f x + F.survivalFn x * δ x - x * F.f x * D x) *
            Real.exp (-plannedExposure F x) +
          (∫ t in F.θMin..x, d t) * (F.survivalFn x * F.f x * Real.exp (-plannedExposure F x)))
        F.interiorInterval :=
      (((((hD_ci.neg.mul F.f_continuousOn).add
        (F.continuous_survivalFn.continuousOn.mul hδ_cont)).sub
        ((continuousOn_id.mul F.f_continuousOn).mul hD_ci)).mul
        (Real.continuous_exp.comp_continuousOn hβ_ci.neg)).add
        (hcont_int_d.mul ((F.continuous_survivalFn.continuousOn.mul F.f_continuousOn).mul
          (Real.continuous_exp.comp_continuousOn hβ_ci.neg))))
    exact (hcont_rhs.aestronglyMeasurable hm).congr
      (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun x hx ↦ (hg_sym'0_eq x hx).symm))
  have hg_sym_bound : ∀ᵐ x ∂volume.restrict F.interiorInterval,
      ∀ η ∈ I_rad, ‖g_sym' η x‖ ≤ 20 * K * F.f x := by
    filter_upwards [ae_restrict_mem hm] with x hx η hη_rad
    have hη := hI_rad_sub hη_rad
    have hfb := hf_surv_bounds η hη x hx
    obtain ⟨hβ_props, _, _⟩ := hβ_diff_and_bounds x hx
    obtain ⟨hβ_lo, _, hβ'_le⟩ := hβ_props η hη
    have hf_pos := F.f_pos x hx.1 hx.2
    have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
    have hSη_nn : 0 ≤ (F_can η).survivalFn x := by
      linarith [hfb.2.2.1, F.survivalFn_pos hx.2]
    have hSη_le : (F_can η).survivalFn x ≤ 5 / 4 := by linarith [hfb.2.2.2]
    have hfη_nn : 0 ≤ (F_can η).f x := by linarith [hfb.1]
    have hfη_le : (F_can η).f x ≤ (5 / 4 : ℝ) * F.f x := hfb.2.1
    have hD_le_K : |D x| ≤ K :=
      ((hD_bounds x ⟨hx.1.le, hx.2.le⟩).2.trans
        (mul_le_mul_of_nonneg_left hS_le1 hK)).trans_eq (mul_one K)
    have hβ_F_nn : 0 ≤ plannedExposure F x := hβ_nn x ⟨hx.1.le, hx.2⟩
    have hexp_le1 : Real.exp (-plannedExposure (F_can η) x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((div_nonneg hβ_F_nn zero_le_two).trans hβ_lo))
    have hexp_le_half : Real.exp (-plannedExposure (F_can η) x) ≤
        Real.exp (-plannedExposure F x / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have ht1 : |-D x * (F_can η).f x| * Real.exp (-plannedExposure (F_can η) x) ≤
        2 * K * F.f x := by
      rw [abs_mul, abs_neg, abs_of_nonneg hfη_nn]
      calc |D x| * (F_can η).f x * Real.exp (-plannedExposure (F_can η) x)
          ≤ K * ((5 / 4 : ℝ) * F.f x) * 1 := by
            refine mul_le_mul (mul_le_mul hD_le_K hfη_le hfη_nn hK) hexp_le1
              (Real.exp_pos _).le (mul_nonneg hK (mul_nonneg (by norm_num) hf_pos.le))
        _ ≤ 2 * K * F.f x := by nlinarith [mul_nonneg hK hf_pos.le]
    have ht2 : |(F_can η).survivalFn x * δ x| * Real.exp (-plannedExposure (F_can η) x) ≤
        2 * K * F.f x := by
      rw [abs_mul, abs_of_nonneg hSη_nn]
      calc (F_can η).survivalFn x * |δ x| * Real.exp (-plannedExposure (F_can η) x)
          ≤ (5 / 4 : ℝ) * (K * F.f x) * 1 := by
            refine mul_le_mul (mul_le_mul hSη_le (hδ_bdd x hx) (abs_nonneg _) (by norm_num))
              hexp_le1 (Real.exp_pos _).le (mul_nonneg (by norm_num) (mul_nonneg hK hf_pos.le))
        _ ≤ 2 * K * F.f x := by nlinarith [mul_nonneg hK hf_pos.le]
    have ht3 : |(F_can η).survivalFn x * (F_can η).f x * β_η_deriv η x| *
          Real.exp (-plannedExposure (F_can η) x) ≤ 16 * K * F.f x := by
      rw [abs_mul, abs_mul, abs_of_nonneg hSη_nn, abs_of_nonneg hfη_nn]
      have hβ_exp := hexp_bound_2 (plannedExposure F x) hβ_F_nn
      have hprod_nn : 0 ≤ (125 / 16 : ℝ) * K * F.f x :=
        mul_nonneg (mul_nonneg (by norm_num) hK) hf_pos.le
      calc (F_can η).survivalFn x * (F_can η).f x * |β_η_deriv η x| *
            Real.exp (-plannedExposure (F_can η) x)
          ≤ (5 / 4 : ℝ) * ((5 / 4 : ℝ) * F.f x) * (5 * K * plannedExposure F x) *
              Real.exp (-plannedExposure F x / 2) := by
            refine mul_le_mul ?_ hexp_le_half (Real.exp_pos _).le ?_
            · refine mul_le_mul (mul_le_mul hSη_le hfη_le hfη_nn (by norm_num)) hβ'_le
                (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hf_pos.le))
            · exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hf_pos.le))
                (mul_nonneg (mul_nonneg (by norm_num) hK) hβ_F_nn)
        _ = ((125 / 16 : ℝ) * K * F.f x) *
              (plannedExposure F x * Real.exp (-plannedExposure F x / 2)) := by ring
        _ ≤ ((125 / 16 : ℝ) * K * F.f x) * 2 :=
            mul_le_mul_of_nonneg_left hβ_exp hprod_nn
        _ ≤ 16 * K * F.f x := by nlinarith [mul_nonneg hK hf_pos.le]
    rw [Real.norm_eq_abs]
    dsimp only [g_sym']
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |-D x * (F_can η).f x + (F_can η).survivalFn x * δ x -
        (F_can η).survivalFn x * (F_can η).f x * β_η_deriv η x| ≤
        |-D x * (F_can η).f x| + |(F_can η).survivalFn x * δ x| +
          |(F_can η).survivalFn x * (F_can η).f x * β_η_deriv η x| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc |-D x * (F_can η).f x + (F_can η).survivalFn x * δ x -
          (F_can η).survivalFn x * (F_can η).f x * β_η_deriv η x| *
          Real.exp (-plannedExposure (F_can η) x)
        ≤ (|-D x * (F_can η).f x| + |(F_can η).survivalFn x * δ x| +
            |(F_can η).survivalFn x * (F_can η).f x * β_η_deriv η x|) *
            Real.exp (-plannedExposure (F_can η) x) :=
          mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ ≤ 20 * K * F.f x := by linarith
  have hg_sym_diff : ∀ᵐ x ∂volume.restrict F.interiorInterval,
      ∀ η ∈ I_rad, HasDerivAt (fun η' ↦ g_sym η' x) (g_sym' η x) η := by
    filter_upwards [ae_restrict_mem hm] with x hx η hη_rad
    have hη := hI_rad_sub hη_rad
    have hnhds_η : Ioo (-ηBar) ηBar ∈ 𝓝 η := isOpen_Ioo.mem_nhds hη
    obtain ⟨hβ_props, _, _⟩ := hβ_diff_and_bounds x hx
    have hd_S : HasDerivAt (fun η' ↦ (F_can η').survivalFn x) (-D x) η := by
      have hd0 : HasDerivAt (fun η' ↦ F.survivalFn x - η' * D x) (-D x) η :=
        ((hasDerivAt_const η (F.survivalFn x)).sub
          ((hasDerivAt_id η).mul_const (D x))).congr_deriv (by ring)
      exact hd0.congr_of_eventuallyEq (eventually_of_mem hnhds_η fun η' hη' ↦
        ((hF_can η' hη').2.2.2.2.2 x ⟨hx.1.le, hx.2.le⟩).2)
    have hd_f : HasDerivAt (fun η' ↦ (F_can η').f x) (δ x) η := by
      have hd0 : HasDerivAt (fun η' ↦ F.f x + η' * δ x) (δ x) η :=
        ((hasDerivAt_const η (F.f x)).add
          ((hasDerivAt_id η).mul_const (δ x))).congr_deriv (by ring)
      exact hd0.congr_of_eventuallyEq (eventually_of_mem hnhds_η fun η' hη' ↦ by
        dsimp only; rw [(hF_can η' hη').2.2.2.1])
    have hd_exp : HasDerivAt (fun η' ↦ Real.exp (-plannedExposure (F_can η') x))
        (Real.exp (-plannedExposure (F_can η) x) * (-β_η_deriv η x)) η :=
      (hβ_props η hη).2.1.neg.exp
    exact ((hd_S.mul hd_f).mul hd_exp).congr_deriv
      (by dsimp only [g_sym', Pi.mul_apply]; ring)
  obtain ⟨hg_sym'0_int, hderiv_int_sym⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hI_rad_nhds (eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) hg_sym_meas)
    hg_sym0_int hg_sym'0_meas hg_sym_bound
    (F.integrableOn_f.const_mul (20 * K)) hg_sym_diff
  have hderiv_q₂ : HasDerivAt (fun η ↦ peaceProb expTech (F_can η))
      (2 * ∫ x in F.interiorInterval, g_sym' 0 x) 0 := by
    refine (hderiv_int_sym.const_mul 2).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with η hη
    obtain ⟨_, _, hp_η, _, _, _⟩ := peaceProb_and_tail_type_formulas (F_can η)
    have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
      unfold RegularValueDist.interiorInterval
      rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
    rw [hp_η, hint_eq]
  let w_can : ℝ → ℝ := fun x ↦
    (-D x * F.f x + F.survivalFn x * δ x - x * F.f x * D x) *
      Real.exp (-plannedExposure F x)
  have hw_can_int : IntegrableOn w_can F.interiorInterval volume := by
    refine (F.integrableOn_f.const_mul (2 * K + K * F.mean)).mono' ?_ ?_
    · have hD_ci := hD_cont.mono (interior_sub_supp F)
      have hβ_ci := hβ_cont.mono (interior_sub_ho F)
      exact (((((hD_ci.neg.mul F.f_continuousOn).add
        (F.continuous_survivalFn.continuousOn.mul hδ_cont)).sub
        ((continuousOn_id.mul F.f_continuousOn).mul hD_ci)).mul
        (Real.continuous_exp.comp_continuousOn hβ_ci.neg)).aestronglyMeasurable hm)
    · filter_upwards [ae_restrict_mem hm] with x hx
      have hf_pos := F.f_pos x hx.1 hx.2
      have hS_pos := F.survivalFn_pos hx.2
      have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
      have hD_S := (hD_bounds x ⟨hx.1.le, hx.2.le⟩).2
      have hD_le_K : |D x| ≤ K :=
        (hD_S.trans (mul_le_mul_of_nonneg_left hS_le1 hK)).trans_eq (mul_one K)
      have hxD_le : x * |D x| ≤ K * F.mean := by
        have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
        calc x * |D x| ≤ x * (K * F.survivalFn x) := mul_le_mul_of_nonneg_left hD_S hx_nn
          _ = K * (x * F.survivalFn x) := by ring
          _ ≤ K * F.mean := mul_le_mul_of_nonneg_left (hmean_le x ⟨hx.1.le, hx.2⟩) hK
      have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
      rw [Real.norm_eq_abs]
      dsimp only [w_can]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |-D x * F.f x| ≤ K * F.f x := by
        rw [abs_mul, abs_neg, abs_of_pos hf_pos]
        exact mul_le_mul_of_nonneg_right hD_le_K hf_pos.le
      have h2 : |F.survivalFn x * δ x| ≤ K * F.f x := by
        rw [abs_mul, abs_of_pos hS_pos]
        calc F.survivalFn x * |δ x| ≤ 1 * (K * F.f x) :=
              mul_le_mul hS_le1 (hδ_bdd x hx) (abs_nonneg _) zero_le_one
          _ = K * F.f x := one_mul _
      have h3 : |x * F.f x * D x| ≤ K * F.mean * F.f x := by
        have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
        rw [abs_mul, abs_mul, abs_of_nonneg hx_nn, abs_of_pos hf_pos]
        calc x * F.f x * |D x| = (x * |D x|) * F.f x := by ring
          _ ≤ (K * F.mean) * F.f x := mul_le_mul_of_nonneg_right hxD_le hf_pos.le
      have ht := (abs_sub (-D x * F.f x + F.survivalFn x * δ x) (x * F.f x * D x)).trans
        (add_le_add (abs_add_le (-D x * F.f x) (F.survivalFn x * δ x)) le_rfl)
      have htri : |-D x * F.f x + F.survivalFn x * δ x - x * F.f x * D x| ≤
          (2 * K + K * F.mean) * F.f x := by linarith
      have hc_nn : 0 ≤ (2 * K + K * F.mean) * F.f x :=
        mul_nonneg (add_nonneg (mul_nonneg zero_le_two hK) (mul_nonneg hK F.mean_nonneg)) hf_pos.le
      exact (mul_le_mul htri hexp_le1 (Real.exp_pos _).le hc_nn).trans_eq (mul_one _)
  have hcancel_term : ∫ x in F.interiorInterval, w_can x = 0 := by
    have htail_eq := upperTail_integral_eq_of_hasDerivAt F
      (W := fun x ↦ -F.survivalFn x * D x * Real.exp (-plannedExposure F x))
      ⟨le_rfl, F.θMin_lt_θMax⟩
      (((F.continuous_survivalFn.continuousOn.neg.mul
        (hD_cont.mono fun x hx ↦ ⟨hx.1, hx.2.le⟩)).mul
        (Real.continuous_exp.comp_continuousOn hβ_cont.neg)))
      (fun x hx ↦ ?_) hw_can_int ⟨K, hK, fun x hx ↦ ?_⟩
    · change ∫ x in {x : ℝ | F.θMin < x ∧ ENNReal.ofReal x < F.θMax}, w_can x = 0
      rw [htail_eq]
      dsimp only [D]
      rw [hD_min]; ring
    · have hexp_deriv : HasDerivAt (fun z ↦ Real.exp (-plannedExposure F z))
          (Real.exp (-plannedExposure F x) * (-(x * F.hazardRate x))) x :=
        (hasDerivAt_plannedExposure F hx).neg.exp
      have hp := (((hasDerivAt_survivalFn F hx).neg.mul (hD_deriv x hx)).mul hexp_deriv)
      refine hp.congr_deriv ?_
      have hS_ne : F.survivalFn x ≠ 0 := (F.survivalFn_pos hx.2).ne'
      dsimp only [w_can, RegularValueDist.hazardRate, Pi.mul_apply, Pi.neg_apply]
      field_simp [hS_ne]
      ring
    · have hS_pos : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
      have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
      have hD_le_K : |D x| ≤ K :=
        ((hD_bounds x ⟨hx.1.le, hx.2.le⟩).2.trans
          (mul_le_mul_of_nonneg_left hS_le1 hK)).trans_eq (mul_one K)
      have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hS_pos, abs_of_pos (Real.exp_pos _)]
      calc F.survivalFn x * |D x| * Real.exp (-plannedExposure F x)
          ≤ F.survivalFn x * K * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD_le_K hS_pos) hexp_le1
              (Real.exp_pos _).le (mul_nonneg hS_pos hK)
        _ = K * F.survivalFn x := by ring
  have hfub_d₂ : ∫ x in F.interiorInterval,
        (∫ t in F.θMin..x, d t) * (F.survivalFn x * F.f x * Real.exp (-plannedExposure F x)) =
      ∫ t in F.interiorInterval, D t * Theta_F t / F.survivalFn t := by
    have hd_loc : ∀ t ∈ F.interiorInterval, IntegrableOn d (Ioo F.θMin t) volume := by
      intro t ht
      refine (integrableOn_const (C := K)
        (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
        ((hd_cont.mono fun s hs ↦ ⟨hs.1.le,
          (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt ht.2⟩).aestronglyMeasurable measurableSet_Ioo)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]
      exact hd_bdd s ⟨hs.1.le, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt ht.2⟩
    have hdom_d : IntegrableOn
        (fun x ↦ (∫ t in Ioo F.θMin x, |d t|) *
          |F.survivalFn x * F.f x * Real.exp (-plannedExposure F x)|)
        F.interiorInterval volume := by
      refine (hxf_int.const_mul K).mono' ?_ ?_
      · have hcont_abs : ContinuousOn (fun x ↦ ∫ t in F.θMin..x, |d t|) F.interiorInterval :=
          (continuousOn_primitive_halfOpenSupport F fun x₁ hx₁ ↦ by
            refine ((continuous_abs.comp_continuousOn hd_cont).mono ?_).intervalIntegrable
            rw [uIcc_of_le hx₁.1.le]
            exact fun y hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt hx₁.2⟩).mono
            (interior_sub_ho F)
        have hmeas1 : AEStronglyMeasurable (fun x ↦ ∫ t in Ioo F.θMin x, |d t|)
            (volume.restrict F.interiorInterval) := by
          refine (hcont_abs.aestronglyMeasurable hm).congr ?_
          filter_upwards [ae_restrict_mem hm] with x hx
          rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
        exact hmeas1.mul hint1_F.norm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hm] with x hx
        have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
        have hS_pos : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
        have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
        have hf_pos : 0 ≤ F.f x := (F.f_pos x hx.1 hx.2).le
        have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
        have hint_le : ∫ t in Ioo F.θMin x, |d t| ≤ K * x := by
          have hconst : ∫ _ in Ioo F.θMin x, K = (x - F.θMin) * K := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_pos.mpr hx.1).le, smul_eq_mul]
          calc ∫ t in Ioo F.θMin x, |d t|
              ≤ ∫ _ in Ioo F.θMin x, K := by
                refine setIntegral_mono_on (hd_loc x hx).norm
                  (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
                  measurableSet_Ioo fun t ht ↦ hd_bdd t
                    ⟨ht.1.le, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
            _ = (x - F.θMin) * K := hconst
            _ ≤ K * x := by nlinarith [F.θMin_nonneg]
        have hint_nn : 0 ≤ ∫ t in Ioo F.θMin x, |d t| :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
        have hr_nn : 0 ≤ F.survivalFn x * F.f x * Real.exp (-plannedExposure F x) :=
          mul_nonneg (mul_nonneg hS_pos hf_pos) (Real.exp_pos _).le
        have hr_le : F.survivalFn x * F.f x * Real.exp (-plannedExposure F x) ≤ F.f x := by
          calc F.survivalFn x * F.f x * Real.exp (-plannedExposure F x)
              ≤ 1 * F.f x * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hS_le1 hf_pos)
                hexp_le1 (Real.exp_pos _).le (mul_nonneg zero_le_one hf_pos)
            _ = F.f x := by ring
        rw [Real.norm_of_nonneg (mul_nonneg hint_nn (abs_nonneg _)), abs_of_nonneg hr_nn]
        calc (∫ t in Ioo F.θMin x, |d t|) *
              (F.survivalFn x * F.f x * Real.exp (-plannedExposure F x))
            ≤ (K * x) * F.f x := mul_le_mul hint_le hr_le hr_nn (mul_nonneg hK hx_nn)
          _ = K * (x * F.f x) := by ring
    have hswap := upperTriangle_fubini F
      ((hd_cont.mono (interior_sub_ho F)).aestronglyMeasurable hm)
      hint1_F.aestronglyMeasurable hd_loc hdom_d
    rw [← hswap]
    refine setIntegral_congr_fun hm fun t _ ↦ ?_
    dsimp only [d, Theta_F]
    ring
  have h2_int : IntegrableOn
      (fun x ↦ (∫ t in F.θMin..x, d t) *
        (F.survivalFn x * F.f x * Real.exp (-plannedExposure F x)))
      F.interiorInterval volume :=
    IntegrableOn.congr_fun (hg_sym'0_int.sub hw_can_int)
      (fun x hx ↦ by simp only [Pi.sub_apply, w_can]; rw [hg_sym'0_eq x hx]; ring) hm
  have hint_g'0_eq : ∫ x in F.interiorInterval, g_sym' 0 x =
      ∫ t in F.interiorInterval, D t * Theta_F t / F.survivalFn t := by
    rw [setIntegral_congr_fun hm hg_sym'0_eq, integral_add hw_can_int h2_int, hcancel_term,
      zero_add, hfub_d₂]
  rwa [hint_g'0_eq] at hderiv_q₂

private theorem symmetric_twoSided_deriv_pos (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hM_nn : ∀ x ∈ F.supportInterval, 0 ≤ ∫ y in F.θMin..x, directionCdfShift F δ y)
    (hM_cont : ContinuousOn (fun x ↦ ∫ y in F.θMin..x, directionCdfShift F δ y) F.supportInterval)
    (hM_pos : ∃ x₀ ∈ F.interiorInterval, 0 < ∫ y in F.θMin..x₀, directionCdfShift F δ y)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x) :
    let D := directionCdfShift F δ
    let M : ℝ → ℝ := fun x ↦ ∫ y in F.θMin..x, D y
    let Theta_F : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
        F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
    ∃ d₂ : ℝ,
      0 < d₂ ∧
      HasDerivAt (fun η ↦ peaceProb expTech (F_can η)) d₂ 0 ∧
      d₂ = 2 * ∫ x in F.interiorInterval, D x * Theta_F x / F.survivalFn x ∧
      d₂ / 2 ≤ ∫ x in F.interiorInterval,
        M x * F.f x * Real.exp (-plannedExposure F x) := by
  intro D M Theta_F
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨_, hβ_mono, hβ_nn, hβ_cont⟩ := plannedExposure_props F
  obtain ⟨hint1_F, _, _, _, _, htail_S2_F⟩ := peaceProb_and_tail_type_formulas F
  obtain ⟨hS_int_F, _, _⟩ := integrableOn_survivalFn_and_mul_le_tail F
  have hderiv_q₂ := peaceProb_perturbed_deriv_raw F δ hδ_cont hK hηBar_pos hηBar_leK
    hδ_bdd hD_min hD_cont hD_deriv hD_bounds hF_can
  let W_theta : ℝ → ℝ := fun x ↦ Theta_F x / F.survivalFn x
  let neg_W_deriv : ℝ → ℝ := fun x ↦
    F.f x * Real.exp (-plannedExposure F x) - F.f x * Theta_F x / F.survivalFn x ^ 2
  have hTheta_bounds : ∀ x ∈ F.halfOpenSupport,
      0 ≤ Theta_F x ∧
        Theta_F x ≤ (1 / 2 : ℝ) * F.survivalFn x ^ 2 * Real.exp (-plannedExposure F x) := by
    intro x hx
    let U := {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}
    have hU_sub : U ⊆ F.interiorInterval := fun t ht ↦ ⟨hx.1.trans_lt ht.1, ht.2⟩
    have hU_meas : MeasurableSet U :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hnn : 0 ≤ Theta_F x := by
      refine setIntegral_nonneg hU_meas fun t ht ↦ ?_
      have ht_int := hU_sub ht
      exact mul_nonneg (mul_nonneg (F.survivalFn_pos ht_int.2).le
        (F.f_pos t ht_int.1 ht_int.2).le) (Real.exp_pos _).le
    have hhi : Theta_F x ≤ (1 / 2 : ℝ) * F.survivalFn x ^ 2 * Real.exp (-plannedExposure F x) := by
      have hSF_int : IntegrableOn (fun t ↦ F.survivalFn t * F.f t) U volume := by
        refine (F.integrableOn_f.mono_set hU_sub).mono'
          (((F.continuous_survivalFn.continuousOn.mul F.f_continuousOn).mono
            hU_sub).aestronglyMeasurable hU_meas) ?_
        filter_upwards [ae_restrict_mem hU_meas] with t ht
        have ht_int := hU_sub ht
        have hS_pos : 0 ≤ F.survivalFn t := (F.survivalFn_pos ht_int.2).le
        have hS_le1 : F.survivalFn t ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)
        have hf_nn : 0 ≤ F.f t := (F.f_pos t ht_int.1 ht_int.2).le
        rw [Real.norm_of_nonneg (mul_nonneg hS_pos hf_nn)]
        exact (mul_le_mul_of_nonneg_right hS_le1 hf_nn).trans_eq (one_mul _)
      calc Theta_F x
          ≤ ∫ t in U, (F.survivalFn t * F.f t) * Real.exp (-plannedExposure F x) := by
            refine setIntegral_mono_on (hint1_F.mono_set hU_sub)
              (hSF_int.mul_const _) hU_meas fun t ht ↦ ?_
            have ht_int := hU_sub ht
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (F.survivalFn_pos ht_int.2).le (F.f_pos t ht_int.1 ht_int.2).le)
            exact Real.exp_le_exp.mpr (neg_le_neg (hβ_mono hx ⟨ht_int.1.le, ht_int.2⟩ ht.1.le))
        _ = (∫ t in U, F.survivalFn t * F.f t) * Real.exp (-plannedExposure F x) :=
            integral_mul_const _ _
        _ = (1 / 2 : ℝ) * F.survivalFn x ^ 2 * Real.exp (-plannedExposure F x) := by
            rw [htail_S2_F x hx]; ring
    exact ⟨hnn, hhi⟩
  have hneg_W_bounds : ∀ x ∈ F.interiorInterval,
      (1 / 2 : ℝ) * F.f x * Real.exp (-plannedExposure F x) ≤ neg_W_deriv x ∧
        neg_W_deriv x ≤ F.f x * Real.exp (-plannedExposure F x) := by
    intro x hx
    obtain ⟨hT_nn, hT_hi⟩ := hTheta_bounds x ⟨hx.1.le, hx.2⟩
    have hf_pos := F.f_pos x hx.1 hx.2
    have hS_pos := F.survivalFn_pos hx.2
    dsimp only [neg_W_deriv]
    refine ⟨?_, ?_⟩
    · have hle : F.f x * Theta_F x / F.survivalFn x ^ 2 ≤
          (1 / 2 : ℝ) * F.f x * Real.exp (-plannedExposure F x) := by
        rw [div_le_iff₀ (sq_pos_of_pos hS_pos)]
        calc F.f x * Theta_F x
            ≤ F.f x * ((1 / 2 : ℝ) * F.survivalFn x ^ 2 * Real.exp (-plannedExposure F x)) :=
              mul_le_mul_of_nonneg_left hT_hi hf_pos.le
          _ = (1 / 2 : ℝ) * F.f x * Real.exp (-plannedExposure F x) * F.survivalFn x ^ 2 := by
              ring
      linarith
    · have hnn : 0 ≤ F.f x * Theta_F x / F.survivalFn x ^ 2 :=
        div_nonneg (mul_nonneg hf_pos.le hT_nn) (sq_nonneg _)
      linarith
  let g0 : ℝ → ℝ := fun t ↦ F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
  have hTheta_split_ho : ∀ y ∈ F.halfOpenSupport,
      Theta_F y = Theta_F F.θMin - ∫ t in F.θMin..y, g0 t := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hy_gt
    · simp
    · let L := Ioc F.θMin y
      let U := {t : ℝ | y < t ∧ ENNReal.ofReal t < F.θMax}
      have hdisj : Disjoint L U :=
        Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2.1
      have hU_meas : MeasurableSet U :=
        measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      have hL_sub : L ⊆ F.interiorInterval := fun z hz ↦
        ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy.2⟩
      have hU_sub : U ⊆ F.interiorInterval := fun z hz ↦ ⟨hy_gt.trans hz.1, hz.2⟩
      have hunion : L ∪ U = F.interiorInterval := by
        ext z
        simp only [L, U, RegularValueDist.interiorInterval, mem_union, mem_Ioc, mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim (fun hz ↦ hL_sub hz) (fun hz ↦ hU_sub hz),
          fun hz ↦ (le_or_gt z y).imp (fun h ↦ ⟨hz.1, h⟩) (fun h ↦ ⟨h, hz.2⟩)⟩
      have hadd := setIntegral_union hdisj hU_meas (hint1_F.mono_set hL_sub)
        (hint1_F.mono_set hU_sub)
      rw [hunion, ← intervalIntegral.integral_of_le hy.1] at hadd
      change Theta_F F.θMin = (∫ t in F.θMin..y, g0 t) + Theta_F y at hadd
      linarith
  have hg0_iv : ∀ x₁ ∈ F.interiorInterval, IntervalIntegrable g0 volume F.θMin x₁ :=
    fun x₁ hx₁ ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁.1.le).mpr
      (hint1_F.mono_set fun z hz ↦
        ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hx₁.2⟩)
  have hTheta_cont : ContinuousOn Theta_F F.halfOpenSupport :=
    ((continuousOn_const (c := Theta_F F.θMin)).sub
      (continuousOn_primitive_halfOpenSupport F hg0_iv)).congr hTheta_split_ho
  have hTheta_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt Theta_F (-g0 x) x := by
    intro x hx
    have hg0_cont : ContinuousOn g0 F.interiorInterval :=
      (F.continuous_survivalFn.continuousOn.mul F.f_continuousOn).mul
        (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg)
    have hnhds := F.isOpen_interiorInterval.mem_nhds hx
    have hprim := intervalIntegral.integral_hasDerivAt_right (hg0_iv x hx)
      (hg0_cont.stronglyMeasurableAtFilter F.isOpen_interiorInterval x hx)
      (hg0_cont.continuousAt hnhds)
    have hd : HasDerivAt (fun u ↦ Theta_F F.θMin - ∫ t in F.θMin..u, g0 t) (-g0 x) x :=
      ((hasDerivAt_const x (Theta_F F.θMin)).sub hprim).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem hnhds fun y hy ↦ hTheta_split_ho y ⟨hy.1.le, hy.2⟩)
  have hneg_W_cont : ContinuousOn neg_W_deriv F.interiorInterval :=
    (F.f_continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg)).sub
      ((F.f_continuousOn.mul (hTheta_cont.mono (interior_sub_ho F))).div
        (F.continuous_survivalFn.continuousOn.pow 2)
        fun x hx ↦ pow_ne_zero 2 (F.survivalFn_pos hx.2).ne')
  have hneg_W_int : IntegrableOn neg_W_deriv F.interiorInterval volume := by
    refine F.integrableOn_f.mono' (hneg_W_cont.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    obtain ⟨hlo, hhi⟩ := hneg_W_bounds x hx
    have hf_pos := F.f_pos x hx.1 hx.2
    have hnn : 0 ≤ neg_W_deriv x :=
      (mul_nonneg (mul_nonneg (by norm_num) hf_pos.le) (Real.exp_pos _).le).trans hlo
    have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
    rw [Real.norm_of_nonneg hnn]
    exact hhi.trans ((mul_le_mul_of_nonneg_left hexp_le1 hf_pos.le).trans_eq (mul_one _))
  have hW_tail : ∀ t ∈ F.interiorInterval,
      W_theta t = ∫ s in {s : ℝ | t < s ∧ ENNReal.ofReal s < F.θMax}, neg_W_deriv s := by
    intro t ht
    symm
    let U := {s : ℝ | t < s ∧ ENNReal.ofReal s < F.θMax}
    have hU_sub : U ⊆ F.interiorInterval := fun s hs ↦ ⟨ht.1.trans hs.1, hs.2⟩
    have hsub_ho : {s : ℝ | t ≤ s ∧ ENNReal.ofReal s < F.θMax} ⊆ F.halfOpenSupport :=
      fun s hs ↦ ⟨ht.1.le.trans hs.1, hs.2⟩
    refine upperTail_integral_eq_of_hasDerivAt F (W := W_theta) ⟨ht.1.le, ht.2⟩
      ((hTheta_cont.mono hsub_ho).div F.continuous_survivalFn.continuousOn
        fun s hs ↦ (F.survivalFn_pos hs.2).ne')
      (fun s hs ↦ ?_) (hneg_W_int.mono_set hU_sub) ⟨1, zero_le_one, fun s hs ↦ ?_⟩
    · have hs_int := hU_sub hs
      have hq := (hTheta_deriv s hs_int).div (hasDerivAt_survivalFn F hs_int)
        (F.survivalFn_pos hs_int.2).ne'
      refine hq.congr_deriv ?_
      have hS_ne : F.survivalFn s ≠ 0 := (F.survivalFn_pos hs_int.2).ne'
      dsimp only [neg_W_deriv, g0]
      field_simp [hS_ne]
      ring
    · have hs_int := hU_sub hs
      obtain ⟨hT_nn, hT_hi⟩ := hTheta_bounds s ⟨hs_int.1.le, hs_int.2⟩
      have hS_pos := F.survivalFn_pos hs_int.2
      have hexp_le1 : Real.exp (-plannedExposure F s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn s ⟨hs_int.1.le, hs_int.2⟩))
      dsimp only [W_theta]
      rw [abs_of_nonneg (div_nonneg hT_nn hS_pos.le), one_mul, div_le_iff₀ hS_pos]
      calc Theta_F s ≤ (1 / 2 : ℝ) * F.survivalFn s ^ 2 * 1 :=
            hT_hi.trans (mul_le_mul_of_nonneg_left hexp_le1
              (mul_nonneg (by norm_num) (sq_nonneg _)))
        _ ≤ F.survivalFn s * F.survivalFn s := by nlinarith [sq_nonneg (F.survivalFn s)]
  have hDW_eq_MW' : ∫ t in F.interiorInterval, D t * Theta_F t / F.survivalFn t =
      ∫ s in F.interiorInterval, M s * neg_W_deriv s := by
    have hD_loc : ∀ t ∈ F.interiorInterval, IntegrableOn D (Ioo F.θMin t) volume := fun t ht ↦
      (show ContinuousOn D (Icc F.θMin t) from hD_cont.mono fun s hs ↦
        ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans ht.2.le⟩).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    let C_S := ∫ t in F.interiorInterval, F.survivalFn t
    have hdom_DW : IntegrableOn
        (fun s ↦ (∫ t in Ioo F.θMin s, |D t|) * |neg_W_deriv s|)
        F.interiorInterval volume := by
      refine (hneg_W_int.norm.const_mul (K * C_S)).mono' ?_ ?_
      · have hcont_absD : ContinuousOn (fun s ↦ ∫ t in F.θMin..s, |D t|) F.interiorInterval :=
          (continuousOn_primitive_halfOpenSupport F fun x₁ hx₁ ↦ by
            refine ((continuous_abs.comp_continuousOn hD_cont).mono ?_).intervalIntegrable
            rw [uIcc_of_le hx₁.1.le]
            exact fun y hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans hx₁.2.le⟩).mono
            (interior_sub_ho F)
        have hm1 : AEStronglyMeasurable (fun s ↦ ∫ t in Ioo F.θMin s, |D t|)
            (volume.restrict F.interiorInterval) := by
          refine (hcont_absD.aestronglyMeasurable hm).congr ?_
          filter_upwards [ae_restrict_mem hm] with x hx
          rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
        exact hm1.mul hneg_W_int.norm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hm] with s hs
        have hsub_s : Ioo F.θMin s ⊆ F.interiorInterval := fun t ht ↦
          ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hs.2⟩
        have hint_D_le : ∫ t in Ioo F.θMin s, |D t| ≤ K * C_S := by
          calc ∫ t in Ioo F.θMin s, |D t|
              ≤ ∫ t in Ioo F.θMin s, K * F.survivalFn t :=
                setIntegral_mono_on (hD_loc s hs).norm
                  ((hS_int_F.mono_set hsub_s).const_mul K) measurableSet_Ioo
                  fun t ht ↦ (hD_bounds t ⟨(hsub_s ht).1.le, (hsub_s ht).2.le⟩).2
            _ = K * ∫ t in Ioo F.θMin s, F.survivalFn t := integral_const_mul _ _
            _ ≤ K * C_S := by
                refine mul_le_mul_of_nonneg_left ?_ hK
                exact setIntegral_mono_set hS_int_F
                  (ae_restrict_iff' hm |>.mpr
                    (Eventually.of_forall fun t ht ↦ (F.survivalFn_pos ht.2).le))
                  hsub_s.eventuallyLE
        have hint_nn : 0 ≤ ∫ t in Ioo F.θMin s, |D t| :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
        rw [Real.norm_of_nonneg (mul_nonneg hint_nn (abs_nonneg _)), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hint_D_le (norm_nonneg _)
    have hswap := upperTriangle_fubini F
      ((hD_cont.mono (interior_sub_supp F)).aestronglyMeasurable hm)
      hneg_W_int.aestronglyMeasurable hD_loc hdom_DW
    calc ∫ t in F.interiorInterval, D t * Theta_F t / F.survivalFn t
        = ∫ t in F.interiorInterval, D t *
            (∫ s in {s : ℝ | t < s ∧ ENNReal.ofReal s < F.θMax}, neg_W_deriv s) := by
          refine setIntegral_congr_fun hm fun t ht ↦ ?_
          rw [← hW_tail t ht]; dsimp [W_theta]; ring
      _ = ∫ s in F.interiorInterval, M s * neg_W_deriv s := hswap
  have hM_bdd : ∀ s ∈ F.interiorInterval, M s ≤ K * ∫ t in F.interiorInterval, F.survivalFn t := by
    intro s hs
    have hsub_s : Ioo F.θMin s ⊆ F.interiorInterval := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hs.2⟩
    have hD_loc_s : IntegrableOn D (Ioo F.θMin s) volume :=
      (show ContinuousOn D (Icc F.θMin s) from hD_cont.mono fun t ht ↦
        ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans hs.2.le⟩).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    dsimp only [M]
    rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    calc ∫ t in Ioo F.θMin s, D t
        ≤ ∫ t in Ioo F.θMin s, K * F.survivalFn t :=
          setIntegral_mono_on hD_loc_s ((hS_int_F.mono_set hsub_s).const_mul K) measurableSet_Ioo
            fun t ht ↦ (le_abs_self _).trans (hD_bounds t ⟨(hsub_s ht).1.le, (hsub_s ht).2.le⟩).2
      _ = K * ∫ t in Ioo F.θMin s, F.survivalFn t := integral_const_mul _ _
      _ ≤ K * ∫ t in F.interiorInterval, F.survivalFn t := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          exact setIntegral_mono_set hS_int_F
            (ae_restrict_iff' hm |>.mpr
              (Eventually.of_forall fun t ht ↦ (F.survivalFn_pos ht.2).le))
            hsub_s.eventuallyLE
  have hMf_int : IntegrableOn (fun s ↦ M s * F.f s * Real.exp (-plannedExposure F s))
      F.interiorInterval volume := by
    let C_M := K * ∫ t in F.interiorInterval, F.survivalFn t
    refine (F.integrableOn_f.const_mul C_M).mono' ?_ ?_
    · exact (((hM_cont.mono (interior_sub_supp F)).mul F.f_continuousOn).mul
        (Real.continuous_exp.comp_continuousOn
          (hβ_cont.mono (interior_sub_ho F)).neg)).aestronglyMeasurable hm
    · filter_upwards [ae_restrict_mem hm] with s hs
      have hM_s_nn := hM_nn s ⟨hs.1.le, hs.2.le⟩
      have hf_nn := (F.f_pos s hs.1 hs.2).le
      have hexp_le1 : Real.exp (-plannedExposure F s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn s ⟨hs.1.le, hs.2⟩))
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM_s_nn hf_nn) (Real.exp_pos _).le)]
      calc M s * F.f s * Real.exp (-plannedExposure F s)
          ≤ C_M * F.f s * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hM_bdd s hs) hf_nn)
            hexp_le1 (Real.exp_pos _).le (mul_nonneg (hM_s_nn.trans (hM_bdd s hs)) hf_nn)
        _ = C_M * F.f s := mul_one _
  have hMW'_int : IntegrableOn (fun s ↦ M s * neg_W_deriv s) F.interiorInterval volume := by
    refine hMf_int.mono'
      (((hM_cont.mono (interior_sub_supp F)).mul hneg_W_cont).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with s hs
    have hM_s_nn := hM_nn s ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hlo, hhi⟩ := hneg_W_bounds s hs
    have hw_nn : 0 ≤ neg_W_deriv s :=
      (mul_nonneg (mul_nonneg (by norm_num) (F.f_pos s hs.1 hs.2).le)
        (Real.exp_pos _).le).trans hlo
    rw [Real.norm_of_nonneg (mul_nonneg hM_s_nn hw_nn), mul_assoc]
    exact mul_le_mul_of_nonneg_left hhi hM_s_nn
  have hMW'_pos : 0 < ∫ s in F.interiorInterval, M s * neg_W_deriv s := by
    obtain ⟨x₀, hx₀, hMx₀_pos⟩ := hM_pos
    let h_lb : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) * M s * F.f s * Real.exp (-plannedExposure F s)
    have hh_lb_cont : ContinuousOn h_lb F.interiorInterval :=
      (((continuousOn_const.mul (hM_cont.mono (interior_sub_supp F))).mul
        F.f_continuousOn).mul
        (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg))
    have hh_lb_x₀ : 0 < h_lb x₀ :=
      mul_pos (mul_pos (mul_pos (by norm_num) hMx₀_pos) (F.f_pos x₀ hx₀.1 hx₀.2))
        (Real.exp_pos _)
    have hnhds : {s ∈ F.interiorInterval | h_lb x₀ / 2 < h_lb s} ∈ 𝓝 x₀ := by
      have hc := hh_lb_cont.continuousAt (F.isOpen_interiorInterval.mem_nhds hx₀)
      exact Filter.inter_mem (F.isOpen_interiorInterval.mem_nhds hx₀)
        (hc.eventually (lt_mem_nhds (half_lt_self hh_lb_x₀)))
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hIoo_sub : Ioo (x₀ - ε) (x₀ + ε) ⊆ F.interiorInterval := fun s hs ↦ by
      have hmem : s ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hball hmem).1
    have hpos_ball : 0 < ∫ s in Ioo (x₀ - ε) (x₀ + ε), M s * neg_W_deriv s := by
      have hconst_pos : 0 < ∫ _ in Ioo (x₀ - ε) (x₀ + ε), (h_lb x₀ / 2) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ (x₀ + ε) - (x₀ - ε)), smul_eq_mul]
        have hlen : 0 < (x₀ + ε) - (x₀ - ε) := by linarith
        exact mul_pos hlen (half_pos hh_lb_x₀)
      refine hconst_pos.trans_le ?_
      refine setIntegral_mono_on
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (hMW'_int.mono_set hIoo_sub) measurableSet_Ioo fun s hs ↦ ?_
      have hmem : s ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsl := (hball hmem).2.le
      have hs_int := (hball hmem).1
      have hM_s_nn : 0 ≤ M s := hM_nn s ⟨hs_int.1.le, hs_int.2.le⟩
      have hlo := (hneg_W_bounds s hs_int).1
      calc h_lb x₀ / 2 ≤ h_lb s := hsl
        _ = M s * ((1 / 2 : ℝ) * F.f s * Real.exp (-plannedExposure F s)) := by dsimp [h_lb]; ring
        _ ≤ M s * neg_W_deriv s := mul_le_mul_of_nonneg_left hlo hM_s_nn
    refine hpos_ball.trans_le ?_
    refine setIntegral_mono_set hMW'_int ?_ hIoo_sub.eventuallyLE
    filter_upwards [ae_restrict_mem hm] with s hs
    obtain ⟨hlo, _⟩ := hneg_W_bounds s hs
    exact mul_nonneg (hM_nn s ⟨hs.1.le, hs.2.le⟩)
      ((mul_nonneg (mul_nonneg (by norm_num) (F.f_pos s hs.1 hs.2).le)
        (Real.exp_pos _).le).trans hlo)
  have hMW'_le : ∫ s in F.interiorInterval, M s * neg_W_deriv s ≤
      ∫ s in F.interiorInterval, M s * F.f s * Real.exp (-plannedExposure F s) := by
    refine setIntegral_mono_on hMW'_int hMf_int hm fun s hs ↦ ?_
    have h := mul_le_mul_of_nonneg_left (hneg_W_bounds s hs).2 (hM_nn s ⟨hs.1.le, hs.2.le⟩)
    linarith
  refine ⟨2 * ∫ x in F.interiorInterval, D x * Theta_F x / F.survivalFn x, ?_, hderiv_q₂, rfl, ?_⟩
  · rw [hDW_eq_MW']; linarith
  · rw [mul_div_cancel_left₀ _ two_ne_zero, hDW_eq_MW']
    exact hMW'_le

/-! ## 3A. Asymmetric Type-Coordinate Matching and Lower-Cutoff Asymptotics -/

private theorem uIcc_sub_Ioo {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    [[x, y]] ⊆ Ioo a b :=
  (convex_Ioo a b).ordConnected.uIcc_subset hx hy

private theorem log_one_sub_bounds {z : ℝ} (hz : |z| ≤ 1 / 4) :
    |-Real.log (1 - z)| ≤ 2 * |z| ∧ |-Real.log (1 - z) - z| ≤ 2 * z ^ 2 := by
  have hz_lu := abs_le.mp hz
  have h1z_pos : 0 < 1 - z := by linarith
  have hlo : 0 ≤ -Real.log (1 - z) - z := by
    have hexp : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    have hlog := Real.log_le_iff_le_exp h1z_pos |>.mpr hexp
    linarith
  have hhi : -Real.log (1 - z) - z ≤ 2 * z ^ 2 := by
    have hexp1 : 1 + (z + 2 * z ^ 2) ≤ Real.exp (z + 2 * z ^ 2) :=
      by linarith [Real.add_one_le_exp (z + 2 * z ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp1 h1z_pos.le
    have hpoly : 1 ≤ (1 - z) * (1 + (z + 2 * z ^ 2)) := by
      have h12z : 0 ≤ 1 - 2 * z := by linarith
      have hsq : 0 ≤ z ^ 2 * (1 - 2 * z) := mul_nonneg (sq_nonneg z) h12z
      nlinarith
    have hone_le : 1 ≤ (1 - z) * Real.exp (z + 2 * z ^ 2) := hpoly.trans hmul
    have hexp_inv : Real.exp (-(z + 2 * z ^ 2)) ≤ 1 - z := by
      have hpos := Real.exp_pos (-(z + 2 * z ^ 2))
      have hmul2 := mul_le_mul_of_nonneg_right hone_le hpos.le
      have hsimp : (1 - z) * Real.exp (z + 2 * z ^ 2) * Real.exp (-(z + 2 * z ^ 2)) = 1 - z := by
        calc (1 - z) * Real.exp (z + 2 * z ^ 2) * Real.exp (-(z + 2 * z ^ 2))
            = (1 - z) * (Real.exp (z + 2 * z ^ 2) * Real.exp (-(z + 2 * z ^ 2))) := by ring
          _ = (1 - z) * Real.exp ((z + 2 * z ^ 2) + -(z + 2 * z ^ 2)) := by rw [← Real.exp_add]
          _ = (1 - z) * Real.exp 0 := by congr 2; ring
          _ = 1 - z := by simp
      linarith
    have hlog := (Real.le_log_iff_exp_le h1z_pos).mpr hexp_inv
    linarith
  have hquad : |-Real.log (1 - z) - z| ≤ 2 * z ^ 2 := by
    rw [abs_of_nonneg hlo]; exact hhi
  refine ⟨?_, hquad⟩
  have htri : |-Real.log (1 - z)| ≤ |-Real.log (1 - z) - z| + |z| := by
    simpa using abs_add_le (-Real.log (1 - z) - z) z
  have hsq_abs : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  have habs_nn : 0 ≤ |z| := abs_nonneg z
  nlinarith

private theorem hasDerivAt_matchingIndex_cdfFn (G₀ : RegularValueDist) {x : ℝ}
    (hx : x ∈ G₀.interiorInterval) :
    G₀.cdfFn x ∈ Ioo (0 : ℝ) 1 ∧
      HasDerivAt (fun z ↦ matchingIndex G₀.quantileFn (G₀.cdfFn z))
        (G₀.f x / (x * G₀.survivalFn x)) x := by
  have hu_pos : 0 < G₀.cdfFn x := by
    rw [← G₀.cdfFn_of_le_θMin le_rfl]
    exact G₀.strictMonoOn_cdfFn ⟨le_rfl, G₀.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  have hu_lt1 : G₀.cdfFn x < 1 := G₀.cdfFn_lt_one hx.2
  have hu : G₀.cdfFn x ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, hu_lt1⟩
  refine ⟨hu, ?_⟩
  let g_m : ℝ → ℝ := fun s ↦ 1 / (G₀.quantileFn s * (1 - s))
  have hg_cont : ContinuousOn g_m (Ioo (0 : ℝ) 1) := by
    refine continuousOn_const.div
      ((G₀.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
        (continuousOn_const.sub continuousOn_id)) fun s hs ↦ ?_
    have hq_pos : 0 < G₀.quantileFn s :=
      G₀.θMin_nonneg.trans_lt (G₀.quantileFn_mem_interiorInterval hs).1
    exact (mul_pos hq_pos (sub_pos.mpr hs.2)).ne'
  have hsub_u : [[(1 / 2 : ℝ), G₀.cdfFn x]] ⊆ Ioo (0 : ℝ) 1 :=
    uIcc_sub_Ioo ⟨by norm_num, by norm_num⟩ hu
  have hg_iv : IntervalIntegrable g_m volume (1 / 2) (G₀.cdfFn x) :=
    (hg_cont.mono hsub_u).intervalIntegrable
  have hd_u : HasDerivAt (matchingIndex G₀.quantileFn) (g_m (G₀.cdfFn x)) (G₀.cdfFn x) :=
    intervalIntegral.integral_hasDerivAt_right hg_iv
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo (G₀.cdfFn x) hu)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hd_comp := hd_u.comp x (G₀.hasDerivAt_cdfFn hx)
  refine hd_comp.congr_deriv ?_
  have hQx : G₀.quantileFn (G₀.cdfFn x) = x := G₀.quantileFn_cdfFn ⟨hx.1.le, hx.2.le⟩
  have hSx : 1 - G₀.cdfFn x = G₀.survivalFn x := rfl
  dsimp only [g_m]
  rw [hQx, hSx]
  ring

private theorem type_matchingIndex_and_shift_identity (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (_hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (_hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let x_m := F.quantileFn (1 / 2)
    let L_F : ℝ → ℝ := fun x ↦ ∫ t in x_m..x, F.f t / (t * F.survivalFn t)
    let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
    let J_η : ℝ → ℝ → ℝ := fun η x ↦
      R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
    (∀ x ∈ F.interiorInterval,
      HasDerivAt L_F (F.f x / (x * F.survivalFn x)) x ∧
        matchingIndex F.quantileFn (F.cdfFn x) = L_F x) ∧
    ContinuousOn L_F F.interiorInterval ∧
    StrictMonoOn L_F F.interiorInterval ∧
    Tendsto (fun x ↦ (L_F x : EReal)) (𝓝[>] F.θMin) (𝓝 (lowerMatchingLimit F.quantileFn)) ∧
    ∀ η ∈ Ioo (-ηBar) ηBar,
      (∀ x ∈ F.interiorInterval,
        |R_η η x| ≤ 2 * |η| * |d x| ∧
          |R_η η x - η * d x| ≤ 2 * η ^ 2 * (d x) ^ 2 ∧
          IntegrableOn (fun t ↦ R_η η t / t ^ 2)
            {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax} volume ∧
          |x * J_η η x| ≤ 4 * K * |η| ∧
          HasDerivAt (J_η η)
            (((F_can η).f x / (F_can η).survivalFn x - F.f x / F.survivalFn x) / x) x ∧
          matchingIndex (F_can η).quantileFn ((F_can η).cdfFn x) +
              matchingShift (F_can η).quantileFn F.quantileFn =
            L_F x + J_η η x) := by
  intro D d x_m L_F R_η J_η
  have hK1 : 0 < K + 1 := by linarith
  have hx_m_int : x_m ∈ F.interiorInterval :=
    F.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  have hL_integrand_cont : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t))
      F.interiorInterval := by
    refine F.f_continuousOn.div (continuousOn_id.mul F.continuous_survivalFn.continuousOn)
      fun t ht ↦ ?_
    exact (mul_pos (F.θMin_nonneg.trans_lt ht.1) (F.survivalFn_pos ht.2)).ne'
  have hL_deriv_and_eq : ∀ x ∈ F.interiorInterval,
      HasDerivAt L_F (F.f x / (x * F.survivalFn x)) x ∧
        matchingIndex F.quantileFn (F.cdfFn x) = L_F x := by
    have hL_deriv : ∀ x ∈ F.interiorInterval,
        HasDerivAt L_F (F.f x / (x * F.survivalFn x)) x := by
      intro x hx
      have hsub : [[x_m, x]] ⊆ F.interiorInterval :=
        F.convex_interiorInterval.ordConnected.uIcc_subset hx_m_int hx
      exact intervalIntegral.integral_hasDerivAt_right
        (hL_integrand_cont.mono hsub).intervalIntegrable
        (hL_integrand_cont.stronglyMeasurableAtFilter F.isOpen_interiorInterval x hx)
        (hL_integrand_cont.continuousAt (F.isOpen_interiorInterval.mem_nhds hx))
    have hdiff_zero : ∀ x ∈ F.interiorInterval,
        HasDerivAt (fun z ↦ matchingIndex F.quantileFn (F.cdfFn z) - L_F z) 0 x := fun x hx ↦
      ((hasDerivAt_matchingIndex_cdfFn F hx).2.sub (hL_deriv x hx)).congr_deriv (by ring)
    have hconst_xm : ∀ x ∈ F.interiorInterval,
        matchingIndex F.quantileFn (F.cdfFn x) - L_F x =
          matchingIndex F.quantileFn (F.cdfFn x_m) - L_F x_m := by
      intro x hx
      exact F.isOpen_interiorInterval.is_const_of_deriv_eq_zero
        F.convex_interiorInterval.isPreconnected
        (fun z hz ↦ (hdiff_zero z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hdiff_zero z hz).deriv) hx hx_m_int
    have hxm_zero : matchingIndex F.quantileFn (F.cdfFn x_m) - L_F x_m = 0 := by
      have hcdf_xm : F.cdfFn x_m = 1 / 2 :=
        F.cdfFn_quantileFn (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      dsimp only [L_F]
      rw [hcdf_xm, matchingIndex, intervalIntegral.integral_same, intervalIntegral.integral_same,
        sub_zero]
    exact fun x hx ↦ ⟨hL_deriv x hx, sub_eq_zero.mp ((hconst_xm x hx).trans hxm_zero)⟩
  have hL_cont : ContinuousOn L_F F.interiorInterval :=
    fun x hx ↦ (hL_deriv_and_eq x hx).1.continuousAt.continuousWithinAt
  have hL_mono : StrictMonoOn L_F F.interiorInterval := by
    intro x hx y hy hxy
    rw [← (hL_deriv_and_eq x hx).2, ← (hL_deriv_and_eq y hy).2]
    have hlt_u : F.cdfFn x < F.cdfFn y :=
      F.strictMonoOn_cdfFn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
    have hu_x := (hasDerivAt_matchingIndex_cdfFn F hx).1
    have hu_y := (hasDerivAt_matchingIndex_cdfFn F hy).1
    unfold matchingIndex
    have hsub_xy : Ioo (F.cdfFn x) (F.cdfFn y) ⊆ Ioo (0 : ℝ) 1 :=
      fun s hs ↦ ⟨hu_x.1.trans hs.1, hs.2.trans hu_y.2⟩
    have hg_cont : ContinuousOn (fun s ↦ 1 / (F.quantileFn s * (1 - s))) (Ioo (0 : ℝ) 1) := by
      refine continuousOn_const.div
        ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
          (continuousOn_const.sub continuousOn_id)) fun s hs ↦ ?_
      exact (mul_pos (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs).1)
        (sub_pos.mpr hs.2)).ne'
    have hiv1 : IntervalIntegrable (fun s ↦ 1 / (F.quantileFn s * (1 - s))) volume
        (1 / 2) (F.cdfFn x) :=
      (hg_cont.mono (uIcc_sub_Ioo ⟨by norm_num, by norm_num⟩ hu_x)).intervalIntegrable
    have hiv2 : IntervalIntegrable (fun s ↦ 1 / (F.quantileFn s * (1 - s))) volume
        (F.cdfFn x) (F.cdfFn y) :=
      (hg_cont.mono (uIcc_sub_Ioo hu_x hu_y)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2]
    have hpos_int : 0 < ∫ s in F.cdfFn x..F.cdfFn y, 1 / (F.quantileFn s * (1 - s)) := by
      rw [intervalIntegral.integral_of_le hlt_u.le, integral_Ioc_eq_integral_Ioo]
      let u_mid := (F.cdfFn x + F.cdfFn y) / 2
      have hu_mid_Ioo : u_mid ∈ Ioo (0 : ℝ) 1 :=
        ⟨by dsimp [u_mid]; linarith [hu_x.1], by dsimp [u_mid]; linarith [hu_y.2]⟩
      have hlb : 0 < 1 / (F.quantileFn (F.cdfFn y) * 1) := by
        rw [F.quantileFn_cdfFn ⟨hy.1.le, hy.2.le⟩, mul_one]
        exact one_div_pos.mpr (F.θMin_nonneg.trans_lt hy.1)
      have hconst_pos : 0 < ∫ _ in Ioo (F.cdfFn x) (F.cdfFn y),
          (1 / (F.quantileFn (F.cdfFn y) * 1)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_pos.mpr hlt_u).le, smul_eq_mul]
        exact mul_pos (sub_pos.mpr hlt_u) hlb
      refine hconst_pos.trans_le (setIntegral_mono_on
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt_u.le).mp hiv2)
        measurableSet_Ioo fun s hs ↦ ?_)
      have hs01 := hsub_xy hs
      have hqs_pos : 0 < F.quantileFn s :=
        F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs01).1
      have hqs_le : F.quantileFn s ≤ F.quantileFn (F.cdfFn y) :=
        F.strictMonoOn_quantileFn.monotoneOn ⟨hs01.1.le, hs01.2⟩ ⟨hu_y.1.le, hu_y.2⟩ hs.2.le
      exact one_div_le_one_div_of_le (mul_pos hqs_pos (sub_pos.mpr hs01.2))
        (mul_le_mul hqs_le (by linarith [hs01.1]) (sub_pos.mpr hs01.2).le
          (hqs_pos.le.trans hqs_le))
    linarith
  have hL_tendsto_min : Tendsto (fun x ↦ (L_F x : EReal)) (𝓝[>] F.θMin)
      (𝓝 (lowerMatchingLimit F.quantileFn)) := by
    have hcdf_lim : Tendsto F.cdfFn (𝓝[>] F.θMin) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto F.cdfFn (𝓝[>] F.θMin) (𝓝 (F.cdfFn F.θMin)) :=
          F.continuous_cdfFn.continuousWithinAt
        rwa [F.cdfFn_of_le_θMin le_rfl] at hc
      · filter_upwards [Ioo_mem_nhdsGT hx_m_int.1] with x hx
        have hx_int : x ∈ F.interiorInterval :=
          ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hx_m_int.2⟩
        exact (hasDerivAt_matchingIndex_cdfFn F hx_int).1.1
    -- Express `lowerMatchingLimit` via monotone lintegral as `u ↓ 0`
    have hu_lim : Tendsto (fun u ↦ (matchingIndex F.quantileFn u : EReal)) (𝓝[>] (0 : ℝ))
        (𝓝 (lowerMatchingLimit F.quantileFn)) := by
      let f_m : ℝ → ℝ := fun s ↦ 1 / (F.quantileFn s * (1 - s))
      have ha : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hb : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) :=
        tendsto_const_nhds
      have hcov : AECover (volume.restrict (Ioo (0 : ℝ) (1 / 2))) (𝓝[>] (0 : ℝ))
          (fun w ↦ Ioo w (1 / 2)) := aecover_Ioo_of_Ioo ha hb
      have hcont_fm : ContinuousOn f_m (Ioo (0 : ℝ) 1) := by
        refine continuousOn_const.div
          ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
            (continuousOn_const.sub continuousOn_id)) fun s hs ↦ ?_
        exact (mul_pos (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs).1)
          (sub_pos.mpr hs.2)).ne'
      have hfm : AEMeasurable (fun s ↦ ENNReal.ofReal (f_m s))
          (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((hcont_fm.mono (Ioo_subset_Ioo_right (by norm_num))).aemeasurable measurableSet_Ioo)
      have hlin := hcov.lintegral_tendsto_of_countably_generated hfm
      have hlim := ((continuous_neg (G := EReal)).comp
        continuous_coe_ennreal_ereal).continuousAt.tendsto.comp hlin
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
      have hsub : Ioo w (1 / 2) ⊆ Ioo (0 : ℝ) (1 / 2) := Ioo_subset_Ioo_left hw.1.le
      dsimp only [Function.comp_apply]
      rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
      have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (by norm_num)⟩
      have hiv : IntervalIntegrable f_m volume w (1 / 2) :=
        (hcont_fm.mono (uIcc_sub_Ioo hw01 ⟨by norm_num, by norm_num⟩)).intervalIntegrable
      have hint : IntegrableOn f_m (Ioo w (1 / 2)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.2.le).mp hiv
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo w (1 / 2))] f_m := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hw.1.trans hs.1, hs.2.trans (by norm_num)⟩
        exact (one_div_pos.mpr (mul_pos
          (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs01).1)
          (sub_pos.mpr hs01.2))).le
      have heq_int : ∫ s in Ioo w (1 / 2), f_m s = -matchingIndex F.quantileFn w := by
        rw [matchingIndex, intervalIntegral.integral_symm, neg_neg,
          intervalIntegral.integral_of_le hw.2.le, integral_Ioc_eq_integral_Ioo]
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, EReal.coe_ennreal_ofReal,
        max_eq_left (setIntegral_nonneg_of_ae_restrict hnn), heq_int, EReal.coe_neg, neg_neg]
    refine (hu_lim.comp hcdf_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx_m_int.1] with x hx
    have hx_int : x ∈ F.interiorInterval :=
      ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hx_m_int.2⟩
    dsimp only [Function.comp_apply]
    rw [(hL_deriv_and_eq x hx_int).2]
  refine ⟨hL_deriv_and_eq, hL_cont, hL_mono, hL_tendsto_min, fun η hη ↦ ?_⟩
  have habs_η : |η| < 1 / (4 * (K + 1)) := (abs_lt.mpr hη).trans_le hηBar_leK
  have hηK : |η| * K ≤ 1 / 4 := by
    calc |η| * K ≤ (1 / (4 * (K + 1))) * (K + 1) :=
          mul_le_mul habs_η.le (by linarith) hK (by positivity)
      _ = 1 / 4 := by field_simp [hK1.ne']
  have hR_pt : ∀ x ∈ F.interiorInterval,
      |R_η η x| ≤ 2 * |η| * |d x| ∧
        |R_η η x - η * d x| ≤ 2 * η ^ 2 * (d x) ^ 2 := by
    intro x hx
    have hS_pos := F.survivalFn_pos hx.2
    have hsc := ((hF_can η hη).2.2.2.2.2 x ⟨hx.1.le, hx.2.le⟩).2
    have hd_le_K : |d x| ≤ K := by
      dsimp only [d]
      rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
      exact (hD_bounds x ⟨hx.1.le, hx.2.le⟩).2
    have hz_bdd : |η * d x| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |η| * |d x| ≤ |η| * K := mul_le_mul_of_nonneg_left hd_le_K (abs_nonneg _)
        _ ≤ 1 / 4 := hηK
    have h1z_pos : 0 < 1 - η * d x := by linarith [(abs_le.mp hz_bdd).2]
    have hR_eq : R_η η x = -Real.log (1 - η * d x) := by
      dsimp only [R_η, d, D]
      rw [hsc]
      have hrat : F.survivalFn x / (F.survivalFn x - η * directionCdfShift F δ x) =
          (1 - η * (directionCdfShift F δ x / F.survivalFn x))⁻¹ := by
        field_simp [hS_pos.ne']
      rw [hrat, Real.log_inv]
    obtain ⟨hb1, hb2⟩ := log_one_sub_bounds hz_bdd
    rw [hR_eq]
    refine ⟨?_, ?_⟩
    · rw [abs_mul] at hb1
      exact hb1.trans_eq (by ring)
    · exact hb2.trans_eq (by ring)
  have hR_tail_int : ∀ x ∈ F.interiorInterval,
      IntegrableOn (fun t ↦ R_η η t / t ^ 2)
        {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax} volume ∧
      |x * J_η η x| ≤ 4 * K * |η| := by
    intro x hx
    let U := {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}
    have hU_sub : U ⊆ F.interiorInterval := fun t ht ↦ ⟨hx.1.trans ht.1, ht.2⟩
    have hU_meas : MeasurableSet U :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
    have hdom_inv2 : IntegrableOn (fun t ↦ (2 * K * |η|) * t ^ (-2 : ℝ)) U volume :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx_pos).mono_set
        (fun _ ht ↦ ht.1)).const_mul (2 * K * |η|)
    have hR_cont : ContinuousOn (R_η η) F.interiorInterval := by
      refine ContinuousOn.log
        (F.continuous_survivalFn.continuousOn.div
          (F_can η).continuous_survivalFn.continuousOn fun t ht ↦ ?_)
        fun t ht ↦ ?_
      · have hpos : 0 < (F_can η).survivalFn t := by
          linarith [(hf_surv_bounds η hη t ht).2.2.1, F.survivalFn_pos ht.2]
        exact hpos.ne'
      · have hpos : 0 < (F_can η).survivalFn t := by
          linarith [(hf_surv_bounds η hη t ht).2.2.1, F.survivalFn_pos ht.2]
        exact (div_pos (F.survivalFn_pos ht.2) hpos).ne'
    have hint_U : IntegrableOn (fun t ↦ R_η η t / t ^ 2) U volume := by
      refine hdom_inv2.mono'
        (((hR_cont.mono hU_sub).div (continuousOn_id.pow 2)
          fun t ht ↦ pow_ne_zero 2 (hx_pos.trans ht.1).ne').aestronglyMeasurable hU_meas) ?_
      filter_upwards [ae_restrict_mem hU_meas] with t ht
      have ht_int := hU_sub ht
      have ht_pos : 0 < t := hx_pos.trans ht.1
      have hS_pos := F.survivalFn_pos ht_int.2
      have hd_le_K : |d t| ≤ K := by
        dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
        exact (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2
      have hR_le : |R_η η t| ≤ 2 * K * |η| := by
        calc |R_η η t| ≤ 2 * |η| * |d t| := (hR_pt t ht_int).1
          _ ≤ 2 * |η| * K := mul_le_mul_of_nonneg_left hd_le_K (by positivity)
          _ = 2 * K * |η| := by ring
      have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos), hrpow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hR_le (inv_nonneg.mpr (sq_nonneg t))
    -- Bound `∫_U (1 / t^2) ≤ 1 / x` via `∫_{Ioi x} t^(-2) = x^(-1)`
    have hinv_tail : ∫ t in U, (2 * K * |η|) * t ^ (-2 : ℝ) ≤ 2 * K * |η| / x := by
      have hfull : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi x) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx_pos
      have hint_eq := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx_pos
      have hx_inv : -x ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = 1 / x := by
        rw [show (-2 : ℝ) + 1 = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
          Real.rpow_natCast, pow_one]
        ring
      rw [hx_inv] at hint_eq
      rw [integral_const_mul]
      have hmono_U : ∫ t in U, t ^ (-2 : ℝ) ≤ ∫ t in Ioi x, t ^ (-2 : ℝ) :=
        setIntegral_mono_set hfull
          (ae_restrict_iff' measurableSet_Ioi |>.mpr
            (Eventually.of_forall fun t ht ↦ Real.rpow_nonneg (hx_pos.trans ht).le _))
          (show U ⊆ Ioi x from fun _ ht ↦ ht.1).eventuallyLE
      calc (2 * K * |η|) * ∫ t in U, t ^ (-2 : ℝ)
          ≤ (2 * K * |η|) * (1 / x) :=
            mul_le_mul_of_nonneg_left (hmono_U.trans_eq hint_eq) (by positivity)
        _ = 2 * K * |η| / x := by ring
    have htail_abs : |∫ t in U, R_η η t / t ^ 2| ≤ 2 * K * |η| / x := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hdom_inv2 ?_).trans hinv_tail
      filter_upwards [ae_restrict_mem hU_meas] with t ht
      have ht_int := hU_sub ht
      have ht_pos : 0 < t := hx_pos.trans ht.1
      have hS_pos := F.survivalFn_pos ht_int.2
      have hd_le_K : |d t| ≤ K := by
        dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
        exact (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2
      have hR_le : |R_η η t| ≤ 2 * K * |η| := by
        calc |R_η η t| ≤ 2 * |η| * |d t| := (hR_pt t ht_int).1
          _ ≤ 2 * |η| * K := mul_le_mul_of_nonneg_left hd_le_K (by positivity)
          _ = 2 * K * |η| := by ring
      have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos), hrpow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hR_le (inv_nonneg.mpr (sq_nonneg t))
    have hR_le_x : |R_η η x| ≤ 2 * K * |η| := by
      have hS_pos := F.survivalFn_pos hx.2
      have hd_le_K : |d x| ≤ K := by
        dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
        exact (hD_bounds x ⟨hx.1.le, hx.2.le⟩).2
      calc |R_η η x| ≤ 2 * |η| * |d x| := (hR_pt x hx).1
        _ ≤ 2 * |η| * K := mul_le_mul_of_nonneg_left hd_le_K (by positivity)
        _ = 2 * K * |η| := by ring
    refine ⟨hint_U, ?_⟩
    have hxJ : x * J_η η x = R_η η x - x * ∫ t in U, R_η η t / t ^ 2 := by
      dsimp only [J_η, U]; field_simp [hx_pos.ne']
    rw [hxJ]
    calc |R_η η x - x * ∫ t in U, R_η η t / t ^ 2|
        ≤ |R_η η x| + |x * ∫ t in U, R_η η t / t ^ 2| := abs_sub _ _
      _ = |R_η η x| + x * |∫ t in U, R_η η t / t ^ 2| := by rw [abs_mul, abs_of_pos hx_pos]
      _ ≤ 2 * K * |η| + x * (2 * K * |η| / x) :=
          add_le_add hR_le_x (mul_le_mul_of_nonneg_left htail_abs hx_pos.le)
      _ = 4 * K * |η| := by field_simp [hx_pos.ne']; ring
  -- Derivative of `J_η η` on `F.interiorInterval`
  have hJ_deriv : ∀ x ∈ F.interiorInterval,
      HasDerivAt (J_η η)
        (((F_can η).f x / (F_can η).survivalFn x - F.f x / F.survivalFn x) / x) x := by
    intro x hx
    have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
    have hx_int_η : x ∈ (F_can η).interiorInterval := by
      unfold RegularValueDist.interiorInterval
      rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
      exact hx
    have hS_pos := F.survivalFn_pos hx.2
    have hSη_pos := (F_can η).survivalFn_pos hx_int_η.2
    have hd_R : HasDerivAt (R_η η)
        ((F_can η).f x / (F_can η).survivalFn x - F.f x / F.survivalFn x) x := by
      have hq := (hasDerivAt_survivalFn F hx).div (hasDerivAt_survivalFn (F_can η) hx_int_η)
        hSη_pos.ne'
      have hl := hq.log (div_pos hS_pos hSη_pos).ne'
      refine hl.congr_deriv ?_
      dsimp only [Pi.div_apply]
      field_simp [hS_pos.ne', hSη_pos.ne']
      ring
    have hd_Rx : HasDerivAt (fun z ↦ R_η η z / z)
        ((((F_can η).f x / (F_can η).survivalFn x - F.f x / F.survivalFn x) * x - R_η η x) /
          x ^ 2) x :=
      (hd_R.div (hasDerivAt_id' x) hx_pos.ne').congr_deriv (by ring)
    -- Split `∫_{t > z} R_η / t^2 = ∫_{t > x/2_mid} - ∫_{x_lo..z}` near `x`
    let x_lo := (F.θMin + x) / 2
    have hx_lo_int : x_lo ∈ F.interiorInterval :=
      ⟨by dsimp [x_lo]; linarith [hx.1],
        (ENNReal.ofReal_le_ofReal (by dsimp [x_lo]; linarith [hx.1])).trans_lt hx.2⟩
    have hx_lo_lt : x_lo < x := by dsimp [x_lo]; linarith [hx.1]
    let U_lo := {t : ℝ | x_lo < t ∧ ENNReal.ofReal t < F.θMax}
    have hU_lo_int := (hR_tail_int x_lo hx_lo_int).1
    have htail_split : ∀ z ∈ F.interiorInterval, x_lo < z →
        ∫ t in {t : ℝ | z < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2 =
          (∫ t in U_lo, R_η η t / t ^ 2) - ∫ t in x_lo..z, R_η η t / t ^ 2 := by
      intro z hz hlo_z
      let L := Ioc x_lo z
      let U_z := {t : ℝ | z < t ∧ ENNReal.ofReal t < F.θMax}
      have hdisj : Disjoint L U_z :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
      have hUz_meas : MeasurableSet U_z :=
        measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      have hL_sub : L ⊆ U_lo := fun t ht ↦
        ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hz.2⟩
      have hUz_sub : U_z ⊆ U_lo := fun t ht ↦ ⟨hlo_z.trans ht.1, ht.2⟩
      have hunion : L ∪ U_z = U_lo := by
        ext t
        simp only [L, U_z, U_lo, mem_union, mem_Ioc, mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim (fun ht ↦ hL_sub ht) (fun ht ↦ hUz_sub ht),
          fun ht ↦ (le_or_gt t z).imp (fun h ↦ ⟨ht.1, h⟩) (fun h ↦ ⟨h, ht.2⟩)⟩
      have hadd := setIntegral_union hdisj hUz_meas (hU_lo_int.mono_set hL_sub)
        (hU_lo_int.mono_set hUz_sub)
      rw [hunion, ← intervalIntegral.integral_of_le hlo_z.le] at hadd
      linarith
    have hR2_cont : ContinuousOn (fun t ↦ R_η η t / t ^ 2) F.interiorInterval := by
      refine (ContinuousOn.log
        (F.continuous_survivalFn.continuousOn.div
          (F_can η).continuous_survivalFn.continuousOn fun t ht ↦ ?_)
        fun t ht ↦ ?_).div (continuousOn_id.pow 2)
        fun t ht ↦ pow_ne_zero 2 (F.θMin_nonneg.trans_lt ht.1).ne'
      · have hp : 0 < (F_can η).survivalFn t := by
          linarith [(hf_surv_bounds η hη t ht).2.2.1, F.survivalFn_pos ht.2]
        exact hp.ne'
      · have hp : 0 < (F_can η).survivalFn t := by
          linarith [(hf_surv_bounds η hη t ht).2.2.1, F.survivalFn_pos ht.2]
        exact (div_pos (F.survivalFn_pos ht.2) hp).ne'
    have hR2_iv : IntervalIntegrable (fun t ↦ R_η η t / t ^ 2) volume x_lo x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx_lo_lt.le).mpr
        (hU_lo_int.mono_set fun t ht ↦
          ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩)
    have hnhds := Filter.inter_mem (F.isOpen_interiorInterval.mem_nhds hx) (Ioi_mem_nhds hx_lo_lt)
    have hprim := intervalIntegral.integral_hasDerivAt_right hR2_iv
      (hR2_cont.stronglyMeasurableAtFilter F.isOpen_interiorInterval x hx)
      (hR2_cont.continuousAt (F.isOpen_interiorInterval.mem_nhds hx))
    have hd_tail_aux : HasDerivAt
        (fun z ↦ (∫ t in U_lo, R_η η t / t ^ 2) - ∫ t in x_lo..z, R_η η t / t ^ 2)
        (-(R_η η x / x ^ 2)) x :=
      ((hasDerivAt_const x (∫ t in U_lo, R_η η t / t ^ 2)).sub hprim).congr_deriv (by ring)
    have hd_tail : HasDerivAt
        (fun z ↦ ∫ t in {t : ℝ | z < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2)
        (-(R_η η x / x ^ 2)) x :=
      hd_tail_aux.congr_of_eventuallyEq
        (eventually_of_mem hnhds fun z hz ↦ htail_split z hz.1 hz.2)
    refine (hd_Rx.sub hd_tail).congr_deriv ?_
    field_simp [hx_pos.ne']
    ring
  -- Top-endpoint constant check (`Δ_η x = 0`) along `u_seq n = 1 - 1 / (n + 3)`
  have hshift_id : ∀ x ∈ F.interiorInterval,
      matchingIndex (F_can η).quantileFn ((F_can η).cdfFn x) +
          matchingShift (F_can η).quantileFn F.quantileFn =
        L_F x + J_η η x := by
    let Q₁ := (F_can η).quantileFn
    let Q₂ := F.quantileFn
    let k_η := matchingShift Q₁ Q₂
    let Δ : ℝ → ℝ := fun z ↦
      (matchingIndex Q₁ ((F_can η).cdfFn z) + k_η) - (L_F z + J_η η z)
    have hΔ_deriv : ∀ z ∈ F.interiorInterval, HasDerivAt Δ 0 z := by
      intro z hz
      have hz_η : z ∈ (F_can η).interiorInterval := by
        unfold RegularValueDist.interiorInterval
        rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact hz
      have hd1 := (hasDerivAt_matchingIndex_cdfFn (F_can η) hz_η).2.add_const k_η
      have hd2 := (hL_deriv_and_eq z hz).1.add (hJ_deriv z hz)
      refine (hd1.sub hd2).congr_deriv ?_
      have hz_pos : 0 < z := F.θMin_nonneg.trans_lt hz.1
      field_simp [hz_pos.ne']
      ring
    have hΔ_const : ∀ z₁ ∈ F.interiorInterval, ∀ z₂ ∈ F.interiorInterval, Δ z₁ = Δ z₂ := by
      intro z₁ hz₁ z₂ hz₂
      exact F.isOpen_interiorInterval.is_const_of_deriv_eq_zero
        F.convex_interiorInterval.isPreconnected
        (fun w hw ↦ (hΔ_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ (hΔ_deriv w hw).deriv) hz₁ hz₂
    -- Evaluate `lim_{n → ∞} Δ (Q₁ (u_seq n)) = 0`
    let u_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
    have hu_Ioo12 : ∀ n, u_seq n ∈ Ioo (1 / 2 : ℝ) 1 := fun n ↦ by
      have hd : (2 : ℝ) < (n : ℝ) + 3 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hdiv_lt : 1 / ((n : ℝ) + 3) < 1 / 2 :=
        one_div_lt_one_div_of_lt zero_lt_two hd
      exact ⟨by dsimp [u_seq]; linarith,
        by dsimp [u_seq]; linarith [div_pos zero_lt_one (zero_lt_two.trans hd)]⟩
    have hu_Ioo01 : ∀ n, u_seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦
      ⟨by linarith [(hu_Ioo12 n).1], (hu_Ioo12 n).2⟩
    have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
        dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    let x_seq : ℕ → ℝ := fun n ↦ Q₁ (u_seq n)
    let z_seq : ℕ → ℝ := fun n ↦ Q₂ (u_seq n)
    have hx_seq_int : ∀ n, x_seq n ∈ F.interiorInterval := fun n ↦ by
      have h := (F_can η).quantileFn_mem_interiorInterval (hu_Ioo01 n)
      unfold RegularValueDist.interiorInterval at h ⊢
      rwa [(hF_can η hη).2.1, (hF_can η hη).2.2.1] at h
    have hz_seq_int : ∀ n, z_seq n ∈ F.interiorInterval := fun n ↦
      F.quantileFn_mem_interiorInterval (hu_Ioo01 n)
    have hconv_k : HasConvergentMatchingShift Q₁ Q₂ :=
      ((lemmaLimitMatching (F_can η) F).2.2.2.1 (hF_can η hη).2.2.1).mpr (hF_can η hη).2.2.2.2.1
    -- Part A: `(matchingIndex Q₁ (u_seq n) + k_η) - L_F (z_seq n) → 0`
    have hlim_partA : Tendsto
        (fun n ↦ (matchingIndex Q₁ (u_seq n) + k_η) - L_F (z_seq n)) atTop (𝓝 0) := by
      have hrew : ∀ n, (matchingIndex Q₁ (u_seq n) + k_η) - L_F (z_seq n) =
          ∫ s in Ioo (1 / 2 : ℝ) 1, (Ioi (u_seq n)).indicator
            (matchingShiftIntegrand Q₁ Q₂) s := by
        intro n
        have hcz : F.cdfFn (z_seq n) = u_seq n :=
          F.cdfFn_quantileFn ⟨(hu_Ioo01 n).1.le, (hu_Ioo01 n).2⟩
        rw [← (hL_deriv_and_eq (z_seq n) (hz_seq_int n)).2, hcz]
        have hu12 := hu_Ioo12 n
        have hdiff_m : matchingIndex Q₁ (u_seq n) - matchingIndex Q₂ (u_seq n) =
            -∫ s in Ioo (1 / 2) (u_seq n), matchingShiftIntegrand Q₁ Q₂ s := by
          have hg_cont_Q : ∀ G₀ : RegularValueDist,
              ContinuousOn (fun s ↦ 1 / (G₀.quantileFn s * (1 - s))) (Ioo (0 : ℝ) 1) := by
            intro G₀
            refine continuousOn_const.div
              ((G₀.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
                (continuousOn_const.sub continuousOn_id)) fun s hs ↦ ?_
            exact (mul_pos (G₀.θMin_nonneg.trans_lt (G₀.quantileFn_mem_interiorInterval hs).1)
              (sub_pos.mpr hs.2)).ne'
          have hi1 : IntegrableOn (fun s ↦ 1 / (Q₁ s * (1 - s))) (Ioo (1 / 2) (u_seq n)) volume :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hu12.1.le).mp
              ((hg_cont_Q (F_can η)).mono
                (uIcc_sub_Ioo ⟨by norm_num, by norm_num⟩ (hu_Ioo01 n))).intervalIntegrable
          have hi2 : IntegrableOn (fun s ↦ 1 / (Q₂ s * (1 - s))) (Ioo (1 / 2) (u_seq n)) volume :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hu12.1.le).mp
              ((hg_cont_Q F).mono
                (uIcc_sub_Ioo ⟨by norm_num, by norm_num⟩ (hu_Ioo01 n))).intervalIntegrable
          rw [matchingIndex, matchingIndex, intervalIntegral.integral_of_le hu12.1.le,
            intervalIntegral.integral_of_le hu12.1.le, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo, ← integral_sub hi1 hi2, ← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans hu12.2⟩
          have hq1_ne : Q₁ s ≠ 0 :=
            ((F_can η).θMin_nonneg.trans_lt ((F_can η).quantileFn_mem_interiorInterval hs01).1).ne'
          have hq2_ne : Q₂ s ≠ 0 :=
            (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs01).1).ne'
          have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs01.2).ne'
          dsimp only [matchingShiftIntegrand]
          field_simp [hq1_ne, hq2_ne, h1s_ne]
          ring
        let L_s := Ioc (1 / 2 : ℝ) (u_seq n)
        let U_s := Ioo (u_seq n) 1
        have hdisj : Disjoint L_s U_s :=
          Set.disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2.1
        have hunion : L_s ∪ U_s = Ioo (1 / 2 : ℝ) 1 :=
          Ioc_union_Ioo_eq_Ioo hu12.1.le hu12.2
        have hL_sub : L_s ⊆ Ioo (1 / 2 : ℝ) 1 := Ioc_subset_Ioo_right hu12.2
        have hU_sub : U_s ⊆ Ioo (1 / 2 : ℝ) 1 := Ioo_subset_Ioo_left hu12.1.le
        have hsplit := setIntegral_union hdisj measurableSet_Ioo (hconv_k.mono_set hL_sub)
          (hconv_k.mono_set hU_sub)
        rw [hunion, integral_Ioc_eq_integral_Ioo] at hsplit
        have hind_eq : ∫ s in Ioo (1 / 2 : ℝ) 1, (Ioi (u_seq n)).indicator
              (matchingShiftIntegrand Q₁ Q₂) s =
            ∫ s in U_s, matchingShiftIntegrand Q₁ Q₂ s := by
          rw [setIntegral_indicator measurableSet_Ioi]
          have hinter : Ioo (1 / 2 : ℝ) 1 ∩ Ioi (u_seq n) = U_s := by
            ext s; simp only [U_s, mem_inter_iff, mem_Ioo, mem_Ioi]
            exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu12.1.trans h.1, h.2⟩, h.1⟩⟩
          rw [hinter]
        dsimp only [k_η, matchingShift]
        linarith
      simp_rw [hrew]
      have hf_lim : ∀ᵐ s ∂volume.restrict (Ioo (1 / 2 : ℝ) 1),
          Tendsto (fun n ↦ (Ioi (u_seq n)).indicator (matchingShiftIntegrand Q₁ Q₂) s)
            atTop (𝓝 0) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hinv_lim.eventually (gt_mem_nhds (sub_pos.mpr hs.2))] with n hn
        have hle : s ≤ u_seq n := by dsimp [u_seq]; linarith
        exact (indicator_of_notMem (not_lt.mpr hle) _).symm
      simpa using tendsto_integral_of_dominated_convergence
        (fun s ↦ ‖matchingShiftIntegrand Q₁ Q₂ s‖)
        (fun n ↦ hconv_k.aestronglyMeasurable.indicator measurableSet_Ioi)
        hconv_k.norm
        (fun _ ↦ Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ s)
        hf_lim
    -- Part B: `(L_F (z_seq n) - L_F (x_seq n)) - R_η η (x_seq n) / (x_seq n) → 0`
    have hlim_partB : Tendsto
        (fun n ↦ (L_F (z_seq n) - L_F (x_seq n)) - R_η η (x_seq n) / x_seq n)
        atTop (𝓝 0) := by
      have hdiff_inv_lim : Tendsto
          (fun n ↦ 1 / min (x_seq n) (z_seq n) - 1 / max (x_seq n) (z_seq n)) atTop (𝓝 0) := by
        have hev_gt_both : ∀ y ∈ F.halfOpenSupport, ∀ᶠ n in atTop,
            y < min (x_seq n) (z_seq n) := by
          intro y hy
          have hy_η : y ∈ (F_can η).halfOpenSupport := by
            unfold RegularValueDist.halfOpenSupport
            rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact hy
          have hp1 : 0 < 1 - (F_can η).cdfFn y := sub_pos.mpr ((F_can η).cdfFn_lt_one hy_η.2)
          have hp2 : 0 < 1 - F.cdfFn y := sub_pos.mpr (F.cdfFn_lt_one hy.2)
          filter_upwards [hinv_lim.eventually (gt_mem_nhds (lt_min hp1 hp2))] with n hn
          obtain ⟨hn1, hn2⟩ := lt_min_iff.mp hn
          have hlt1 : y < x_seq n := by
            have hq := (F_can η).strictMonoOn_quantileFn (a := (F_can η).cdfFn y) (b := u_seq n)
              ⟨ProbabilityTheory.cdf_nonneg _ y, (F_can η).cdfFn_lt_one hy_η.2⟩
              ⟨(hu_Ioo01 n).1.le, (hu_Ioo01 n).2⟩ (by dsimp [u_seq]; linarith)
            rwa [(F_can η).quantileFn_cdfFn ⟨hy_η.1, hy_η.2.le⟩] at hq
          have hlt2 : y < z_seq n := by
            have hq := F.strictMonoOn_quantileFn (a := F.cdfFn y) (b := u_seq n)
              ⟨ProbabilityTheory.cdf_nonneg _ y, F.cdfFn_lt_one hy.2⟩
              ⟨(hu_Ioo01 n).1.le, (hu_Ioo01 n).2⟩ (by dsimp [u_seq]; linarith)
            rwa [F.quantileFn_cdfFn ⟨hy.1, hy.2.le⟩] at hq
          exact lt_min hlt1 hlt2
        by_cases htop : F.θMax = ⊤
        · rw [Metric.tendsto_atTop]
          intro ε hε
          let B := max x_m (1 / ε) + 1
          have hB_ho : B ∈ F.halfOpenSupport :=
            ⟨by dsimp [B]; linarith [hx_m_int.1, le_max_left x_m (1 / ε)],
              htop ▸ ENNReal.ofReal_lt_top⟩
          have hB_pos : 0 < B := (F.θMin_nonneg.trans_lt hx_m_int.1).trans
            (by dsimp [B]; linarith [le_max_left x_m (1 / ε)])
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_gt_both B hB_ho)
          refine ⟨N, fun n hn ↦ ?_⟩
          have hmn_gt := hN n hn
          have hmn_pos : 0 < min (x_seq n) (z_seq n) := hB_pos.trans hmn_gt
          have hle_max : min (x_seq n) (z_seq n) ≤ max (x_seq n) (z_seq n) :=
            (min_le_left _ _).trans (le_max_left _ _)
          have hdiff_nn : 0 ≤ 1 / min (x_seq n) (z_seq n) - 1 / max (x_seq n) (z_seq n) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hmn_pos hle_max)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn]
          have hinv_max_nn : 0 ≤ 1 / max (x_seq n) (z_seq n) :=
            one_div_nonneg.mpr (hmn_pos.le.trans hle_max)
          have h1B : 1 / B < ε := by
            rw [div_lt_iff₀ hB_pos]
            have hge : 1 / ε < B := by dsimp [B]; linarith [le_max_right x_m (1 / ε)]
            have hm := (div_lt_iff₀ hε).mp hge
            linarith
          linarith [one_div_lt_one_div_of_lt hB_pos hmn_gt]
        · let r := F.θMax.toReal
          have hr_eq : ENNReal.ofReal r = F.θMax := ENNReal.ofReal_toReal htop
          have hxm_pos : 0 < x_m := F.θMin_nonneg.trans_lt hx_m_int.1
          have hxm_lt_r : x_m < r := by
            have hlt_e : ENNReal.ofReal x_m < ENNReal.ofReal r := hr_eq ▸ hx_m_int.2
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hxm_pos.le).mp hlt_e
          have hr_pos : 0 < r := hxm_pos.trans hxm_lt_r
          have hmin_lim : Tendsto (fun n ↦ min (x_seq n) (z_seq n)) atTop (𝓝 r) := by
            rw [tendsto_order]
            refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun n ↦ ?_⟩
            · let y := (max x_m a + r) / 2
              have hy_lt_r : y < r := by
                have hm_lt : max x_m a < r := max_lt hxm_lt_r ha
                change (max x_m a + r) / 2 < r
                linarith
              have hy_ho : y ∈ F.halfOpenSupport := by
                refine ⟨by change F.θMin ≤ (max x_m a + r) / 2
                           linarith [hx_m_int.1, le_max_left x_m a, hxm_lt_r], ?_⟩
                rw [← hr_eq]
                exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hy_lt_r
              filter_upwards [hev_gt_both y hy_ho] with n hn
              have ha_lt_y : a < y := by
                have hm_lt : max x_m a < r := max_lt hxm_lt_r ha
                change a < (max x_m a + r) / 2
                linarith [le_max_right x_m a]
              exact ha_lt_y.trans hn
            · have hx_lt : x_seq n < r :=
                (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hr_eq ▸ (hx_seq_int n).2)
              exact ((min_le_left _ _).trans_lt hx_lt).trans hb
          have hmax_lim : Tendsto (fun n ↦ max (x_seq n) (z_seq n)) atTop (𝓝 r) := by
            rw [tendsto_order]
            refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun n ↦ ?_⟩
            · filter_upwards [hmin_lim.eventually (lt_mem_nhds ha)] with n hn
              exact hn.trans_le ((min_le_left _ _).trans (le_max_left _ _))
            · have hx_lt : x_seq n < r :=
                (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hr_eq ▸ (hx_seq_int n).2)
              have hz_lt : z_seq n < r :=
                (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hr_eq ▸ (hz_seq_int n).2)
              exact (max_lt hx_lt hz_lt).trans hb
          have h1 : Tendsto (fun n ↦ 1 / min (x_seq n) (z_seq n)) atTop (𝓝 (1 / r)) :=
            tendsto_const_nhds.div hmin_lim hr_pos.ne'
          have h2 : Tendsto (fun n ↦ 1 / max (x_seq n) (z_seq n)) atTop (𝓝 (1 / r)) :=
            tendsto_const_nhds.div hmax_lim hr_pos.ne'
          simpa using h1.sub h2
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa only [zero_mul] using hdiff_inv_lim.mul_const (2 * K * |η|))
      let xn := x_seq n
      let zn := z_seq n
      have hxn_int := hx_seq_int n
      have hzn_int := hz_seq_int n
      have hxn_pos : 0 < xn := F.θMin_nonneg.trans_lt hxn_int.1
      have hzn_pos : 0 < zn := F.θMin_nonneg.trans_lt hzn_int.1
      have hS_eq : (F_can η).survivalFn xn = F.survivalFn zn := by
        have hc1 := (F_can η).cdfFn_quantileFn ⟨(hu_Ioo01 n).1.le, (hu_Ioo01 n).2⟩
        have hc2 := F.cdfFn_quantileFn ⟨(hu_Ioo01 n).1.le, (hu_Ioo01 n).2⟩
        change 1 - (F_can η).cdfFn xn = 1 - F.cdfFn zn
        rw [hc1, hc2]
      have hsub_xz : [[xn, zn]] ⊆ F.interiorInterval :=
        F.convex_interiorInterval.ordConnected.uIcc_subset hxn_int hzn_int
      have hiv_haz : IntervalIntegrable (fun t ↦ F.f t / F.survivalFn t) volume xn zn :=
        ((F.f_continuousOn.div F.continuous_survivalFn.continuousOn
          fun t ht ↦ (F.survivalFn_pos ht.2).ne').mono hsub_xz).intervalIntegrable
      have hR_int_eq : R_η η xn = ∫ t in xn..zn, F.f t / F.survivalFn t := by
        have hd_log : ∀ t ∈ [[xn, zn]],
            HasDerivAt (fun w ↦ -Real.log (F.survivalFn w)) (F.f t / F.survivalFn t) t := by
          intro t ht
          have ht_int := hsub_xz ht
          have hS_pos := F.survivalFn_pos ht_int.2
          exact ((hasDerivAt_survivalFn F ht_int).log hS_pos.ne').neg.congr_deriv
            (by field_simp [hS_pos.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hiv_haz]
        dsimp only [R_η]
        rw [hS_eq, Real.log_div (F.survivalFn_pos hxn_int.2).ne'
          (F.survivalFn_pos hzn_int.2).ne']
        ring
      have hL_diff_eq : L_F zn - L_F xn = ∫ t in xn..zn, F.f t / (t * F.survivalFn t) := by
        dsimp only [L_F]
        have hiv1 : IntervalIntegrable (fun t ↦ F.f t / (t * F.survivalFn t)) volume x_m xn :=
          (hL_integrand_cont.mono
            (F.convex_interiorInterval.ordConnected.uIcc_subset
              hx_m_int hxn_int)).intervalIntegrable
        have hiv2 : IntervalIntegrable (fun t ↦ F.f t / (t * F.survivalFn t)) volume xn zn :=
          (hL_integrand_cont.mono hsub_xz).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2
        linarith
      have hcomb_eq : (L_F zn - L_F xn) - R_η η xn / xn =
          ∫ t in xn..zn, (1 / t - 1 / xn) * (F.f t / F.survivalFn t) := by
        have hiv1 : IntervalIntegrable (fun t ↦ F.f t / (t * F.survivalFn t)) volume xn zn :=
          (hL_integrand_cont.mono hsub_xz).intervalIntegrable
        have hiv2 := hiv_haz.div_const xn
        rw [hL_diff_eq, hR_int_eq, ← intervalIntegral.integral_div,
          ← intervalIntegral.integral_sub hiv1 hiv2]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have ht_pos : 0 < t := F.θMin_nonneg.trans_lt (hsub_xz ht).1
        field_simp [ht_pos.ne', hxn_pos.ne']
      rw [hcomb_eq]
      let mn := min xn zn
      let Mn := max xn zn
      have hmn_pos : 0 < mn := lt_min hxn_pos hzn_pos
      have hpt_uIcc : ∀ t ∈ [[xn, zn]],
          ‖(1 / t - 1 / xn) * (F.f t / F.survivalFn t)‖ ≤
            (1 / mn - 1 / Mn) * (F.f t / F.survivalFn t) := by
        intro t ht
        have ht_int := hsub_xz ht
        have hmn_le_t : mn ≤ t := ht.1
        have ht_le_Mn : t ≤ Mn := ht.2
        have hinv_t_lo : 1 / Mn ≤ 1 / t :=
          one_div_le_one_div_of_le (hmn_pos.trans_le hmn_le_t) ht_le_Mn
        have hinv_t_hi : 1 / t ≤ 1 / mn := one_div_le_one_div_of_le hmn_pos hmn_le_t
        have hinv_x_lo : 1 / Mn ≤ 1 / xn :=
          one_div_le_one_div_of_le hxn_pos (le_max_left xn zn)
        have hinv_x_hi : 1 / xn ≤ 1 / mn :=
          one_div_le_one_div_of_le hmn_pos (min_le_left xn zn)
        have habs_inv : |1 / t - 1 / xn| ≤ 1 / mn - 1 / Mn :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hhaz_pos : 0 < F.f t / F.survivalFn t :=
          div_pos (F.f_pos t ht_int.1 ht_int.2) (F.survivalFn_pos ht_int.2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hhaz_pos]
        exact mul_le_mul_of_nonneg_right habs_inv hhaz_pos.le
      have hR_le_xn : |R_η η xn| ≤ 2 * K * |η| := by
        have hS_pos := F.survivalFn_pos hxn_int.2
        have hd_le_K : |d xn| ≤ K := by
          dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
          exact (hD_bounds xn ⟨hxn_int.1.le, hxn_int.2.le⟩).2
        calc |R_η η xn| ≤ 2 * |η| * |d xn| := (hR_pt xn hxn_int).1
          _ ≤ 2 * |η| * K := mul_le_mul_of_nonneg_left hd_le_K (by positivity)
          _ = 2 * K * |η| := by ring
      have hdiff_inv_nn : 0 ≤ 1 / mn - 1 / Mn :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hmn_pos (min_le_max (a := xn) (b := zn)))
      rcases le_total xn zn with hxz | hzx
      · rw [intervalIntegral.integral_of_le hxz]
        have hi_on : IntegrableOn (fun t ↦ F.f t / F.survivalFn t) (Ioc xn zn) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hxz).mp hiv_haz
        have hle1 := norm_integral_le_of_norm_le (hi_on.const_mul (1 / mn - 1 / Mn)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hpt_uIcc t (uIcc_of_le hxz ▸ ⟨ht.1.le, ht.2⟩))
        have hR_pos : ∫ t in Ioc xn zn, F.f t / F.survivalFn t = R_η η xn := by
          rw [hR_int_eq, intervalIntegral.integral_of_le hxz]
        rw [integral_const_mul, hR_pos] at hle1
        exact hle1.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hR_le_xn) hdiff_inv_nn)
      · rw [intervalIntegral.integral_of_ge hzx, norm_neg]
        have hi_on : IntegrableOn (fun t ↦ F.f t / F.survivalFn t) (Ioc zn xn) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hzx).mp hiv_haz.symm
        have hle1 := norm_integral_le_of_norm_le (hi_on.const_mul (1 / mn - 1 / Mn)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hpt_uIcc t (uIcc_of_ge hzx ▸ ⟨ht.1.le, ht.2⟩))
        have hR_neg : ∫ t in Ioc zn xn, F.f t / F.survivalFn t = -R_η η xn := by
          rw [hR_int_eq, intervalIntegral.integral_of_ge hzx, neg_neg]
        rw [integral_const_mul, hR_neg] at hle1
        exact hle1.trans (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hR_le_xn) hdiff_inv_nn)
    -- Part C: `∫_{t > x_seq n} R_η η t / t^2 → 0`
    have hlim_partC : Tendsto
        (fun n ↦ ∫ t in {t : ℝ | x_seq n < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2)
        atTop (𝓝 0) := by
      let x0_base := x_seq 0
      let U0 := {t : ℝ | x0_base < t ∧ ENNReal.ofReal t < F.θMax}
      have hU0_meas : MeasurableSet U0 :=
        measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      have hU0_int := (hR_tail_int x0_base (hx_seq_int 0)).1
      have hrew_U0 : ∀ n,
          ∫ t in {t : ℝ | x_seq n < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2 =
            ∫ t in U0, (Ioi (x_seq n)).indicator (fun t ↦ R_η η t / t ^ 2) t := by
        intro n
        have hu_le : u_seq 0 ≤ u_seq n := by
          dsimp only [u_seq]
          have hge : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have hd : 1 / ((n : ℝ) + 3) ≤ 1 / ((0 : ℝ) + 3) := by
            simpa only [zero_add] using one_div_le_one_div_of_le (by norm_num) hge
          linarith
        have hx0_le_xn : x0_base ≤ x_seq n :=
          (F_can η).strictMonoOn_quantileFn.monotoneOn
            ⟨(hu_Ioo01 0).1.le, (hu_Ioo01 0).2⟩ ⟨(hu_Ioo01 n).1.le, (hu_Ioo01 n).2⟩ hu_le
        rw [setIntegral_indicator measurableSet_Ioi]
        have hinter : U0 ∩ Ioi (x_seq n) =
            {t : ℝ | x_seq n < t ∧ ENNReal.ofReal t < F.θMax} := by
          ext t; simp only [U0, mem_inter_iff, mem_ofPred_eq, mem_Ioi]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hx0_le_xn.trans_lt h.1, h.2⟩, h.1⟩⟩
        rw [hinter]
      simp_rw [hrew_U0]
      have hf_lim : ∀ᵐ t ∂volume.restrict U0,
          Tendsto (fun n ↦ (Ioi (x_seq n)).indicator (fun s ↦ R_η η s / s ^ 2) t)
            atTop (𝓝 0) := by
        filter_upwards [ae_restrict_mem hU0_meas] with t ht
        have ht_η : t ∈ (F_can η).interiorInterval := by
          unfold RegularValueDist.interiorInterval
          rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
          exact ⟨(hx_seq_int 0).1.trans ht.1, ht.2⟩
        have hp : 0 < 1 - (F_can η).cdfFn t := sub_pos.mpr ((F_can η).cdfFn_lt_one ht_η.2)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hinv_lim.eventually (gt_mem_nhds hp)] with n hn
        have hlt : t < x_seq n := by
          have hq := (F_can η).strictMonoOn_quantileFn (a := (F_can η).cdfFn t) (b := u_seq n)
            ⟨ProbabilityTheory.cdf_nonneg _ t, (F_can η).cdfFn_lt_one ht_η.2⟩
            ⟨(hu_Ioo01 n).1.le, (hu_Ioo01 n).2⟩ (by dsimp [u_seq]; linarith)
          rwa [(F_can η).quantileFn_cdfFn ⟨ht_η.1.le, ht_η.2.le⟩] at hq
        exact (indicator_of_notMem (not_lt.mpr hlt.le) _).symm
      simpa using tendsto_integral_of_dominated_convergence
        (fun t ↦ ‖R_η η t / t ^ 2‖)
        (fun _ ↦ hU0_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        hU0_int.norm
        (fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ t)
        hf_lim
    -- Combine Parts A, B, C to get `Δ (x_seq n) → 0`, hence `Δ x = 0`
    have hΔ_lim : Tendsto (fun n ↦ Δ (x_seq n)) atTop (𝓝 0) := by
      have hsum := (hlim_partA.add hlim_partB).add hlim_partC
      simp only [add_zero] at hsum
      refine hsum.congr fun n ↦ ?_
      have hcx : (F_can η).cdfFn (x_seq n) = u_seq n :=
        (F_can η).cdfFn_quantileFn ⟨(hu_Ioo01 n).1.le, (hu_Ioo01 n).2⟩
      dsimp only [Δ, J_η]
      rw [hcx]
      ring
    intro x hx
    have hconst_lim : Tendsto (fun n ↦ Δ (x_seq n)) atTop (𝓝 (Δ x)) :=
      tendsto_const_nhds.congr fun n ↦ hΔ_const x hx (x_seq n) (hx_seq_int n)
    have hzero : Δ x = 0 := tendsto_nhds_unique hconst_lim hΔ_lim
    dsimp only [Δ, Q₁, Q₂, k_η] at hzero
    linarith
  intro x hx
  exact ⟨(hR_pt x hx).1, (hR_pt x hx).2, (hR_tail_int x hx).1, (hR_tail_int x hx).2,
    hJ_deriv x hx, hshift_id x hx⟩

private theorem matchingIndex_type_inv_props (F : RegularValueDist) :
    let x_m := F.quantileFn (1 / 2)
    let L_F : ℝ → ℝ := fun x ↦ ∫ t in x_m..x, F.f t / (t * F.survivalFn t)
    let R_L : Set ℝ := L_F '' F.interiorInterval
    ∃ L_inv : ℝ → ℝ,
      IsOpen R_L ∧
      (∀ x ∈ F.interiorInterval, L_inv (L_F x) = x) ∧
      (∀ z ∈ R_L, L_inv z ∈ F.interiorInterval ∧ L_F (L_inv z) = z) ∧
      StrictMonoOn L_inv R_L ∧
      (∀ z ∈ R_L, ContinuousAt L_inv z ∧
        HasDerivAt L_inv (L_inv z * F.survivalFn (L_inv z) / F.f (L_inv z)) z) := by
  intro x_m L_F R_L
  classical
  have hx_m_int : x_m ∈ F.interiorInterval :=
    F.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hL_integrand_cont : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t))
      F.interiorInterval :=
    F.f_continuousOn.div (continuousOn_id.mul F.continuous_survivalFn.continuousOn) fun t ht ↦
      (mul_pos (F.θMin_nonneg.trans_lt ht.1) (F.survivalFn_pos ht.2)).ne'
  have hL_deriv : ∀ x ∈ F.interiorInterval,
      HasDerivAt L_F (F.f x / (x * F.survivalFn x)) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (hL_integrand_cont.mono
        (F.convex_interiorInterval.ordConnected.uIcc_subset hx_m_int hx)).intervalIntegrable
      (hL_integrand_cont.stronglyMeasurableAtFilter F.isOpen_interiorInterval x hx)
      (hL_integrand_cont.continuousAt (F.isOpen_interiorInterval.mem_nhds hx))
  have hL_cont : ContinuousOn L_F F.interiorInterval :=
    fun x hx ↦ (hL_deriv x hx).continuousAt.continuousWithinAt
  have hL_mono : StrictMonoOn L_F F.interiorInterval := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ F.interiorInterval := fun t ht ↦
      ⟨hx.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hy.2⟩
    have hiv1 : IntervalIntegrable (fun t ↦ F.f t / (t * F.survivalFn t)) volume x_m x :=
      (hL_integrand_cont.mono
        (F.convex_interiorInterval.ordConnected.uIcc_subset hx_m_int hx)).intervalIntegrable
    have hiv2 : IntervalIntegrable (fun t ↦ F.f t / (t * F.survivalFn t)) volume x y :=
      (hL_integrand_cont.mono (uIcc_of_le hxy.le ▸ hsub)).intervalIntegrable
    dsimp only [L_F]
    rw [← intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2]
    have hpos : 0 < ∫ t in x..y, F.f t / (t * F.survivalFn t) := by
      rw [intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
      have hlb : 0 < F.f ((x + y) / 2) := by
        have hmid : (x + y) / 2 ∈ F.interiorInterval :=
          hsub ⟨by linarith, by linarith⟩
        exact F.f_pos _ hmid.1 hmid.2
      obtain ⟨m_f, hm_f_pos, hm_f_le⟩ : ∃ m_f > 0, ∀ t ∈ Icc x y, m_f ≤ F.f t := by
        obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le)
          (F.f_continuousOn.mono hsub)
        exact ⟨F.f t₀, F.f_pos t₀ (hsub ht₀).1 (hsub ht₀).2, fun t ht ↦ ht₀_min ht⟩
      have hc_pos : 0 < m_f / (y * 1) :=
        div_pos hm_f_pos (mul_pos (F.θMin_nonneg.trans_lt hy.1) zero_lt_one)
      have hconst_pos : 0 < ∫ _ in Ioo x y, m_f / (y * 1) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_pos.mpr hxy).le, smul_eq_mul]
        exact mul_pos (sub_pos.mpr hxy) hc_pos
      refine hconst_pos.trans_le (setIntegral_mono_on
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hxy.le).mp hiv2)
        measurableSet_Ioo fun t ht ↦ ?_)
      have ht_int := hsub ⟨ht.1.le, ht.2.le⟩
      have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
      have hS_pos : 0 < F.survivalFn t := F.survivalFn_pos ht_int.2
      have hS_le1 : F.survivalFn t ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)
      have hf_nn : 0 ≤ F.f t := (F.f_pos t ht_int.1 ht_int.2).le
      exact div_le_div₀ hf_nn (hm_f_le t ⟨ht.1.le, ht.2.le⟩) (mul_pos ht_pos hS_pos)
        (mul_le_mul ht.2.le hS_le1 hS_pos.le (ht_pos.le.trans ht.2.le))
    linarith
  have hRL_open : IsOpen R_L := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp F.isOpen_interiorInterval x hx
    let a := x - ε / 2
    let b := x + ε / 2
    have hab : a < b := by dsimp [a, b]; linarith
    have hax : a < x := by dsimp [a]; linarith
    have hxb : x < b := by dsimp [b]; linarith
    have hsub_ab : Icc a b ⊆ F.interiorInterval := fun t ht ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [a] at ht; linarith [ht.1], by dsimp [b] at ht; linarith [ht.2]⟩)
    have himg : L_F '' Ioo a b = Ioo (L_F a) (L_F b) :=
      ContinuousOn.image_Ioo_of_strictMonoOn hab.le (hL_cont.mono hsub_ab) (hL_mono.mono hsub_ab)
    have hmem_Ioo : L_F x ∈ Ioo (L_F a) (L_F b) :=
      ⟨hL_mono (hsub_ab ⟨le_rfl, hab.le⟩) hx hax, hL_mono hx (hsub_ab ⟨hab.le, le_rfl⟩) hxb⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem_Ioo)
      (himg ▸ image_mono (Ioo_subset_Icc_self.trans hsub_ab))
  let L_inv : ℝ → ℝ := fun z ↦
    if h : ∃ y ∈ F.interiorInterval, L_F y = z then Classical.choose h else 0
  have hL_inv_right : ∀ z ∈ R_L, L_inv z ∈ F.interiorInterval ∧ L_F (L_inv z) = z := by
    intro z hz
    have hex : ∃ y ∈ F.interiorInterval, L_F y = z := by
      rcases hz with ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    dsimp only [L_inv]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hL_inv_left : ∀ x ∈ F.interiorInterval, L_inv (L_F x) = x := by
    intro x hx
    obtain ⟨hy, hLy⟩ := hL_inv_right (L_F x) ⟨x, hx, rfl⟩
    exact hL_mono.injOn hy hx hLy
  have hL_inv_mono : StrictMonoOn L_inv R_L := by
    intro z₁ hz₁ z₂ hz₂ hz
    obtain ⟨hy₁, hLy₁⟩ := hL_inv_right z₁ hz₁
    obtain ⟨hy₂, hLy₂⟩ := hL_inv_right z₂ hz₂
    by_contra hge
    have hle := hL_mono.monotoneOn hy₂ hy₁ (not_lt.mp hge)
    rw [hLy₁, hLy₂] at hle
    linarith
  have hL_inv_img : L_inv '' R_L = F.interiorInterval := by
    ext x
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ (hL_inv_right z hz).1,
      fun hx ↦ ⟨L_F x, ⟨x, hx, rfl⟩, hL_inv_left x hx⟩⟩
  refine ⟨L_inv, hRL_open, hL_inv_left, hL_inv_right, hL_inv_mono, fun z hz ↦ ?_⟩
  obtain ⟨hy, hLy⟩ := hL_inv_right z hz
  have hcont_z : ContinuousAt L_inv z :=
    hL_inv_mono.continuousAt_of_image_mem_nhds (hRL_open.mem_nhds hz)
      (hL_inv_img ▸ F.isOpen_interiorInterval.mem_nhds hy)
  have hd_pos : 0 < F.f (L_inv z) / (L_inv z * F.survivalFn (L_inv z)) :=
    div_pos (F.f_pos _ hy.1 hy.2) (mul_pos (F.θMin_nonneg.trans_lt hy.1) (F.survivalFn_pos hy.2))
  have hd_inv := HasDerivAt.of_local_left_inverse hcont_z (hL_deriv (L_inv z) hy) hd_pos.ne'
    (eventually_of_mem (hRL_open.mem_nhds hz) fun w hw ↦ (hL_inv_right w hw).2)
  exact ⟨hcont_z, hd_inv.congr_deriv (inv_div _ _)⟩

private theorem asymDisaster_type_formula (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let x_m := F.quantileFn (1 / 2)
    let L_F : ℝ → ℝ := fun x ↦ ∫ t in x_m..x, F.f t / (t * F.survivalFn t)
    let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
    let J_η : ℝ → ℝ → ℝ := fun η x ↦
      R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
    let x₀_η : ℝ → ℝ := fun η ↦
      (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
    let y_η : ℝ → ℝ → ℝ := fun η x ↦
      F.quantileFn (limitRankMatch (F_can η).quantileFn F.quantileFn ((F_can η).cdfFn x))
    let b_η : ℝ → ℝ → ℝ := fun η x ↦
      ∫ t in x₀_η η..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t)
    asymPeaceProb expTech (F_can 0) F = peaceProb expTech F ∧
      ∀ η ∈ Ioo (-ηBar) ηBar,
        x₀_η η ∈ F.halfOpenSupport ∧
          (F_can η).cdfFn (x₀_η η) =
            lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn ∧
          (∀ x ∈ F.interiorInterval,
            (x₀_η η < x ↔
              lowerMatchingLimit F.quantileFn < ((L_F x + J_η η x : ℝ) : EReal))) ∧
          (∀ x ∈ {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
            y_η η x ∈ F.interiorInterval ∧
              L_F (y_η η x) = L_F x + J_η η x ∧
              0 ≤ b_η η x) ∧
          1 - asymPeaceProb expTech (F_can η) F =
            ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
              (y_η η x * F.survivalFn (y_η η x)) * (F_can η).f x * Real.exp (-b_η η x) := by
  intro x_m L_F R_η J_η x₀_η y_η b_η
  obtain ⟨hL_deriv_eq, _, _, _, hshift_props⟩ := type_matchingIndex_and_shift_identity F δ
    hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  obtain ⟨L_inv, _, hL_inv_left, _, _, hL_inv_reg⟩ := matchingIndex_type_inv_props F
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  -- `asymPeaceProb expTech (F_can 0) F = peaceProb expTech F`
  have hq0_eq : asymPeaceProb expTech (F_can 0) F = peaceProb expTech F := by
    have hQ0 : (F_can 0).quantileFn = F.quantileFn := by
      unfold RegularValueDist.quantileFn; rw [hF_can_zero_μ]
    have htail0 := (hF_can 0 h0_mem).2.2.2.2.1
    have hconv0 : HasConvergentMatchingShift (F_can 0).quantileFn F.quantileFn :=
      ((lemmaLimitMatching (F_can 0) F).2.2.2.1 htail0.1).mpr htail0
    have hL2_0 := ((lemmaLimitMatching (F_can 0) F).2.2.2.2.1 hconv0).2 expTech
    have hk0 : matchingShift (F_can 0).quantileFn F.quantileFn = 0 :=
      (hL2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hQ0 ▸ eqOn_refl _ _)).1
    obtain ⟨_, _, _, _, hneut⟩ := comparableUpperTails_transfer_and_neutrality hF_can_zero_μ.symm
      htail0
    have hadm0 : IsAdmissibleShift F.quantileFn F.quantileFn 0 := by
      have hconvF : HasConvergentMatchingShift F.quantileFn F.quantileFn := hQ0 ▸ hconv0
      have hc0_lim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) ∧
          (∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1) ∧
          Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
        refine ⟨by simpa using tendsto_const_nhds.sub h0, fun n ↦ ?_,
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub h0,
            Eventually.of_forall fun n ↦ ?_⟩⟩
        · have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hd)).mpr hd],
            by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
        · have hd : (0 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          exact sub_lt_self 1 (div_pos zero_lt_one hd)
      have hkF : matchingShift F.quantileFn F.quantileFn = 0 := hQ0 ▸ hk0
      rw [← hkF]
      exact ((lemmaLimitMatching F F).1 _ _ hc0_lim.2.1 hc0_lim.1
        (((lemmaLimitMatching F F).2.2.2.2.1 hconvF).1.comp hc0_lim.2.2)).1
    have hdisF := lemmaDisasterFormula F F 0 hadm0 expTech expTech
    have hconvF : HasConvergentMatchingShift F.quantileFn F.quantileFn := hQ0 ▸ hconv0
    have hkF : matchingShift F.quantileFn F.quantileFn = 0 := hQ0 ▸ hk0
    have haF : shiftedPeaceProb expTech F F 0 = asymPeaceProb expTech F F :=
      hdisF.2.2.2.1 hconvF hkF.symm
    have hsF : shiftedPeaceProb expTech F F 0 = peaceProb expTech F :=
      (hdisF.2.2.2.2 (eqOn_refl _ _) rfl).1
    exact (hneut expTech).2.2.1.symm.trans (haF.symm.trans hsF)
  refine ⟨hq0_eq, fun η hη ↦ ?_⟩
  let G₁ := F_can η
  have hmin_eq : G₁.θMin = F.θMin := (hF_can η hη).2.1
  have hmax_eq : G₁.θMax = F.θMax := (hF_can η hη).2.2.1
  have hint_eq : G₁.interiorInterval = F.interiorInterval := by
    unfold RegularValueDist.interiorInterval; rw [hmin_eq, hmax_eq]
  have hsupp_eq : G₁.supportInterval = F.supportInterval := by
    unfold RegularValueDist.supportInterval; rw [hmin_eq, hmax_eq]
  have htail_η := (hF_can η hη).2.2.2.2.1
  have hconv_η : HasConvergentMatchingShift G₁.quantileFn F.quantileFn :=
    ((lemmaLimitMatching G₁ F).2.2.2.1 htail_η.1).mpr htail_η
  have hL2 := ((lemmaLimitMatching G₁ F).2.2.2.2.1 hconv_η).2 expTech
  let u₀ := lowestEscalatingRank₁ G₁.quantileFn F.quantileFn
  let v₀ := lowestEscalatingRank₂ G₁.quantileFn F.quantileFn
  let v := limitRankMatch G₁.quantileFn F.quantileFn
  let b₁ := asymLimitExposure₁ G₁.quantileFn F.quantileFn
  let κ := matchingShift G₁.quantileFn F.quantileFn
  have hu₀_Ico : u₀ ∈ Ico (0 : ℝ) 1 := hL2.1
  have hv₀_Ico : v₀ ∈ Ico (0 : ℝ) 1 := hL2.2.1
  have hu₀_iff := hL2.2.2.2.1
  have hv_props := hL2.2.2.2.2.1
  -- `x₀_η η ∈ F.halfOpenSupport` and `G₁.cdfFn (x₀_η η) = u₀`
  have hx₀_ho_and_cdf : x₀_η η ∈ F.halfOpenSupport ∧ G₁.cdfFn (x₀_η η) = u₀ := by
    change G₁.quantileFn u₀ ∈ F.halfOpenSupport ∧ G₁.cdfFn (G₁.quantileFn u₀) = u₀
    rcases hu₀_Ico.1.eq_or_lt with hu₀_zero | hu₀_pos
    · rw [← hu₀_zero, G₁.quantileFn_zero]
      exact ⟨⟨hmin_eq.ge, hmin_eq ▸ F.θMin_lt_θMax⟩, G₁.cdfFn_of_le_θMin le_rfl⟩
    · have hmem := G₁.quantileFn_mem_interiorInterval ⟨hu₀_pos, hu₀_Ico.2⟩
      rw [hint_eq] at hmem
      exact ⟨⟨hmem.1.le, hmem.2⟩, G₁.cdfFn_quantileFn hu₀_Ico⟩
  obtain ⟨hx₀_ho, hx₀_cdf⟩ := hx₀_ho_and_cdf
  -- Active escalating interval equivalence
  have hx₀_lt_iff : ∀ x ∈ F.interiorInterval,
      x₀_η η < x ↔ lowerMatchingLimit F.quantileFn < ((L_F x + J_η η x : ℝ) : EReal) := by
    intro x hx
    have hx_G₁ : x ∈ G₁.interiorInterval := hint_eq.symm ▸ hx
    have hu_x : G₁.cdfFn x ∈ Ioo (0 : ℝ) 1 := (hasDerivAt_matchingIndex_cdfFn G₁ hx_G₁).1
    have hx₀_supp : x₀_η η ∈ G₁.supportInterval := hsupp_eq.symm ▸ ⟨hx₀_ho.1, hx₀_ho.2.le⟩
    have hx_supp : x ∈ G₁.supportInterval := ⟨hx_G₁.1.le, hx_G₁.2.le⟩
    have hlt_u : x₀_η η < x ↔ u₀ < G₁.cdfFn x := by
      rw [← hx₀_cdf]
      exact (G₁.strictMonoOn_cdfFn.lt_iff_lt hx₀_supp hx_supp).symm
    have hmem_u : u₀ < G₁.cdfFn x ↔ G₁.cdfFn x ∈ Ioo u₀ 1 :=
      ⟨fun h ↦ ⟨h, hu_x.2⟩, fun h ↦ h.1⟩
    rw [hlt_u, hmem_u, ← hu₀_iff (G₁.cdfFn x) hu_x, (hshift_props η hη x hx).2.2.2.2.2]
  let U_η := {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}
  have hU_sub : U_η ⊆ F.interiorInterval := fun x hx ↦ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
  have hU_meas : MeasurableSet U_η :=
    measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hy_props : ∀ x ∈ U_η, y_η η x ∈ F.interiorInterval ∧ L_F (y_η η x) = L_F x + J_η η x := by
    intro x hx
    have hx_int := hU_sub hx
    have hx_G₁ : x ∈ G₁.interiorInterval := hint_eq.symm ▸ hx_int
    have hu_x : G₁.cdfFn x ∈ Ioo (0 : ℝ) 1 := (hasDerivAt_matchingIndex_cdfFn G₁ hx_G₁).1
    have hx₀_supp : x₀_η η ∈ G₁.supportInterval := hsupp_eq.symm ▸ ⟨hx₀_ho.1, hx₀_ho.2.le⟩
    have hx_supp : x ∈ G₁.supportInterval := ⟨hx_G₁.1.le, hx_G₁.2.le⟩
    have hu_gt : u₀ < G₁.cdfFn x := by
      rw [← hx₀_cdf]
      exact G₁.strictMonoOn_cdfFn hx₀_supp hx_supp hx.1
    obtain ⟨hv_mem, hv_eq, _⟩ := hv_props (G₁.cdfFn x) ⟨hu_gt, hu_x.2⟩
    have hv_Ioo01 : v (G₁.cdfFn x) ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hv_mem.1, hv_mem.2⟩
    have hy_int : y_η η x ∈ F.interiorInterval := F.quantileFn_mem_interiorInterval hv_Ioo01
    have hcdf_y : F.cdfFn (y_η η x) = v (G₁.cdfFn x) :=
      F.cdfFn_quantileFn ⟨hv_Ioo01.1.le, hv_Ioo01.2⟩
    have hLy : L_F (y_η η x) = L_F x + J_η η x := by
      have h1 : matchingIndex F.quantileFn (F.cdfFn (y_η η x)) = L_F (y_η η x) :=
        (hL_deriv_eq (y_η η x) hy_int).2
      rw [← h1, hcdf_y, hv_eq]
      exact (hshift_props η hη x hx_int).2.2.2.2.2
    exact ⟨hy_int, hLy⟩
  have hy_eq_inv : ∀ x ∈ U_η, y_η η x = L_inv (L_F x + J_η η x) := by
    intro x hx
    obtain ⟨hy_int, hLy⟩ := hy_props x hx
    rw [← hLy, hL_inv_left (y_η η x) hy_int]
  have hy_cont_U : ContinuousOn (y_η η) U_η := by
    refine ContinuousOn.congr ?_ hy_eq_inv
    intro x hx
    obtain ⟨hy_int, hLy⟩ := hy_props x hx
    have hz_mem : L_F x + J_η η x ∈ L_F '' F.interiorInterval := ⟨y_η η x, hy_int, hLy⟩
    have hsum_cont : ContinuousAt (fun z ↦ L_F z + J_η η z) x :=
      ((hL_deriv_eq x (hU_sub hx)).1.add (hshift_props η hη x (hU_sub hx)).2.2.2.2.1).continuousAt
    exact (ContinuousAt.comp (f := fun z ↦ L_F z + J_η η z)
      (hL_inv_reg _ hz_mem).1 hsum_cont).continuousWithinAt
  have hy_mono_U : MonotoneOn (y_η η) U_η := by
    intro x₁ hx₁ x₂ hx₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hsum_deriv : ∀ z ∈ F.interiorInterval,
          HasDerivAt (fun w ↦ L_F w + J_η η w) (G₁.f z / (z * G₁.survivalFn z)) z := fun z hz ↦
        ((hL_deriv_eq z hz).1.add (hshift_props η hη z hz).2.2.2.2.1).congr_deriv (by
          have hne : z ≠ 0 := (F.θMin_nonneg.trans_lt hz.1).ne'
          field_simp [hne]; ring)
      have hsum_mono : StrictMonoOn (fun w ↦ L_F w + J_η η w) F.interiorInterval := by
        refine strictMonoOn_of_deriv_pos F.convex_interiorInterval
          (fun z hz ↦ (hsum_deriv z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
        rw [F.isOpen_interiorInterval.interior_eq] at hz
        rw [(hsum_deriv z hz).deriv]
        have hz_G₁ : z ∈ G₁.interiorInterval := hint_eq.symm ▸ hz
        exact div_pos (G₁.f_pos z hz_G₁.1 hz_G₁.2)
          (mul_pos (F.θMin_nonneg.trans_lt hz.1) (G₁.survivalFn_pos hz_G₁.2))
      have h1 := hy_props x₁ hx₁
      have h2 := hy_props x₂ hx₂
      have hlt_sum := hsum_mono (hU_sub hx₁) (hU_sub hx₂) hlt
      dsimp only at hlt_sum
      rw [← h1.2, ← h2.2] at hlt_sum
      have hmono_L := (type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK
        hδ_bdd hD_cont hD_bounds hF_can).2.2.1
      by_contra hgt
      exact not_lt_of_ge (hmono_L.monotoneOn h2.1 h1.1 (not_le.mp hgt).le) hlt_sum
  -- Relate `b₁ (G₁.cdfFn x)` to `b_η η x` for `x ∈ U_η`
  have hb_eq : ∀ x ∈ U_η, b₁ (G₁.cdfFn x) = b_η η x ∧ 0 ≤ b_η η x := by
    intro x hx
    have hx_int := hU_sub hx
    have hx_G₁ : x ∈ G₁.interiorInterval := hint_eq.symm ▸ hx_int
    have hu_x : G₁.cdfFn x ∈ Ioo (0 : ℝ) 1 := (hasDerivAt_matchingIndex_cdfFn G₁ hx_G₁).1
    have hx₀_supp : x₀_η η ∈ G₁.supportInterval := hsupp_eq.symm ▸ ⟨hx₀_ho.1, hx₀_ho.2.le⟩
    have hx_supp : x ∈ G₁.supportInterval := ⟨hx_G₁.1.le, hx_G₁.2.le⟩
    have hu_gt : u₀ < G₁.cdfFn x := by
      rw [← hx₀_cdf]; exact G₁.strictMonoOn_cdfFn hx₀_supp hx_supp hx.1
    let φ_b : ℝ → ℝ := (Ioo (x₀_η η) x).piecewise
      (fun t ↦ y_η η t / G₁.survivalFn t) (fun _ ↦ 0)
    have hsub_Ioo : Ioo (x₀_η η) x ⊆ U_η := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
    have hφ_b_meas : Measurable φ_b := by
      refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_Ioo
      exact (hy_cont_U.mono hsub_Ioo).div
        (G₁.continuous_survivalFn.continuousOn.mono fun _ _ ↦ trivial) fun t ht ↦
        (G₁.survivalFn_pos (hmax_eq ▸ (hU_sub (hsub_Ioo ht)).2)).ne'
    let M_b := y_η η x / G₁.survivalFn x
    have hSx_pos : 0 < G₁.survivalFn x := G₁.survivalFn_pos hx_G₁.2
    have hyx_nn : 0 ≤ y_η η x := F.θMin_nonneg.trans (hy_props x hx).1.1.le
    have hφ_b_int : Integrable φ_b G₁.μ := by
      refine Integrable.of_bound hφ_b_meas.aestronglyMeasurable M_b ?_
      filter_upwards with t
      by_cases ht : t ∈ Ioo (x₀_η η) x
      · simp only [φ_b, piecewise_eq_of_mem _ _ _ ht]
        have ht_U := hsub_Ioo ht
        have ht_G₁ : t ∈ G₁.interiorInterval := hint_eq.symm ▸ hU_sub ht_U
        have hSt_pos : 0 < G₁.survivalFn t := G₁.survivalFn_pos ht_G₁.2
        have hSt_ge : G₁.survivalFn x ≤ G₁.survivalFn t :=
          sub_le_sub_left ((cdf G₁.μ).mono ht.2.le) 1
        have hyt_nn : 0 ≤ y_η η t := F.θMin_nonneg.trans (hy_props t ht_U).1.1.le
        have hyt_le : y_η η t ≤ y_η η x := hy_mono_U ht_U hx ht.2.le
        rw [Real.norm_of_nonneg (div_nonneg hyt_nn hSt_pos.le)]
        exact div_le_div₀ hyx_nn hyt_le hSx_pos hSt_ge
      · simp only [φ_b, piecewise_eq_of_notMem _ _ _ ht, norm_zero]
        exact div_nonneg hyx_nn hSx_pos.le
    have htype_b : ∫ t, φ_b t ∂G₁.μ = b_η η x := by
      rw [G₁.integral_eq_integral_f φ_b]
      have hsub_G₁ : Ioo (x₀_η η) x ⊆ G₁.interiorInterval :=
        hsub_Ioo.trans (hU_sub.trans hint_eq.symm.subset)
      have hfun : EqOn (fun t ↦ φ_b t * G₁.f t)
          ((Ioo (x₀_η η) x).indicator (fun t ↦ y_η η t * (G₁.f t / G₁.survivalFn t)))
          G₁.interiorInterval := by
        intro t _
        by_cases ht : t ∈ Ioo (x₀_η η) x
        · simp only [φ_b, piecewise_eq_of_mem _ _ _ ht, indicator_of_mem ht]; ring
        · simp [φ_b, piecewise_eq_of_notMem _ _ _ ht, indicator_of_notMem ht]
      rw [setIntegral_congr_fun G₁.isOpen_interiorInterval.measurableSet hfun,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_G₁]
      dsimp only [b_η]
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    have hquant_b : ∫ t, φ_b t ∂G₁.μ = b₁ (G₁.cdfFn x) := by
      rw [integral_eq_integral_quantile G₁.measure_compl_Ici_θMin hφ_b_int,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hfun_u : EqOn (fun s ↦ φ_b (quantile G₁.μ s))
          ((Ioo u₀ (G₁.cdfFn x)).indicator
            (fun s ↦ F.quantileFn (v s) / (1 - s))) (Ioo (0 : ℝ) 1) := by
        intro s hs
        change φ_b (G₁.quantileFn s) = _
        have hq_int := G₁.quantileFn_mem_interiorInterval hs
        have hq_supp : G₁.quantileFn s ∈ G₁.supportInterval := ⟨hq_int.1.le, hq_int.2.le⟩
        have hcdf_q : G₁.cdfFn (G₁.quantileFn s) = s := G₁.cdfFn_quantileFn ⟨hs.1.le, hs.2⟩
        have hmem_iff : G₁.quantileFn s ∈ Ioo (x₀_η η) x ↔ s ∈ Ioo u₀ (G₁.cdfFn x) := by
          simp only [mem_Ioo]
          rw [← hx₀_cdf, ← G₁.strictMonoOn_cdfFn.lt_iff_lt hx₀_supp hq_supp,
            ← G₁.strictMonoOn_cdfFn.lt_iff_lt hq_supp hx_supp, hcdf_q]
        by_cases hs_mem : s ∈ Ioo u₀ (G₁.cdfFn x)
        · have hq_mem := hmem_iff.mpr hs_mem
          simp only [φ_b, piecewise_eq_of_mem _ _ _ hq_mem, indicator_of_mem hs_mem]
          have hS_q : G₁.survivalFn (G₁.quantileFn s) = 1 - s := by
            change 1 - G₁.cdfFn (G₁.quantileFn s) = 1 - s; rw [hcdf_q]
          dsimp only [y_η]
          rw [hcdf_q, hS_q]
        · have hq_nmem : G₁.quantileFn s ∉ Ioo (x₀_η η) x := mt hmem_iff.mp hs_mem
          simp [φ_b, piecewise_eq_of_notMem _ _ _ hq_nmem, indicator_of_notMem hs_mem]
      rw [setIntegral_congr_fun measurableSet_Ioo hfun_u, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo hu₀_Ico.1 hu_x.2.le)]
      dsimp only [b₁, asymLimitExposure₁, shiftedExposure₁]
      change _ = if G₁.cdfFn x ≤ u₀ then 0 else ∫ s in u₀..G₁.cdfFn x, F.quantileFn (v s) / (1 - s)
      rw [if_neg (not_le.mpr hu_gt), intervalIntegral.integral_of_le hu_gt.le,
        integral_Ioc_eq_integral_Ioo]
    have hb_nn : 0 ≤ b_η η x := by
      rw [← htype_b]
      refine integral_nonneg fun t ↦ ?_
      by_cases ht : t ∈ Ioo (x₀_η η) x
      · simp only [φ_b, piecewise_eq_of_mem _ _ _ ht]
        have ht_U := hsub_Ioo ht
        have ht_G₁ : t ∈ G₁.interiorInterval := hint_eq.symm ▸ hU_sub ht_U
        exact div_nonneg (F.θMin_nonneg.trans (hy_props t ht_U).1.1.le)
          (G₁.survivalFn_pos ht_G₁.2).le
      · simp [φ_b, piecewise_eq_of_notMem _ _ _ ht]
    exact ⟨hquant_b.symm.trans htype_b, hb_nn⟩
  -- Disaster integral change of variables via `G₁.integral_eq_integral_f` & quantile pushforward
  have hadm_η : IsAdmissibleShift G₁.quantileFn F.quantileFn κ := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    have hc_mem : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hd)).mpr hd],
        by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
    have hc_lim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    have hc_lt : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
    exact ((lemmaLimitMatching G₁ F).1 _ _ hc_mem hc_lim
      (((lemmaLimitMatching G₁ F).2.2.2.2.1 hconv_η).1.comp hc_lt)).1
  have hdis_u : 1 - asymPeaceProb expTech G₁ F =
      ∫ u in u₀..1, (1 - v u) * F.quantileFn (v u) * Real.exp (-b₁ u) := by
    have hd := lemmaDisasterFormula G₁ F κ hadm_η expTech expTech
    rw [← hd.2.2.2.1 hconv_η rfl]
    exact hd.2.1
  let φ_I : ℝ → ℝ := U_η.piecewise
    (fun x ↦ (y_η η x * F.survivalFn (y_η η x)) * Real.exp (-b_η η x)) (fun _ ↦ 0)
  have hb_cont_U : ContinuousOn (b_η η) U_η := by
    have hb₁_cont : ContinuousOn b₁ (Ioo u₀ 1) :=
      fun u hu ↦ (hL2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).1.continuousAt.continuousWithinAt
    refine ContinuousOn.congr ?_ (fun x hx ↦ (hb_eq x hx).1.symm)
    refine hb₁_cont.comp (G₁.continuous_cdfFn.continuousOn.mono fun _ _ ↦ trivial) fun x hx ↦ ?_
    have hx_G₁ : x ∈ G₁.interiorInterval := hint_eq.symm ▸ hU_sub hx
    have hu_x := (hasDerivAt_matchingIndex_cdfFn G₁ hx_G₁).1
    have hx₀_supp : x₀_η η ∈ G₁.supportInterval := hsupp_eq.symm ▸ ⟨hx₀_ho.1, hx₀_ho.2.le⟩
    have hx_supp : x ∈ G₁.supportInterval := ⟨hx_G₁.1.le, hx_G₁.2.le⟩
    exact ⟨hx₀_cdf ▸ G₁.strictMonoOn_cdfFn hx₀_supp hx_supp hx.1, hu_x.2⟩
  have hφ_I_meas : Measurable φ_I := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hU_meas
    exact (hy_cont_U.mul (F.continuous_survivalFn.comp_continuousOn hy_cont_U))
      |>.mul (Real.continuous_exp.comp_continuousOn hb_cont_U.neg)
  have hφ_I_int : Integrable φ_I G₁.μ := by
    refine Integrable.of_bound hφ_I_meas.aestronglyMeasurable F.mean ?_
    filter_upwards with x
    by_cases hx : x ∈ U_η
    · simp only [φ_I, piecewise_eq_of_mem _ _ _ hx]
      have hy_int := (hy_props x hx).1
      have hw_nn : 0 ≤ y_η η x * F.survivalFn (y_η η x) :=
        mul_nonneg (F.θMin_nonneg.trans hy_int.1.le) (F.survivalFn_pos hy_int.2).le
      have hw_le : y_η η x * F.survivalFn (y_η η x) ≤ F.mean :=
        hmean_le (y_η η x) ⟨hy_int.1.le, hy_int.2⟩
      have hexp_le1 : Real.exp (-b_η η x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb_eq x hx).2)
      rw [Real.norm_of_nonneg (mul_nonneg hw_nn (Real.exp_pos _).le)]
      exact (mul_le_mul hw_le hexp_le1 (Real.exp_pos _).le F.mean_nonneg).trans_eq (mul_one _)
    · simp only [φ_I, piecewise_eq_of_notMem _ _ _ hx, norm_zero]
      exact F.mean_nonneg
  have htype_I : ∫ x, φ_I x ∂G₁.μ =
      ∫ x in U_η, (y_η η x * F.survivalFn (y_η η x)) * G₁.f x * Real.exp (-b_η η x) := by
    rw [G₁.integral_eq_integral_f φ_I]
    have hsub_G₁ : U_η ⊆ G₁.interiorInterval := hU_sub.trans hint_eq.symm.subset
    have hfun : EqOn (fun x ↦ φ_I x * G₁.f x)
        (U_η.indicator (fun x ↦ (y_η η x * F.survivalFn (y_η η x)) * G₁.f x *
          Real.exp (-b_η η x))) G₁.interiorInterval := by
      intro x _
      by_cases hx : x ∈ U_η
      · simp only [φ_I, piecewise_eq_of_mem _ _ _ hx, indicator_of_mem hx]; ring
      · simp [φ_I, piecewise_eq_of_notMem _ _ _ hx, indicator_of_notMem hx]
    rw [setIntegral_congr_fun G₁.isOpen_interiorInterval.measurableSet hfun,
      setIntegral_indicator hU_meas, inter_eq_right.mpr hsub_G₁]
  have hquant_I : ∫ x, φ_I x ∂G₁.μ =
      ∫ u in u₀..1, (1 - v u) * F.quantileFn (v u) * Real.exp (-b₁ u) := by
    rw [integral_eq_integral_quantile G₁.measure_compl_Ici_θMin hφ_I_int,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hfun_u : EqOn (fun s ↦ φ_I (quantile G₁.μ s))
        ((Ioo u₀ 1).indicator (fun s ↦ (1 - v s) * F.quantileFn (v s) * Real.exp (-b₁ s)))
        (Ioo (0 : ℝ) 1) := by
      intro s hs
      change φ_I (G₁.quantileFn s) = _
      have hq_int := G₁.quantileFn_mem_interiorInterval hs
      have hq_supp : G₁.quantileFn s ∈ G₁.supportInterval := ⟨hq_int.1.le, hq_int.2.le⟩
      have hx₀_supp : x₀_η η ∈ G₁.supportInterval := hsupp_eq.symm ▸ ⟨hx₀_ho.1, hx₀_ho.2.le⟩
      have hcdf_q : G₁.cdfFn (G₁.quantileFn s) = s := G₁.cdfFn_quantileFn ⟨hs.1.le, hs.2⟩
      have hmem_iff : G₁.quantileFn s ∈ U_η ↔ s ∈ Ioo u₀ 1 := by
        simp only [U_η, mem_ofPred_eq, mem_Ioo]
        rw [← hx₀_cdf, ← G₁.strictMonoOn_cdfFn.lt_iff_lt hx₀_supp hq_supp, hcdf_q]
        exact ⟨fun h ↦ ⟨h.1, hs.2⟩, fun h ↦ ⟨h.1, hmax_eq ▸ hq_int.2⟩⟩
      by_cases hs_mem : s ∈ Ioo u₀ 1
      · have hq_mem := hmem_iff.mpr hs_mem
        simp only [φ_I, piecewise_eq_of_mem _ _ _ hq_mem, indicator_of_mem hs_mem,
          ← (hb_eq _ hq_mem).1]
        obtain ⟨hv_mem, _, _⟩ := hv_props s hs_mem
        have hv01 : v s ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hv_mem.1, hv_mem.2⟩
        have hS_v : F.survivalFn (F.quantileFn (v s)) = 1 - v s := by
          change 1 - F.cdfFn (F.quantileFn (v s)) = 1 - v s
          rw [F.cdfFn_quantileFn ⟨hv01.1.le, hv01.2⟩]
        dsimp only [y_η]
        rw [hcdf_q, hS_v]; ring
      · have hq_nmem : G₁.quantileFn s ∉ U_η := mt hmem_iff.mp hs_mem
        simp [φ_I, piecewise_eq_of_notMem _ _ _ hq_nmem, indicator_of_notMem hs_mem]
    rw [setIntegral_congr_fun measurableSet_Ioo hfun_u, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left hu₀_Ico.1),
      intervalIntegral.integral_of_le hu₀_Ico.2.le, integral_Ioc_eq_integral_Ioo]
  exact ⟨hx₀_ho, hx₀_cdf, hx₀_lt_iff,
    fun x hx ↦ ⟨(hy_props x hx).1, (hy_props x hx).2, (hb_eq x hx).2⟩,
    hdis_u.trans (hquant_I.symm.trans htype_I)⟩

private theorem lowerCutoff_asymptotics (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ directionCdfShift F δ x / (x ^ 2 * F.survivalFn x))
        F.interiorInterval volume)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let D := directionCdfShift F δ
    let x₀_η : ℝ → ℝ := fun η ↦
      (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
    let S_0 : ℝ := if 0 < F.θMin then -∫ t in F.interiorInterval, D t / (t ^ 2 * F.survivalFn t)
      else 0
    let kink_η : ℝ → ℝ := fun η ↦ if 0 < F.θMin then F.θMin ^ 2 * max (-η * S_0) 0 else 0
    let g0_dis : ℝ → ℝ := fun x ↦
      x * F.survivalFn x * F.f x * Real.exp (-plannedExposure F x)
    Tendsto x₀_η (𝓝 0) (𝓝 F.θMin) ∧
      Tendsto (fun η ↦ F.cdfFn (x₀_η η)) (𝓝 0) (𝓝 0) ∧
      (∀ η ∈ Ioo (-ηBar) ηBar, F.cdfFn (x₀_η η) ≤ 4 * K * |η|) ∧
      Tendsto (fun η ↦ ((∫ x in F.θMin..x₀_η η, g0_dis x) - kink_η η) / |η|) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun η ↦ (plannedExposure (F_can η) (x₀_η η) - kink_η η) / |η|) (𝓝[≠] 0) (𝓝 0) := by
  intro D x₀_η S_0 kink_η g0_dis
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨_, hβ_mono, hβ_nn, hβ_cont⟩ := plannedExposure_props F
  obtain ⟨_, hint2_F, _, _, _, _⟩ := peaceProb_and_tail_type_formulas F
  obtain ⟨hL_deriv_eq, _, hL_mono, hL_tendsto_min, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  obtain ⟨_, hdis_props⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  let x_m := F.quantileFn (1 / 2)
  have hx_m_int : x_m ∈ F.interiorInterval :=
    F.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  let L_F : ℝ → ℝ := fun x ↦ ∫ t in x_m..x, F.f t / (t * F.survivalFn t)
  let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
  let J_η : ℝ → ℝ → ℝ := fun η x ↦
    R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
  let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
  -- Whenever `F.θMin < x₀_η η`, `lowerMatchingLimit F.quantileFn` is finite (`≠ ⊥`, `≠ ⊤`)
  have hlim_ne_top : lowerMatchingLimit F.quantileFn ≠ ⊤ := by
    unfold lowerMatchingLimit
    simp
  have hx₀_pos_imp_bot : ∀ η ∈ Ioo (-ηBar) ηBar, F.θMin < x₀_η η →
      lowerMatchingLimit F.quantileFn ≠ ⊥ := by
    intro η hη hgt
    obtain ⟨hx₀_ho, _, hx₀_iff, _, _⟩ := hdis_props η hη
    let z := (F.θMin + x₀_η η) / 2
    have hz_int : z ∈ F.interiorInterval :=
      ⟨by dsimp [z]; linarith,
        (ENNReal.ofReal_le_ofReal (by dsimp [z]; linarith)).trans_lt hx₀_ho.2⟩
    have hz_lt : z < x₀_η η := by dsimp [z]; linarith
    have hnot := mt (hx₀_iff z hz_int).mpr (not_lt.mpr hz_lt.le)
    have hle : ((L_F z + J_η η z : ℝ) : EReal) ≤ lowerMatchingLimit F.quantileFn := not_lt.mp hnot
    intro hbot
    rw [hbot] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  -- When `lowerMatchingLimit F.quantileFn ≠ ⊥`, establish cutoff equation & `L_F` sandwich
  have hfinite_cutoff : lowerMatchingLimit F.quantileFn ≠ ⊥ →
      let ℓ₀ := (lowerMatchingLimit F.quantileFn).toReal
      Tendsto L_F (𝓝[>] F.θMin) (𝓝 ℓ₀) ∧
        (∀ y ∈ F.interiorInterval, F.cdfFn y / y ≤ L_F y - ℓ₀ ∧
          (0 < F.θMin → L_F y - ℓ₀ ≤ F.cdfFn y / (F.θMin * F.survivalFn y))) ∧
        (∀ η ∈ Ioo (-ηBar) ηBar, F.θMin < x₀_η η →
          L_F (x₀_η η) - ℓ₀ = -J_η η (x₀_η η)) := by
    intro hne_bot ℓ₀
    have hcoe_ℓ₀ : (ℓ₀ : EReal) = lowerMatchingLimit F.quantileFn :=
      EReal.coe_toReal hlim_ne_top hne_bot
    have hL_lim_real : Tendsto L_F (𝓝[>] F.θMin) (𝓝 ℓ₀) := by
      have h1 : Tendsto (fun x ↦ (L_F x : EReal)) (𝓝[>] F.θMin) (𝓝 (ℓ₀ : EReal)) := by
        rwa [hcoe_ℓ₀]
      exact EReal.tendsto_coe.mp h1
    have hL_sand : ∀ y ∈ F.interiorInterval, F.cdfFn y / y ≤ L_F y - ℓ₀ ∧
        (0 < F.θMin → L_F y - ℓ₀ ≤ F.cdfFn y / (F.θMin * F.survivalFn y)) := by
      intro y hy
      have hy_pos : 0 < y := F.θMin_nonneg.trans_lt hy.1
      have hL_integrand_cont : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t))
          F.interiorInterval :=
        F.f_continuousOn.div (continuousOn_id.mul F.continuous_survivalFn.continuousOn) fun t ht ↦
          (mul_pos (F.θMin_nonneg.trans_lt ht.1) (F.survivalFn_pos ht.2)).ne'
      have hdiff_zy : ∀ z ∈ Ioo F.θMin y,
          L_F y - L_F z = ∫ t in Ioo z y, F.f t / (t * F.survivalFn t) ∧
            F.cdfFn y - F.cdfFn z = ∫ t in Ioo z y, F.f t := by
        intro z hz
        have hz_int : z ∈ F.interiorInterval :=
          ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hy.2⟩
        have hiv1 := (hL_integrand_cont.mono
          (F.convex_interiorInterval.ordConnected.uIcc_subset
            hx_m_int hz_int)).intervalIntegrable (μ := volume)
        have hiv2 := (hL_integrand_cont.mono
          (F.convex_interiorInterval.ordConnected.uIcc_subset
            hz_int hy)).intervalIntegrable (μ := volume)
        have hadd := intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2
        have hL_sub : L_F y - L_F z = ∫ t in Ioo z y, F.f t / (t * F.survivalFn t) := by
          dsimp only [L_F]
          rw [← hadd, add_sub_cancel_left, intervalIntegral.integral_of_le hz.2.le,
            integral_Ioc_eq_integral_Ioo]
        have hcdf_y := F.cdfFn_eq_integral ⟨hy.1.le, hy.2.le⟩
        have hcdf_z := F.cdfFn_eq_integral ⟨hz_int.1.le, hz_int.2.le⟩
        have hf_iv1 : IntervalIntegrable F.f volume F.θMin z :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hz_int.1.le).mpr
            (F.integrableOn_f.mono_set fun t ht ↦
              ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hz_int.2⟩)
        have hf_iv2 : IntervalIntegrable F.f volume z y :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hz.2.le).mpr
            (F.integrableOn_f.mono_set fun t ht ↦
              ⟨hz.1.trans ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hy.2⟩)
        have hcdf_sub : F.cdfFn y - F.cdfFn z = ∫ t in Ioo z y, F.f t := by
          rw [hcdf_y, hcdf_z, ← intervalIntegral.integral_add_adjacent_intervals hf_iv1 hf_iv2,
            add_sub_cancel_left, intervalIntegral.integral_of_le hz.2.le,
            integral_Ioc_eq_integral_Ioo]
        exact ⟨hL_sub, hcdf_sub⟩
      have hcdf_z_lim : Tendsto F.cdfFn (𝓝[>] F.θMin) (𝓝 0) := by
        have hc : Tendsto F.cdfFn (𝓝[>] F.θMin) (𝓝 (F.cdfFn F.θMin)) :=
          F.continuous_cdfFn.continuousWithinAt
        rwa [F.cdfFn_of_le_θMin le_rfl] at hc
      have hlo_lim : Tendsto (fun z ↦ (F.cdfFn y - F.cdfFn z) / y) (𝓝[>] F.θMin)
          (𝓝 (F.cdfFn y / y)) := by
        simpa using (tendsto_const_nhds.sub hcdf_z_lim).div_const y
      have hhi_lim : Tendsto (fun z ↦ L_F y - L_F z) (𝓝[>] F.θMin) (𝓝 (L_F y - ℓ₀)) :=
        tendsto_const_nhds.sub hL_lim_real
      have hlo : F.cdfFn y / y ≤ L_F y - ℓ₀ := by
        refine le_of_tendsto_of_tendsto hlo_lim hhi_lim ?_
        filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
        obtain ⟨hL_zy, hcdf_zy⟩ := hdiff_zy z hz
        rw [hcdf_zy, hL_zy, ← integral_div]
        have hsub_zy : Ioo z y ⊆ F.interiorInterval := fun t ht ↦
          ⟨hz.1.trans ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hy.2⟩
        have hint_L : IntegrableOn (fun t ↦ F.f t / (t * F.survivalFn t)) (Ioo z y) volume :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hz.2.le).mp
            (hL_integrand_cont.mono (uIcc_of_le hz.2.le ▸ fun t ht ↦
              ⟨hz.1.trans_le ht.1,
                (ENNReal.ofReal_le_ofReal ht.2).trans_lt hy.2⟩)).intervalIntegrable
        refine setIntegral_mono_on ((F.integrableOn_f.mono_set hsub_zy).div_const y)
          hint_L measurableSet_Ioo fun t ht ↦ ?_
        have ht_int := hsub_zy ht
        have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
        have hS_pos : 0 < F.survivalFn t := F.survivalFn_pos ht_int.2
        have hS_le1 : F.survivalFn t ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)
        exact div_le_div_of_nonneg_left (F.f_pos t ht_int.1 ht_int.2).le (mul_pos ht_pos hS_pos)
          ((mul_le_mul ht.2.le hS_le1 hS_pos.le hy_pos.le).trans_eq (mul_one y))
      refine ⟨hlo, fun hθ_pos ↦ ?_⟩
      have hSy_pos : 0 < F.survivalFn y := F.survivalFn_pos hy.2
      have hub_lim : Tendsto (fun z ↦ (F.cdfFn y - F.cdfFn z) / (F.θMin * F.survivalFn y))
          (𝓝[>] F.θMin) (𝓝 (F.cdfFn y / (F.θMin * F.survivalFn y))) := by
        simpa using (tendsto_const_nhds.sub hcdf_z_lim).div_const _
      refine le_of_tendsto_of_tendsto hhi_lim hub_lim ?_
      filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
      obtain ⟨hL_zy, hcdf_zy⟩ := hdiff_zy z hz
      rw [hcdf_zy, hL_zy, ← integral_div]
      have hsub_zy : Ioo z y ⊆ F.interiorInterval := fun t ht ↦
        ⟨hz.1.trans ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hy.2⟩
      have hint_L : IntegrableOn (fun t ↦ F.f t / (t * F.survivalFn t)) (Ioo z y) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hz.2.le).mp
          (hL_integrand_cont.mono (uIcc_of_le hz.2.le ▸ fun t ht ↦
            ⟨hz.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hy.2⟩)).intervalIntegrable
      refine setIntegral_mono_on hint_L
        ((F.integrableOn_f.mono_set hsub_zy).div_const _) measurableSet_Ioo fun t ht ↦ ?_
      have ht_int := hsub_zy ht
      have hSt_ge : F.survivalFn y ≤ F.survivalFn t :=
        sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
      exact div_le_div_of_nonneg_left (F.f_pos t ht_int.1 ht_int.2).le (mul_pos hθ_pos hSy_pos)
        (mul_le_mul ht_int.1.le hSt_ge hSy_pos.le (hθ_pos.le.trans ht_int.1.le))
    refine ⟨hL_lim_real, hL_sand, fun η hη hgt ↦ ?_⟩
    obtain ⟨hx₀_ho, _, hx₀_iff, _, _⟩ := hdis_props η hη
    have hx₀_int : x₀_η η ∈ F.interiorInterval := ⟨hgt, hx₀_ho.2⟩
    have hsum_cont : ContinuousAt (fun z ↦ L_F z + J_η η z) (x₀_η η) :=
      ((hL_deriv_eq _ hx₀_int).1.add (hshift_props η hη _ hx₀_int).2.2.2.2.1).continuousAt
    have hle_ℓ₀ : L_F (x₀_η η) + J_η η (x₀_η η) ≤ ℓ₀ := by
      refine le_of_tendsto (hsum_cont.mono_left (nhdsWithin_le_nhds (s := Iio (x₀_η η)))) ?_
      filter_upwards [Ioo_mem_nhdsLT hgt] with z hz
      have hz_int : z ∈ F.interiorInterval :=
        ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hx₀_int.2⟩
      have hnot := mt (hx₀_iff z hz_int).mpr (not_lt.mpr hz.2.le)
      rw [← hcoe_ℓ₀, EReal.coe_lt_coe_iff] at hnot
      exact not_lt.mp hnot
    have hge_ℓ₀ : ℓ₀ ≤ L_F (x₀_η η) + J_η η (x₀_η η) := by
      obtain ⟨x₁, hx₁_int, hx₁_gt⟩ := exists_gt_mem_interiorInterval F hx₀_ho
      refine ge_of_tendsto (hsum_cont.mono_left (nhdsWithin_le_nhds (s := Ioi (x₀_η η)))) ?_
      filter_upwards [Ioo_mem_nhdsGT hx₁_gt] with z hz
      have hz_int : z ∈ F.interiorInterval :=
        ⟨hx₀_int.1.trans hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hx₁_int.2⟩
      have hlt_e := (hx₀_iff z hz_int).mp hz.1
      rw [← hcoe_ℓ₀, EReal.coe_lt_coe_iff] at hlt_e
      exact hlt_e.le
    linarith
  -- Uniform `O(|η|)` bound on `F.cdfFn (x₀_η η)`, hence `F.cdfFn (x₀_η η) → 0`
  have hcdf_le_4K : ∀ η ∈ Ioo (-ηBar) ηBar, F.cdfFn (x₀_η η) ≤ 4 * K * |η| := by
    intro η hη
    obtain ⟨hx₀_ho, _, _, _, _⟩ := hdis_props η hη
    rcases hx₀_ho.1.eq_or_lt with heq | hgt
    · have heq' : x₀_η η = F.θMin := heq.symm
      rw [heq', F.cdfFn_of_le_θMin le_rfl]; positivity
    · have hne_bot := hx₀_pos_imp_bot η hη hgt
      obtain ⟨_, hL_sand, hcut_eq⟩ := hfinite_cutoff hne_bot
      have hx₀_int : x₀_η η ∈ F.interiorInterval := ⟨hgt, hx₀_ho.2⟩
      have hx₀_pos : 0 < x₀_η η := F.θMin_nonneg.trans_lt hgt
      have hlo := (div_le_iff₀ hx₀_pos).mp (hL_sand (x₀_η η) hx₀_int).1
      rw [hcut_eq η hη hgt] at hlo
      calc F.cdfFn (x₀_η η)
          ≤ (L_F (x₀_η η) - (lowerMatchingLimit F.quantileFn).toReal) * x₀_η η := by
            have h := (div_le_iff₀ hx₀_pos).mp (hL_sand (x₀_η η) hx₀_int).1
            exact h
        _ = -(x₀_η η * J_η η (x₀_η η)) := by rw [hcut_eq η hη hgt]; ring
        _ ≤ |x₀_η η * J_η η (x₀_η η)| := neg_le_abs _
        _ ≤ 4 * K * |η| := (hshift_props η hη (x₀_η η) hx₀_int).2.2.2.1
  have hcdf_tendsto : Tendsto (fun η ↦ F.cdfFn (x₀_η η)) (𝓝 0) (𝓝 0) := by
    have hrhs : Tendsto (fun η : ℝ ↦ 4 * K * |η|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul (4 * K)
    refine squeeze_zero' (Eventually.of_forall fun η ↦ ProbabilityTheory.cdf_nonneg F.μ _) ?_ hrhs
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos] with η hη
    exact hcdf_le_4K η hη
  have hx₀_tendsto : Tendsto x₀_η (𝓝 0) (𝓝 F.θMin) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r := min (F.θMin + ε / 2) x_m
    have hr_gt : F.θMin < r := lt_min (by linarith) hx_m_int.1
    have hr_le_xm : r ≤ x_m := min_le_right _ _
    have hr_int : r ∈ F.interiorInterval :=
      ⟨hr_gt, (ENNReal.ofReal_le_ofReal hr_le_xm).trans_lt hx_m_int.2⟩
    have hcdf_r_pos : 0 < F.cdfFn r := (hasDerivAt_matchingIndex_cdfFn F hr_int).1.1
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos,
      hcdf_tendsto.eventually (gt_mem_nhds hcdf_r_pos)] with η hη hcdf_lt
    obtain ⟨hx₀_ho, _, _, _, _⟩ := hdis_props η hη
    have hx₀_lt_r : x₀_η η < r := by
      by_contra hge
      have hle_cdf := F.strictMonoOn_cdfFn.monotoneOn ⟨hr_int.1.le, hr_int.2.le⟩
        ⟨hx₀_ho.1, hx₀_ho.2.le⟩ (not_lt.mp hge)
      linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx₀_ho.1)]
    have hr_eps : r - F.θMin ≤ ε / 2 := by
      have h : r ≤ F.θMin + ε / 2 := min_le_left _ _
      linarith
    linarith
  -- Sandwich inequalities on `∫_{θMin}^{x₀_η} g0_dis` and `plannedExposure (F_can η) (x₀_η η)`
  have hg0_sand : ∀ η ∈ Ioo (-ηBar) ηBar,
      F.θMin * F.survivalFn (x₀_η η) * Real.exp (-plannedExposure F (x₀_η η)) *
          F.cdfFn (x₀_η η) ≤ ∫ x in F.θMin..x₀_η η, g0_dis x ∧
        ∫ x in F.θMin..x₀_η η, g0_dis x ≤ x₀_η η * F.cdfFn (x₀_η η) := by
    intro η hη
    obtain ⟨hx₀_ho, _, _, _, _⟩ := hdis_props η hη
    have hsub_lo : Ioo F.θMin (x₀_η η) ⊆ F.interiorInterval := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx₀_ho.2⟩
    have hcdf_int : F.cdfFn (x₀_η η) = ∫ t in Ioo F.θMin (x₀_η η), F.f t := by
      rw [F.cdfFn_eq_integral ⟨hx₀_ho.1, hx₀_ho.2.le⟩,
        intervalIntegral.integral_of_le hx₀_ho.1, integral_Ioc_eq_integral_Ioo]
    rw [intervalIntegral.integral_of_le hx₀_ho.1, integral_Ioc_eq_integral_Ioo, hcdf_int,
      ← integral_const_mul, ← integral_const_mul]
    refine ⟨setIntegral_mono_on ((F.integrableOn_f.mono_set hsub_lo).const_mul _)
      (hint2_F.mono_set hsub_lo) measurableSet_Ioo fun t ht ↦ ?_,
      setIntegral_mono_on (hint2_F.mono_set hsub_lo)
        ((F.integrableOn_f.mono_set hsub_lo).const_mul _) measurableSet_Ioo fun t ht ↦ ?_⟩
    · have ht_int := hsub_lo ht
      have hf_nn := (F.f_pos t ht_int.1 ht_int.2).le
      have hSt_ge : F.survivalFn (x₀_η η) ≤ F.survivalFn t :=
        sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
      have hexp_ge : Real.exp (-plannedExposure F (x₀_η η)) ≤ Real.exp (-plannedExposure F t) :=
        Real.exp_le_exp.mpr (neg_le_neg (hβ_mono ⟨ht_int.1.le, ht_int.2⟩ hx₀_ho ht.2.le))
      have hc1 : F.θMin * F.survivalFn (x₀_η η) ≤ t * F.survivalFn t :=
        mul_le_mul ht.1.le hSt_ge (F.survivalFn_pos hx₀_ho.2).le (F.θMin_nonneg.trans ht.1.le)
      have hc2 : F.θMin * F.survivalFn (x₀_η η) * Real.exp (-plannedExposure F (x₀_η η)) ≤
          t * F.survivalFn t * Real.exp (-plannedExposure F t) :=
        mul_le_mul hc1 hexp_ge (Real.exp_pos _).le
          (mul_nonneg (F.θMin_nonneg.trans ht.1.le) (F.survivalFn_pos ht_int.2).le)
      calc F.θMin * F.survivalFn (x₀_η η) * Real.exp (-plannedExposure F (x₀_η η)) * F.f t
          ≤ (t * F.survivalFn t * Real.exp (-plannedExposure F t)) * F.f t :=
            mul_le_mul_of_nonneg_right hc2 hf_nn
        _ = g0_dis t := by dsimp [g0_dis]; ring
    · have ht_int := hsub_lo ht
      have hf_nn := (F.f_pos t ht_int.1 ht_int.2).le
      have hS_le1 : F.survivalFn t ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)
      have hexp_le1 : Real.exp (-plannedExposure F t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn t ⟨ht_int.1.le, ht_int.2⟩))
      have hc1 : t * F.survivalFn t ≤ x₀_η η * 1 :=
        mul_le_mul ht.2.le hS_le1 (F.survivalFn_pos ht_int.2).le
          (F.θMin_nonneg.trans hx₀_ho.1)
      have hc2 : t * F.survivalFn t * Real.exp (-plannedExposure F t) ≤ x₀_η η :=
        (mul_le_mul hc1 hexp_le1 (Real.exp_pos _).le
          (mul_nonneg (F.θMin_nonneg.trans hx₀_ho.1) zero_le_one)).trans_eq (by ring)
      calc g0_dis t
          = (t * F.survivalFn t * Real.exp (-plannedExposure F t)) * F.f t := by
            dsimp [g0_dis]; ring
        _ ≤ x₀_η η * F.f t := mul_le_mul_of_nonneg_right hc2 hf_nn
  have hβ_sand : ∀ η ∈ Ioo (-ηBar) ηBar,
      F.survivalFn (x₀_η η) - |η| * K > 0 →
        (F.θMin * (1 - |η| * K) / (1 + |η| * K)) * F.cdfFn (x₀_η η) ≤
            plannedExposure (F_can η) (x₀_η η) ∧
          plannedExposure (F_can η) (x₀_η η) ≤
            (x₀_η η * (1 + |η| * K) / (F.survivalFn (x₀_η η) - |η| * K)) * F.cdfFn (x₀_η η) := by
    intro η hη hden_pos
    obtain ⟨hx₀_ho, _, _, _, _⟩ := hdis_props η hη
    have hsub_lo : Ioo F.θMin (x₀_η η) ⊆ F.interiorInterval := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx₀_ho.2⟩
    have hK1 : 0 < K + 1 := by linarith
    have hηK : |η| * K ≤ 1 / 4 := by
      have habs : |η| < 1 / (4 * (K + 1)) := (abs_lt.mpr hη).trans_le hηBar_leK
      calc |η| * K ≤ (1 / (4 * (K + 1))) * (K + 1) :=
            mul_le_mul habs.le (by linarith) hK (by positivity)
        _ = 1 / 4 := by field_simp [hK1.ne']
    have h1_sub_nn : 0 ≤ 1 - |η| * K := by linarith
    have h1_add_pos : 0 < 1 + |η| * K := by positivity
    have hcdf_int : F.cdfFn (x₀_η η) = ∫ t in Ioo F.θMin (x₀_η η), F.f t := by
      rw [F.cdfFn_eq_integral ⟨hx₀_ho.1, hx₀_ho.2.le⟩,
        intervalIntegral.integral_of_le hx₀_ho.1, integral_Ioc_eq_integral_Ioo]
    have hx₀_G₁ : x₀_η η ∈ (F_can η).halfOpenSupport := by
      unfold RegularValueDist.halfOpenSupport
      rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact hx₀_ho
    have hiv_η : IntegrableOn (fun t ↦ t * (F_can η).hazardRate t)
        (Ioo F.θMin (x₀_η η)) volume := by
      have hiv := intervalIntegrable_mul_hazardRate (F_can η) hx₀_G₁
      rwa [(hF_can η hη).2.1, intervalIntegrable_iff_integrableOn_Ioo_of_le hx₀_ho.1] at hiv
    unfold plannedExposure
    rw [(hF_can η hη).2.1, intervalIntegral.integral_of_le hx₀_ho.1, integral_Ioc_eq_integral_Ioo,
      hcdf_int, ← integral_const_mul, ← integral_const_mul]
    refine ⟨setIntegral_mono_on ((F.integrableOn_f.mono_set hsub_lo).const_mul _)
      hiv_η measurableSet_Ioo fun t ht ↦ ?_,
      setIntegral_mono_on hiv_η
        ((F.integrableOn_f.mono_set hsub_lo).const_mul _) measurableSet_Ioo fun t ht ↦ ?_⟩
    · have ht_int := hsub_lo ht
      have hf_pos := F.f_pos t ht_int.1 ht_int.2
      have hfc := (hF_can η hη).2.2.2.1
      have hsc := ((hF_can η hη).2.2.2.2.2 t ⟨ht_int.1.le, ht_int.2.le⟩).2
      have hfη_ge : (1 - |η| * K) * F.f t ≤ (F_can η).f t := by
        have habs : |η * δ t| ≤ (|η| * K) * F.f t := by
          rw [abs_mul]
          calc |η| * |δ t| ≤ |η| * (K * F.f t) :=
                mul_le_mul_of_nonneg_left (hδ_bdd t ht_int) (abs_nonneg _)
            _ = (|η| * K) * F.f t := by ring
        rw [hfc]; linarith [(abs_le.mp habs).1]
      have hSη_pos : 0 < (F_can η).survivalFn t := by
        linarith [(hf_surv_bounds η hη t ht_int).2.2.1, F.survivalFn_pos ht_int.2]
      have hSη_le : (F_can η).survivalFn t ≤ 1 + |η| * K := by
        have hS_le1 : F.survivalFn t ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)
        have hD_le_K : |D t| ≤ K :=
          ((hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2.trans
            (mul_le_mul_of_nonneg_left hS_le1 hK)).trans_eq (mul_one K)
        have habs : |η * D t| ≤ |η| * K := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hD_le_K (abs_nonneg _)
        rw [hsc]; linarith [(abs_le.mp habs).1]
      dsimp only [RegularValueDist.hazardRate]
      calc (F.θMin * (1 - |η| * K) / (1 + |η| * K)) * F.f t
          = F.θMin * (((1 - |η| * K) * F.f t) / (1 + |η| * K)) := by ring
        _ ≤ t * ((F_can η).f t / (F_can η).survivalFn t) := by
            refine mul_le_mul ht.1.le ?_ (div_nonneg (mul_nonneg h1_sub_nn hf_pos.le) h1_add_pos.le)
              (F.θMin_nonneg.trans ht.1.le)
            exact div_le_div₀ (mul_nonneg h1_sub_nn hf_pos.le |>.trans hfη_ge) hfη_ge hSη_pos hSη_le
    · have ht_int := hsub_lo ht
      have hf_pos := F.f_pos t ht_int.1 ht_int.2
      have hfc := (hF_can η hη).2.2.2.1
      have hsc := ((hF_can η hη).2.2.2.2.2 t ⟨ht_int.1.le, ht_int.2.le⟩).2
      have hfη_le : (F_can η).f t ≤ (1 + |η| * K) * F.f t := by
        have habs : |η * δ t| ≤ (|η| * K) * F.f t := by
          rw [abs_mul]
          calc |η| * |δ t| ≤ |η| * (K * F.f t) :=
                mul_le_mul_of_nonneg_left (hδ_bdd t ht_int) (abs_nonneg _)
            _ = (|η| * K) * F.f t := by ring
        rw [hfc]; linarith [(abs_le.mp habs).2]
      have hfη_nn : 0 ≤ (F_can η).f t := by linarith [(hf_surv_bounds η hη t ht_int).1]
      have hSη_ge : F.survivalFn (x₀_η η) - |η| * K ≤ (F_can η).survivalFn t := by
        have hSt_ge : F.survivalFn (x₀_η η) ≤ F.survivalFn t :=
          sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
        have hS_le1 : F.survivalFn t ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)
        have hD_le_K : |D t| ≤ K :=
          ((hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2.trans
            (mul_le_mul_of_nonneg_left hS_le1 hK)).trans_eq (mul_one K)
        have habs : |η * D t| ≤ |η| * K := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hD_le_K (abs_nonneg _)
        rw [hsc]; linarith [(abs_le.mp habs).2]
      dsimp only [RegularValueDist.hazardRate]
      calc t * ((F_can η).f t / (F_can η).survivalFn t)
          ≤ x₀_η η * (((1 + |η| * K) * F.f t) / (F.survivalFn (x₀_η η) - |η| * K)) := by
            refine mul_le_mul ht.2.le ?_
              (div_nonneg hfη_nn (hden_pos.trans_le hSη_ge).le)
              (F.θMin_nonneg.trans hx₀_ho.1)
            exact div_le_div₀ (by positivity) hfη_le hden_pos hSη_ge
        _ = (x₀_η η * (1 + |η| * K) / (F.survivalFn (x₀_η η) - |η| * K)) * F.f t := by ring
  have hS_x₀_lim : Tendsto (fun η ↦ F.survivalFn (x₀_η η)) (𝓝 0) (𝓝 1) := by
    have hS_min : F.survivalFn F.θMin = 1 := by
      change 1 - F.cdfFn F.θMin = 1; rw [F.cdfFn_of_le_θMin le_rfl, sub_zero]
    rw [← hS_min]
    exact (F.continuous_survivalFn.tendsto F.θMin).comp hx₀_tendsto
  have hexp_x₀_lim : Tendsto (fun η ↦ Real.exp (-plannedExposure F (x₀_η η))) (𝓝 0) (𝓝 1) := by
    have h0 : plannedExposure F F.θMin = 0 := intervalIntegral.integral_same
    have hnhds_ho : Tendsto x₀_η (𝓝 0) (𝓝[F.halfOpenSupport] F.θMin) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx₀_tendsto, by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos] with η hη
        exact (hdis_props η hη).1⟩
    have hβ_lim0 : Tendsto (fun η ↦ plannedExposure F (x₀_η η)) (𝓝 0)
        (𝓝 (plannedExposure F F.θMin)) :=
      (hβ_cont F.θMin ⟨le_rfl, F.θMin_lt_θMax⟩).tendsto.comp hnhds_ho
    rw [h0] at hβ_lim0
    have hneg : Tendsto (fun η ↦ -plannedExposure F (x₀_η η)) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using hβ_lim0.neg
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
  -- Split into `F.θMin = 0` vs `0 < F.θMin`
  refine ⟨hx₀_tendsto, hcdf_tendsto, hcdf_le_4K, ?_⟩
  rcases F.θMin_nonneg.eq_or_lt with hθ0 | hθ_pos
  · -- Case `F.θMin = 0`: `kink_η = 0` and both integrals are `O(x₀_η η * |η|) = o(|η|)`
    have hθ0' : F.θMin = 0 := hθ0.symm
    have hkink0 : ∀ η, kink_η η = 0 := fun η ↦ by simp [kink_η, hθ0']
    simp_rw [hkink0, sub_zero]
    have hx₀_zero : Tendsto x₀_η (𝓝[≠] 0) (𝓝 0) := by
      have hx₀_0 : Tendsto x₀_η (𝓝 0) (𝓝 0) := by simpa only [hθ0'] using hx₀_tendsto
      exact hx₀_0.mono_left nhdsWithin_le_nhds
    have hg0_lim : Tendsto (fun η ↦ (∫ x in F.θMin..x₀_η η, g0_dis x) / |η|) (𝓝[≠] 0) (𝓝 0) := by
      have hub : Tendsto (fun η ↦ x₀_η η * (4 * K)) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [ zero_mul] using hx₀_zero.mul_const (4 * K)
      refine squeeze_zero' ?_ ?_ hub
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)]
          with η hη
        have hlo := (hg0_sand η hη).1
        have hlo0 : 0 ≤ ∫ x in F.θMin..x₀_η η, g0_dis x := by
          simpa only [hθ0', zero_mul] using hlo
        exact div_nonneg hlo0 (abs_nonneg η)
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)] with η hη_ne hη
        have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
        have hhi := (hg0_sand η hη).2
        have hx₀_nn : 0 ≤ x₀_η η := hθ0 ▸ (hdis_props η hη).1.1
        calc (∫ x in F.θMin..x₀_η η, g0_dis x) / |η|
            ≤ (x₀_η η * (4 * K * |η|)) / |η| :=
              div_le_div_of_nonneg_right (hhi.trans (mul_le_mul_of_nonneg_left
                (hcdf_le_4K η hη) hx₀_nn)) habs_pos.le
          _ = x₀_η η * (4 * K) := by field_simp [habs_pos.ne']
    have hβ_lim0 : Tendsto (fun η ↦ plannedExposure (F_can η) (x₀_η η) / |η|)
        (𝓝[≠] 0) (𝓝 0) := by
      have hden_lim : Tendsto (fun η ↦ F.survivalFn (x₀_η η) - |η| * K) (𝓝 0) (𝓝 1) := by
        have h1 : Tendsto (fun η : ℝ ↦ |η| * K) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const K
        simpa using hS_x₀_lim.sub h1
      have hub : Tendsto
          (fun η ↦ (x₀_η η * (1 + |η| * K) / (F.survivalFn (x₀_η η) - |η| * K)) * (4 * K))
          (𝓝[≠] 0) (𝓝 0) := by
        have hnum : Tendsto (fun η ↦ x₀_η η * (1 + |η| * K)) (𝓝[≠] 0) (𝓝 0) := by
          have hc : Tendsto (fun η : ℝ ↦ 1 + |η| * K) (𝓝[≠] 0) (𝓝 1) := by
            simpa using tendsto_const_nhds.add
              (((continuous_abs.tendsto (0 : ℝ)).mul_const K).mono_left nhdsWithin_le_nhds)
          simpa using hx₀_zero.mul hc
        simpa using (hnum.div (hden_lim.mono_left nhdsWithin_le_nhds) one_ne_zero).mul_const (4 * K)
      refine squeeze_zero' ?_ ?_ hub
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos),
          nhdsWithin_le_nhds (hden_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))]
          with η hη hden
        have hlo := (hβ_sand η hη (by linarith)).1
        have hlo0 : 0 ≤ plannedExposure (F_can η) (x₀_η η) := by
          simpa only [hθ0', zero_mul, zero_div] using hlo
        exact div_nonneg hlo0 (abs_nonneg η)
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos),
          nhdsWithin_le_nhds (hden_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))]
          with η hη_ne hη hden
        have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
        have hden_pos : 0 < F.survivalFn (x₀_η η) - |η| * K := by linarith
        have hhi := (hβ_sand η hη hden_pos).2
        have hx₀_nn : 0 ≤ x₀_η η := hθ0 ▸ (hdis_props η hη).1.1
        have hcoeff_nn : 0 ≤ x₀_η η * (1 + |η| * K) / (F.survivalFn (x₀_η η) - |η| * K) :=
          div_nonneg (mul_nonneg hx₀_nn (by positivity)) hden_pos.le
        calc plannedExposure (F_can η) (x₀_η η) / |η|
            ≤ ((x₀_η η * (1 + |η| * K) / (F.survivalFn (x₀_η η) - |η| * K)) *
                (4 * K * |η|)) / |η| :=
              div_le_div_of_nonneg_right
                (hhi.trans (mul_le_mul_of_nonneg_left (hcdf_le_4K η hη) hcoeff_nn)) habs_pos.le
          _ = (x₀_η η * (1 + |η| * K) / (F.survivalFn (x₀_η η) - |η| * K)) * (4 * K) := by
              field_simp [habs_pos.ne']
    exact ⟨hg0_lim, hβ_lim0⟩
  · -- Case `0 < F.θMin`: `lowerMatchingLimit ≠ ⊥` and `F(x₀_η) = θMin * max(-η S_0, 0) + o(|η|)`
    have hne_bot_pos : lowerMatchingLimit F.quantileFn ≠ ⊥ := by
      have hSx_m : 0 < F.survivalFn x_m := F.survivalFn_pos hx_m_int.2
      let C_lb := -1 / (F.θMin * F.survivalFn x_m)
      have hge_lb : (C_lb : EReal) ≤ lowerMatchingLimit F.quantileFn := by
        refine ge_of_tendsto hL_tendsto_min ?_
        filter_upwards [Ioo_mem_nhdsGT hx_m_int.1] with x hx
        rw [EReal.coe_le_coe_iff]
        have hsub_xm : Ioo x x_m ⊆ F.interiorInterval := fun t ht ↦
          ⟨hx.1.trans ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx_m_int.2⟩
        have hL_cont_xm : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t)) (Icc x x_m) :=
          (F.f_continuousOn.div (continuousOn_id.mul F.continuous_survivalFn.continuousOn)
            fun t ht ↦ (mul_pos (hθ_pos.trans ht.1) (F.survivalFn_pos ht.2)).ne').mono fun t ht ↦
              ⟨hx.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx_m_int.2⟩
        have hL_x : L_F x = -∫ t in Ioo x x_m, F.f t / (t * F.survivalFn t) := by
          dsimp only [L_F]
          rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.2.le,
            integral_Ioc_eq_integral_Ioo]
        have hint_le : ∫ t in Ioo x x_m, F.f t / (t * F.survivalFn t) ≤
            1 / (F.θMin * F.survivalFn x_m) := by
          have hf_le1 : ∫ t in Ioo x x_m, F.f t ≤ 1 := by
            have h1 := F.integral_f_eq_one
            rw [← h1]
            exact setIntegral_mono_set F.integrableOn_f
              (ae_restrict_iff' hm |>.mpr
                (Eventually.of_forall fun t ht ↦ (F.f_pos t ht.1 ht.2).le))
              hsub_xm.eventuallyLE
          calc ∫ t in Ioo x x_m, F.f t / (t * F.survivalFn t)
              ≤ ∫ t in Ioo x x_m, F.f t / (F.θMin * F.survivalFn x_m) := by
                refine setIntegral_mono_on
                  (hL_cont_xm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                  ((F.integrableOn_f.mono_set hsub_xm).div_const _) measurableSet_Ioo fun t ht ↦ ?_
                have ht_int := hsub_xm ht
                have hSt_ge : F.survivalFn x_m ≤ F.survivalFn t :=
                  sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
                exact div_le_div_of_nonneg_left (F.f_pos t ht_int.1 ht_int.2).le
                  (mul_pos hθ_pos hSx_m)
                  (mul_le_mul ht_int.1.le hSt_ge hSx_m.le (hθ_pos.le.trans ht_int.1.le))
            _ = (∫ t in Ioo x x_m, F.f t) / (F.θMin * F.survivalFn x_m) := integral_div _ _
            _ ≤ 1 / (F.θMin * F.survivalFn x_m) :=
                div_le_div_of_nonneg_right hf_le1 (mul_pos hθ_pos hSx_m).le
        change C_lb ≤ L_F x
        rw [hL_x, show C_lb = -(1 / (F.θMin * F.survivalFn x_m)) by dsimp [C_lb]; ring]
        exact neg_le_neg hint_le
      intro hbot
      rw [hbot] at hge_lb
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hge_lb)
    obtain ⟨hL_lim_real, hL_sand, hcut_eq⟩ := hfinite_cutoff hne_bot_pos
    let ℓ₀ := (lowerMatchingLimit F.quantileFn).toReal
    have hS0_eq : S_0 = -∫ t in F.interiorInterval, d t / t ^ 2 := by
      dsimp only [S_0, d]; rw [if_pos hθ_pos]
      congr 1; refine setIntegral_congr_fun hm fun t _ ↦ by ring
    have hd_inv2_int : IntegrableOn (fun t ↦ d t / t ^ 2) F.interiorInterval volume :=
      IntegrableOn.congr_fun (hD_atom_int hθ_pos) (fun t _ ↦ by dsimp [d]; ring) hm
    have hinv2_int : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) F.interiorInterval volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hθ_pos).mono_set fun _ ht ↦ ht.1
    have hinv2_le : ∫ t in F.interiorInterval, t ^ (-2 : ℝ) ≤ 1 / F.θMin := by
      have hfull := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hθ_pos
      have heq := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hθ_pos
      have hval : -F.θMin ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = 1 / F.θMin := by
        rw [show (-2 : ℝ) + 1 = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hθ_pos.le,
          Real.rpow_natCast, pow_one]; ring
      rw [hval] at heq
      exact (setIntegral_mono_set hfull
        (ae_restrict_iff' measurableSet_Ioi |>.mpr
          (Eventually.of_forall fun t ht ↦ Real.rpow_nonneg (hθ_pos.trans ht).le _))
        (show F.interiorInterval ⊆ Ioi F.θMin from fun _ ht ↦ ht.1).eventuallyLE).trans_eq heq
    let Δ₀ : ℝ → ℝ := fun η ↦ -∫ t in F.interiorInterval, R_η η t / t ^ 2
    have hR_int_all : ∀ η ∈ Ioo (-ηBar) ηBar,
        IntegrableOn (fun t ↦ R_η η t / t ^ 2) F.interiorInterval volume ∧
          |Δ₀ η - η * S_0| ≤ (2 * K ^ 2 / F.θMin) * η ^ 2 ∧
          ∀ x ∈ F.interiorInterval,
            |J_η η x - Δ₀ η| ≤
              ((2 * K / F.θMin) * (F.cdfFn x / F.survivalFn x) +
                (2 * K / F.θMin ^ 2) * (x - F.θMin)) * |η| := by
      intro η hη
      have hR_cont : ContinuousOn (R_η η) F.interiorInterval := by
        refine ContinuousOn.log
          (F.continuous_survivalFn.continuousOn.div (F_can η).continuous_survivalFn.continuousOn
            fun t ht ↦ ?_) fun t ht ↦ ?_
        · have hp : 0 < (F_can η).survivalFn t := by
            linarith [(hf_surv_bounds η hη t ht).2.2.1, F.survivalFn_pos ht.2]
          exact hp.ne'
        · have hp : 0 < (F_can η).survivalFn t := by
            linarith [(hf_surv_bounds η hη t ht).2.2.1, F.survivalFn_pos ht.2]
          exact (div_pos (F.survivalFn_pos ht.2) hp).ne'
      have hR_int : IntegrableOn (fun t ↦ R_η η t / t ^ 2) F.interiorInterval volume := by
        refine (hinv2_int.const_mul (2 * K * |η|)).mono'
          ((hR_cont.div (continuousOn_id.pow 2)
            fun t ht ↦ pow_ne_zero 2 (hθ_pos.trans ht.1).ne').aestronglyMeasurable hm) ?_
        filter_upwards [ae_restrict_mem hm] with t ht
        have ht_pos : 0 < t := hθ_pos.trans ht.1
        have hS_pos := F.survivalFn_pos ht.2
        have hd_le_K : |d t| ≤ K := by
          dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
          exact (hD_bounds t ⟨ht.1.le, ht.2.le⟩).2
        have hR_le : |R_η η t| ≤ 2 * K * |η| := by
          calc |R_η η t| ≤ 2 * |η| * |d t| := (hshift_props η hη t ht).1
            _ ≤ 2 * |η| * K := mul_le_mul_of_nonneg_left hd_le_K (by positivity)
            _ = 2 * K * |η| := by ring
        have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
            Real.rpow_natCast]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos), hrpow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hR_le (inv_nonneg.mpr (sq_nonneg t))
      have hΔ_err : |Δ₀ η - η * S_0| ≤ (2 * K ^ 2 / F.θMin) * η ^ 2 := by
        have hdiff_eq : Δ₀ η - η * S_0 =
            -∫ t in F.interiorInterval, (R_η η t - η * d t) / t ^ 2 := by
          have hint_sub : ∫ t in F.interiorInterval, (R_η η t - η * d t) / t ^ 2 =
              (∫ t in F.interiorInterval, R_η η t / t ^ 2) -
                η * ∫ t in F.interiorInterval, d t / t ^ 2 := by
            rw [← integral_const_mul, ← integral_sub hR_int (hd_inv2_int.const_mul η)]
            exact setIntegral_congr_fun hm fun t _ ↦ by ring
          dsimp only [Δ₀]
          rw [hS0_eq, hint_sub]
          ring
        rw [hdiff_eq, abs_neg, ← Real.norm_eq_abs]
        have hle := norm_integral_le_of_norm_le (f := fun t ↦ (R_η η t - η * d t) / t ^ 2)
          (hinv2_int.const_mul (2 * K ^ 2 * η ^ 2)) (by
          filter_upwards [ae_restrict_mem hm] with t ht
          have ht_pos : 0 < t := hθ_pos.trans ht.1
          have hS_pos := F.survivalFn_pos ht.2
          have hd_le_K : |d t| ≤ K := by
            dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
            exact (hD_bounds t ⟨ht.1.le, ht.2.le⟩).2
          have hd2_le : (d t) ^ 2 ≤ K ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_le_K 2
          have hquad : |R_η η t - η * d t| ≤ 2 * K ^ 2 * η ^ 2 := by
            calc |R_η η t - η * d t| ≤ 2 * η ^ 2 * (d t) ^ 2 := (hshift_props η hη t ht).2.1
              _ ≤ 2 * η ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hd2_le (by positivity)
              _ = 2 * K ^ 2 * η ^ 2 := by ring
          have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
              Real.rpow_natCast]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos), hrpow, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hquad (inv_nonneg.mpr (sq_nonneg t)))
        rw [integral_const_mul] at hle
        calc ‖∫ t in F.interiorInterval, (R_η η t - η * d t) / t ^ 2‖
            ≤ (2 * K ^ 2 * η ^ 2) * (1 / F.θMin) :=
              hle.trans (mul_le_mul_of_nonneg_left hinv2_le (by positivity))
          _ = (2 * K ^ 2 / F.θMin) * η ^ 2 := by ring
      refine ⟨hR_int, hΔ_err, fun x hx ↦ ?_⟩
      let L_x := Ioc F.θMin x
      let U_x := {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}
      have hdisj : Disjoint L_x U_x :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
      have hUx_meas : MeasurableSet U_x :=
        measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      have hLx_sub : L_x ⊆ F.interiorInterval := fun t ht ↦
        ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
      have hUx_sub : U_x ⊆ F.interiorInterval := fun t ht ↦ ⟨hx.1.trans ht.1, ht.2⟩
      have hunion : L_x ∪ U_x = F.interiorInterval := by
        ext t
        simp only [L_x, U_x, RegularValueDist.interiorInterval, mem_union, mem_Ioc, mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim (fun ht ↦ hLx_sub ht) (fun ht ↦ hUx_sub ht),
          fun ht ↦ (le_or_gt t x).imp (fun h ↦ ⟨ht.1, h⟩) (fun h ↦ ⟨h, ht.2⟩)⟩
      have hsplit := setIntegral_union hdisj hUx_meas (hR_int.mono_set hLx_sub)
        (hR_int.mono_set hUx_sub)
      rw [hunion, integral_Ioc_eq_integral_Ioo] at hsplit
      have hJ_sub : J_η η x - Δ₀ η = R_η η x / x + ∫ t in Ioo F.θMin x, R_η η t / t ^ 2 := by
        dsimp only [J_η, Δ₀]
        linarith
      have hx_pos : 0 < x := hθ_pos.trans hx.1
      have hSx_pos := F.survivalFn_pos hx.2
      have hR_x_le : |R_η η x / x| ≤ (2 * K / F.θMin) * (F.cdfFn x / F.survivalFn x) * |η| := by
        have hd_x_cdf : |d x| ≤ K * F.cdfFn x / F.survivalFn x := by
          dsimp only [d]; rw [abs_div, abs_of_pos hSx_pos]
          exact div_le_div_of_nonneg_right (hD_bounds x ⟨hx.1.le, hx.2.le⟩).1 hSx_pos.le
        have hcdf_x_nn := ProbabilityTheory.cdf_nonneg F.μ x
        rw [abs_div, abs_of_pos hx_pos]
        calc |R_η η x| / x
            ≤ (2 * |η| * (K * F.cdfFn x / F.survivalFn x)) / F.θMin := by
              refine div_le_div₀ (by positivity) ?_ hθ_pos hx.1.le
              exact ((hshift_props η hη x hx).1).trans
                (mul_le_mul_of_nonneg_left hd_x_cdf (by positivity))
          _ = (2 * K / F.θMin) * (F.cdfFn x / F.survivalFn x) * |η| := by ring
      have hint_x_le : |∫ t in Ioo F.θMin x, R_η η t / t ^ 2| ≤
          (2 * K / F.θMin ^ 2) * (x - F.θMin) * |η| := by
        have hconst_int : ∫ _ in Ioo F.θMin x, (2 * K * |η| / F.θMin ^ 2) =
            (x - F.θMin) * (2 * K * |η| / F.θMin ^ 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hx.1).le, smul_eq_mul]
        rw [← Real.norm_eq_abs]
        have hsub_oo : Ioo F.θMin x ⊆ F.interiorInterval := fun t ht ↦
          ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
        have hle1 := norm_integral_le_of_norm_le (f := fun t ↦ R_η η t / t ^ 2)
          (integrableOn_const (C := 2 * K * |η| / F.θMin ^ 2) (s := Ioo F.θMin x) (μ := volume)
            (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have ht_int := hsub_oo ht
            have hSt_pos := F.survivalFn_pos ht_int.2
            have hd_le_K : |d t| ≤ K := by
              dsimp only [d]; rw [abs_div, abs_of_pos hSt_pos, div_le_iff₀ hSt_pos]
              exact (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2
            have hR_le : |R_η η t| ≤ 2 * K * |η| :=
              ((hshift_props η hη t ht_int).1).trans
                ((mul_le_mul_of_nonneg_left hd_le_K (by positivity)).trans_eq (by ring))
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (hθ_pos.trans ht.1))]
            exact div_le_div₀ (by positivity) hR_le (sq_pos_of_pos hθ_pos)
              (pow_le_pow_left₀ hθ_pos.le ht.1.le 2))
        exact hle1.trans_eq (hconst_int.trans (by ring))
      rw [hJ_sub]
      exact (abs_add_le _ _).trans ((add_le_add hR_x_le hint_x_le).trans_eq (by ring))
    -- Key asymptotic: `(F.cdfFn (x₀_η η) - F.θMin * max (-η * S_0) 0) / |η| → 0`
    have hcdf_asymp : Tendsto
        (fun η ↦ (F.cdfFn (x₀_η η) - F.θMin * max (-η * S_0) 0) / |η|) (𝓝[≠] 0) (𝓝 0) := by
      let ψ_err : ℝ → ℝ := fun η ↦
        F.θMin * ((2 * K / F.θMin) * (F.cdfFn (x₀_η η) / F.survivalFn (x₀_η η)) +
          (2 * K / F.θMin ^ 2) * (x₀_η η - F.θMin) + (2 * K ^ 2 / F.θMin) * |η|) +
        ((x₀_η η - F.θMin) + F.θMin * |1 - F.survivalFn (x₀_η η)|) * (4 * K / F.θMin)
      have hψ_lim : Tendsto ψ_err (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun η ↦ F.cdfFn (x₀_η η) / F.survivalFn (x₀_η η)) (𝓝 0) (𝓝 0) := by
          have hd := Filter.Tendsto.div hcdf_tendsto hS_x₀_lim one_ne_zero
          rwa [zero_div] at hd
        have h2 : Tendsto (fun η ↦ x₀_η η - F.θMin) (𝓝 0) (𝓝 0) := by
          simpa only [sub_self] using hx₀_tendsto.sub_const F.θMin
        have h3 : Tendsto (fun η ↦ |1 - F.survivalFn (x₀_η η)|) (𝓝 0) (𝓝 0) := by
          have hs : Tendsto (fun η ↦ 1 - F.survivalFn (x₀_η η)) (𝓝 0) (𝓝 0) := by
            simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hS_x₀_lim
          simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hs
        have hcont0 : Tendsto ψ_err (𝓝 0) (𝓝 0) := by
          dsimp only [ψ_err]
          have ha := ((h1.const_mul (2 * K / F.θMin)).add (h2.const_mul (2 * K / F.θMin ^ 2))).add
            ((continuous_abs.tendsto (0 : ℝ)).const_mul (2 * K ^ 2 / F.θMin))
          have hb := (h2.add (h3.const_mul F.θMin)).mul_const (4 * K / F.θMin)
          simpa using (ha.const_mul F.θMin).add hb
        exact hcont0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hψ_lim
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)] with η hη_ne hη
      have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
      obtain ⟨hx₀_ho, _, hx₀_iff, _, _⟩ := hdis_props η hη
      obtain ⟨_, hΔ_err, hJ_Δ⟩ := hR_int_all η hη
      have hmax_lip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
        · simp [max_eq_right ha, max_eq_right hb]
        · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
          exact (le_sub_iff_add_le.mpr (by linarith)).trans (le_abs_self (b - a) |>.trans_eq
            (abs_sub_comm b a))
        · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
          exact (le_sub_iff_add_le.mpr (by linarith)).trans (le_abs_self (a - b))
        · rw [max_eq_left ha, max_eq_left hb]
      have hΔ_S0 : |max (-Δ₀ η) 0 - max (-η * S_0) 0| ≤ (2 * K ^ 2 / F.θMin) * |η| * |η| := by
        calc |max (-Δ₀ η) 0 - max (-η * S_0) 0|
            ≤ |(-Δ₀ η) - (-η * S_0)| := hmax_lip _ _
          _ = |Δ₀ η - η * S_0| := by rw [← abs_neg]; congr 1; ring
          _ ≤ (2 * K ^ 2 / F.θMin) * η ^ 2 := hΔ_err
          _ = (2 * K ^ 2 / F.θMin) * |η| * |η| := by rw [← sq_abs η]; ring
      rw [Real.norm_eq_abs, abs_div, abs_of_pos habs_pos, div_le_iff₀ habs_pos]
      rcases hx₀_ho.1.eq_or_lt with heq | hgt
      · -- `x₀_η η = F.θMin` implies `0 ≤ Δ₀ η`, so `max (-Δ₀ η) 0 = 0`
        have heq' : x₀_η η = F.θMin := heq.symm
        have hΔ_nn : 0 ≤ Δ₀ η := by
          have hJ_lim : Tendsto (J_η η) (𝓝[>] F.θMin) (𝓝 (Δ₀ η)) := by
            have h0 : Tendsto (fun x ↦ J_η η x - Δ₀ η) (𝓝[>] F.θMin) (𝓝 0) := by
              have hcdf_z : Tendsto F.cdfFn (𝓝[>] F.θMin) (𝓝 0) := by
                have hc : Tendsto F.cdfFn (𝓝[>] F.θMin) (𝓝 (F.cdfFn F.θMin)) :=
                  F.continuous_cdfFn.continuousWithinAt
                rwa [F.cdfFn_of_le_θMin le_rfl] at hc
              have hS_z : Tendsto F.survivalFn (𝓝[>] F.θMin) (𝓝 1) := by
                have hc : Tendsto F.survivalFn (𝓝[>] F.θMin) (𝓝 (F.survivalFn F.θMin)) :=
                  F.continuous_survivalFn.continuousWithinAt
                have h1 : F.survivalFn F.θMin = 1 := by
                  change 1 - F.cdfFn F.θMin = 1; rw [F.cdfFn_of_le_θMin le_rfl, sub_zero]
                rwa [h1] at hc
              have hsub_z : Tendsto (fun x : ℝ ↦ x - F.θMin) (𝓝[>] F.θMin) (𝓝 0) := by
                have hid_z : Tendsto (fun x : ℝ ↦ x) (𝓝[>] F.θMin) (𝓝 F.θMin) :=
                  tendsto_id.mono_left nhdsWithin_le_nhds
                simpa only [sub_self] using hid_z.sub_const F.θMin
              have hrhs_z : Tendsto (fun x ↦
                  ((2 * K / F.θMin) * (F.cdfFn x / F.survivalFn x) +
                    (2 * K / F.θMin ^ 2) * (x - F.θMin)) * |η|) (𝓝[>] F.θMin) (𝓝 0) := by
                have hd_z : Tendsto (fun x ↦ F.cdfFn x / F.survivalFn x) (𝓝[>] F.θMin) (𝓝 0) := by
                  have hd := Filter.Tendsto.div hcdf_z hS_z one_ne_zero
                  rwa [zero_div] at hd
                simpa using ((hd_z.const_mul (2 * K / F.θMin)).add
                  (hsub_z.const_mul (2 * K / F.θMin ^ 2))).mul_const |η|
              refine squeeze_zero_norm' ?_ hrhs_z
              filter_upwards [Ioo_mem_nhdsGT hx_m_int.1] with x hx
              rw [Real.norm_eq_abs]
              exact hJ_Δ x ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hx_m_int.2⟩
            simpa using h0.add_const (Δ₀ η)
          have hsum_ge : ℓ₀ ≤ ℓ₀ + Δ₀ η := by
            refine ge_of_tendsto (hL_lim_real.add hJ_lim) ?_
            filter_upwards [Ioo_mem_nhdsGT hx_m_int.1] with x hx
            have hx_int : x ∈ F.interiorInterval :=
              ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hx_m_int.2⟩
            have hlt_e := (hx₀_iff x hx_int).mp (by change x₀_η η < x; rw [heq']; exact hx.1)
            have hcoe : (ℓ₀ : EReal) = lowerMatchingLimit F.quantileFn :=
              EReal.coe_toReal hlim_ne_top hne_bot_pos
            rw [← hcoe, EReal.coe_lt_coe_iff] at hlt_e
            exact hlt_e.le
          linarith
        have hmax_Δ0 : max (-Δ₀ η) 0 = 0 := max_eq_right (by linarith)
        rw [heq', F.cdfFn_of_le_θMin le_rfl, zero_sub, abs_neg]
        have h1 : |F.θMin * max (-η * S_0) 0| ≤ F.θMin * ((2 * K ^ 2 / F.θMin) * |η| * |η|) := by
          rw [abs_mul, abs_of_pos hθ_pos, abs_of_nonneg (le_max_right _ _)]
          refine mul_le_mul_of_nonneg_left ?_ hθ_pos.le
          have h := hΔ_S0; rw [hmax_Δ0, zero_sub, abs_neg] at h
          exact (le_abs_self _).trans h
        have hpsi_ge : F.θMin * ((2 * K ^ 2 / F.θMin) * |η|) ≤ ψ_err η := by
          dsimp only [ψ_err]
          rw [heq', F.cdfFn_of_le_θMin le_rfl]
          have hS1 : F.survivalFn F.θMin = 1 := by
            change 1 - F.cdfFn F.θMin = 1; rw [F.cdfFn_of_le_θMin le_rfl, sub_zero]
          rw [hS1]; simp only [zero_div, mul_zero, sub_self, abs_zero, add_zero, zero_add, zero_mul]
          exact le_rfl
        calc |F.θMin * max (-η * S_0) 0|
            ≤ (F.θMin * ((2 * K ^ 2 / F.θMin) * |η|)) * |η| := by linarith
          _ ≤ ψ_err η * |η| := mul_le_mul_of_nonneg_right hpsi_ge habs_pos.le
      · -- `F.θMin < x₀_η η`: combine `hL_sand` with `L_F x₀ - ℓ₀ = -J_η η x₀`
        have hx₀_int : x₀_η η ∈ F.interiorInterval := ⟨hgt, hx₀_ho.2⟩
        have hx₀_pos : 0 < x₀_η η := hθ_pos.trans hgt
        have hSx₀_pos := F.survivalFn_pos hx₀_ho.2
        have hL_diff_eq := hcut_eq η hη hgt
        have hL_diff_nn : 0 ≤ L_F (x₀_η η) - ℓ₀ :=
          (div_nonneg (ProbabilityTheory.cdf_nonneg F.μ _) hx₀_pos.le).trans
            (hL_sand _ hx₀_int).1
        have hL_diff_le : L_F (x₀_η η) - ℓ₀ ≤ (4 * K / F.θMin) * |η| := by
          rw [hL_diff_eq]
          have h4K := (hshift_props η hη (x₀_η η) hx₀_int).2.2.2.1
          calc -J_η η (x₀_η η) ≤ |J_η η (x₀_η η)| := neg_le_abs _
            _ = |x₀_η η * J_η η (x₀_η η)| / x₀_η η := by
                rw [abs_mul, abs_of_pos hx₀_pos, mul_div_cancel_left₀ _ hx₀_pos.ne']
            _ ≤ (4 * K * |η|) / F.θMin := div_le_div₀ (by positivity) h4K hθ_pos hgt.le
            _ = (4 * K / F.θMin) * |η| := by ring
        have hcdf_sand1 : F.θMin * F.survivalFn (x₀_η η) * (L_F (x₀_η η) - ℓ₀) ≤
            F.cdfFn (x₀_η η) := by
          have hs := (le_div_iff₀ (mul_pos hθ_pos hSx₀_pos)).mp ((hL_sand _ hx₀_int).2 hθ_pos)
          linarith
        have hcdf_sand2 : F.cdfFn (x₀_η η) ≤ x₀_η η * (L_F (x₀_η η) - ℓ₀) := by
          have hs := (div_le_iff₀ hx₀_pos).mp (hL_sand _ hx₀_int).1
          linarith
        have hcdf_L_err : |F.cdfFn (x₀_η η) - F.θMin * (L_F (x₀_η η) - ℓ₀)| ≤
            ((x₀_η η - F.θMin) + F.θMin * |1 - F.survivalFn (x₀_η η)|) *
              ((4 * K / F.θMin) * |η|) := by
          have hhi_sub : F.cdfFn (x₀_η η) - F.θMin * (L_F (x₀_η η) - ℓ₀) ≤
              (x₀_η η - F.θMin) * (L_F (x₀_η η) - ℓ₀) := by linarith
          have hlo_sub : -(F.θMin * (1 - F.survivalFn (x₀_η η)) * (L_F (x₀_η η) - ℓ₀)) ≤
              F.cdfFn (x₀_η η) - F.θMin * (L_F (x₀_η η) - ℓ₀) := by linarith
          have hS_le1 : F.survivalFn (x₀_η η) ≤ 1 :=
            sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ _)
          have habs1 : |F.cdfFn (x₀_η η) - F.θMin * (L_F (x₀_η η) - ℓ₀)| ≤
              ((x₀_η η - F.θMin) + F.θMin * |1 - F.survivalFn (x₀_η η)|) *
                (L_F (x₀_η η) - ℓ₀) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hS_le1)]
            rw [abs_le]
            refine ⟨?_, ?_⟩
            · have hnn1 : 0 ≤ (x₀_η η - F.θMin) * (L_F (x₀_η η) - ℓ₀) :=
                mul_nonneg (sub_nonneg.mpr hgt.le) hL_diff_nn
              linarith
            · have hnn2 : 0 ≤ F.θMin * (1 - F.survivalFn (x₀_η η)) * (L_F (x₀_η η) - ℓ₀) :=
                mul_nonneg (mul_nonneg hθ_pos.le (sub_nonneg.mpr hS_le1)) hL_diff_nn
              linarith
          exact habs1.trans (mul_le_mul_of_nonneg_left hL_diff_le
            (add_nonneg (sub_nonneg.mpr hgt.le) (mul_nonneg hθ_pos.le (abs_nonneg _))))
        have hL_max_err : |F.θMin * (L_F (x₀_η η) - ℓ₀) - F.θMin * max (-η * S_0) 0| ≤
            F.θMin * (((2 * K / F.θMin) * (F.cdfFn (x₀_η η) / F.survivalFn (x₀_η η)) +
              (2 * K / F.θMin ^ 2) * (x₀_η η - F.θMin) + (2 * K ^ 2 / F.θMin) * |η|) * |η|) := by
          have hmax_J : L_F (x₀_η η) - ℓ₀ = max (-J_η η (x₀_η η)) 0 := by
            rw [← hL_diff_eq, max_eq_left hL_diff_nn]
          rw [← mul_sub, abs_mul, abs_of_pos hθ_pos, hmax_J]
          refine mul_le_mul_of_nonneg_left ?_ hθ_pos.le
          have h1 : |max (-J_η η (x₀_η η)) 0 - max (-Δ₀ η) 0| ≤ |J_η η (x₀_η η) - Δ₀ η| :=
            (hmax_lip _ _).trans_eq (by rw [← abs_neg]; congr 1; ring)
          exact ((abs_sub_le _ (max (-Δ₀ η) 0) _).trans (add_le_add (h1.trans (hJ_Δ _ hx₀_int))
            hΔ_S0)).trans_eq (by ring)
        calc |F.cdfFn (x₀_η η) - F.θMin * max (-η * S_0) 0|
            ≤ |F.cdfFn (x₀_η η) - F.θMin * (L_F (x₀_η η) - ℓ₀)| +
                |F.θMin * (L_F (x₀_η η) - ℓ₀) - F.θMin * max (-η * S_0) 0| :=
              abs_sub_le _ _ _
          _ ≤ ψ_err η * |η| := by
              have hsum := add_le_add hcdf_L_err hL_max_err
              exact hsum.trans_eq (by dsimp [ψ_err]; ring)
    -- Deduce `g0_dis` and `plannedExposure` limits from `hcdf_asymp` and sandwiching
    have hkink_pos : ∀ η, kink_η η = F.θMin * (F.θMin * max (-η * S_0) 0) := fun η ↦ by
      dsimp only [kink_η]; rw [if_pos hθ_pos]; ring
    have hsqueeze_from_cdf : ∀ {H c_lo c_hi : ℝ → ℝ},
        Tendsto c_lo (𝓝 0) (𝓝 F.θMin) →
        Tendsto c_hi (𝓝 0) (𝓝 F.θMin) →
        (∀ᶠ η in 𝓝 0, c_lo η * F.cdfFn (x₀_η η) ≤ H η ∧ H η ≤ c_hi η * F.cdfFn (x₀_η η)) →
        Tendsto (fun η ↦ (H η - kink_η η) / |η|) (𝓝[≠] 0) (𝓝 0) := by
      intro H c_lo c_hi hlo_lim hhi_lim hsand_ev
      have hdiff_H_θ : Tendsto (fun η ↦ (H η - F.θMin * F.cdfFn (x₀_η η)) / |η|)
          (𝓝[≠] 0) (𝓝 0) := by
        have hbd_lim : Tendsto
            (fun η ↦ (|c_lo η - F.θMin| + |c_hi η - F.θMin|) * (4 * K)) (𝓝[≠] 0) (𝓝 0) := by
          have ha : Tendsto (fun η ↦ |c_lo η - F.θMin|) (𝓝 0) (𝓝 0) := by
            have hs : Tendsto (fun η ↦ c_lo η - F.θMin) (𝓝 0) (𝓝 0) := by
              simpa only [sub_self] using hlo_lim.sub_const F.θMin
            simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hs
          have hb : Tendsto (fun η ↦ |c_hi η - F.θMin|) (𝓝 0) (𝓝 0) := by
            have hs : Tendsto (fun η ↦ c_hi η - F.θMin) (𝓝 0) (𝓝 0) := by
              simpa only [sub_self] using hhi_lim.sub_const F.θMin
            simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hs
          simpa using ((ha.add hb).mul_const (4 * K)).mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hbd_lim
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos),
          nhdsWithin_le_nhds hsand_ev] with η hη_ne hη hsand
        have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
        have hcdf_nn := ProbabilityTheory.cdf_nonneg F.μ (x₀_η η)
        have hcdf_4K := hcdf_le_4K η hη
        have habs_H : |H η - F.θMin * F.cdfFn (x₀_η η)| ≤
            (|c_lo η - F.θMin| + |c_hi η - F.θMin|) * F.cdfFn (x₀_η η) := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have h1 : -(|c_lo η - F.θMin| * F.cdfFn (x₀_η η)) ≤
                (c_lo η - F.θMin) * F.cdfFn (x₀_η η) := by
              rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) hcdf_nn
            have h2 : 0 ≤ |c_hi η - F.θMin| * F.cdfFn (x₀_η η) :=
              mul_nonneg (abs_nonneg _) hcdf_nn
            linarith [hsand.1]
          · have h1 : (c_hi η - F.θMin) * F.cdfFn (x₀_η η) ≤
                |c_hi η - F.θMin| * F.cdfFn (x₀_η η) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hcdf_nn
            have h2 : 0 ≤ |c_lo η - F.θMin| * F.cdfFn (x₀_η η) :=
              mul_nonneg (abs_nonneg _) hcdf_nn
            linarith [hsand.2]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos habs_pos, div_le_iff₀ habs_pos]
        calc |H η - F.θMin * F.cdfFn (x₀_η η)|
            ≤ (|c_lo η - F.θMin| + |c_hi η - F.θMin|) * (4 * K * |η|) :=
              habs_H.trans (mul_le_mul_of_nonneg_left hcdf_4K
                (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          _ = ((|c_lo η - F.θMin| + |c_hi η - F.θMin|) * (4 * K)) * |η| := by ring
      have hcomb := hdiff_H_θ.add (hcdf_asymp.const_mul F.θMin)
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun η ↦ ?_
      rw [hkink_pos η]; ring
    refine ⟨hsqueeze_from_cdf
      (by simpa using ((tendsto_const_nhds.mul hS_x₀_lim).mul hexp_x₀_lim))
      hx₀_tendsto
      (by filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos] with η hη
          exact hg0_sand η hη), ?_⟩
    have hden_lim : Tendsto (fun η ↦ F.survivalFn (x₀_η η) - |η| * K) (𝓝 0) (𝓝 1) := by
      have h1 : Tendsto (fun η : ℝ ↦ |η| * K) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const K
      simpa using hS_x₀_lim.sub h1
    have h1_sub_lim : Tendsto (fun η : ℝ ↦ 1 - |η| * K) (𝓝 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((continuous_abs.tendsto (0 : ℝ)).mul_const K)
    have h1_add_lim : Tendsto (fun η : ℝ ↦ 1 + |η| * K) (𝓝 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((continuous_abs.tendsto (0 : ℝ)).mul_const K)
    exact hsqueeze_from_cdf
      (by simpa using (h1_sub_lim.const_mul F.θMin).div h1_add_lim one_ne_zero)
      (by simpa using (hx₀_tendsto.mul h1_add_lim).div hden_lim one_ne_zero)
      (by filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos,
            hden_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with η hη hden
          exact hβ_sand η hη (by linarith))

private theorem swap_rect_intervalIntegral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    (∫ x in c..d, ∫ s in a..b, g s x) = ∫ s in a..b, ∫ x in c..d, g s x := by
  have hint_prod : Integrable (Function.uncurry g)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hswap := integral_integral_swap (μ := volume.restrict (Icc c d))
    (ν := volume.restrict (Icc a b)) (f := fun x s ↦ g s x) (by
      have hsymm : Integrable (Function.uncurry fun x s ↦ g s x)
          ((volume.restrict (Icc c d)).prod (volume.restrict (Icc a b))) := by
        rw [Measure.prod_restrict]
        exact (hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      exact hsymm)
  have hlhs : ∫ x in c..d, ∫ s in a..b, g s x =
      ∫ x in Icc c d, ∫ s in Icc a b, g s x := by
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hrhs : ∫ s in a..b, ∫ x in c..d, g s x =
      ∫ s in Icc a b, ∫ x in Icc c d, g s x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  rw [hlhs, hrhs]
  exact hswap

private theorem continuousOn_rect_intervalIntegral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun s ↦ ∫ t in c..d, g s t) (Icc a b) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in c..p.2, g p.1 t) (Icc a b ×ˢ Icc c d) := by
  let cl₁ : ℝ → ℝ := fun s ↦ max a (min b s)
  let cl₂ : ℝ → ℝ := fun t ↦ max c (min d t)
  have hcl₁_mem : ∀ s, cl₁ s ∈ Icc a b := fun s ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcl₂_mem : ∀ t, cl₂ t ∈ Icc c d := fun t ↦
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hcl₁_eq : ∀ s ∈ Icc a b, cl₁ s = s := fun s hs ↦ by
    dsimp [cl₁]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hcl₂_eq : ∀ t ∈ Icc c d, cl₂ t = t := fun t ht ↦ by
    dsimp [cl₂]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let f : ℝ → ℝ → ℝ := fun s t ↦ g (cl₁ s) (cl₂ t)
  have hf : Continuous f.uncurry :=
    hg.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
        (continuous_const.max (continuous_const.min continuous_snd)))
      fun p ↦ ⟨hcl₁_mem p.1, hcl₂_mem p.2⟩
  refine ⟨(intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf c d).continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr ?_,
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (a₀ := c) hf).continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr ?_⟩
  · rw [uIcc_of_le hcd]
    intro t ht
    dsimp [f]; rw [hcl₁_eq s hs, hcl₂_eq t ht]
  · rw [uIcc_of_le hp.2.1]
    intro t ht
    dsimp [f]; rw [hcl₁_eq p.1 hp.1, hcl₂_eq t ⟨ht.1, ht.2.trans hp.2.2⟩]

private theorem exp_neg_sub_abs_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have haux : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hab
    have hdiff_nn : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
    have hprod : Real.exp (-a) * Real.exp (-(b - a)) = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod] at hmul
    have hexp_le1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have h2 : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
      have hsub_nn : 0 ≤ b - a := sub_nonneg.mpr hab
      nlinarith
    rw [abs_of_nonneg hdiff_nn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h2
  rcases le_total u v with huv | hvu
  · exact haux hu huv
  · rw [abs_sub_comm (Real.exp (-u)), abs_sub_comm u v]
    exact haux hv hvu

private theorem stage1_dom_and_interp_curve (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
    let J_η : ℝ → ℝ → ℝ := fun η x ↦
      R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
    let x₀_η : ℝ → ℝ := fun η ↦
      (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
    let y_η : ℝ → ℝ → ℝ := fun η x ↦
      F.quantileFn (limitRankMatch (F_can η).quantileFn F.quantileFn ((F_can η).cdfFn x))
    let B_0 : ℝ → ℝ → ℝ := fun η x ↦
      plannedExposure (F_can η) x - plannedExposure (F_can η) (x₀_η η)
    let G_dom : ℝ → ℝ := fun y ↦ ∫ z in F.θMin..y, (F.survivalFn z + z * F.f z)
    let C_dom : ℝ := ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z)
    IntegrableOn (fun z ↦ F.survivalFn z + z * F.f z) F.interiorInterval volume ∧
      ContinuousOn G_dom F.halfOpenSupport ∧
      G_dom F.θMin = 0 ∧
      MonotoneOn G_dom F.halfOpenSupport ∧
      (∀ y ∈ F.halfOpenSupport, G_dom y ≤ C_dom) ∧
      (∀ y ∈ F.interiorInterval, HasDerivAt G_dom (F.survivalFn y + y * F.f y) y) ∧
      Tendsto (fun n : ℕ ↦ G_dom (F.quantileFn (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 C_dom) ∧
      ∀ η ∈ Ioo (-ηBar) ηBar,
        let U_η := {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}
        ∃ (y_s dy_ds dy_dt : ℝ → ℝ → ℝ),
          (∀ x ∈ U_η,
            B_0 η x = ∫ t in x₀_η η..x, t * ((F_can η).f t / (F_can η).survivalFn t) ∧
              0 ≤ B_0 η x) ∧
          ContinuousOn (Function.uncurry y_s) (Icc 0 1 ×ˢ U_η) ∧
          ContinuousOn (Function.uncurry dy_ds) (Icc 0 1 ×ˢ U_η) ∧
          ContinuousOn (Function.uncurry dy_dt) (Icc 0 1 ×ˢ U_η) ∧
          (∀ s t, dy_ds s t = J_η η t * (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))) ∧
          (∀ t ∈ U_η, y_s 0 t = t ∧ y_s 1 t = y_η η t ∧
            ∀ s ∈ Icc (0 : ℝ) 1,
              y_s s t ∈ F.interiorInterval ∧
              min t (y_η η t) ≤ y_s s t ∧ y_s s t ≤ max t (y_η η t) ∧
              HasDerivAt (fun s' ↦ y_s s' t) (dy_ds s t) s ∧
              HasDerivAt (fun t' ↦ y_s s t') (dy_dt s t) t ∧
              0 < dy_dt s t ∧
              |dy_ds s t| * ((F_can η).f t / (F_can η).survivalFn t) ≤
                12 * K * |η| * dy_dt s t) := by
  intro R_η J_η x₀_η y_η B_0 G_dom C_dom
  let x_m := F.quantileFn (1 / 2)
  let L_F : ℝ → ℝ := fun x ↦ ∫ t in x_m..x, F.f t / (t * F.survivalFn t)
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨hxf_int, _⟩ := integrableOn_mul_f_and_mean F
  obtain ⟨hS_int, _, _⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨hL_deriv_eq, hL_cont, hL_mono, _, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  obtain ⟨L_inv, _, hL_inv_left, hL_inv_right, hL_inv_mono, hL_inv_reg⟩ :=
    matchingIndex_type_inv_props F
  obtain ⟨_, hdis_props⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  -- Properties of `G_dom`
  have hdom_int : IntegrableOn (fun z ↦ F.survivalFn z + z * F.f z) F.interiorInterval volume :=
    hS_int.add hxf_int
  have hdom_iv : ∀ y ∈ F.halfOpenSupport,
      IntervalIntegrable (fun z ↦ F.survivalFn z + z * F.f z) volume F.θMin y := fun y hy ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1).mpr
      (hdom_int.mono_set fun z hz ↦ ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hy.2⟩)
  have hG_dom_cont : ContinuousOn G_dom F.halfOpenSupport :=
    continuousOn_primitive_halfOpenSupport F fun x₁ hx₁ ↦ hdom_iv x₁ ⟨hx₁.1.le, hx₁.2⟩
  have hG_dom_min : G_dom F.θMin = 0 := intervalIntegral.integral_same
  have hG_dom_mono : MonotoneOn G_dom F.halfOpenSupport := by
    intro y₁ hy₁ y₂ hy₂ hle
    dsimp only [G_dom]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hdom_iv y₁ hy₁)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
        (hdom_int.mono_set fun z hz ↦
          ⟨hy₁.1.trans_lt hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hy₂.2⟩))]
    have hnn : 0 ≤ ∫ z in y₁..y₂, (F.survivalFn z + z * F.f z) := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun z hz ↦ ?_
      have hz_int : z ∈ F.interiorInterval :=
        ⟨hy₁.1.trans_lt hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hy₂.2⟩
      exact add_nonneg (F.survivalFn_pos hz_int.2).le
        (mul_nonneg (F.θMin_nonneg.trans hz_int.1.le) (F.f_pos z hz_int.1 hz_int.2).le)
    linarith
  have hG_dom_le_C : ∀ y ∈ F.halfOpenSupport, G_dom y ≤ C_dom := by
    intro y hy
    dsimp only [G_dom, C_dom]
    rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hdom_int
      (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun z hz ↦
        add_nonneg (F.survivalFn_pos hz.2).le
          (mul_nonneg (F.θMin_nonneg.trans hz.1.le) (F.f_pos z hz.1 hz.2).le)))
      (show Ioo F.θMin y ⊆ F.interiorInterval from fun z hz ↦
        ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hy.2⟩).eventuallyLE
  have hG_dom_deriv : ∀ y ∈ F.interiorInterval,
      HasDerivAt G_dom (F.survivalFn y + y * F.f y) y := by
    intro y hy
    have hcont : ContinuousOn (fun z ↦ F.survivalFn z + z * F.f z) F.interiorInterval :=
      F.continuous_survivalFn.continuousOn.add (continuousOn_id.mul F.f_continuousOn)
    exact intervalIntegral.integral_hasDerivAt_right (hdom_iv y ⟨hy.1.le, hy.2⟩)
      (hcont.stronglyMeasurableAtFilter F.isOpen_interiorInterval y hy)
      (hcont.continuousAt (F.isOpen_interiorInterval.mem_nhds hy))
  have hG_dom_top : Tendsto (fun n : ℕ ↦ G_dom (F.quantileFn (1 - 1 / ((n : ℝ) + 2))))
      atTop (𝓝 C_dom) := by
    let r_seq : ℕ → ℝ := fun n ↦ F.quantileFn (1 - 1 / ((n : ℝ) + 2))
    have hu_mem : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hd)).mpr hd],
        by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
    have hr_int : ∀ n, r_seq n ∈ F.interiorInterval := fun n ↦
      F.quantileFn_mem_interiorInterval (hu_mem n)
    have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    let f_dom := fun z ↦ F.survivalFn z + z * F.f z
    have hrew : ∀ n, G_dom (r_seq n) =
        ∫ z in F.interiorInterval, (Ioo F.θMin (r_seq n)).indicator f_dom z := by
      intro n
      have hsub : Ioo F.θMin (r_seq n) ⊆ F.interiorInterval := fun z hz ↦
        ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt (hr_int n).2⟩
      dsimp only [G_dom, f_dom]
      rw [intervalIntegral.integral_of_le (hr_int n).1.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
    refine Tendsto.congr' (Eventually.of_forall fun n ↦ (hrew n).symm) ?_
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f_dom z‖)
      (fun _ ↦ hdom_int.aestronglyMeasurable.indicator measurableSet_Ioo) hdom_int.norm
      (fun _ ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self _ z) ?_
    filter_upwards [ae_restrict_mem hm] with z hz
    have hp : 0 < 1 - F.cdfFn z := sub_pos.mpr (F.cdfFn_lt_one hz.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv_lim.eventually (gt_mem_nhds hp)] with n hn
    have hlt : z < r_seq n := by
      have hq := F.strictMonoOn_quantileFn (a := F.cdfFn z) (b := 1 - 1 / ((n : ℝ) + 2))
        ⟨ProbabilityTheory.cdf_nonneg F.μ z, F.cdfFn_lt_one hz.2⟩
        ⟨(hu_mem n).1.le, (hu_mem n).2⟩ (by linarith)
      rwa [F.quantileFn_cdfFn ⟨hz.1.le, hz.2.le⟩] at hq
    exact (indicator_of_mem (show z ∈ Ioo F.θMin (r_seq n) from ⟨hz.1, hlt⟩) f_dom).symm
  -- Per-`η` interpolation `y_s` and fundamental derivative bounds
  have hη_interp : ∀ η ∈ Ioo (-ηBar) ηBar,
      let U_η := {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}
      let y_s : ℝ → ℝ → ℝ := fun s t ↦ L_inv (L_F t + s * J_η η t)
      let dy_ds : ℝ → ℝ → ℝ := fun s t ↦
        J_η η t * (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))
      let dy_dt : ℝ → ℝ → ℝ := fun s t ↦
        ((1 - s) * (F.f t / (t * F.survivalFn t)) +
          s * ((F_can η).f t / (t * (F_can η).survivalFn t))) *
          (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))
      (∀ x ∈ U_η,
        B_0 η x = ∫ t in x₀_η η..x, t * ((F_can η).f t / (F_can η).survivalFn t) ∧
          0 ≤ B_0 η x) ∧
      ContinuousOn (Function.uncurry y_s) (Icc 0 1 ×ˢ U_η) ∧
      ContinuousOn (Function.uncurry dy_ds) (Icc 0 1 ×ˢ U_η) ∧
      ContinuousOn (Function.uncurry dy_dt) (Icc 0 1 ×ˢ U_η) ∧
      (∀ s t, dy_ds s t = J_η η t * (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))) ∧
      (∀ t ∈ U_η, y_s 0 t = t ∧ y_s 1 t = y_η η t ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          y_s s t ∈ F.interiorInterval ∧
          min t (y_η η t) ≤ y_s s t ∧ y_s s t ≤ max t (y_η η t) ∧
          HasDerivAt (fun s' ↦ y_s s' t) (dy_ds s t) s ∧
          HasDerivAt (fun t' ↦ y_s s t') (dy_dt s t) t ∧
          0 < dy_dt s t ∧
          |dy_ds s t| * ((F_can η).f t / (F_can η).survivalFn t) ≤
            12 * K * |η| * dy_dt s t) := by
    intro η hη U_η y_s dy_ds dy_dt
    obtain ⟨hx₀_ho, _, _, hy_U_props, _⟩ := hdis_props η hη
    have hU_sub : U_η ⊆ F.interiorInterval := fun x hx ↦ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
    have hmin_eq := (hF_can η hη).2.1
    have hmax_eq := (hF_can η hη).2.2.1
    have hB0_props : ∀ x ∈ U_η,
        B_0 η x = ∫ t in x₀_η η..x, t * ((F_can η).f t / (F_can η).survivalFn t) ∧
          0 ≤ B_0 η x := by
      intro x hx
      have hx₀_G₁ : x₀_η η ∈ (F_can η).halfOpenSupport := by
        unfold RegularValueDist.halfOpenSupport; rw [hmin_eq, hmax_eq]; exact hx₀_ho
      have hx_G₁ : x ∈ (F_can η).halfOpenSupport := by
        unfold RegularValueDist.halfOpenSupport
        rw [hmin_eq, hmax_eq]; exact ⟨(hU_sub hx).1.le, hx.2⟩
      have hiv1 := intervalIntegrable_mul_hazardRate (F_can η) hx₀_G₁
      have hiv2 : IntervalIntegrable (fun z ↦ z * (F_can η).hazardRate z) volume (x₀_η η) x := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
        have hfull := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx_G₁.1).mp
          (intervalIntegrable_mul_hazardRate (F_can η) hx_G₁)
        exact hfull.mono_set (Ioo_subset_Ioo_left hx₀_G₁.1)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2
      have hmono := (plannedExposure_props (F_can η)).2.1 hx₀_G₁ hx_G₁ hx.1.le
      refine ⟨?_, sub_nonneg.mpr hmono⟩
      dsimp only [B_0]
      unfold plannedExposure RegularValueDist.hazardRate at hadd ⊢
      linarith
    have hz_in_RL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U_η,
        L_F t + s * J_η η t ∈ L_F '' F.interiorInterval ∧
          L_F t + s * J_η η t ∈ [[L_F t, L_F (y_η η t)]] := by
      intro s hs t ht
      have ht_int := hU_sub ht
      obtain ⟨hy_int, hLy, _⟩ := hy_U_props t ht
      have hLy' : L_F (y_η η t) = L_F t + J_η η t := hLy
      have hcomb : L_F t + s * J_η η t = (1 - s) * L_F t + s * L_F (y_η η t) := by
        rw [hLy']; ring
      have hmem_uIcc : L_F t + s * J_η η t ∈ [[L_F t, L_F (y_η η t)]] := by
        rw [hcomb]
        rcases le_total (L_F t) (L_F (y_η η t)) with hle | hge
        · rw [uIcc_of_le hle]
          exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
        · rw [uIcc_of_ge hge]
          exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
      have huIcc_sub : [[t, y_η η t]] ⊆ F.interiorInterval :=
        F.convex_interiorInterval.ordConnected.uIcc_subset ht_int hy_int
      have himg_sub := intermediate_value_uIcc (hL_cont.mono huIcc_sub) hmem_uIcc
      exact ⟨image_mono huIcc_sub himg_sub, hmem_uIcc⟩
    have harg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ L_F p.2 + p.1 * J_η η p.2)
        (Icc 0 1 ×ˢ U_η) := by
      have hL_c : ContinuousOn (fun p : ℝ × ℝ ↦ L_F p.2) (Icc 0 1 ×ˢ U_η) :=
        (hL_cont.mono hU_sub).comp continuousOn_snd fun _ hp ↦ hp.2
      have hJ_c : ContinuousOn (fun p : ℝ × ℝ ↦ J_η η p.2) (Icc 0 1 ×ˢ U_η) :=
        (show ContinuousOn (J_η η) U_η from fun z hz ↦
          (hshift_props η hη z (hU_sub hz)).2.2.2.2.1.continuousAt.continuousWithinAt).comp
          continuousOn_snd fun _ hp ↦ hp.2
      exact hL_c.add (continuousOn_fst.mul hJ_c)
    have hy_s_cont : ContinuousOn (Function.uncurry y_s) (Icc 0 1 ×ˢ U_η) :=
      (show ContinuousOn L_inv (L_F '' F.interiorInterval) from
        fun z hz ↦ (hL_inv_reg z hz).1.continuousWithinAt).comp harg_cont
        fun p hp ↦ (hz_in_RL p.1 hp.1 p.2 hp.2).1
    have hy_s_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ U_η, y_s p.1 p.2 ∈ F.interiorInterval :=
      fun p hp ↦ (hL_inv_right _ (hz_in_RL p.1 hp.1 p.2 hp.2).1).1
    have hinv_factor_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ y_s p.1 p.2 * F.survivalFn (y_s p.1 p.2) / F.f (y_s p.1 p.2))
        (Icc 0 1 ×ˢ U_η) :=
      (hy_s_cont.mul (F.continuous_survivalFn.comp_continuousOn hy_s_cont)).div
        (F.f_continuousOn.comp hy_s_cont hy_s_mem)
        fun p hp ↦ (F.f_pos _ (hy_s_mem p hp).1 (hy_s_mem p hp).2).ne'
    have hdy_ds_cont : ContinuousOn (Function.uncurry dy_ds) (Icc 0 1 ×ˢ U_η) := by
      have hJ_c : ContinuousOn (fun p : ℝ × ℝ ↦ J_η η p.2) (Icc 0 1 ×ˢ U_η) :=
        (show ContinuousOn (J_η η) U_η from fun z hz ↦
          (hshift_props η hη z (hU_sub hz)).2.2.2.2.1.continuousAt.continuousWithinAt).comp
          continuousOn_snd fun _ hp ↦ hp.2
      exact hJ_c.mul hinv_factor_cont
    have hdy_dt_cont : ContinuousOn (Function.uncurry dy_dt) (Icc 0 1 ×ˢ U_η) := by
      have h1 : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t)) U_η :=
        (F.f_continuousOn.div (continuousOn_id.mul F.continuous_survivalFn.continuousOn) fun t ht ↦
          (mul_pos (F.θMin_nonneg.trans_lt ht.1) (F.survivalFn_pos ht.2)).ne').mono hU_sub
      have h2 : ContinuousOn (fun t ↦ (F_can η).f t / (t * (F_can η).survivalFn t)) U_η := by
        have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
          unfold RegularValueDist.interiorInterval; rw [hmin_eq, hmax_eq]
        exact ((F_can η).f_continuousOn.div
          (continuousOn_id.mul (F_can η).continuous_survivalFn.continuousOn) fun t ht ↦ by
            change t ∈ (F_can η).interiorInterval at ht
            rw [hint_eq] at ht
            have hp : 0 < (F_can η).survivalFn t := by
              linarith [(hf_surv_bounds η hη t ht).2.2.1, F.survivalFn_pos ht.2]
            exact (mul_pos (F.θMin_nonneg.trans_lt ht.1) hp).ne').mono
              (hU_sub.trans hint_eq.symm.subset)
      exact (((continuousOn_const.sub continuousOn_fst).mul
        (h1.comp continuousOn_snd fun _ hp ↦ hp.2)).add
        (continuousOn_fst.mul (h2.comp continuousOn_snd fun _ hp ↦ hp.2))).mul hinv_factor_cont
    refine ⟨hB0_props, hy_s_cont, hdy_ds_cont, hdy_dt_cont, fun s t ↦ rfl, fun t ht ↦ ?_⟩
    have ht_int := hU_sub ht
    obtain ⟨hy_int, hLy, _⟩ := hy_U_props t ht
    have hLy' : L_F (y_η η t) = L_F t + J_η η t := hLy
    have hy0 : y_s 0 t = t := by
      dsimp only [y_s]; rw [zero_mul, add_zero]; exact hL_inv_left t ht_int
    have hy1 : y_s 1 t = y_η η t := by
      dsimp only [y_s]; rw [one_mul, ← hLy']; exact hL_inv_left (y_η η t) hy_int
    refine ⟨hy0, hy1, fun s hs ↦ ?_⟩
    obtain ⟨hz_RL, hz_uIcc⟩ := hz_in_RL s hs t ht
    have hys_int : y_s s t ∈ F.interiorInterval := (hL_inv_right _ hz_RL).1
    have hys_bounds : min t (y_η η t) ≤ y_s s t ∧ y_s s t ≤ max t (y_η η t) := by
      have ht_RL : L_F t ∈ L_F '' F.interiorInterval := ⟨t, ht_int, rfl⟩
      have hy_RL : L_F (y_η η t) ∈ L_F '' F.interiorInterval := ⟨y_η η t, hy_int, rfl⟩
      have hl1 : L_inv (L_F t) = t := hL_inv_left t ht_int
      have hl2 : L_inv (L_F (y_η η t)) = y_η η t := hL_inv_left (y_η η t) hy_int
      dsimp only [y_s]
      rcases le_total t (y_η η t) with hle | hge
      · have hL_le := hL_mono.monotoneOn ht_int hy_int hle
        rw [uIcc_of_le hL_le] at hz_uIcc
        rw [min_eq_left hle, max_eq_right hle]
        have hlo := hL_inv_mono.monotoneOn ht_RL hz_RL hz_uIcc.1
        have hhi := hL_inv_mono.monotoneOn hz_RL hy_RL hz_uIcc.2
        rw [hl1] at hlo; rw [hl2] at hhi
        exact ⟨hlo, hhi⟩
      · have hL_ge := hL_mono.monotoneOn hy_int ht_int hge
        rw [uIcc_of_ge hL_ge] at hz_uIcc
        rw [min_eq_right hge, max_eq_left hge]
        have hlo := hL_inv_mono.monotoneOn hy_RL hz_RL hz_uIcc.1
        have hhi := hL_inv_mono.monotoneOn hz_RL ht_RL hz_uIcc.2
        rw [hl2] at hlo; rw [hl1] at hhi
        exact ⟨hlo, hhi⟩
    have hd_s : HasDerivAt (fun s' ↦ y_s s' t) (dy_ds s t) s := by
      have hd_in : HasDerivAt (fun s' ↦ L_F t + s' * J_η η t) (J_η η t) s :=
        ((hasDerivAt_const s (L_F t)).add ((hasDerivAt_id s).mul_const (J_η η t))).congr_deriv
          (by ring)
      exact ((hL_inv_reg _ hz_RL).2.comp s hd_in).congr_deriv (by dsimp [dy_ds, y_s]; ring)
    have hd_t : HasDerivAt (fun t' ↦ y_s s t') (dy_dt s t) t := by
      have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
      have hd_in : HasDerivAt (fun t' ↦ L_F t' + s * J_η η t')
          ((1 - s) * (F.f t / (t * F.survivalFn t)) +
            s * ((F_can η).f t / (t * (F_can η).survivalFn t))) t :=
        ((hL_deriv_eq t ht_int).1.add
          (((hshift_props η hη t ht_int).2.2.2.2.1).const_mul s)).congr_deriv
          (by field_simp [ht_pos.ne']; ring)
      exact ((hL_inv_reg _ hz_RL).2.comp t hd_in).congr_deriv (by dsimp [dy_dt, y_s]; ring)
    have hfb := hf_surv_bounds η hη t ht_int
    have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
    have hf_pos := F.f_pos t ht_int.1 ht_int.2
    have hS_pos := F.survivalFn_pos ht_int.2
    have hSη_pos : 0 < (F_can η).survivalFn t := by linarith [hfb.2.2.1]
    have hinv_pos : 0 < y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t) :=
      div_pos (mul_pos (F.θMin_nonneg.trans_lt hys_int.1) (F.survivalFn_pos hys_int.2))
        (F.f_pos _ hys_int.1 hys_int.2)
    have hrat_lo : (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) ≤
        (F_can η).f t / (t * (F_can η).survivalFn t) := by
      rw [le_div_iff₀ (mul_pos ht_pos hSη_pos)]
      have hle_S : t * (F_can η).survivalFn t ≤ (5 / 4 : ℝ) * (t * F.survivalFn t) := by
        nlinarith [hfb.2.2.2]
      calc (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) * (t * (F_can η).survivalFn t)
          ≤ (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) * ((5 / 4 : ℝ) * (t * F.survivalFn t)) :=
            mul_le_mul_of_nonneg_left hle_S (by positivity)
        _ = (3 / 4 : ℝ) * F.f t := by field_simp [(mul_pos ht_pos hS_pos).ne']
        _ ≤ (F_can η).f t := hfb.1
    have hcomb_lo : (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) ≤
        (1 - s) * (F.f t / (t * F.survivalFn t)) +
          s * ((F_can η).f t / (t * (F_can η).survivalFn t)) := by
      have hbase_pos : 0 < F.f t / (t * F.survivalFn t) := div_pos hf_pos (mul_pos ht_pos hS_pos)
      have hs_mul := mul_le_mul_of_nonneg_left hrat_lo hs.1
      have h1s : (3 / 5 : ℝ) * (1 - s) * (F.f t / (t * F.survivalFn t)) ≤
          (1 - s) * (F.f t / (t * F.survivalFn t)) := by
        nlinarith [hs.2, hbase_pos]
      linarith
    have hdy_dt_ge : (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) *
        (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t)) ≤ dy_dt s t :=
      mul_le_mul_of_nonneg_right hcomb_lo hinv_pos.le
    have hdy_dt_pos : 0 < dy_dt s t :=
      (mul_pos (mul_pos (by norm_num) (div_pos hf_pos (mul_pos ht_pos hS_pos))) hinv_pos).trans_le
        hdy_dt_ge
    have hJ_le : |J_η η t| ≤ 4 * K * |η| / t := by
      have h4K := (hshift_props η hη t ht_int).2.2.2.1
      rw [le_div_iff₀ ht_pos]
      calc |J_η η t| * t = |t * J_η η t| := by rw [abs_mul, abs_of_pos ht_pos, mul_comm]
        _ ≤ 4 * K * |η| := h4K
    have haη_le : (F_can η).f t / (F_can η).survivalFn t ≤
        (5 / 3 : ℝ) * (F.f t / F.survivalFn t) := by
      rw [div_le_iff₀ hSη_pos]
      calc (F_can η).f t ≤ (5 / 4 : ℝ) * F.f t := hfb.2.1
        _ = (5 / 3 : ℝ) * (F.f t / F.survivalFn t) * ((3 / 4 : ℝ) * F.survivalFn t) := by
            field_simp [hS_pos.ne']
        _ ≤ (5 / 3 : ℝ) * (F.f t / F.survivalFn t) * (F_can η).survivalFn t :=
            mul_le_mul_of_nonneg_left hfb.2.2.1 (by positivity)
    have h12K : |dy_ds s t| * ((F_can η).f t / (F_can η).survivalFn t) ≤
        12 * K * |η| * dy_dt s t := by
      dsimp only [dy_ds]
      rw [abs_mul, abs_of_pos hinv_pos]
      calc |J_η η t| * (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t)) *
              ((F_can η).f t / (F_can η).survivalFn t)
          = (|J_η η t| * ((F_can η).f t / (F_can η).survivalFn t)) *
              (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t)) := by ring
        _ ≤ ((4 * K * |η| / t) * ((5 / 3 : ℝ) * (F.f t / F.survivalFn t))) *
              (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t)) := by
            refine mul_le_mul_of_nonneg_right ?_ hinv_pos.le
            exact mul_le_mul hJ_le haη_le (div_nonneg (by linarith [hfb.1]) hSη_pos.le)
              (div_nonneg (by positivity) ht_pos.le)
        _ = (100 / 9 : ℝ) * K * |η| *
              ((3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) *
                (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))) := by ring
        _ ≤ (100 / 9 : ℝ) * K * |η| * dy_dt s t :=
            mul_le_mul_of_nonneg_left hdy_dt_ge (by positivity)
        _ ≤ 12 * K * |η| * dy_dt s t := by
            have hnn : 0 ≤ K * |η| * dy_dt s t := by positivity
            linarith
    exact ⟨hys_int, hys_bounds.1, hys_bounds.2, hd_s, hd_t, hdy_dt_pos, h12K⟩
  refine ⟨hdom_int, hG_dom_cont, hG_dom_min, hG_dom_mono, hG_dom_le_C, hG_dom_deriv, hG_dom_top,
    fun η hη ↦ ⟨_, _, _, hη_interp η hη⟩⟩

private theorem stage1_per_η_tail_bounds (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let x₀_η : ℝ → ℝ := fun η ↦
      (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
    let y_η : ℝ → ℝ → ℝ := fun η x ↦
      F.quantileFn (limitRankMatch (F_can η).quantileFn F.quantileFn ((F_can η).cdfFn x))
    let b_η : ℝ → ℝ → ℝ := fun η x ↦
      ∫ t in x₀_η η..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t)
    let B_0 : ℝ → ℝ → ℝ := fun η x ↦
      plannedExposure (F_can η) x - plannedExposure (F_can η) (x₀_η η)
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let G_dom : ℝ → ℝ := fun y ↦ ∫ z in F.θMin..y, (F.survivalFn z + z * F.f z)
    let C_dom : ℝ := ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z)
    ∀ η ∈ Ioo (-ηBar) ηBar,
      let U_η := {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}
      (∀ x ∈ U_η,
        B_0 η x = ∫ t in x₀_η η..x, t * ((F_can η).f t / (F_can η).survivalFn t) ∧
          0 ≤ B_0 η x ∧
          |b_η η x - B_0 η x| ≤ 12 * K * |η| * (max x (y_η η x) - F.θMin)) ∧
      (∀ R ∈ U_η,
        ∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax},
            |w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x) -
              w_F x * (F_can η).f x * Real.exp (-B_0 η x)| ≤
          12 * K * |η| * (C_dom - G_dom (min R (y_η η R))) +
            15 * K * |η| * F.mean * F.survivalFn R) ∧
      (∀ R_low ∈ U_η,
        ∫ x in Ioo (x₀_η η) R_low,
            |w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x) -
              w_F x * (F_can η).f x * Real.exp (-B_0 η x)| ≤
          12 * K * |η| * G_dom (max R_low (y_η η R_low)) +
            15 * K * |η| * F.mean * (max R_low (y_η η R_low) - F.θMin)) := by
  intro x₀_η y_η b_η B_0 w_F G_dom C_dom η hη U_η
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨_, hdis_props⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  obtain ⟨_, hG_dom_cont, hG_dom_min, hG_dom_mono, hG_dom_le_C, hG_dom_deriv, _, hη_interp⟩ :=
    stage1_dom_and_interp_curve F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
      hF_can_zero_μ
  obtain ⟨hx₀_ho, _, _, hy_U_props, _⟩ := hdis_props η hη
  obtain ⟨y_s, dy_ds, dy_dt, hB0_props, hy_s_cont, hdy_ds_cont, hdy_dt_cont, _, hys_pt⟩ :=
    hη_interp η hη
  have hU_sub : U_η ⊆ F.interiorInterval := fun x hx ↦ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
  let a_η : ℝ → ℝ := fun t ↦ (F_can η).f t / (F_can η).survivalFn t
  refine ?_
  · have ha_η_cont : ContinuousOn a_η U_η := by
      have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
        unfold RegularValueDist.interiorInterval
        rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
      exact ((F_can η).f_continuousOn.div (F_can η).continuous_survivalFn.continuousOn fun t ht ↦
        ((F_can η).survivalFn_pos ht.2).ne').mono (hU_sub.trans hint_eq.symm.subset)
    -- Bound `∫_{x_1}^x |y_η η t - t| * a_η t ≤ 12 * K * |η| * (max x (y_η η x) - F.θMin)`
    have hsub_int_bound : ∀ x₁ x : ℝ, x₁ ∈ U_η → x ∈ U_η → x₁ ≤ x →
        ∫ t in x₁..x, |y_η η t - t| * a_η t ≤
          12 * K * |η| * (max x (y_η η x) - F.θMin) := by
      intro x₁ x hx₁ hx hle
      have hIcc_U : Icc x₁ x ⊆ U_η := fun t ht ↦
        ⟨hx₁.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
      have hrect_sub : Icc (0 : ℝ) 1 ×ˢ Icc x₁ x ⊆ Icc (0 : ℝ) 1 ×ˢ U_η :=
        prod_mono Subset.rfl hIcc_U
      have hpt_t : ∀ t ∈ Icc x₁ x,
          |y_η η t - t| * a_η t ≤ 12 * K * |η| * ∫ s in (0 : ℝ)..1, dy_dt s t := by
        intro t ht
        have ht_U := hIcc_U ht
        obtain ⟨hy0, hy1, hst⟩ := hys_pt t ht_U
        have hs_cont : ContinuousOn (fun s ↦ y_s s t) [[(0 : ℝ), 1]] := by
          rw [uIcc_of_le zero_le_one]
          exact (hy_s_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, ht_U⟩)
        have hds_cont : ContinuousOn (fun s ↦ dy_ds s t) [[(0 : ℝ), 1]] := by
          rw [uIcc_of_le zero_le_one]
          exact (hdy_ds_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, ht_U⟩)
        have hdt_cont : ContinuousOn (fun s ↦ dy_dt s t) [[(0 : ℝ), 1]] := by
          rw [uIcc_of_le zero_le_one]
          exact (hdy_dt_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, ht_U⟩)
        have hftc_s := intervalIntegral.integral_eq_sub_of_hasDeriv_right hs_cont
          (fun s hs ↦ by
            rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
            exact (hst s ⟨hs.1.le, hs.2.le⟩).2.2.2.1.hasDerivWithinAt)
          (hds_cont.intervalIntegrable (μ := volume))
        rw [hy1, hy0] at hftc_s
        have ha_nn : 0 ≤ a_η t := by
          have ht_int := hU_sub ht_U
          have hfb := hf_surv_bounds η hη t ht_int
          exact div_nonneg (by linarith [hfb.1, F.f_pos t ht_int.1 ht_int.2])
            (by linarith [hfb.2.2.1, F.survivalFn_pos ht_int.2])
        rw [← hftc_s, ← Real.norm_eq_abs]
        have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
          (f := fun s ↦ dy_ds s t)
        calc ‖∫ s in (0 : ℝ)..1, dy_ds s t‖ * a_η t
            ≤ (∫ s in (0 : ℝ)..1, |dy_ds s t|) * a_η t := by
              simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hle1 ha_nn
          _ = ∫ s in (0 : ℝ)..1, |dy_ds s t| * a_η t :=
              (intervalIntegral.integral_mul_const _ _).symm
          _ ≤ ∫ s in (0 : ℝ)..1, 12 * K * |η| * dy_dt s t := by
              refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
                (((continuous_abs.comp_continuousOn hds_cont).mul
                  continuousOn_const).intervalIntegrable)
                ((hdt_cont.const_mul _).intervalIntegrable)
                fun s hs ↦ (hst s hs).2.2.2.2.2.2
          _ = 12 * K * |η| * ∫ s in (0 : ℝ)..1, dy_dt s t :=
              intervalIntegral.integral_const_mul _ _
      have hy_cont_Icc : ContinuousOn (y_η η) (Icc x₁ x) :=
        ((hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
          ⟨⟨zero_le_one, le_rfl⟩, hIcc_U ht⟩).congr fun t ht ↦ (hys_pt t (hIcc_U ht)).2.1.symm)
      have hlhs_iv : IntervalIntegrable (fun t ↦ |y_η η t - t| * a_η t) volume x₁ x :=
        ((continuous_abs.comp_continuousOn (hy_cont_Icc.sub continuousOn_id)).mul
          (ha_η_cont.mono hIcc_U) |> fun hc ↦ (uIcc_of_le hle ▸ hc).intervalIntegrable)
      have hdy_dt_swap : ContinuousOn (Function.uncurry fun t s ↦ dy_dt s t)
          (Icc x₁ x ×ˢ Icc (0 : ℝ) 1) :=
        (hdy_dt_cont.mono hrect_sub).comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
      have hrhs_iv : IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..1, dy_dt s t) volume x₁ x :=
        (uIcc_of_le hle ▸ (continuousOn_rect_intervalIntegral hle zero_le_one hdy_dt_swap).1)
          |>.intervalIntegrable
      have hmono_int := intervalIntegral.integral_mono_on hle hlhs_iv
        (hrhs_iv.const_mul (12 * K * |η|)) hpt_t
      rw [intervalIntegral.integral_const_mul,
        swap_rect_intervalIntegral zero_le_one hle (hdy_dt_cont.mono hrect_sub)] at hmono_int
      have hinner_le : ∀ s ∈ Icc (0 : ℝ) 1,
          ∫ t in x₁..x, dy_dt s t ≤ max x (y_η η x) - F.θMin := by
        intro s hs
        have hyt_cont : ContinuousOn (fun t ↦ y_s s t) [[x₁, x]] := by
          rw [uIcc_of_le hle]
          exact hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨hs, hIcc_U ht⟩
        have hdt_cont_x : ContinuousOn (fun t ↦ dy_dt s t) [[x₁, x]] := by
          rw [uIcc_of_le hle]
          exact hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨hs, hIcc_U ht⟩
        have hftc_t := intervalIntegral.integral_eq_sub_of_hasDeriv_right hyt_cont
          (fun t ht ↦ by
            rw [min_eq_left hle, max_eq_right hle] at ht
            exact (hys_pt t (hIcc_U ⟨ht.1.le, ht.2.le⟩)).2.2 s hs |>.2.2.2.2.1.hasDerivWithinAt)
          (hdt_cont_x.intervalIntegrable (μ := volume))
        rw [hftc_t]
        have hhi := (hys_pt x hx).2.2 s hs |>.2.2.1
        have hlo := (hys_pt x₁ hx₁).2.2 s hs |>.1.1.le
        linarith
      have houter_cont := (continuousOn_rect_intervalIntegral zero_le_one hle
        (hdy_dt_cont.mono hrect_sub)).1
      have houter_le : ∫ s in (0 : ℝ)..1, ∫ t in x₁..x, dy_dt s t ≤
          max x (y_η η x) - F.θMin := by
        calc ∫ s in (0 : ℝ)..1, ∫ t in x₁..x, dy_dt s t
            ≤ ∫ _ in (0 : ℝ)..1, (max x (y_η η x) - F.θMin) :=
              intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
                ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ houter_cont).intervalIntegrable)
                intervalIntegrable_const hinner_le
          _ = max x (y_η η x) - F.θMin := by simp
      exact hmono_int.trans (mul_le_mul_of_nonneg_left houter_le (by positivity))
    -- Integrability of `y_η η t * a_η t` and `t * a_η t` on `(x₀_η η, x)` for `x ∈ U_η`
    have hint_eq_F : (F_can η).interiorInterval = F.interiorInterval := by
      unfold RegularValueDist.interiorInterval
      rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
    have hy_aη_int : ∀ x ∈ U_η,
        IntegrableOn (fun t ↦ y_η η t * a_η t) (Ioo (x₀_η η) x) volume ∧
          IntegrableOn (fun t ↦ t * a_η t) (Ioo (x₀_η η) x) volume := by
      intro x hx
      have hsub_U : Ioo (x₀_η η) x ⊆ U_η := fun t ht ↦
        ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
      have hsub_int : Ioo (x₀_η η) x ⊆ (F_can η).interiorInterval :=
        hsub_U.trans (hU_sub.trans hint_eq_F.symm.subset)
      have hy_cont : ContinuousOn (y_η η) U_η :=
        (hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
          ⟨⟨zero_le_one, le_rfl⟩, ht⟩).congr fun t ht ↦ (hys_pt t ht).2.1.symm
      have hy_mono : MonotoneOn (y_η η) U_η := by
        intro z₁ hz₁ z₂ hz₂ hle
        have hIcc_U : Icc z₁ z₂ ⊆ U_η := fun t ht ↦
          ⟨hz₁.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hz₂.2⟩
        have hy1_cont : ContinuousOn (fun t ↦ y_s 1 t) [[z₁, z₂]] := by
          rw [uIcc_of_le hle]
          exact hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨⟨zero_le_one, le_rfl⟩, hIcc_U ht⟩
        have hdt1_cont : ContinuousOn (fun t ↦ dy_dt 1 t) [[z₁, z₂]] := by
          rw [uIcc_of_le hle]
          exact hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨⟨zero_le_one, le_rfl⟩, hIcc_U ht⟩
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hy1_cont
          (fun t ht ↦ by
            rw [min_eq_left hle, max_eq_right hle] at ht
            exact (hys_pt t (hIcc_U ⟨ht.1.le, ht.2.le⟩)).2.2 1 ⟨zero_le_one, le_rfl⟩
              |>.2.2.2.2.1.hasDerivWithinAt)
          (hdt1_cont.intervalIntegrable (μ := volume))
        rw [(hys_pt z₂ hz₂).2.1, (hys_pt z₁ hz₁).2.1] at hftc
        have hnn : 0 ≤ ∫ t in z₁..z₂, dy_dt 1 t :=
          intervalIntegral.integral_nonneg hle fun t ht ↦
            ((hys_pt t (hIcc_U ht)).2.2 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.2.1.le
        linarith
      have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq_F.symm ▸ hU_sub hx
      have hSx_pos : 0 < (F_can η).survivalFn x := (F_can η).survivalFn_pos hx_G₁.2
      have hf_sub_int : IntegrableOn (F_can η).f (Ioo (x₀_η η) x) volume :=
        (F_can η).integrableOn_f.mono_set hsub_int
      refine ⟨(hf_sub_int.const_mul (y_η η x / (F_can η).survivalFn x)).mono'
          (((hy_cont.mono hsub_U).mul (ha_η_cont.mono hsub_U)).aestronglyMeasurable
            measurableSet_Ioo) ?_,
        (hf_sub_int.const_mul (x / (F_can η).survivalFn x)).mono'
          ((continuousOn_id.mul (ha_η_cont.mono hsub_U)).aestronglyMeasurable
            measurableSet_Ioo) ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_U := hsub_U ht
        have ht_G₁ : t ∈ (F_can η).interiorInterval := hsub_int ht
        have hSt_pos : 0 < (F_can η).survivalFn t := (F_can η).survivalFn_pos ht_G₁.2
        have hSt_ge : (F_can η).survivalFn x ≤ (F_can η).survivalFn t :=
          sub_le_sub_left ((cdf (F_can η).μ).mono ht.2.le) 1
        have hyt_nn : 0 ≤ y_η η t := F.θMin_nonneg.trans (hy_U_props t ht_U).1.1.le
        have hyx_nn : 0 ≤ y_η η x := F.θMin_nonneg.trans (hy_U_props x hx).1.1.le
        have hft_nn : 0 ≤ (F_can η).f t := ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
        dsimp only [a_η]
        rw [Real.norm_of_nonneg (mul_nonneg hyt_nn (div_nonneg hft_nn hSt_pos.le)),
          show y_η η t * ((F_can η).f t / (F_can η).survivalFn t) =
            (y_η η t / (F_can η).survivalFn t) * (F_can η).f t by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div₀ hyx_nn (hy_mono ht_U hx ht.2.le) hSx_pos hSt_ge) hft_nn
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_G₁ : t ∈ (F_can η).interiorInterval := hsub_int ht
        have hSt_pos : 0 < (F_can η).survivalFn t := (F_can η).survivalFn_pos ht_G₁.2
        have hSt_ge : (F_can η).survivalFn x ≤ (F_can η).survivalFn t :=
          sub_le_sub_left ((cdf (F_can η).μ).mono ht.2.le) 1
        have ht_nn : 0 ≤ t := F.θMin_nonneg.trans (hU_sub (hsub_U ht)).1.le
        have hx_nn : 0 ≤ x := F.θMin_nonneg.trans (hU_sub hx).1.le
        have hft_nn : 0 ≤ (F_can η).f t := ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
        dsimp only [a_η]
        rw [Real.norm_of_nonneg (mul_nonneg ht_nn (div_nonneg hft_nn hSt_pos.le)),
          show t * ((F_can η).f t / (F_can η).survivalFn t) =
            (t / (F_can η).survivalFn t) * (F_can η).f t by ring]
        exact mul_le_mul_of_nonneg_right (div_le_div₀ hx_nn ht.2.le hSx_pos hSt_ge) hft_nn
    have hinv_seq_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    -- Lower-endpoint approximation helper on `(x₀_η η, c)` for `c ∈ U_η`
    have hlow_tail_lim : ∀ c ∈ U_η, ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioo (x₀_η η) c) volume →
        Tendsto (fun n : ℕ ↦ ∫ t in (x₀_η η + (c - x₀_η η) / ((n : ℝ) + 2))..c, g t)
          atTop (𝓝 (∫ t in x₀_η η..c, g t)) ∧
        Tendsto (fun n : ℕ ↦ ∫ t in x₀_η η..(x₀_η η + (c - x₀_η η) / ((n : ℝ) + 2)), g t)
          atTop (𝓝 0) := by
      intro c hc g hg_int
      let x₁_seq : ℕ → ℝ := fun n ↦ x₀_η η + (c - x₀_η η) / ((n : ℝ) + 2)
      have hx₁_mem : ∀ n : ℕ, x₁_seq n ∈ Ioo (x₀_η η) c := fun n ↦ by
        have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hpos : 0 < c - x₀_η η := sub_pos.mpr hc.1
        exact ⟨by dsimp [x₁_seq]; linarith [div_pos hpos (zero_lt_one.trans hd)],
          by dsimp [x₁_seq]; linarith [div_lt_self hpos hd]⟩
      have hx₁_lim' : Tendsto x₁_seq atTop (𝓝 (x₀_η η)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (c - x₀_η η) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
          simpa using hinv_seq_lim.const_mul (c - x₀_η η)
        have hsum : Tendsto (fun n : ℕ ↦ x₀_η η + (c - x₀_η η) * (1 / ((n : ℝ) + 2)))
            atTop (𝓝 (x₀_η η)) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := x₀_η η)).add h0
        exact hsum.congr fun n ↦ by dsimp [x₁_seq]; ring
      have hrew1 : ∀ n, ∫ t in x₁_seq n..c, g t =
          ∫ t in Ioo (x₀_η η) c, (Ioo (x₁_seq n) c).indicator g t := fun n ↦ by
        rw [intervalIntegral.integral_of_le (hx₁_mem n).2.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_left (hx₁_mem n).1.le)]
      have hlim1 : Tendsto (fun n : ℕ ↦ ∫ t in x₁_seq n..c, g t)
          atTop (𝓝 (∫ t in x₀_η η..c, g t)) := by
        simp_rw [hrew1]
        rw [intervalIntegral.integral_of_le hc.1.le, integral_Ioc_eq_integral_Ioo]
        refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖g t‖)
          (fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioo) hg_int.norm
          (fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self g t) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx₁_lim'.eventually (gt_mem_nhds ht.1)] with n hn
        exact (indicator_of_mem (show t ∈ Ioo (x₁_seq n) c from ⟨hn, ht.2⟩) g).symm
      have hlim2 : Tendsto (fun n : ℕ ↦ ∫ t in x₀_η η..x₁_seq n, g t) atTop (𝓝 0) := by
        have hsplit : ∀ n, ∫ t in x₀_η η..x₁_seq n, g t =
            (∫ t in x₀_η η..c, g t) - ∫ t in x₁_seq n..c, g t := fun n ↦ by
          have hiv1 : IntervalIntegrable g volume (x₀_η η) (x₁_seq n) :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le (hx₁_mem n).1.le).mpr
              (hg_int.mono_set (Ioo_subset_Ioo_right (hx₁_mem n).2.le))
          have hiv2 : IntervalIntegrable g volume (x₁_seq n) c :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le (hx₁_mem n).2.le).mpr
              (hg_int.mono_set (Ioo_subset_Ioo_left (hx₁_mem n).1.le))
          linarith [intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2]
        simp_rw [hsplit]
        simpa using (tendsto_const_nhds (x := ∫ t in x₀_η η..c, g t)).sub hlim1
      exact ⟨hlim1, hlim2⟩
    -- 1. Pointwise bound `|b_η η x - B_0 η x| ≤ 12 * K * |η| * (max x (y_η η x) - F.θMin)`
    have hb_B0_bound : ∀ x ∈ U_η,
        |b_η η x - B_0 η x| ≤ 12 * K * |η| * (max x (y_η η x) - F.θMin) := by
      intro x hx
      obtain ⟨hy_int_x, ht_int_x⟩ := hy_aη_int x hx
      have hB0_eq_x : B_0 η x = ∫ t in x₀_η η..x, t * ((F_can η).f t / (F_can η).survivalFn t) :=
        (hB0_props x hx).1
      have hdiff_eq : b_η η x - B_0 η x = ∫ t in x₀_η η..x, (y_η η t - t) * a_η t := by
        rw [hB0_eq_x]
        dsimp only [b_η]
        rw [← intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr hy_int_x)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr ht_int_x)]
        exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [a_η]; ring
      let x₁_seq : ℕ → ℝ := fun n ↦ x₀_η η + (x - x₀_η η) / ((n : ℝ) + 2)
      have hx₁_mem : ∀ n : ℕ, x₁_seq n ∈ U_η ∧ x₁_seq n ≤ x := fun n ↦ by
        have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hpos : 0 < x - x₀_η η := sub_pos.mpr hx.1
        have hlt : x₁_seq n < x := by dsimp [x₁_seq]; linarith [div_lt_self hpos hd]
        exact ⟨⟨by dsimp [x₁_seq]; linarith [div_pos hpos (zero_lt_one.trans hd)],
          (ENNReal.ofReal_le_ofReal hlt.le).trans_lt hx.2⟩, hlt.le⟩
      have hg_sub_int : IntegrableOn (fun t ↦ (y_η η t - t) * a_η t) (Ioo (x₀_η η) x) volume :=
        (hy_int_x.sub ht_int_x).congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioo
      have hlim_sub := (hlow_tail_lim x hx hg_sub_int).1
      rw [← hdiff_eq] at hlim_sub
      refine le_of_tendsto ((continuous_abs.tendsto _).comp hlim_sub)
        (Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [← Real.norm_eq_abs]
      calc ‖∫ t in x₁_seq n..x, (y_η η t - t) * a_η t‖
          ≤ ∫ t in x₁_seq n..x, ‖(y_η η t - t) * a_η t‖ :=
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) (hx₁_mem n).2
        _ = ∫ t in x₁_seq n..x, |y_η η t - t| * a_η t := by
            refine intervalIntegral.integral_congr ?_
            rw [uIcc_of_le (hx₁_mem n).2]
            intro t ht
            have ht_G₁ : t ∈ (F_can η).interiorInterval :=
              hint_eq_F.symm ▸ hU_sub ⟨(hx₁_mem n).1.1.trans_le ht.1,
                (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg
              ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le ((F_can η).survivalFn_pos ht_G₁.2).le)]
        _ ≤ 12 * K * |η| * (max x (y_η η x) - F.θMin) :=
            hsub_int_bound (x₁_seq n) x (hx₁_mem n).1 hx (hx₁_mem n).2
    -- 2. Compact subinterval `[a, b] ⊆ U_η` stage-1 integral bounds
    let Φ₁ : ℝ → ℝ := fun x ↦ w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x)
    let Φ₀ : ℝ → ℝ := fun x ↦ w_F x * (F_can η).f x * Real.exp (-B_0 η x)
    have hrect_ab : ∀ a b : ℝ, a ∈ U_η → b ∈ U_η → a ≤ b →
        (∫ x in a..b, |Φ₁ x - Φ₀ x| ≤
          12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
            15 * K * |η| * F.mean * F.survivalFn a) ∧
        (∫ x in a..b, |Φ₁ x - Φ₀ x| ≤
          12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
            15 * K * |η| * F.mean * (max b (y_η η b) - F.θMin)) := by
      intro a b ha hb hab
      have hcut_ab : ∀ x₁ ∈ U_η, x₁ ≤ a →
          let B_cut : ℝ → ℝ → ℝ := fun s x ↦ ∫ t in x₁..x, y_s s t * a_η t
          let H_cut : ℝ → ℝ → ℝ := fun s x ↦
            w_F (y_s s x) * (F_can η).f x * Real.exp (-B_cut s x)
          (∫ x in a..b, |H_cut 1 x - H_cut 0 x| ≤
            12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
              15 * K * |η| * F.mean * F.survivalFn a) ∧
          (∫ x in a..b, |H_cut 1 x - H_cut 0 x| ≤
            12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
              15 * K * |η| * F.mean * (max b (y_η η b) - F.θMin)) := by
        intro x₁ hx₁ hx₁a B_cut_let H_cut_let
        have hx₁b : x₁ ≤ b := hx₁a.trans hab
        have hIcc_x₁b : Icc x₁ b ⊆ U_η := fun t ht ↦
          ⟨hx₁.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
        have hIcc_ab : Icc a b ⊆ Icc x₁ b := Icc_subset_Icc_left hx₁a
        have hIcc_ab_U : Icc a b ⊆ U_η := hIcc_ab.trans hIcc_x₁b
        have hrect_x₁b : Icc (0 : ℝ) 1 ×ˢ Icc x₁ b ⊆ Icc (0 : ℝ) 1 ×ˢ U_η :=
          prod_mono Subset.rfl hIcc_x₁b
        have hya_cont : ContinuousOn (Function.uncurry fun s t ↦ y_s s t * a_η t)
            (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
          (hy_s_cont.mono hrect_x₁b).mul
            ((ha_η_cont.mono hIcc_x₁b).comp continuousOn_snd fun _ hp ↦ hp.2)
        have hdysa_cont : ContinuousOn (Function.uncurry fun s t ↦ dy_ds s t * a_η t)
            (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
          (hdy_ds_cont.mono hrect_x₁b).mul
            ((ha_η_cont.mono hIcc_x₁b).comp continuousOn_snd fun _ hp ↦ hp.2)
        obtain ⟨B_cut, hB_cut_def, hB_cut_cont⟩ :
            ∃ B_cut : ℝ → ℝ → ℝ,
              (∀ s x, B_cut s x = ∫ t in x₁..x, y_s s t * a_η t) ∧
              ContinuousOn (Function.uncurry B_cut) (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
          ⟨fun s x ↦ ∫ t in x₁..x, y_s s t * a_η t, fun _ _ ↦ rfl,
            (continuousOn_rect_intervalIntegral zero_le_one hx₁b hya_cont).2⟩
        obtain ⟨dB_ds, hdB_ds_def, hdB_ds_cont⟩ :
            ∃ dB_ds : ℝ → ℝ → ℝ,
              (∀ s x, dB_ds s x = ∫ t in x₁..x, dy_ds s t * a_η t) ∧
              ContinuousOn (Function.uncurry dB_ds) (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
          ⟨fun s x ↦ ∫ t in x₁..x, dy_ds s t * a_η t, fun _ _ ↦ rfl,
            (continuousOn_rect_intervalIntegral zero_le_one hx₁b hdysa_cont).2⟩
        have hfη_cont_x₁b : ContinuousOn (F_can η).f (Icc x₁ b) :=
          (F_can η).f_continuousOn.mono (hIcc_x₁b.trans (hU_sub.trans hint_eq_F.symm.subset))
        have hys_mem_int : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc x₁ b, y_s p.1 p.2 ∈ F.interiorInterval :=
          fun p hp ↦ ((hys_pt p.2 (hIcc_x₁b hp.2)).2.2 p.1 hp.1).1
        have hw_ys_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w_F (y_s p.1 p.2))
            (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
          (hy_s_cont.mono hrect_x₁b).mul
            (F.continuous_survivalFn.comp_continuousOn (hy_s_cont.mono hrect_x₁b))
        obtain ⟨H_cut, hH_cut_def, hH_cut_cont⟩ :
            ∃ H_cut : ℝ → ℝ → ℝ,
              (∀ s x, H_cut s x = w_F (y_s s x) * (F_can η).f x * Real.exp (-B_cut s x)) ∧
              ContinuousOn (Function.uncurry H_cut) (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
          ⟨fun s x ↦ w_F (y_s s x) * (F_can η).f x * Real.exp (-B_cut s x), fun _ _ ↦ rfl,
            (hw_ys_cont.mul (hfη_cont_x₁b.comp continuousOn_snd fun _ hp ↦ hp.2)).mul
              (Real.continuous_exp.comp_continuousOn hB_cut_cont.neg)⟩
        obtain ⟨dH_ds, hdH_ds_def, hdH_ds_cont⟩ :
            ∃ dH_ds : ℝ → ℝ → ℝ,
              (∀ s x, dH_ds s x =
                ((F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)) * dy_ds s x -
                  w_F (y_s s x) * dB_ds s x) * (F_can η).f x * Real.exp (-B_cut s x)) ∧
              ContinuousOn (Function.uncurry dH_ds) (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) := by
          refine ⟨_, fun _ _ ↦ rfl, ?_⟩
          have hwf' : ContinuousOn
              (fun p : ℝ × ℝ ↦ F.survivalFn (y_s p.1 p.2) - y_s p.1 p.2 * F.f (y_s p.1 p.2))
              (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
            (F.continuous_survivalFn.comp_continuousOn (hy_s_cont.mono hrect_x₁b)).sub
              ((hy_s_cont.mono hrect_x₁b).mul
                (F.f_continuousOn.comp (hy_s_cont.mono hrect_x₁b) hys_mem_int))
          exact (((hwf'.mul (hdy_ds_cont.mono hrect_x₁b)).sub
            (hw_ys_cont.mul hdB_ds_cont)).mul
              (hfη_cont_x₁b.comp continuousOn_snd fun _ hp ↦ hp.2)).mul
                (Real.continuous_exp.comp_continuousOn hB_cut_cont.neg)
        have hH_let_eq : ∀ s x, H_cut_let s x = H_cut s x := fun s x ↦ by
          dsimp only [H_cut_let, B_cut_let]; rw [hH_cut_def, hB_cut_def]
        have hB_cut_deriv_s : ∀ x ∈ Icc x₁ b, ∀ s ∈ Ioo (0 : ℝ) 1,
            HasDerivAt (fun s' ↦ B_cut s' x) (dB_ds s x) s := by
          intro x hx s hs
          have hx₁x : x₁ ≤ x := hx.1
          have hdB_s_cont : ContinuousOn (fun u ↦ dB_ds u x) (Icc (0 : ℝ) 1) :=
            hdB_ds_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, hx⟩
          have hB_eq : ∀ u ∈ Icc (0 : ℝ) 1,
              B_cut u x = B_cut 0 x + ∫ v in (0 : ℝ)..u, dB_ds v x := by
            intro u hu
            have hrect_ux : Icc (0 : ℝ) u ×ˢ Icc x₁ x ⊆ Icc (0 : ℝ) 1 ×ˢ Icc x₁ b :=
              prod_mono (Icc_subset_Icc_right hu.2) (Icc_subset_Icc_right hx.2)
            simp_rw [hdB_ds_def _ x]
            rw [show ∫ v in (0 : ℝ)..u, ∫ t in x₁..x, dy_ds v t * a_η t =
                ∫ t in x₁..x, ∫ v in (0 : ℝ)..u, dy_ds v t * a_η t from
              (swap_rect_intervalIntegral hu.1 hx₁x (hdysa_cont.mono hrect_ux)).symm]
            have hcongr : ∫ t in x₁..x, (∫ v in (0 : ℝ)..u, dy_ds v t * a_η t) =
                ∫ t in x₁..x, (y_s u t * a_η t - y_s 0 t * a_η t) := by
              refine intervalIntegral.integral_congr ?_
              rw [uIcc_of_le hx₁x]
              intro t ht
              have ht_U := hIcc_x₁b ⟨ht.1, ht.2.trans hx.2⟩
              have hys_u_cont : ContinuousOn (fun v ↦ y_s v t) [[(0 : ℝ), u]] := by
                rw [uIcc_of_le hu.1]
                exact hy_s_cont.comp (continuousOn_id.prodMk continuousOn_const)
                  fun v hv ↦ ⟨⟨hv.1, hv.2.trans hu.2⟩, ht_U⟩
              have hdys_u_cont : ContinuousOn (fun v ↦ dy_ds v t) [[(0 : ℝ), u]] := by
                rw [uIcc_of_le hu.1]
                exact hdy_ds_cont.comp (continuousOn_id.prodMk continuousOn_const)
                  fun v hv ↦ ⟨⟨hv.1, hv.2.trans hu.2⟩, ht_U⟩
              have hftc_u := intervalIntegral.integral_eq_sub_of_hasDeriv_right hys_u_cont
                (fun v hv ↦ by
                  rw [min_eq_left hu.1, max_eq_right hu.1] at hv
                  exact ((hys_pt t ht_U).2.2 v ⟨hv.1.le, hv.2.le.trans hu.2⟩)
                    |>.2.2.2.1.hasDerivWithinAt)
                (hdys_u_cont.intervalIntegrable (μ := volume))
              dsimp only
              rw [intervalIntegral.integral_mul_const, hftc_u]; ring
            rw [hcongr]
            have hc_u : ContinuousOn (fun t ↦ y_s u t * a_η t) [[x₁, x]] := by
              rw [uIcc_of_le hx₁x]
              exact hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun t ht ↦ ⟨hu, ht.1, ht.2.trans hx.2⟩
            have hc_0 : ContinuousOn (fun t ↦ y_s 0 t * a_η t) [[x₁, x]] := by
              rw [uIcc_of_le hx₁x]
              exact hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun t ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht.1, ht.2.trans hx.2⟩
            have hiv_u : IntervalIntegrable (fun t ↦ y_s u t * a_η t) volume x₁ x :=
              hc_u.intervalIntegrable
            have hiv_0 : IntervalIntegrable (fun t ↦ y_s 0 t * a_η t) volume x₁ x :=
              hc_0.intervalIntegrable
            rw [intervalIntegral.integral_sub hiv_u hiv_0, hB_cut_def u x, hB_cut_def 0 x]; ring
          have hd_prim : HasDerivAt (fun s' ↦ ∫ v in (0 : ℝ)..s', dB_ds v x) (dB_ds s x) s :=
            intervalIntegral.integral_hasDerivAt_right
              ((uIcc_of_le hs.1.le ▸ hdB_s_cont.mono (Icc_subset_Icc_right hs.2.le))
                |>.intervalIntegrable)
              (hdB_s_cont.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo s hs)
              (hdB_s_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
          exact ((hasDerivAt_const s (B_cut 0 x)).add hd_prim).congr_of_eventuallyEq
            (eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hB_eq)
            |>.congr_deriv (zero_add _)
        have hH_diff_le : ∀ x ∈ Icc a b,
            |H_cut 1 x - H_cut 0 x| ≤ ∫ s in (0 : ℝ)..1, |dH_ds s x| := by
          intro x hx
          have hx_x₁b := hIcc_ab hx
          have hx_U := hIcc_ab_U hx
          have hH_s_cont : ContinuousOn (fun s ↦ H_cut s x) [[(0 : ℝ), 1]] := by
            rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
            exact hH_cut_cont.comp
              ((continuousOn_id (s := Icc (0 : ℝ) 1)).prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, hx_x₁b⟩
          have hdH_s_cont : ContinuousOn (fun s ↦ dH_ds s x) [[(0 : ℝ), 1]] := by
            rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
            exact hdH_ds_cont.comp
              ((continuousOn_id (s := Icc (0 : ℝ) 1)).prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, hx_x₁b⟩
          have hftc_H := intervalIntegral.integral_eq_sub_of_hasDeriv_right hH_s_cont
            (fun s hs ↦ by
              rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
              have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
              have hys_int := ((hys_pt x hx_U).2.2 s hs_Icc).1
              have hd_ys := ((hys_pt x hx_U).2.2 s hs_Icc).2.2.2.1
              have hd_w : HasDerivAt w_F (F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x))
                  (y_s s x) :=
                ((hasDerivAt_id (y_s s x)).mul (hasDerivAt_survivalFn F hys_int)).congr_deriv
                  (by dsimp; ring)
              have hd_wys := hd_w.comp s hd_ys
              have hd_exp := ((hB_cut_deriv_s x hx_x₁b s hs).neg).exp
              have hd_H : HasDerivAt (fun s' ↦ H_cut s' x) (dH_ds s x) s :=
                (((hd_wys.mul_const ((F_can η).f x)).mul hd_exp).congr_of_eventuallyEq
                  (Eventually.of_forall fun s' ↦ hH_cut_def s' x)).congr_deriv
                  (by rw [hdH_ds_def s x]; dsimp [w_F]; ring)
              exact hd_H.hasDerivWithinAt)
            (hdH_s_cont.intervalIntegrable (μ := volume))
          rw [← hftc_H, ← Real.norm_eq_abs]
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
              (f := fun s ↦ dH_ds s x)
        have hrect_ab_sub : Icc (0 : ℝ) 1 ×ˢ Icc a b ⊆ Icc (0 : ℝ) 1 ×ˢ Icc x₁ b :=
          prod_mono Subset.rfl hIcc_ab
        have habs_dH_cont : ContinuousOn (Function.uncurry fun s x ↦ |dH_ds s x|)
            (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
          continuous_abs.comp_continuousOn (hdH_ds_cont.mono hrect_ab_sub)
        have habs_dH_swap : ContinuousOn (Function.uncurry fun x s ↦ |dH_ds s x|)
            (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
          habs_dH_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
        have hlhs_H_iv : IntervalIntegrable (fun x ↦ |H_cut 1 x - H_cut 0 x|) volume a b := by
          have hc1 : ContinuousOn (fun x ↦ H_cut 1 x) (Icc a b) :=
            hH_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, hIcc_ab hx⟩
          have hc0 : ContinuousOn (fun x ↦ H_cut 0 x) (Icc a b) :=
            hH_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun x hx ↦ ⟨⟨le_rfl, zero_le_one⟩, hIcc_ab hx⟩
          exact (uIcc_of_le hab ▸ (continuous_abs.comp_continuousOn (hc1.sub hc0)))
            |>.intervalIntegrable
        have hrhs_H_iv : IntervalIntegrable (fun x ↦ ∫ s in (0 : ℝ)..1, |dH_ds s x|)
            volume a b :=
          (uIcc_of_le hab ▸ (continuousOn_rect_intervalIntegral hab zero_le_one habs_dH_swap).1)
            |>.intervalIntegrable
        have hstep1 : ∫ x in a..b, |H_cut 1 x - H_cut 0 x| ≤
            ∫ s in (0 : ℝ)..1, ∫ x in a..b, |dH_ds s x| := by
          rw [← swap_rect_intervalIntegral zero_le_one hab habs_dH_cont]
          exact intervalIntegral.integral_mono_on hab hlhs_H_iv hrhs_H_iv hH_diff_le
        -- Bound `∫ x in a..b, |dH_ds s x|` for each `s ∈ Icc 0 1`
        have hs_inner_bounds : ∀ s ∈ Icc (0 : ℝ) 1,
            (∫ x in a..b, |dH_ds s x| ≤
              12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
                15 * K * |η| * F.mean * F.survivalFn a) ∧
            (∫ x in a..b, |dH_ds s x| ≤
              12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
                15 * K * |η| * F.mean * (max b (y_η η b) - F.θMin)) := by
          intro s hs
          let termA : ℝ → ℝ := fun x ↦
            12 * K * |η| * ((F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) * dy_dt s x)
          let termB_up : ℝ → ℝ := fun x ↦
            15 * K * |η| * F.mean * F.survivalFn a *
              (y_s s x * a_η x * Real.exp (-B_cut s x))
          let termB_lo : ℝ → ℝ := fun x ↦
            15 * K * |η| * F.mean * (max b (y_η η b) - F.θMin) * (F_can η).f x
          have hB_cut_nn : ∀ x ∈ Icc x₁ b, 0 ≤ B_cut s x := by
            intro x hx
            rw [hB_cut_def s x]
            refine intervalIntegral.integral_nonneg hx.1 fun t ht ↦ ?_
            have ht_U := hIcc_x₁b ⟨ht.1, ht.2.trans hx.2⟩
            have hys_t := ((hys_pt t ht_U).2.2 s hs).1
            have ht_G₁ : t ∈ (F_can η).interiorInterval := hint_eq_F.symm ▸ hU_sub ht_U
            exact mul_nonneg (F.θMin_nonneg.trans hys_t.1.le)
              (div_nonneg ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
                ((F_can η).survivalFn_pos ht_G₁.2).le)
          have hdB_le : ∀ x ∈ Icc a b, |dB_ds s x| ≤ 12 * K * |η| * (y_s s x - y_s s x₁) := by
            intro x hx
            have hx_x₁b := hIcc_ab hx
            have hx₁x : x₁ ≤ x := hx_x₁b.1
            have hdysa_t_cont : ContinuousOn (fun t ↦ dy_ds s t * a_η t) (Icc x₁ x) :=
              hdysa_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun t ht ↦ ⟨hs, ht.1, ht.2.trans hx_x₁b.2⟩
            have hdt_t_cont : ContinuousOn (fun t ↦ dy_dt s t) [[x₁, x]] := by
              rw [uIcc_of_le hx₁x]
              exact hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun t ht ↦ ⟨hs, hIcc_x₁b ⟨ht.1, ht.2.trans hx_x₁b.2⟩⟩
            have hys_t_cont : ContinuousOn (fun t ↦ y_s s t) [[x₁, x]] := by
              rw [uIcc_of_le hx₁x]
              exact hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun t ht ↦ ⟨hs, hIcc_x₁b ⟨ht.1, ht.2.trans hx_x₁b.2⟩⟩
            have hftc_y := intervalIntegral.integral_eq_sub_of_hasDeriv_right hys_t_cont
              (fun t ht ↦ by
                rw [min_eq_left hx₁x, max_eq_right hx₁x] at ht
                exact ((hys_pt t (hIcc_x₁b ⟨ht.1.le, ht.2.le.trans hx_x₁b.2⟩)).2.2 s hs)
                  |>.2.2.2.2.1.hasDerivWithinAt)
              (hdt_t_cont.intervalIntegrable (μ := volume))
            rw [hdB_ds_def s x, ← Real.norm_eq_abs]
            calc ‖∫ t in x₁..x, dy_ds s t * a_η t‖
                ≤ ∫ t in x₁..x, ‖dy_ds s t * a_η t‖ :=
                  intervalIntegral.norm_integral_le_integral_norm (μ := volume) hx₁x
              _ ≤ ∫ t in x₁..x, 12 * K * |η| * dy_dt s t := by
                  refine intervalIntegral.integral_mono_on hx₁x
                    ((uIcc_of_le hx₁x ▸ hdysa_t_cont.norm).intervalIntegrable)
                    ((hdt_t_cont.const_mul _).intervalIntegrable) fun t ht ↦ ?_
                  have ht_U := hIcc_x₁b ⟨ht.1, ht.2.trans hx_x₁b.2⟩
                  have ht_G₁ : t ∈ (F_can η).interiorInterval := hint_eq_F.symm ▸ hU_sub ht_U
                  have ha_nn : 0 ≤ a_η t := div_nonneg ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
                    ((F_can η).survivalFn_pos ht_G₁.2).le
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_nn]
                  exact ((hys_pt t ht_U).2.2 s hs).2.2.2.2.2.2
              _ = 12 * K * |η| * (y_s s x - y_s s x₁) := by
                  rw [intervalIntegral.integral_const_mul, hftc_y]
          have hpt_split : ∀ x ∈ Icc a b,
              |dH_ds s x| ≤ termA x +
                w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) := by
            intro x hx
            have hx_U := hIcc_ab_U hx
            have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq_F.symm ▸ hU_sub hx_U
            have hys_int := ((hys_pt x hx_U).2.2 s hs).1
            have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
            have hSη_pos : 0 < (F_can η).survivalFn x := (F_can η).survivalFn_pos hx_G₁.2
            have hSη_le1 : (F_can η).survivalFn x ≤ 1 :=
              sub_le_self 1 (ProbabilityTheory.cdf_nonneg (F_can η).μ x)
            have hexp_pos : 0 ≤ Real.exp (-B_cut s x) := (Real.exp_pos _).le
            have hexp_le1 : Real.exp (-B_cut s x) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB_cut_nn x (hIcc_ab hx)))
            have hw_nn : 0 ≤ w_F (y_s s x) :=
              mul_nonneg (F.θMin_nonneg.trans hys_int.1.le) (F.survivalFn_pos hys_int.2).le
            have hwf'_le : |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| ≤
                F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x) := by
              have h1 : 0 ≤ F.survivalFn (y_s s x) := (F.survivalFn_pos hys_int.2).le
              have h2 : 0 ≤ y_s s x * F.f (y_s s x) :=
                mul_nonneg (F.θMin_nonneg.trans hys_int.1.le)
                  (F.f_pos _ hys_int.1 hys_int.2).le
              exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
            have hf_le_a : (F_can η).f x * Real.exp (-B_cut s x) ≤ a_η x := by
              calc (F_can η).f x * Real.exp (-B_cut s x)
                  ≤ (F_can η).f x * 1 := mul_le_mul_of_nonneg_left hexp_le1 hfη_nn
                _ = (F_can η).f x := mul_one _
                _ ≤ (F_can η).f x / (F_can η).survivalFn x := by
                    rw [le_div_iff₀ hSη_pos]
                    exact (mul_le_mul_of_nonneg_left hSη_le1 hfη_nn).trans_eq (mul_one _)
            have hA_le : |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| *
                (F_can η).f x * Real.exp (-B_cut s x) ≤ termA x := by
              calc |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| *
                      (F_can η).f x * Real.exp (-B_cut s x)
                  = |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| *
                      (|dy_ds s x| * ((F_can η).f x * Real.exp (-B_cut s x))) := by ring
                _ ≤ (F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) *
                      (|dy_ds s x| * a_η x) := by
                    refine mul_le_mul hwf'_le
                      (mul_le_mul_of_nonneg_left hf_le_a (abs_nonneg _))
                      (mul_nonneg (abs_nonneg _) (mul_nonneg hfη_nn hexp_pos)) ?_
                    exact add_nonneg (F.survivalFn_pos hys_int.2).le
                      (mul_nonneg (F.θMin_nonneg.trans hys_int.1.le)
                        (F.f_pos _ hys_int.1 hys_int.2).le)
                _ ≤ (F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) *
                      (12 * K * |η| * dy_dt s x) := by
                    refine mul_le_mul_of_nonneg_left (((hys_pt x hx_U).2.2 s hs).2.2.2.2.2.2) ?_
                    exact add_nonneg (F.survivalFn_pos hys_int.2).le
                      (mul_nonneg (F.θMin_nonneg.trans hys_int.1.le)
                        (F.f_pos _ hys_int.1 hys_int.2).le)
                _ = termA x := by dsimp [termA]; ring
            rw [hdH_ds_def s x, abs_mul, abs_mul, abs_of_nonneg hfη_nn, abs_of_nonneg hexp_pos]
            have htri : |(F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)) * dy_ds s x -
                w_F (y_s s x) * dB_ds s x| ≤
              |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| +
                w_F (y_s s x) * |dB_ds s x| := by
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hw_nn]
            calc |(F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)) * dy_ds s x -
                    w_F (y_s s x) * dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x)
                ≤ (|F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| +
                    w_F (y_s s x) * |dB_ds s x|) * ((F_can η).f x * Real.exp (-B_cut s x)) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_right htri (mul_nonneg hfη_nn hexp_pos)
              _ = |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| *
                    (F_can η).f x * Real.exp (-B_cut s x) +
                    w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) := by ring
              _ ≤ termA x +
                    w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) := by
                  linarith [hA_le]
          have hpt_up : ∀ x ∈ Icc a b, |dH_ds s x| ≤ termA x + termB_up x := by
            intro x hx
            have hx_U := hIcc_ab_U hx
            have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq_F.symm ▸ hU_sub hx_U
            have hys_int := ((hys_pt x hx_U).2.2 s hs).1
            have hys_x₁_nn : 0 ≤ y_s s x₁ := F.θMin_nonneg.trans ((hys_pt x₁ hx₁).2.2 s hs).1.1.le
            have hw_le : w_F (y_s s x) ≤ F.mean := hmean_le _ ⟨hys_int.1.le, hys_int.2⟩
            have hSη_le : (F_can η).survivalFn x ≤ (5 / 4 : ℝ) * F.survivalFn a := by
              have hmono_S : (F_can η).survivalFn x ≤ (F_can η).survivalFn a :=
                sub_le_sub_left ((cdf (F_can η).μ).mono hx.1) 1
              exact hmono_S.trans (hf_surv_bounds η hη a (hU_sub ha)).2.2.2
            have hSη_pos : 0 < (F_can η).survivalFn x := (F_can η).survivalFn_pos hx_G₁.2
            have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
            have hexp_nn : 0 ≤ Real.exp (-B_cut s x) := (Real.exp_pos _).le
            have hB_le : w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) ≤
                termB_up x := by
              have hdB_x : |dB_ds s x| ≤ 12 * K * |η| * y_s s x :=
                (hdB_le x hx).trans (mul_le_mul_of_nonneg_left
                  (sub_le_self _ hys_x₁_nn) (by positivity))
              calc w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x)
                  ≤ F.mean * (12 * K * |η| * y_s s x) *
                      ((F_can η).f x * Real.exp (-B_cut s x)) := by
                    rw [mul_assoc (w_F _ * _)]
                    refine mul_le_mul_of_nonneg_right (mul_le_mul hw_le hdB_x (abs_nonneg _)
                      F.mean_nonneg) (mul_nonneg hfη_nn hexp_nn)
                _ = 12 * K * |η| * F.mean * (F_can η).survivalFn x *
                      (y_s s x * a_η x * Real.exp (-B_cut s x)) := by
                    dsimp [a_η]; field_simp [hSη_pos.ne']
                _ ≤ 12 * K * |η| * F.mean * ((5 / 4 : ℝ) * F.survivalFn a) *
                      (y_s s x * a_η x * Real.exp (-B_cut s x)) := by
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hSη_le
                        (mul_nonneg (by positivity) F.mean_nonneg)) ?_
                    exact mul_nonneg (mul_nonneg (F.θMin_nonneg.trans hys_int.1.le)
                      (div_nonneg hfη_nn hSη_pos.le)) hexp_nn
                _ = termB_up x := by dsimp [termB_up]; ring
            linarith [hpt_split x hx, hB_le]
          have hpt_lo : ∀ x ∈ Icc a b, |dH_ds s x| ≤ termA x + termB_lo x := by
            intro x hx
            have hx_U := hIcc_ab_U hx
            have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq_F.symm ▸ hU_sub hx_U
            have hys_int := ((hys_pt x hx_U).2.2 s hs).1
            have hw_le : w_F (y_s s x) ≤ F.mean := hmean_le _ ⟨hys_int.1.le, hys_int.2⟩
            have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
            have hexp_nn : 0 ≤ Real.exp (-B_cut s x) := (Real.exp_pos _).le
            have hexp_le1 : Real.exp (-B_cut s x) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB_cut_nn x (hIcc_ab hx)))
            have hys_xb : y_s s x ≤ y_s s b := by
              have hys_cont_xb : ContinuousOn (fun t ↦ y_s s t) [[x, b]] := by
                rw [uIcc_of_le hx.2]
                exact hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
                  fun t ht ↦ ⟨hs, hIcc_ab_U ⟨hx.1.trans ht.1, ht.2⟩⟩
              have hdt_cont_xb : ContinuousOn (fun t ↦ dy_dt s t) [[x, b]] := by
                rw [uIcc_of_le hx.2]
                exact hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
                  fun t ht ↦ ⟨hs, hIcc_ab_U ⟨hx.1.trans ht.1, ht.2⟩⟩
              have hftc_xb := intervalIntegral.integral_eq_sub_of_hasDeriv_right hys_cont_xb
                (fun t ht ↦ by
                  rw [min_eq_left hx.2, max_eq_right hx.2] at ht
                  exact ((hys_pt t (hIcc_ab_U ⟨hx.1.trans ht.1.le, ht.2.le⟩)).2.2 s hs)
                    |>.2.2.2.2.1.hasDerivWithinAt)
                (hdt_cont_xb.intervalIntegrable (μ := volume))
              have hnn_xb : 0 ≤ ∫ t in x..b, dy_dt s t :=
                intervalIntegral.integral_nonneg hx.2 fun t ht ↦
                  ((hys_pt t (hIcc_ab_U ⟨hx.1.trans ht.1, ht.2⟩)).2.2 s hs).2.2.2.2.2.1.le
              linarith
            have hdiff_y_le : y_s s x - y_s s x₁ ≤ max b (y_η η b) - F.θMin := by
              have hhi := ((hys_pt b hb).2.2 s hs).2.2.1
              have hlo := ((hys_pt x₁ hx₁).2.2 s hs).1.1.le
              linarith
            have hmax_sub_nn : 0 ≤ max b (y_η η b) - F.θMin := by
              linarith [(hU_sub hb).1.le, le_max_left b (y_η η b)]
            have hB_le : w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) ≤
                termB_lo x := by
              have hdB_x : |dB_ds s x| ≤ 15 * K * |η| * (max b (y_η η b) - F.θMin) := by
                calc |dB_ds s x| ≤ 12 * K * |η| * (y_s s x - y_s s x₁) := hdB_le x hx
                  _ ≤ 12 * K * |η| * (max b (y_η η b) - F.θMin) :=
                      mul_le_mul_of_nonneg_left hdiff_y_le (by positivity)
                  _ ≤ 15 * K * |η| * (max b (y_η η b) - F.θMin) := by
                      have hnn : 0 ≤ K * |η| * (max b (y_η η b) - F.θMin) := by positivity
                      nlinarith
              calc w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x)
                  ≤ F.mean * (15 * K * |η| * (max b (y_η η b) - F.θMin)) *
                      ((F_can η).f x * 1) := by
                    rw [mul_assoc (w_F _ * _)]
                    exact mul_le_mul (mul_le_mul hw_le hdB_x (abs_nonneg _) F.mean_nonneg)
                      (mul_le_mul_of_nonneg_left hexp_le1 hfη_nn)
                      (mul_nonneg hfη_nn hexp_nn) (mul_nonneg F.mean_nonneg (by positivity))
                _ = termB_lo x := by dsimp [termB_lo]; ring
            linarith [hpt_split x hx, hB_le]
          -- Integrate `termA`, `termB_up`, and `termB_lo` on `a..b`
          have hys_ab_cont : ContinuousOn (fun x ↦ y_s s x) (Icc a b) :=
            hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun x hx ↦ ⟨hs, hIcc_ab_U hx⟩
          have htermA_cont : ContinuousOn termA (Icc a b) := by
            have hc1 : ContinuousOn
                (fun x ↦ F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) (Icc a b) :=
              (F.continuous_survivalFn.comp_continuousOn hys_ab_cont).add
                (hys_ab_cont.mul (F.f_continuousOn.comp hys_ab_cont
                  fun x hx ↦ ((hys_pt x (hIcc_ab_U hx)).2.2 s hs).1))
            have hc2 : ContinuousOn (fun x ↦ dy_dt s x) (Icc a b) :=
              hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun x hx ↦ ⟨hs, hIcc_ab_U hx⟩
            exact (hc1.mul hc2).const_mul _
          have hint_termA : ∫ x in a..b, termA x ≤
              12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) := by
            have hG_ys_cont : ContinuousOn (fun x ↦ G_dom (y_s s x)) [[a, b]] := by
              rw [uIcc_of_le hab]
              exact hG_dom_cont.comp hys_ab_cont fun x hx ↦ by
                have hmem := ((hys_pt x (hIcc_ab_U hx)).2.2 s hs).1
                exact ⟨hmem.1.le, hmem.2⟩
            have hdom_ys_cont : ContinuousOn
                (fun x ↦ (F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) * dy_dt s x)
                [[a, b]] := by
              rw [uIcc_of_le hab]
              exact ((F.continuous_survivalFn.comp_continuousOn hys_ab_cont).add
                (hys_ab_cont.mul (F.f_continuousOn.comp hys_ab_cont
                  fun x hx ↦ ((hys_pt x (hIcc_ab_U hx)).2.2 s hs).1))).mul
                (hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
                  fun x hx ↦ ⟨hs, hIcc_ab_U hx⟩)
            have hftc_G := intervalIntegral.integral_eq_sub_of_hasDeriv_right hG_ys_cont
              (fun x hx ↦ by
                rw [min_eq_left hab, max_eq_right hab] at hx
                have hx_U := hIcc_ab_U ⟨hx.1.le, hx.2.le⟩
                have hys_int := ((hys_pt x hx_U).2.2 s hs).1
                exact ((hG_dom_deriv _ hys_int).comp x
                  (((hys_pt x hx_U).2.2 s hs).2.2.2.2.1)).hasDerivWithinAt)
              (hdom_ys_cont.intervalIntegrable (μ := volume))
            dsimp only [termA]
            rw [intervalIntegral.integral_const_mul, hftc_G]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hb_max_ho : max b (y_η η b) ∈ F.halfOpenSupport := by
              rcases le_total b (y_η η b) with hle | hge
              · rw [max_eq_right hle]
                exact ⟨(hy_U_props b hb).1.1.le, (hy_U_props b hb).1.2⟩
              · rw [max_eq_left hge]
                exact ⟨(hU_sub hb).1.le, (hU_sub hb).2⟩
            have ha_min_ho : min a (y_η η a) ∈ F.halfOpenSupport := by
              rcases le_total a (y_η η a) with hle | hge
              · rw [min_eq_left hle]
                exact ⟨(hU_sub ha).1.le, (hU_sub ha).2⟩
              · rw [min_eq_right hge]
                exact ⟨(hy_U_props a ha).1.1.le, (hy_U_props a ha).1.2⟩
            have hhi_G := hG_dom_mono
              ⟨((hys_pt b hb).2.2 s hs).1.1.le, ((hys_pt b hb).2.2 s hs).1.2⟩ hb_max_ho
              ((hys_pt b hb).2.2 s hs).2.2.1
            have hlo_G := hG_dom_mono ha_min_ho
              ⟨((hys_pt a ha).2.2 s hs).1.1.le, ((hys_pt a ha).2.2 s hs).1.2⟩
              ((hys_pt a ha).2.2 s hs).2.1
            linarith
          have htermB_up_cont : ContinuousOn termB_up (Icc a b) :=
            ((hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun x hx ↦ ⟨hs, hIcc_ab hx⟩).mul
                (Real.continuous_exp.comp_continuousOn
                  ((hB_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
                    fun x hx ↦ ⟨hs, hIcc_ab hx⟩).neg))).const_mul _
          have hint_termB_up : ∫ x in a..b, termB_up x ≤
              15 * K * |η| * F.mean * F.survivalFn a := by
            have hexp_B_cont : ContinuousOn (fun x ↦ -Real.exp (-B_cut s x)) [[a, b]] := by
              rw [uIcc_of_le hab]
              exact (Real.continuous_exp.comp_continuousOn
                ((hB_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
                  fun x hx ↦ ⟨hs, hIcc_ab hx⟩).neg)).neg
            have hderiv_B_cont : ContinuousOn
                (fun x ↦ y_s s x * a_η x * Real.exp (-B_cut s x)) [[a, b]] := by
              rw [uIcc_of_le hab]
              exact (hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun x hx ↦ ⟨hs, hIcc_ab hx⟩).mul
                (Real.continuous_exp.comp_continuousOn
                  ((hB_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
                    fun x hx ↦ ⟨hs, hIcc_ab hx⟩).neg))
            have hftc_exp := intervalIntegral.integral_eq_sub_of_hasDeriv_right hexp_B_cont
              (fun x hx ↦ by
                rw [min_eq_left hab, max_eq_right hab] at hx
                have hx_Icc : x ∈ Icc x₁ b := hIcc_ab ⟨hx.1.le, hx.2.le⟩
                have hya_x_cont : ContinuousOn (fun t ↦ y_s s t * a_η t) (Icc x₁ b) :=
                  hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
                    fun t ht ↦ ⟨hs, ht⟩
                have hd_Bx : HasDerivAt (fun x' ↦ B_cut s x') (y_s s x * a_η x) x := by
                  have hx_in_Ioo : x ∈ Ioo x₁ b := ⟨lt_of_le_of_lt hx₁a hx.1, hx.2⟩
                  have hd_int := intervalIntegral.integral_hasDerivAt_right
                    ((uIcc_of_le hx_Icc.1 ▸ hya_x_cont.mono
                      (Icc_subset_Icc_right hx_Icc.2)).intervalIntegrable)
                    (hya_x_cont.mono Ioo_subset_Icc_self
                      |>.stronglyMeasurableAtFilter isOpen_Ioo x hx_in_Ioo)
                    (hya_x_cont.continuousAt (Icc_mem_nhds hx_in_Ioo.1 hx_in_Ioo.2))
                  exact hd_int.congr_of_eventuallyEq
                    (Eventually.of_forall fun x' ↦ hB_cut_def s x')
                exact (((hd_Bx.neg).exp).neg).congr_deriv (by dsimp; ring) |>.hasDerivWithinAt)
              (hderiv_B_cont.intervalIntegrable (μ := volume))
            dsimp only [termB_up]
            rw [intervalIntegral.integral_const_mul, hftc_exp]
            have hexp_a_le1 : Real.exp (-B_cut s a) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (hB_cut_nn a (hIcc_ab ⟨le_rfl, hab⟩)))
            have hexp_b_nn : 0 ≤ Real.exp (-B_cut s b) := (Real.exp_pos _).le
            have hdiff_le1 : -Real.exp (-B_cut s b) - -Real.exp (-B_cut s a) ≤ 1 := by linarith
            have hSa_nn : 0 ≤ F.survivalFn a := (F.survivalFn_pos ha.2).le
            exact (mul_le_mul_of_nonneg_left hdiff_le1
              (mul_nonneg (mul_nonneg (by positivity) F.mean_nonneg) hSa_nn)).trans_eq
              (mul_one _)
          have htermB_lo_cont : ContinuousOn termB_lo (Icc a b) :=
            (hfη_cont_x₁b.mono hIcc_ab).const_mul _
          have hint_termB_lo : ∫ x in a..b, termB_lo x ≤
              15 * K * |η| * F.mean * (max b (y_η η b) - F.θMin) := by
            have hf_int_le1 : ∫ x in a..b, (F_can η).f x ≤ 1 := by
              have hftc_f := intervalIntegral.integral_eq_sub_of_hasDeriv_right
                ((F_can η).continuous_cdfFn.continuousOn)
                (fun x hx ↦ by
                  rw [min_eq_left hab, max_eq_right hab] at hx
                  have hx_G₁ : x ∈ (F_can η).interiorInterval :=
                    hint_eq_F.symm ▸ hU_sub (hIcc_ab_U ⟨hx.1.le, hx.2.le⟩)
                  exact ((F_can η).hasDerivAt_cdfFn hx_G₁).hasDerivWithinAt)
                ((uIcc_of_le hab ▸ hfη_cont_x₁b.mono hIcc_ab).intervalIntegrable)
              rw [hftc_f]
              have hcdf_le1 : (F_can η).cdfFn b ≤ 1 := ProbabilityTheory.cdf_le_one _ _
              have hcdf_nn : 0 ≤ (F_can η).cdfFn a := ProbabilityTheory.cdf_nonneg _ _
              linarith
            dsimp only [termB_lo]
            rw [intervalIntegral.integral_const_mul]
            have hmax_sub_nn : 0 ≤ max b (y_η η b) - F.θMin := by
              linarith [(hU_sub hb).1.le, le_max_left b (y_η η b)]
            exact (mul_le_mul_of_nonneg_left hf_int_le1
              (mul_nonneg (mul_nonneg (by positivity) F.mean_nonneg) hmax_sub_nn)).trans_eq
              (mul_one _)
          have hdH_ab_iv : IntervalIntegrable (fun x ↦ |dH_ds s x|) volume a b :=
            (uIcc_of_le hab ▸ (habs_dH_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun x hx ↦ ⟨hs, hx⟩)).intervalIntegrable
          have hA_iv : IntervalIntegrable termA volume a b :=
            (uIcc_of_le hab ▸ htermA_cont).intervalIntegrable
          have hB_up_iv : IntervalIntegrable termB_up volume a b :=
            (uIcc_of_le hab ▸ htermB_up_cont).intervalIntegrable
          have hB_lo_iv : IntervalIntegrable termB_lo volume a b :=
            (uIcc_of_le hab ▸ htermB_lo_cont).intervalIntegrable
          refine ⟨?_, ?_⟩
          · calc ∫ x in a..b, |dH_ds s x|
                ≤ ∫ x in a..b, (termA x + termB_up x) :=
                  intervalIntegral.integral_mono_on hab hdH_ab_iv (hA_iv.add hB_up_iv) hpt_up
              _ = (∫ x in a..b, termA x) + ∫ x in a..b, termB_up x :=
                  intervalIntegral.integral_add hA_iv hB_up_iv
              _ ≤ 12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
                    15 * K * |η| * F.mean * F.survivalFn a :=
                  add_le_add hint_termA hint_termB_up
          · calc ∫ x in a..b, |dH_ds s x|
                ≤ ∫ x in a..b, (termA x + termB_lo x) :=
                  intervalIntegral.integral_mono_on hab hdH_ab_iv (hA_iv.add hB_lo_iv) hpt_lo
              _ = (∫ x in a..b, termA x) + ∫ x in a..b, termB_lo x :=
                  intervalIntegral.integral_add hA_iv hB_lo_iv
              _ ≤ 12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
                    15 * K * |η| * F.mean * (max b (y_η η b) - F.θMin) :=
                  add_le_add hint_termA hint_termB_lo
        have houter_dH_iv : IntervalIntegrable (fun s ↦ ∫ x in a..b, |dH_ds s x|) volume 0 1 :=
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
            (continuousOn_rect_intervalIntegral zero_le_one hab habs_dH_cont).1)
            |>.intervalIntegrable
        simp_rw [hH_let_eq 1, hH_let_eq 0]
        refine ⟨hstep1.trans ?_, hstep1.trans ?_⟩
        · calc ∫ s in (0 : ℝ)..1, ∫ x in a..b, |dH_ds s x|
              ≤ ∫ _ in (0 : ℝ)..1,
                  (12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
                    15 * K * |η| * F.mean * F.survivalFn a) :=
                intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) houter_dH_iv
                  intervalIntegrable_const fun s hs ↦ (hs_inner_bounds s hs).1
            _ = _ := by
                rw [intervalIntegral.integral_const, sub_zero, one_smul]
        · calc ∫ s in (0 : ℝ)..1, ∫ x in a..b, |dH_ds s x|
              ≤ ∫ _ in (0 : ℝ)..1,
                  (12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
                    15 * K * |η| * F.mean * (max b (y_η η b) - F.θMin)) :=
                intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) houter_dH_iv
                  intervalIntegrable_const fun s hs ↦ (hs_inner_bounds s hs).2
            _ = _ := by
                rw [intervalIntegral.integral_const, sub_zero, one_smul]
      -- Pass `x₁_n → x₀_η η` using scalar factorization `H_cut_n 1 x = exp(δ₁_n) * Φ₁ x`
      let x₁_seq : ℕ → ℝ := fun n ↦ x₀_η η + (a - x₀_η η) / ((n : ℝ) + 2)
      have hx₁_mem : ∀ n : ℕ, x₁_seq n ∈ U_η ∧ x₁_seq n ≤ a := fun n ↦ by
        have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hpos : 0 < a - x₀_η η := sub_pos.mpr ha.1
        have hlt : x₁_seq n < a := by dsimp [x₁_seq]; linarith [div_lt_self hpos hd]
        exact ⟨⟨by dsimp [x₁_seq]; linarith [div_pos hpos (zero_lt_one.trans hd)],
          (ENNReal.ofReal_le_ofReal hlt.le).trans_lt ha.2⟩, hlt.le⟩
      obtain ⟨hy_int_a, ht_int_a⟩ := hy_aη_int a ha
      let δ₁_seq : ℕ → ℝ := fun n ↦ ∫ t in x₀_η η..x₁_seq n, y_η η t * a_η t
      let δ₀_seq : ℕ → ℝ := fun n ↦ ∫ t in x₀_η η..x₁_seq n, t * a_η t
      have hδ₁_lim : Tendsto δ₁_seq atTop (𝓝 0) := (hlow_tail_lim a ha hy_int_a).2
      have hδ₀_lim : Tendsto δ₀_seq atTop (𝓝 0) := (hlow_tail_lim a ha ht_int_a).2
      have hΦ₁_cont : ContinuousOn Φ₁ (Icc a b) := by
        have hIcc_U : Icc a b ⊆ U_η := fun t ht ↦
          ⟨ha.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
        have hy_c : ContinuousOn (y_η η) (Icc a b) :=
          (hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, hIcc_U hx⟩).congr
            fun x hx ↦ (hys_pt x (hIcc_U hx)).2.1.symm
        have hb_eq_add : ∀ x ∈ Icc a b,
            b_η η x = b_η η a + ∫ t in a..x, y_η η t * a_η t := by
          intro x hx
          obtain ⟨hy_int_x, _⟩ := hy_aη_int x (hIcc_U hx)
          have hiv1 : IntervalIntegrable (fun t ↦ y_η η t * a_η t) volume (x₀_η η) a :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.1.le).mpr hy_int_a
          have hiv2 : IntervalIntegrable (fun t ↦ y_η η t * a_η t) volume a x :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mpr
              (hy_int_x.mono_set (Ioo_subset_Ioo_left ha.1.le))
          dsimp only [b_η]
          linarith [intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2]
        have hb_c : ContinuousOn (b_η η) (Icc a b) := by
          refine ((continuousOn_const (c := b_η η a)).add ?_).congr fun x hx ↦ hb_eq_add x hx
          exact (intervalIntegral.continuousOn_primitive_interval'
            ((uIcc_of_le hab ▸ (hy_c.mul (ha_η_cont.mono hIcc_U))).intervalIntegrable)
            left_mem_uIcc |> fun hc ↦ uIcc_of_le hab ▸ hc)
        exact ((hy_c.mul (F.continuous_survivalFn.comp_continuousOn hy_c)).mul
          ((F_can η).f_continuousOn.mono (hIcc_U.trans (hU_sub.trans hint_eq_F.symm.subset)))).mul
          (Real.continuous_exp.comp_continuousOn hb_c.neg)
      have hΦ₀_cont : ContinuousOn Φ₀ (Icc a b) := by
        have hIcc_U : Icc a b ⊆ U_η := fun t ht ↦
          ⟨ha.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
        have hB0_c : ContinuousOn (B_0 η) (Icc a b) :=
          (((plannedExposure_props (F_can η)).2.2.2).mono fun x hx ↦ by
            unfold RegularValueDist.halfOpenSupport
            rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
            exact ⟨(hU_sub (hIcc_U hx)).1.le, (hU_sub (hIcc_U hx)).2⟩).sub continuousOn_const
        exact ((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mul
          ((F_can η).f_continuousOn.mono (hIcc_U.trans (hU_sub.trans hint_eq_F.symm.subset)))).mul
          (Real.continuous_exp.comp_continuousOn hB0_c.neg)
      have hΦ_diff_iv : IntervalIntegrable (fun x ↦ |Φ₁ x - Φ₀ x|) volume a b :=
        (uIcc_of_le hab ▸ (continuous_abs.comp_continuousOn (hΦ₁_cont.sub hΦ₀_cont)))
          |>.intervalIntegrable
      have hΦ₁_iv : IntervalIntegrable Φ₁ volume a b :=
        (uIcc_of_le hab ▸ hΦ₁_cont).intervalIntegrable
      have hΦ₀_iv : IntervalIntegrable Φ₀ volume a b :=
        (uIcc_of_le hab ▸ hΦ₀_cont).intervalIntegrable
      have happrox_le : ∀ n : ℕ,
          ∫ x in a..b, |Φ₁ x - Φ₀ x| ≤
            (∫ x in a..b,
              |w_F (y_s 1 x) * (F_can η).f x *
                  Real.exp (-(∫ t in x₁_seq n..x, y_s 1 t * a_η t)) -
                w_F (y_s 0 x) * (F_can η).f x *
                  Real.exp (-(∫ t in x₁_seq n..x, y_s 0 t * a_η t))|) +
              |Real.exp (δ₁_seq n) - 1| * (∫ x in a..b, Φ₁ x) +
              |Real.exp (δ₀_seq n) - 1| * (∫ x in a..b, Φ₀ x) := by
        intro n
        let H₁_n : ℝ → ℝ := fun x ↦
          w_F (y_s 1 x) * (F_can η).f x * Real.exp (-(∫ t in x₁_seq n..x, y_s 1 t * a_η t))
        let H₀_n : ℝ → ℝ := fun x ↦
          w_F (y_s 0 x) * (F_can η).f x * Real.exp (-(∫ t in x₁_seq n..x, y_s 0 t * a_η t))
        have hIcc_U : Icc a b ⊆ U_η := fun t ht ↦
          ⟨ha.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
        have hH₁_eq : ∀ x ∈ Icc a b, H₁_n x = Real.exp (δ₁_seq n) * Φ₁ x := by
          intro x hx
          obtain ⟨hy_int_x, _⟩ := hy_aη_int x (hIcc_U hx)
          have hx₁_lt : x₀_η η < x₁_seq n := (hx₁_mem n).1.1
          have hx₁_le_x : x₁_seq n ≤ x := (hx₁_mem n).2.trans hx.1
          have hiv1 : IntervalIntegrable (fun t ↦ y_η η t * a_η t) volume (x₀_η η) (x₁_seq n) :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_lt.le).mpr
              (hy_int_x.mono_set (Ioo_subset_Ioo_right hx₁_le_x))
          have hiv2 : IntervalIntegrable (fun t ↦ y_η η t * a_η t) volume (x₁_seq n) x :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_le_x).mpr
              (hy_int_x.mono_set (Ioo_subset_Ioo_left hx₁_lt.le))
          have hys1_congr : ∫ t in x₁_seq n..x, y_s 1 t * a_η t =
              ∫ t in x₁_seq n..x, y_η η t * a_η t := by
            refine intervalIntegral.integral_congr ?_
            rw [uIcc_of_le hx₁_le_x]
            intro t ht
            dsimp only
            rw [(hys_pt t ⟨hx₁_lt.trans_le ht.1,
              (ENNReal.ofReal_le_ofReal ht.2).trans_lt (hIcc_U hx).2⟩).2.1]
          have hsplit := intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2
          dsimp only [H₁_n, Φ₁, δ₁_seq, b_η]
          rw [(hys_pt x (hIcc_U hx)).2.1, hys1_congr,
            show -(∫ t in x₁_seq n..x, y_η η t * a_η t) =
              (∫ t in x₀_η η..x₁_seq n, y_η η t * a_η t) +
                -(∫ t in x₀_η η..x, y_η η t * a_η t) by linarith [hsplit],
            Real.exp_add]
          ring
        have hH₀_eq : ∀ x ∈ Icc a b, H₀_n x = Real.exp (δ₀_seq n) * Φ₀ x := by
          intro x hx
          obtain ⟨_, ht_int_x⟩ := hy_aη_int x (hIcc_U hx)
          have hx₁_lt : x₀_η η < x₁_seq n := (hx₁_mem n).1.1
          have hx₁_le_x : x₁_seq n ≤ x := (hx₁_mem n).2.trans hx.1
          have hiv1 : IntervalIntegrable (fun t ↦ t * a_η t) volume (x₀_η η) (x₁_seq n) :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_lt.le).mpr
              (ht_int_x.mono_set (Ioo_subset_Ioo_right hx₁_le_x))
          have hiv2 : IntervalIntegrable (fun t ↦ t * a_η t) volume (x₁_seq n) x :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_le_x).mpr
              (ht_int_x.mono_set (Ioo_subset_Ioo_left hx₁_lt.le))
          have hys0_congr : ∫ t in x₁_seq n..x, y_s 0 t * a_η t =
              ∫ t in x₁_seq n..x, t * a_η t := by
            refine intervalIntegral.integral_congr ?_
            rw [uIcc_of_le hx₁_le_x]
            intro t ht
            dsimp only
            rw [(hys_pt t ⟨hx₁_lt.trans_le ht.1,
              (ENNReal.ofReal_le_ofReal ht.2).trans_lt (hIcc_U hx).2⟩).1]
          have hsplit := intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2
          have hB0_x : B_0 η x = ∫ t in x₀_η η..x, t * ((F_can η).f t / (F_can η).survivalFn t) :=
            (hB0_props x (hIcc_U hx)).1
          dsimp only [H₀_n, Φ₀, δ₀_seq]
          rw [(hys_pt x (hIcc_U hx)).1, hys0_congr, hB0_x,
            show -(∫ t in x₁_seq n..x, t * a_η t) =
              (∫ t in x₀_η η..x₁_seq n, t * a_η t) +
                -(∫ t in x₀_η η..x, t * ((F_can η).f t / (F_can η).survivalFn t)) by
              dsimp [a_η] at hsplit ⊢; linarith [hsplit],
            Real.exp_add]
          ring
        have hH_diff_iv : IntervalIntegrable (fun x ↦ |H₁_n x - H₀_n x|) volume a b := by
          have hc : ContinuousOn (fun x ↦ |H₁_n x - H₀_n x|) (Icc a b) :=
            continuous_abs.comp_continuousOn
              (((hΦ₁_cont.const_mul (Real.exp (δ₁_seq n))).congr fun x hx ↦ hH₁_eq x hx).sub
                ((hΦ₀_cont.const_mul (Real.exp (δ₀_seq n))).congr fun x hx ↦ hH₀_eq x hx))
          exact (uIcc_of_le hab ▸ hc).intervalIntegrable
        have hpt_tri : ∀ x ∈ Icc a b,
            |Φ₁ x - Φ₀ x| ≤ |H₁_n x - H₀_n x| +
              |Real.exp (δ₁_seq n) - 1| * Φ₁ x + |Real.exp (δ₀_seq n) - 1| * Φ₀ x := by
          intro x hx
          have hx_U := hIcc_U hx
          have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq_F.symm ▸ hU_sub hx_U
          have hΦ₁_nn : 0 ≤ Φ₁ x :=
            mul_nonneg (mul_nonneg
              (mul_nonneg (F.θMin_nonneg.trans (hy_U_props x hx_U).1.1.le)
                (F.survivalFn_pos (hy_U_props x hx_U).1.2).le)
              ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le) (Real.exp_pos _).le
          have hΦ₀_nn : 0 ≤ Φ₀ x :=
            mul_nonneg (mul_nonneg
              (mul_nonneg (F.θMin_nonneg.trans (hU_sub hx_U).1.le)
                (F.survivalFn_pos (hU_sub hx_U).2).le)
              ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le) (Real.exp_pos _).le
          rw [hH₁_eq x hx, hH₀_eq x hx]
          have hdecomp : Φ₁ x - Φ₀ x =
              (Real.exp (δ₁_seq n) * Φ₁ x - Real.exp (δ₀_seq n) * Φ₀ x) -
                (Real.exp (δ₁_seq n) - 1) * Φ₁ x + (Real.exp (δ₀_seq n) - 1) * Φ₀ x := by ring
          calc |Φ₁ x - Φ₀ x|
              ≤ |Real.exp (δ₁_seq n) * Φ₁ x - Real.exp (δ₀_seq n) * Φ₀ x -
                  (Real.exp (δ₁_seq n) - 1) * Φ₁ x| +
                  |(Real.exp (δ₀_seq n) - 1) * Φ₀ x| := by
                rw [hdecomp]; exact abs_add_le _ _
            _ ≤ |Real.exp (δ₁_seq n) * Φ₁ x - Real.exp (δ₀_seq n) * Φ₀ x| +
                  |(Real.exp (δ₁_seq n) - 1) * Φ₁ x| +
                  |(Real.exp (δ₀_seq n) - 1) * Φ₀ x| := by
                linarith [abs_sub (Real.exp (δ₁_seq n) * Φ₁ x - Real.exp (δ₀_seq n) * Φ₀ x)
                  ((Real.exp (δ₁_seq n) - 1) * Φ₁ x)]
            _ = _ := by
                rw [abs_mul, abs_of_nonneg hΦ₁_nn, abs_mul, abs_of_nonneg hΦ₀_nn]
        have hint_mono := intervalIntegral.integral_mono_on hab hΦ_diff_iv
          ((hH_diff_iv.add (hΦ₁_iv.const_mul _)).add (hΦ₀_iv.const_mul _)) hpt_tri
        rwa [intervalIntegral.integral_add (hH_diff_iv.add (hΦ₁_iv.const_mul _))
          (hΦ₀_iv.const_mul _), intervalIntegral.integral_add hH_diff_iv (hΦ₁_iv.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
      have herr_lim : Tendsto (fun n : ℕ ↦
          |Real.exp (δ₁_seq n) - 1| * (∫ x in a..b, Φ₁ x) +
            |Real.exp (δ₀_seq n) - 1| * (∫ x in a..b, Φ₀ x)) atTop (𝓝 0) := by
        have he1 : Tendsto (fun n : ℕ ↦ |Real.exp (δ₁_seq n) - 1|) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.exp_zero, sub_self, abs_zero] using
            (continuous_abs.tendsto (Real.exp 0 - 1)).comp
              (((Real.continuous_exp.tendsto 0).comp hδ₁_lim).sub
                (tendsto_const_nhds (x := (1 : ℝ))))
        have he0 : Tendsto (fun n : ℕ ↦ |Real.exp (δ₀_seq n) - 1|) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.exp_zero, sub_self, abs_zero] using
            (continuous_abs.tendsto (Real.exp 0 - 1)).comp
              (((Real.continuous_exp.tendsto 0).comp hδ₀_lim).sub
                (tendsto_const_nhds (x := (1 : ℝ))))
        simpa using (he1.mul_const (∫ x in a..b, Φ₁ x)).add (he0.mul_const (∫ x in a..b, Φ₀ x))
      refine ⟨?_, ?_⟩
      · let C_up := 12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
            15 * K * |η| * F.mean * F.survivalFn a
        have hrhs_lim : Tendsto (fun n : ℕ ↦ C_up +
            (|Real.exp (δ₁_seq n) - 1| * (∫ x in a..b, Φ₁ x) +
              |Real.exp (δ₀_seq n) - 1| * (∫ x in a..b, Φ₀ x))) atTop (𝓝 C_up) := by
          simpa using tendsto_const_nhds.add herr_lim
        exact ge_of_tendsto hrhs_lim (Eventually.of_forall fun n ↦ by
          have hc := (hcut_ab (x₁_seq n) (hx₁_mem n).1 (hx₁_mem n).2).1
          linarith [happrox_le n])
      · let C_lo := 12 * K * |η| * (G_dom (max b (y_η η b)) - G_dom (min a (y_η η a))) +
            15 * K * |η| * F.mean * (max b (y_η η b) - F.θMin)
        have hrhs_lim : Tendsto (fun n : ℕ ↦ C_lo +
            (|Real.exp (δ₁_seq n) - 1| * (∫ x in a..b, Φ₁ x) +
              |Real.exp (δ₀_seq n) - 1| * (∫ x in a..b, Φ₀ x))) atTop (𝓝 C_lo) := by
          simpa using tendsto_const_nhds.add herr_lim
        exact ge_of_tendsto hrhs_lim (Eventually.of_forall fun n ↦ by
          have hc := (hcut_ab (x₁_seq n) (hx₁_mem n).1 (hx₁_mem n).2).2
          linarith [happrox_le n])
    -- Global integrability of `|Φ₁ - Φ₀|` on `U_η`
    have hU_meas : MeasurableSet U_η :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hΦ_diff_int_U : IntegrableOn (fun x ↦ |Φ₁ x - Φ₀ x|) U_η volume := by
      have hy_cont_U : ContinuousOn (y_η η) U_η :=
        (hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, hx⟩).congr fun x hx ↦ (hys_pt x hx).2.1.symm
      have hb_cont_U : ContinuousOn (b_η η) U_η := by
        intro x hx
        obtain ⟨x₂, hx₂, hlt⟩ := exists_gt_mem_interiorInterval F ⟨(hU_sub hx).1.le, hx.2⟩
        have hx₂_U : x₂ ∈ U_η := ⟨hx.1.trans hlt, hx₂.2⟩
        obtain ⟨hy_int_x₂, _⟩ := hy_aη_int x₂ hx₂_U
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx₂_U.1.le).mpr hy_int_x₂) left_mem_uIcc
        rw [uIcc_of_le hx₂_U.1.le] at hprim
        refine (hprim x ⟨hx.1.le, hlt.le⟩).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨Ioo (x₀_η η) x₂, isOpen_Ioo, ⟨hx.1, hlt⟩, fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩⟩
      have hB0_cont_U : ContinuousOn (B_0 η) U_η :=
        (((plannedExposure_props (F_can η)).2.2.2).mono fun x hx ↦ by
          unfold RegularValueDist.halfOpenSupport
          rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
          exact ⟨(hU_sub hx).1.le, hx.2⟩).sub continuousOn_const
      have hfη_cont_U : ContinuousOn (F_can η).f U_η :=
        (F_can η).f_continuousOn.mono (hU_sub.trans hint_eq_F.symm.subset)
      have hcont_U : ContinuousOn (fun x ↦ |Φ₁ x - Φ₀ x|) U_η :=
        continuous_abs.comp_continuousOn
          ((((hy_cont_U.mul (F.continuous_survivalFn.comp_continuousOn hy_cont_U)).mul
            hfη_cont_U).mul (Real.continuous_exp.comp_continuousOn hb_cont_U.neg)).sub
            ((((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mono fun _ _ ↦ trivial)
              |>.mul hfη_cont_U).mul (Real.continuous_exp.comp_continuousOn hB0_cont_U.neg)))
      refine (((F_can η).integrableOn_f.mono_set (hU_sub.trans hint_eq_F.symm.subset)).const_mul
        (2 * F.mean)).mono' (hcont_U.aestronglyMeasurable hU_meas) ?_
      filter_upwards [ae_restrict_mem hU_meas] with x hx
      have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq_F.symm ▸ hU_sub hx
      have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
      have hy_int := (hy_U_props x hx).1
      have hΦ₁_nn : 0 ≤ Φ₁ x :=
        mul_nonneg (mul_nonneg (mul_nonneg (F.θMin_nonneg.trans hy_int.1.le)
          (F.survivalFn_pos hy_int.2).le) hfη_nn) (Real.exp_pos _).le
      have hΦ₀_nn : 0 ≤ Φ₀ x :=
        mul_nonneg (mul_nonneg (mul_nonneg (F.θMin_nonneg.trans (hU_sub hx).1.le)
          (F.survivalFn_pos hx.2).le) hfη_nn) (Real.exp_pos _).le
      have hΦ₁_le : Φ₁ x ≤ F.mean * (F_can η).f x := by
        have hw1 : w_F (y_η η x) ≤ F.mean := hmean_le _ ⟨hy_int.1.le, hy_int.2⟩
        have he1 : Real.exp (-b_η η x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hy_U_props x hx).2.2)
        dsimp only [Φ₁]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hw1 hfη_nn) he1 (Real.exp_pos _).le
          (mul_nonneg F.mean_nonneg hfη_nn)).trans_eq (mul_one _)
      have hΦ₀_le : Φ₀ x ≤ F.mean * (F_can η).f x := by
        have hw0 : w_F x ≤ F.mean := hmean_le _ ⟨(hU_sub hx).1.le, hx.2⟩
        have he0 : Real.exp (-B_0 η x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB0_props x hx).2)
        dsimp only [Φ₀]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hw0 hfη_nn) he0 (Real.exp_pos _).le
          (mul_nonneg F.mean_nonneg hfη_nn)).trans_eq (mul_one _)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hΦ₁_nn, abs_of_nonneg hΦ₀_nn]; linarith)
    -- 3. Upper-tail bound (`R ∈ U_η`)
    have hupper_tail : ∀ R ∈ U_η,
        ∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, |Φ₁ x - Φ₀ x| ≤
          12 * K * |η| * (C_dom - G_dom (min R (y_η η R))) +
            15 * K * |η| * F.mean * F.survivalFn R := by
      intro R hR
      let T_R := {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}
      have hTR_meas : MeasurableSet T_R :=
        measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      have hTR_sub : T_R ⊆ U_η := fun x hx ↦ ⟨hR.1.trans hx.1, hx.2⟩
      have hΦ_TR : IntegrableOn (fun x ↦ |Φ₁ x - Φ₀ x|) T_R volume :=
        hΦ_diff_int_U.mono_set hTR_sub
      let r_seq : ℕ → ℝ := fun n ↦ F.quantileFn (1 - 1 / ((n : ℝ) + 2))
      have hu_mem : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
        have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hd)).mpr hd],
          by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
      have hr_int : ∀ n, r_seq n ∈ F.interiorInterval := fun n ↦
        F.quantileFn_mem_interiorInterval (hu_mem n)
      have hev_gt : ∀ x ∈ F.halfOpenSupport, ∀ᶠ n in atTop, x < r_seq n := by
        intro x hx
        have hp : 0 < 1 - F.cdfFn x := sub_pos.mpr (F.cdfFn_lt_one hx.2)
        filter_upwards [hinv_seq_lim.eventually (gt_mem_nhds hp)] with n hn
        have hq := F.strictMonoOn_quantileFn (a := F.cdfFn x) (b := 1 - 1 / ((n : ℝ) + 2))
          ⟨ProbabilityTheory.cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩
          ⟨(hu_mem n).1.le, (hu_mem n).2⟩ (by linarith)
        rwa [F.quantileFn_cdfFn ⟨hx.1, hx.2.le⟩] at hq
      have hlim_TR : Tendsto (fun n : ℕ ↦
          ∫ x in T_R, (Ioo R (r_seq n)).indicator (fun z ↦ |Φ₁ z - Φ₀ z|) x)
          atTop (𝓝 (∫ x in T_R, |Φ₁ x - Φ₀ x|)) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖|Φ₁ x - Φ₀ x|‖)
          (fun _ ↦ hΦ_TR.aestronglyMeasurable.indicator measurableSet_Ioo) hΦ_TR.norm
          (fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ x) ?_
        filter_upwards [ae_restrict_mem hTR_meas] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_gt x ⟨(hU_sub (hTR_sub hx)).1.le, hx.2⟩] with n hn
        exact (indicator_of_mem (show x ∈ Ioo R (r_seq n) from ⟨hx.1, hn⟩)
          (fun z ↦ |Φ₁ z - Φ₀ z|)).symm
      refine le_of_tendsto hlim_TR ?_
      filter_upwards [hev_gt R ⟨(hU_sub hR).1.le, hR.2⟩] with n hRn
      have hsub_n : Ioo R (r_seq n) ⊆ T_R := fun x hx ↦
        ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt (hr_int n).2⟩
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_n,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRn.le]
      have hr_U : r_seq n ∈ U_η := ⟨hR.1.trans hRn, (hr_int n).2⟩
      have hb_max_ho : max (r_seq n) (y_η η (r_seq n)) ∈ F.halfOpenSupport := by
        rcases le_total (r_seq n) (y_η η (r_seq n)) with hle | hge
        · rw [max_eq_right hle]
          exact ⟨(hy_U_props _ hr_U).1.1.le, (hy_U_props _ hr_U).1.2⟩
        · rw [max_eq_left hge]
          exact ⟨(hr_int n).1.le, (hr_int n).2⟩
      have hG_le := hG_dom_le_C _ hb_max_ho
      refine ((hrect_ab R (r_seq n) hR hr_U hRn.le).1).trans ?_
      have hsub_G : G_dom (max (r_seq n) (y_η η (r_seq n))) - G_dom (min R (y_η η R)) ≤
          C_dom - G_dom (min R (y_η η R)) := by linarith
      have hmul_G := mul_le_mul_of_nonneg_left hsub_G (by positivity : 0 ≤ 12 * K * |η|)
      linarith
    -- 4. Lower-tail bound (`R_low ∈ U_η`)
    have hlower_tail : ∀ R_low ∈ U_η,
        ∫ x in Ioo (x₀_η η) R_low, |Φ₁ x - Φ₀ x| ≤
          12 * K * |η| * G_dom (max R_low (y_η η R_low)) +
            15 * K * |η| * F.mean * (max R_low (y_η η R_low) - F.θMin) := by
      intro R_low hR
      have hsub_U : Ioo (x₀_η η) R_low ⊆ U_η := fun x hx ↦
        ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hR.2⟩
      have hΦ_lo := hΦ_diff_int_U.mono_set hsub_U
      have hlim_lo := (hlow_tail_lim R_low hR hΦ_lo).1
      rw [intervalIntegral.integral_of_le hR.1.le, integral_Ioc_eq_integral_Ioo] at hlim_lo
      refine le_of_tendsto hlim_lo (Eventually.of_forall fun n ↦ ?_)
      let a_n := x₀_η η + (R_low - x₀_η η) / ((n : ℝ) + 2)
      have ha_n_mem : a_n ∈ U_η ∧ a_n ≤ R_low := by
        have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hpos : 0 < R_low - x₀_η η := sub_pos.mpr hR.1
        have hlt : a_n < R_low := by dsimp [a_n]; linarith [div_lt_self hpos hd]
        exact ⟨⟨by dsimp [a_n]; linarith [div_pos hpos (zero_lt_one.trans hd)],
          (ENNReal.ofReal_le_ofReal hlt.le).trans_lt hR.2⟩, hlt.le⟩
      have ha_min_ho : min a_n (y_η η a_n) ∈ F.halfOpenSupport := by
        rcases le_total a_n (y_η η a_n) with hle | hge
        · rw [min_eq_left hle]; exact ⟨(hU_sub ha_n_mem.1).1.le, ha_n_mem.1.2⟩
        · rw [min_eq_right hge]
          exact ⟨(hy_U_props _ ha_n_mem.1).1.1.le, (hy_U_props _ ha_n_mem.1).1.2⟩
      have hG_nn : 0 ≤ G_dom (min a_n (y_η η a_n)) :=
        hG_dom_min ▸ hG_dom_mono ⟨le_rfl, F.θMin_lt_θMax⟩ ha_min_ho ha_min_ho.1
      refine ((hrect_ab a_n R_low ha_n_mem.1 hR ha_n_mem.2).2).trans ?_
      have hsub_G : G_dom (max R_low (y_η η R_low)) - G_dom (min a_n (y_η η a_n)) ≤
          G_dom (max R_low (y_η η R_low)) := by linarith
      have hmul_G := mul_le_mul_of_nonneg_left hsub_G (by positivity : 0 ≤ 12 * K * |η|)
      linarith
    exact ⟨fun x hx ↦ ⟨(hB0_props x hx).1, (hB0_props x hx).2, hb_B0_bound x hx⟩,
      hupper_tail, hlower_tail⟩

private theorem stage1_interpolation_bounds (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ directionCdfShift F δ x / (x ^ 2 * F.survivalFn x))
        F.interiorInterval volume)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let x₀_η : ℝ → ℝ := fun η ↦
      (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
    let y_η : ℝ → ℝ → ℝ := fun η x ↦
      F.quantileFn (limitRankMatch (F_can η).quantileFn F.quantileFn ((F_can η).cdfFn x))
    let b_η : ℝ → ℝ → ℝ := fun η x ↦
      ∫ t in x₀_η η..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t)
    let B_0 : ℝ → ℝ → ℝ := fun η x ↦
      plannedExposure (F_can η) x - plannedExposure (F_can η) (x₀_η η)
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let G_dom : ℝ → ℝ := fun y ↦ ∫ z in F.θMin..y, (F.survivalFn z + z * F.f z)
    let C_dom : ℝ := ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z)
    IntegrableOn (fun z ↦ F.survivalFn z + z * F.f z) F.interiorInterval volume ∧
      ContinuousOn G_dom F.halfOpenSupport ∧
      G_dom F.θMin = 0 ∧
      Tendsto (fun n : ℕ ↦ G_dom (F.quantileFn (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 C_dom) ∧
      ∀ η ∈ Ioo (-ηBar) ηBar,
        let U_η := {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}
        (∀ x ∈ U_η,
          B_0 η x = ∫ t in x₀_η η..x, t * ((F_can η).f t / (F_can η).survivalFn t) ∧
            0 ≤ B_0 η x ∧
            |b_η η x - B_0 η x| ≤ 12 * K * |η| * (max x (y_η η x) - F.θMin)) ∧
        (∀ R ∈ U_η,
          ∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax},
              |w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x) -
                w_F x * (F_can η).f x * Real.exp (-B_0 η x)| ≤
            12 * K * |η| * (C_dom - G_dom (min R (y_η η R))) +
              15 * K * |η| * F.mean * F.survivalFn R) ∧
        (∀ R_low ∈ U_η,
          ∫ x in Ioo (x₀_η η) R_low,
              |w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x) -
                w_F x * (F_can η).f x * Real.exp (-B_0 η x)| ≤
            12 * K * |η| * G_dom (max R_low (y_η η R_low)) +
              15 * K * |η| * F.mean * (max R_low (y_η η R_low) - F.θMin)) ∧
        (∀ a b : ℝ, a < b → a ∈ F.interiorInterval → b ∈ F.interiorInterval →
          ∃ δ_ab > 0, ∃ C_ab ≥ 0, ∀ η' : ℝ, |η'| < δ_ab →
            η' ∈ Ioo (-ηBar) ηBar ∧ x₀_η η' < a ∧
            (∀ t ∈ Icc a b,
              |y_η η' t - t| * ((F_can η').f t / (F_can η').survivalFn t) ≤ C_ab * |η'|) ∧
            (∀ x ∈ Icc a b,
              |w_F (y_η η' x) * (F_can η').f x * Real.exp (-b_η η' x) -
                w_F x * (F_can η').f x * Real.exp (-B_0 η' x)| ≤ C_ab * |η'|)) := by
  intro x₀_η y_η b_η B_0 w_F G_dom C_dom
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨_, _, hL_mono, _, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  obtain ⟨_, hdis_props⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  obtain ⟨hdom_int, hG_dom_cont, hG_dom_min, _, _, _, hG_dom_top, hη_interp⟩ :=
    stage1_dom_and_interp_curve F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
      hF_can_zero_μ
  have hper_η_bounds := stage1_per_η_tail_bounds F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont
    hD_bounds hF_can hF_can_zero_μ
  let x_m := F.quantileFn (1 / 2)
  let L_F : ℝ → ℝ := fun x ↦ ∫ t in x_m..x, F.f t / (t * F.survivalFn t)
  let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
  let J_η : ℝ → ℝ → ℝ := fun η x ↦
    R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
  obtain ⟨hx₀_tendsto, _, _, _, _⟩ := lowerCutoff_asymptotics F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hD_atom_int hF_can hF_can_zero_μ
  refine ⟨hdom_int, hG_dom_cont, hG_dom_min, hG_dom_top, fun η hη ↦ ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hper_η_bounds η hη
  refine ⟨hb1, hb2, hb3, fun a b hab ha hb ↦ ?_⟩
  let a_lo := (F.θMin + a) / 2
  have ha_lo_lt : a_lo < a := by dsimp [a_lo]; linarith [ha.1]
  have ha_lo_int : a_lo ∈ F.interiorInterval :=
    ⟨by dsimp [a_lo]; linarith [ha.1],
      (ENNReal.ofReal_le_ofReal ha_lo_lt.le).trans_lt ha.2⟩
  obtain ⟨b_hi, hb_hi_int, hb_lt_hi⟩ := exists_gt_mem_interiorInterval F ⟨hb.1.le, hb.2⟩
  have ha_lo_le_hi : a_lo ≤ b_hi := (ha_lo_lt.trans (hab.trans hb_lt_hi)).le
  have hIcc_wide_int : Icc a_lo b_hi ⊆ F.interiorInterval := fun z hz ↦
    ⟨ha_lo_int.1.trans_le hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hb_hi_int.2⟩
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ha_lo_le_hi) (F.f_continuousOn.mono hIcc_wide_int)
  obtain ⟨z_max, _, hz_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ha_lo_le_hi) (F.f_continuousOn.mono hIcc_wide_int)
  let m_f := F.f z_min
  let M_f := F.f z_max
  have hm_f_pos : 0 < m_f :=
    F.f_pos z_min (hIcc_wide_int hz_min_mem).1 (hIcc_wide_int hz_min_mem).2
  have hM_f_nn : 0 ≤ M_f := hm_f_pos.le.trans (hz_max hz_min_mem)
  have ha_pos : 0 < a := F.θMin_nonneg.trans_lt ha.1
  have hb_hi_pos : 0 < b_hi := F.θMin_nonneg.trans_lt hb_hi_int.1
  have hSb_pos : 0 < F.survivalFn b := F.survivalFn_pos hb.2
  let gap := min (L_F a - L_F a_lo) (L_F b_hi - L_F b)
  have hgap_pos : 0 < gap := lt_min
    (sub_pos.mpr (hL_mono ha_lo_int ha ha_lo_lt))
    (sub_pos.mpr (hL_mono hb hb_hi_int hb_lt_hi))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_x₀⟩ := Metric.tendsto_nhds_nhds.mp hx₀_tendsto (a - F.θMin)
    (sub_pos.mpr ha.1)
  let δ_ab := min (min (ηBar / 2) (δ₀ / 2)) (a * gap / (4 * (K + 1)))
  have hδ_ab_pos : 0 < δ_ab := lt_min (lt_min (half_pos hηBar_pos) (half_pos hδ₀_pos))
    (div_pos (mul_pos ha_pos hgap_pos) (by positivity))
  let C_y := 4 * K * b_hi / (a * m_f)
  let C_haz := (5 / 3 : ℝ) * M_f / F.survivalFn b
  let C_w := 1 + b_hi * M_f
  let C_f := (5 / 4 : ℝ) * M_f
  let C_b := 12 * K * (b_hi - F.θMin)
  let C_ab := max (C_y * C_haz) (C_w * C_y * C_f + F.mean * C_f * C_b)
  have hC_ab_nn : 0 ≤ C_ab := le_max_of_le_left (by positivity)
  refine ⟨δ_ab, hδ_ab_pos, C_ab, hC_ab_nn, fun η' hη'_lt ↦ ?_⟩
  have hη'_Ioo : η' ∈ Ioo (-ηBar) ηBar := by
    have hlt : |η'| < ηBar / 2 :=
      hη'_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact ⟨by linarith [(abs_lt.mp hlt).1, hηBar_pos],
      by linarith [(abs_lt.mp hlt).2, hηBar_pos]⟩
  have hx₀_lt_a : x₀_η η' < a := by
    have hlt2 : |η'| < δ₀ / 2 :=
      hη'_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hlt : dist η' 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero]; linarith [hδ₀_pos]
    have hdist := hδ₀_x₀ hlt
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  obtain ⟨y_s_η', dy_ds_η', _, hB0_η', hy_s_cont_η', hdy_ds_cont_η', _, hdy_ds_eq_η', hys_pt_η'⟩ :=
    hη_interp η' hη'_Ioo
  obtain ⟨hb1_η', _, _⟩ := hper_η_bounds η' hη'_Ioo
  obtain ⟨_, _, _, hy_U_η', _⟩ := hdis_props η' hη'_Ioo
  have hy_in_wide : ∀ t ∈ Icc a b,
      t ∈ {z : ℝ | x₀_η η' < z ∧ ENNReal.ofReal z < F.θMax} ∧
        y_η η' t ∈ Icc a_lo b_hi ∧
        |y_η η' t - t| ≤ C_y * |η'| := by
    intro t ht
    have ht_U : t ∈ {z : ℝ | x₀_η η' < z ∧ ENNReal.ofReal z < F.θMax} :=
      ⟨hx₀_lt_a.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
    have ht_int : t ∈ F.interiorInterval :=
      ⟨ha.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    obtain ⟨hy_int, hLy, _⟩ := hy_U_η' t ht_U
    have hLy' : L_F (y_η η' t) = L_F t + J_η η' t := hLy
    have hJ_lt_gap : |J_η η' t| < gap := by
      have h4K := (hshift_props η' hη'_Ioo t ht_int).2.2.2.1
      have hη'_gap : |η'| < a * gap / (4 * (K + 1)) := hη'_lt.trans_le (min_le_right _ _)
      have h1 : a * |J_η η' t| ≤ |t * J_η η' t| := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact mul_le_mul_of_nonneg_right ht.1 (abs_nonneg _)
      have h2 : 4 * K * |η'| < a * gap := by
        have hK_lt : 4 * K * |η'| ≤ 4 * (K + 1) * |η'| := by nlinarith [abs_nonneg η']
        have h3 : 4 * (K + 1) * |η'| < a * gap :=
          (lt_div_iff₀' (by positivity : (0 : ℝ) < 4 * (K + 1))).mp hη'_gap
        linarith
      exact lt_of_mul_lt_mul_left (by linarith : a * |J_η η' t| < a * gap) ha_pos.le
    have hy_wide : y_η η' t ∈ Icc a_lo b_hi := by
      have hLa_le : L_F a ≤ L_F t := hL_mono.monotoneOn ha ht_int ht.1
      have hLt_le : L_F t ≤ L_F b := hL_mono.monotoneOn ht_int hb ht.2
      have hL_gt : L_F a_lo < L_F (y_η η' t) := by
        rw [hLy']
        have hg1 : gap ≤ L_F a - L_F a_lo := min_le_left _ _
        linarith [(abs_lt.mp hJ_lt_gap).1]
      have hL_lt : L_F (y_η η' t) < L_F b_hi := by
        rw [hLy']
        have hg2 : gap ≤ L_F b_hi - L_F b := min_le_right _ _
        linarith [(abs_lt.mp hJ_lt_gap).2]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact not_le_of_gt hL_gt (hL_mono.monotoneOn hy_int ha_lo_int (not_le.mp hlt).le)
      · by_contra hgt
        exact not_le_of_gt hL_lt (hL_mono.monotoneOn hb_hi_int hy_int (not_le.mp hgt).le)
    let y_s' : ℝ → ℝ := fun s ↦ y_s_η' s t
    let dy_ds' : ℝ → ℝ := fun s ↦ dy_ds_η' s t
    have hys'_cont : ContinuousOn y_s' [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one]
      exact hy_s_cont_η'.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, ht_U⟩
    have hdys'_cont : ContinuousOn dy_ds' [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one]
      exact hdy_ds_cont_η'.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, ht_U⟩
    have hftc_s := intervalIntegral.integral_eq_sub_of_hasDeriv_right hys'_cont
      (fun s hs ↦ by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
        exact ((hys_pt_η' t ht_U).2.2 s ⟨hs.1.le, hs.2.le⟩).2.2.2.1.hasDerivWithinAt)
      (hdys'_cont.intervalIntegrable (μ := volume))
    dsimp only [y_s'] at hftc_s
    rw [(hys_pt_η' t ht_U).2.1, (hys_pt_η' t ht_U).1] at hftc_s
    have hpt_dys : ∀ s ∈ Icc (0 : ℝ) 1, |dy_ds' s| ≤ C_y * |η'| := by
      intro s hs
      have hb_ys := (hys_pt_η' t ht_U).2.2 s hs
      have hys_wide : y_s' s ∈ Icc a_lo b_hi := by
        have ht_wide : t ∈ Icc a_lo b_hi := ⟨ha_lo_lt.le.trans ht.1, ht.2.trans hb_lt_hi.le⟩
        exact ⟨le_trans (le_min ht_wide.1 hy_wide.1) hb_ys.2.1,
          le_trans hb_ys.2.2.1 (max_le ht_wide.2 hy_wide.2)⟩
      have hf_ge : m_f ≤ F.f (y_s' s) := hz_min hys_wide
      have hJ_le_a : |J_η η' t| ≤ 4 * K * |η'| / a := by
        rw [le_div_iff₀ ha_pos]
        calc |J_η η' t| * a ≤ |J_η η' t| * t :=
              mul_le_mul_of_nonneg_left ht.1 (abs_nonneg _)
          _ = |t * J_η η' t| := by rw [abs_mul, abs_of_pos ht_pos, mul_comm]
          _ ≤ 4 * K * |η'| := (hshift_props η' hη'_Ioo t ht_int).2.2.2.1
      have hfac_le : y_s' s * F.survivalFn (y_s' s) / F.f (y_s' s) ≤ b_hi / m_f := by
        have hys_nn : 0 ≤ y_s' s := F.θMin_nonneg.trans hb_ys.1.1.le
        have hS_le1 : F.survivalFn (y_s' s) ≤ 1 :=
          sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ _)
        have hnum_le : y_s' s * F.survivalFn (y_s' s) ≤ b_hi := by
          calc y_s' s * F.survivalFn (y_s' s) ≤ y_s' s * 1 :=
                mul_le_mul_of_nonneg_left hS_le1 hys_nn
            _ = y_s' s := mul_one _
            _ ≤ b_hi := hys_wide.2
        exact div_le_div₀ hb_hi_pos.le hnum_le hm_f_pos hf_ge
      have hfac_nn : 0 ≤ y_s' s * F.survivalFn (y_s' s) / F.f (y_s' s) :=
        div_nonneg (mul_nonneg (F.θMin_nonneg.trans hb_ys.1.1.le)
          (F.survivalFn_pos hb_ys.1.2).le) (F.f_pos _ hb_ys.1.1 hb_ys.1.2).le
      dsimp only [dy_ds', y_s']
      rw [hdy_ds_eq_η' s t, abs_mul, abs_of_nonneg hfac_nn]
      calc |J_η η' t| * (y_s' s * F.survivalFn (y_s' s) / F.f (y_s' s))
          ≤ (4 * K * |η'| / a) * (b_hi / m_f) :=
            mul_le_mul hJ_le_a hfac_le hfac_nn (div_nonneg (by positivity) ha_pos.le)
        _ = C_y * |η'| := by dsimp [C_y]; ring
    have hy_diff_le : |y_η η' t - t| ≤ C_y * |η'| := by
      rw [← hftc_s, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      calc ∫ s in (0 : ℝ)..1, ‖dy_ds' s‖
          ≤ ∫ _ in (0 : ℝ)..1, (C_y * |η'|) :=
            intervalIntegral.integral_mono_on zero_le_one
              (hdys'_cont.norm.intervalIntegrable (μ := volume)) intervalIntegrable_const
              fun s hs ↦ by rw [Real.norm_eq_abs]; exact hpt_dys s hs
        _ = C_y * |η'| := by simp
    exact ⟨ht_U, hy_wide, hy_diff_le⟩
  refine ⟨hη'_Ioo, hx₀_lt_a, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨_, _, hy_diff_le⟩ := hy_in_wide t ht
    have ht_int : t ∈ F.interiorInterval :=
      ⟨ha.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
    have ht_wide : t ∈ Icc a_lo b_hi := ⟨ha_lo_lt.le.trans ht.1, ht.2.trans hb_lt_hi.le⟩
    have hfb := hf_surv_bounds η' hη'_Ioo t ht_int
    have hSη'_pos : 0 < (F_can η').survivalFn t := by
      linarith [hfb.2.2.1, F.survivalFn_pos ht_int.2]
    have hSt_ge : F.survivalFn b ≤ F.survivalFn t :=
      sub_le_sub_left ((cdf F.μ).mono ht.2) 1
    have hhaz_le : (F_can η').f t / (F_can η').survivalFn t ≤ C_haz := by
      rw [div_le_iff₀ hSη'_pos]
      calc (F_can η').f t ≤ (5 / 4 : ℝ) * F.f t := hfb.2.1
        _ ≤ (5 / 4 : ℝ) * M_f := mul_le_mul_of_nonneg_left (hz_max ht_wide) (by norm_num)
        _ = C_haz * ((3 / 4 : ℝ) * F.survivalFn b) := by
            dsimp [C_haz]; field_simp [hSb_pos.ne']
        _ ≤ C_haz * (F_can η').survivalFn t :=
            mul_le_mul_of_nonneg_left (le_trans
              (mul_le_mul_of_nonneg_left hSt_ge (by norm_num)) hfb.2.2.1) (by positivity)
    have hhaz_nn : 0 ≤ (F_can η').f t / (F_can η').survivalFn t :=
      div_nonneg (by linarith [hfb.1, F.f_pos t ht_int.1 ht_int.2]) hSη'_pos.le
    calc |y_η η' t - t| * ((F_can η').f t / (F_can η').survivalFn t)
        ≤ (C_y * |η'|) * C_haz := mul_le_mul hy_diff_le hhaz_le hhaz_nn (by positivity)
      _ = (C_y * C_haz) * |η'| := by ring
      _ ≤ C_ab * |η'| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · obtain ⟨hx_U, hy_wide, hy_diff_le⟩ := hy_in_wide x hx
    have hx_int : x ∈ F.interiorInterval :=
      ⟨ha.1.trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb.2⟩
    have hx_wide : x ∈ Icc a_lo b_hi := ⟨ha_lo_lt.le.trans hx.1, hx.2.trans hb_lt_hi.le⟩
    have hfb := hf_surv_bounds η' hη'_Ioo x hx_int
    have hfη'_nn : 0 ≤ (F_can η').f x := by linarith [hfb.1, F.f_pos x hx_int.1 hx_int.2]
    have hfη'_le : (F_can η').f x ≤ C_f :=
      hfb.2.1.trans (mul_le_mul_of_nonneg_left (hz_max hx_wide) (by norm_num))
    have hwf_lip : |w_F (y_η η' x) - w_F x| ≤ C_w * |y_η η' x - x| := by
      have hu_sub : [[x, y_η η' x]] ⊆ Icc a_lo b_hi :=
        (convex_Icc a_lo b_hi).ordConnected.uIcc_subset hx_wide hy_wide
      have hw_diff : ∀ z ∈ Icc a_lo b_hi,
          HasDerivAt w_F (F.survivalFn z - z * F.f z) z := fun z hz ↦
        ((hasDerivAt_id z).mul (hasDerivAt_survivalFn F (hIcc_wide_int hz))).congr_deriv
          (by dsimp; ring)
      have hw_deriv_bdd : ∀ z ∈ Icc a_lo b_hi, |F.survivalFn z - z * F.f z| ≤ C_w := by
        intro z hz
        have hz_int := hIcc_wide_int hz
        have h1 : 0 ≤ F.survivalFn z := (F.survivalFn_pos hz_int.2).le
        have h2 : 0 ≤ z * F.f z :=
          mul_nonneg (F.θMin_nonneg.trans hz_int.1.le) (F.f_pos z hz_int.1 hz_int.2).le
        have hS1 : F.survivalFn z ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ z)
        have hzf : z * F.f z ≤ b_hi * M_f :=
          mul_le_mul hz.2 (hz_max hz) (F.f_pos z hz_int.1 hz_int.2).le hb_hi_pos.le
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]; dsimp [C_w]; linarith)
      have hw'_cont : ContinuousOn (fun z ↦ F.survivalFn z - z * F.f z) (Icc a_lo b_hi) :=
        F.continuous_survivalFn.continuousOn.sub
          (continuousOn_id.mul (F.f_continuousOn.mono hIcc_wide_int))
      rcases le_total x (y_η η' x) with hle | hge
      · have hsub_xy : Icc x (y_η η' x) ⊆ Icc a_lo b_hi := by rwa [uIcc_of_le hle] at hu_sub
        have hftc_w := intervalIntegral.integral_eq_sub_of_hasDeriv_right
          ((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mono hu_sub)
          (fun z hz ↦ by
            rw [min_eq_left hle, max_eq_right hle] at hz
            exact (hw_diff z (hsub_xy ⟨hz.1.le, hz.2.le⟩)).hasDerivWithinAt)
          ((hw'_cont.mono hu_sub).intervalIntegrable)
        change ∫ y in x..y_η η' x, (F.survivalFn y - y * F.f y) = w_F (y_η η' x) - w_F x at hftc_w
        rw [← hftc_w, ← Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
        refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
        calc ∫ z in x..y_η η' x, ‖F.survivalFn z - z * F.f z‖
            ≤ ∫ _ in x..y_η η' x, C_w :=
              intervalIntegral.integral_mono_on hle
                ((hw'_cont.mono hu_sub).norm.intervalIntegrable)
                intervalIntegrable_const fun z hz ↦ by
                  rw [Real.norm_eq_abs]; exact hw_deriv_bdd z (hsub_xy hz)
          _ = C_w * (y_η η' x - x) := by simp [mul_comm]
      · have hu_sub' : [[y_η η' x, x]] ⊆ Icc a_lo b_hi := uIcc_comm x (y_η η' x) ▸ hu_sub
        have hsub_yx : Icc (y_η η' x) x ⊆ Icc a_lo b_hi := by rwa [uIcc_of_le hge] at hu_sub'
        have hftc_w := intervalIntegral.integral_eq_sub_of_hasDeriv_right
          ((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mono hu_sub')
          (fun z hz ↦ by
            rw [min_eq_left hge, max_eq_right hge] at hz
            exact (hw_diff z (hsub_yx ⟨hz.1.le, hz.2.le⟩)).hasDerivWithinAt)
          ((hw'_cont.mono hu_sub').intervalIntegrable)
        change ∫ y in y_η η' x..x, (F.survivalFn y - y * F.f y) = w_F x - w_F (y_η η' x) at hftc_w
        rw [abs_sub_comm, ← hftc_w, ← Real.norm_eq_abs,
          abs_sub_comm (y_η η' x) x, abs_of_nonneg (sub_nonneg.mpr hge)]
        refine (intervalIntegral.norm_integral_le_integral_norm hge).trans ?_
        calc ∫ z in y_η η' x..x, ‖F.survivalFn z - z * F.f z‖
            ≤ ∫ _ in y_η η' x..x, C_w :=
              intervalIntegral.integral_mono_on hge
                ((hw'_cont.mono hu_sub').norm.intervalIntegrable)
                intervalIntegrable_const fun z hz ↦ by
                  rw [Real.norm_eq_abs]; exact hw_deriv_bdd z (hsub_yx hz)
          _ = C_w * (x - y_η η' x) := by simp [mul_comm]
    have hb_diff_le : |Real.exp (-b_η η' x) - Real.exp (-B_0 η' x)| ≤ C_b * |η'| := by
      have hexp_le := exp_neg_sub_abs_le (hy_U_η' x hx_U).2.2 (hb1_η' x hx_U).2.1
      have hb_le := (hb1_η' x hx_U).2.2
      have hmax_le : max x (y_η η' x) - F.θMin ≤ b_hi - F.θMin :=
        sub_le_sub_right (max_le hx_wide.2 hy_wide.2) _
      calc |Real.exp (-b_η η' x) - Real.exp (-B_0 η' x)|
          ≤ 12 * K * |η'| * (max x (y_η η' x) - F.θMin) := hexp_le.trans hb_le
        _ ≤ 12 * K * |η'| * (b_hi - F.θMin) :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ = C_b * |η'| := by dsimp [C_b]; ring
    have hexp_b_le1 : Real.exp (-b_η η' x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hy_U_η' x hx_U).2.2)
    have hw_x_nn : 0 ≤ w_F x :=
      mul_nonneg (F.θMin_nonneg.trans hx_int.1.le) (F.survivalFn_pos hx_int.2).le
    have hw_x_le : w_F x ≤ F.mean := hmean_le x ⟨hx_int.1.le, hx_int.2⟩
    have hsplit : w_F (y_η η' x) * (F_can η').f x * Real.exp (-b_η η' x) -
        w_F x * (F_can η').f x * Real.exp (-B_0 η' x) =
      (w_F (y_η η' x) - w_F x) * (F_can η').f x * Real.exp (-b_η η' x) +
        w_F x * (F_can η').f x * (Real.exp (-b_η η' x) - Real.exp (-B_0 η' x)) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hfη'_nn, abs_of_pos (Real.exp_pos _),
      abs_mul, abs_mul, abs_of_nonneg hw_x_nn, abs_of_nonneg hfη'_nn]
    have hp1 : |w_F (y_η η' x) - w_F x| * (F_can η').f x * Real.exp (-b_η η' x) ≤
        (C_w * C_y * C_f) * |η'| := by
      have hw_η' : |w_F (y_η η' x) - w_F x| ≤ C_w * (C_y * |η'|) :=
        hwf_lip.trans (mul_le_mul_of_nonneg_left hy_diff_le (by positivity))
      calc |w_F (y_η η' x) - w_F x| * (F_can η').f x * Real.exp (-b_η η' x)
          ≤ (C_w * (C_y * |η'|)) * C_f * 1 :=
            mul_le_mul (mul_le_mul hw_η' hfη'_le hfη'_nn (by positivity)) hexp_b_le1
              (Real.exp_pos _).le (by positivity)
        _ = (C_w * C_y * C_f) * |η'| := by ring
    have hp2 : w_F x * (F_can η').f x * |Real.exp (-b_η η' x) - Real.exp (-B_0 η' x)| ≤
        (F.mean * C_f * C_b) * |η'| := by
      calc w_F x * (F_can η').f x * |Real.exp (-b_η η' x) - Real.exp (-B_0 η' x)|
          ≤ (F.mean * C_f) * (C_b * |η'|) :=
            mul_le_mul (mul_le_mul hw_x_le hfη'_le hfη'_nn F.mean_nonneg) hb_diff_le
              (abs_nonneg _) (mul_nonneg F.mean_nonneg (by positivity))
        _ = (F.mean * C_f * C_b) * |η'| := by ring
    calc |w_F (y_η η' x) - w_F x| * (F_can η').f x * Real.exp (-b_η η' x) +
            w_F x * (F_can η').f x * |Real.exp (-b_η η' x) - Real.exp (-B_0 η' x)|
        ≤ (C_w * C_y * C_f + F.mean * C_f * C_b) * |η'| := by linarith
      _ ≤ C_ab * |η'| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

private theorem setIntegral_split_at {c a : ℝ} {θMax : ℝ≥0∞} {g : ℝ → ℝ}
    (hca : c ≤ a) (ha : ENNReal.ofReal a < θMax)
    (hg : IntegrableOn g {x : ℝ | c < x ∧ ENNReal.ofReal x < θMax} volume) :
    ∫ x in {x : ℝ | c < x ∧ ENNReal.ofReal x < θMax}, g x =
      (∫ x in Ioo c a, g x) + ∫ x in {x : ℝ | a < x ∧ ENNReal.ofReal x < θMax}, g x := by
  let S := {x : ℝ | c < x ∧ ENNReal.ofReal x < θMax}
  let T := {x : ℝ | a < x ∧ ENNReal.ofReal x < θMax}
  have hT_meas : MeasurableSet T :=
    measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hunion : S = Ioc c a ∪ T := by
    ext x
    simp only [S, T, mem_union, mem_Ioc, mem_ofPred_eq]
    constructor
    · intro hx
      rcases le_or_gt x a with hle | hgt
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨hgt, hx.2⟩
    · rintro (hx | hx)
      · exact ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt ha⟩
      · exact ⟨hca.trans_lt hx.1, hx.2⟩
  have hdisj : Disjoint (Ioc c a) T :=
    disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  change IntegrableOn g S volume at hg
  change ∫ x in S, g x = (∫ x in Ioo c a, g x) + ∫ x in T, g x
  rw [hunion] at hg ⊢
  obtain ⟨hg1, hg2⟩ := integrableOn_union.mp hg
  rw [setIntegral_union hdisj hT_meas hg1 hg2, integral_Ioc_eq_integral_Ioo]

private theorem tendsto_quot_comp_of_hasDerivAt {g : ℝ → ℝ} {z₀ g' : ℝ}
    (hg : HasDerivAt g g' z₀) {u : ℝ → ℝ} {u' : ℝ}
    (hu_zero : Tendsto u (𝓝[≠] 0) (𝓝 0))
    (hu_quot : Tendsto (fun η ↦ u η / η) (𝓝[≠] 0) (𝓝 u')) :
    Tendsto (fun η ↦ (g (z₀ + u η) - g z₀) / η) (𝓝[≠] 0) (𝓝 (g' * u')) := by
  let q_g : ℝ → ℝ := fun h ↦ if h = 0 then g' else (g (z₀ + h) - g z₀) / h
  have hslope : Tendsto (fun h : ℝ ↦ (g (z₀ + h) - g z₀) / h) (𝓝[≠] 0) (𝓝 g') :=
    hg.tendsto_slope_zero.congr fun h ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  have hq_cont : Tendsto q_g (𝓝 0) (𝓝 g') := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := Metric.tendsto_nhds.mp hslope ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with h hh
    by_cases h0 : h = 0
    · simp [q_g, h0, hε]
    · simpa [q_g, h0] using hh h0
  have hprod := (hq_cont.comp hu_zero).mul hu_quot
  refine hprod.congr fun η ↦ ?_
  dsimp only [Function.comp_apply, q_g]
  by_cases h0 : u η = 0
  · simp [h0]
  · rw [if_neg h0]; field_simp [h0]

private theorem nonlocal_shift_kernels_props (F : RegularValueDist) (δ : ℝ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    ContinuousOn d F.halfOpenSupport ∧
      d F.θMin = 0 ∧
      (∀ x ∈ F.halfOpenSupport, |d x| ≤ K) ∧
      (∀ x ∈ F.interiorInterval,
        IntegrableOn (fun t ↦ d t / t ^ 2)
          {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax} volume ∧
        HasDerivAt H_D (-(d x / x ^ 2)) x ∧
        |x * H_D x| ≤ K ∧
        |x * J_dot x| ≤ 2 * K) ∧
      ContinuousOn H_D F.interiorInterval ∧
      ContinuousOn B_D F.halfOpenSupport ∧
      B_D F.θMin = 0 ∧
      (∀ x ∈ F.halfOpenSupport, |B_D x| ≤ K * (x - F.θMin)) ∧
      (∀ x ∈ F.interiorInterval, HasDerivAt B_D (x * H_D x) x) := by
  intro D d H_D B_D J_dot
  have hd_cont : ContinuousOn d F.halfOpenSupport :=
    (hD_cont.mono fun x hx ↦ ⟨hx.1, hx.2.le⟩).div
      F.continuous_survivalFn.continuousOn fun x hx ↦ (F.survivalFn_pos hx.2).ne'
  have hd_min : d F.θMin = 0 := by dsimp [d, D]; rw [hD_min, zero_div]
  have hd_bdd : ∀ x ∈ F.halfOpenSupport, |d x| ≤ K := by
    intro x hx
    have hS_pos := F.survivalFn_pos hx.2
    rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
    exact (hD_bounds x ⟨hx.1, hx.2.le⟩).2
  have hH_int_and_bdd : ∀ x ∈ F.interiorInterval,
      IntegrableOn (fun t ↦ d t / t ^ 2)
        {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax} volume ∧
      |x * H_D x| ≤ K := by
    intro x hx
    have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
    let T_x := {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}
    have hTx_meas : MeasurableSet T_x :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hTx_sub_ho : T_x ⊆ F.halfOpenSupport := fun t ht ↦ ⟨(hx.1.trans ht.1).le, ht.2⟩
    have hrpow_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi x) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx_pos
    have hrpow_Tx : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) T_x volume :=
      hrpow_Ioi.mono_set fun _ ht ↦ ht.1
    have hcont_Tx : ContinuousOn (fun t ↦ d t / t ^ 2) T_x :=
      (hd_cont.mono hTx_sub_ho).div (continuousOn_id.pow 2)
        fun t ht ↦ (sq_pos_of_pos (hx_pos.trans ht.1)).ne'
    have hpt_le : ∀ t ∈ T_x, |d t / t ^ 2| ≤ K * t ^ (-2 : ℝ) := by
      intro t ht
      have ht_pos : 0 < t := hx_pos.trans ht.1
      have hrpow_eq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
      rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos), hrpow_eq, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hd_bdd t (hTx_sub_ho ht)) (inv_nonneg.mpr (sq_nonneg t))
    have hd_int : IntegrableOn (fun t ↦ d t / t ^ 2) T_x volume := by
      refine (hrpow_Tx.const_mul K).mono' (hcont_Tx.aestronglyMeasurable hTx_meas) ?_
      filter_upwards [ae_restrict_mem hTx_meas] with t ht
      rw [Real.norm_eq_abs]; exact hpt_le t ht
    have hrpow_le : ∫ t in T_x, t ^ (-2 : ℝ) ≤ 1 / x := by
      have heq := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx_pos
      have hval : -x ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = 1 / x := by
        rw [show (-2 : ℝ) + 1 = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
          Real.rpow_natCast, pow_one, one_div]; ring
      rw [hval] at heq
      rw [← heq]
      exact setIntegral_mono_set hrpow_Ioi
        (ae_restrict_iff' measurableSet_Ioi |>.mpr (Eventually.of_forall fun t ht ↦
          Real.rpow_nonneg (hx_pos.trans ht).le _))
        (show T_x ⊆ Ioi x from fun _ ht ↦ ht.1).eventuallyLE
    have hH_le : |H_D x| ≤ K * (1 / x) := by
      dsimp only [H_D]
      rw [← Real.norm_eq_abs]
      calc ‖∫ t in T_x, d t / t ^ 2‖
          ≤ ∫ t in T_x, ‖d t / t ^ 2‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in T_x, K * t ^ (-2 : ℝ) := by
            refine setIntegral_mono_on hd_int.norm (hrpow_Tx.const_mul K) hTx_meas fun t ht ↦ ?_
            rw [Real.norm_eq_abs]; exact hpt_le t ht
        _ = K * ∫ t in T_x, t ^ (-2 : ℝ) := integral_const_mul _ _
        _ ≤ K * (1 / x) := mul_le_mul_of_nonneg_left hrpow_le hK
    refine ⟨hd_int, ?_⟩
    rw [abs_mul, abs_of_pos hx_pos]
    calc x * |H_D x| ≤ x * (K * (1 / x)) := mul_le_mul_of_nonneg_left hH_le hx_pos.le
      _ = K := by field_simp [hx_pos.ne']
  have hH_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt H_D (-(d x / x ^ 2)) x := by
    intro x hx
    let x₁ := (F.θMin + x) / 2
    have hx₁_lt : x₁ < x := by dsimp [x₁]; linarith [hx.1]
    have hx₁_int : x₁ ∈ F.interiorInterval :=
      ⟨by dsimp [x₁]; linarith [hx.1], (ENNReal.ofReal_le_ofReal hx₁_lt.le).trans_lt hx.2⟩
    obtain ⟨x₂, hx₂_int, hx_lt₂⟩ := exists_gt_mem_interiorInterval F ⟨hx.1.le, hx.2⟩
    have hIcc_int : Icc x₁ x₂ ⊆ F.interiorInterval := fun z hz ↦
      ⟨hx₁_int.1.trans_le hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hx₂_int.2⟩
    have hdg_cont : ContinuousOn (fun t ↦ d t / t ^ 2) (Icc x₁ x₂) :=
      (hd_cont.mono (hIcc_int.trans (interior_sub_ho F))).div (continuousOn_id.pow 2)
        fun t ht ↦ (sq_pos_of_pos (F.θMin_nonneg.trans_lt (hIcc_int ht).1)).ne'
    have hH_eq : ∀ z ∈ Ioo x₁ x₂, H_D z = H_D x₁ - ∫ t in x₁..z, d t / t ^ 2 := by
      intro z hz
      have hz_int := hIcc_int ⟨hz.1.le, hz.2.le⟩
      have hsplit := setIntegral_split_at hz.1.le hz_int.2 (hH_int_and_bdd x₁ hx₁_int).1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le] at hsplit
      dsimp only [H_D] at hsplit ⊢
      linarith
    have hx_Ioo : x ∈ Ioo x₁ x₂ := ⟨hx₁_lt, hx_lt₂⟩
    have hd_prim := intervalIntegral.integral_hasDerivAt_right
      ((uIcc_of_le hx₁_lt.le ▸ hdg_cont.mono (Icc_subset_Icc_right hx_lt₂.le)).intervalIntegrable)
      (hdg_cont.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo x hx_Ioo)
      (hdg_cont.continuousAt (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2))
    exact (((hasDerivAt_const x (H_D x₁)).sub hd_prim).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx_Ioo) hH_eq)).congr_deriv (by ring)
  have hH_cont : ContinuousOn H_D F.interiorInterval :=
    fun x hx ↦ (hH_deriv x hx).continuousAt.continuousWithinAt
  have htH_iv : ∀ x ∈ F.halfOpenSupport,
      IntervalIntegrable (fun t ↦ t * H_D t) volume F.θMin x := by
    intro x hx
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
    have hsub : Ioo F.θMin x ⊆ F.interiorInterval := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
    have hfin : volume (Ioo F.θMin x) < ⊤ := by simp
    have hconst : IntegrableOn (fun _ : ℝ ↦ K) (Ioo F.θMin x) volume :=
      integrableOn_const (hs := hfin.ne)
    refine hconst.mono'
      (((continuousOn_id.mul hH_cont).mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact (hH_int_and_bdd t (hsub ht)).2
  have hB_cont : ContinuousOn B_D F.halfOpenSupport :=
    continuousOn_primitive_halfOpenSupport F fun x₁ hx₁ ↦ htH_iv x₁ ⟨hx₁.1.le, hx₁.2⟩
  have hB_min : B_D F.θMin = 0 := intervalIntegral.integral_same
  have hB_bdd : ∀ x ∈ F.halfOpenSupport, |B_D x| ≤ K * (x - F.θMin) := by
    intro x hx
    dsimp only [B_D]
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
    have hsub : Ioo F.θMin x ⊆ F.interiorInterval := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
    have hfin : volume (Ioo F.θMin x) < ⊤ := by simp
    calc ‖∫ t in Ioo F.θMin x, t * H_D t‖
        ≤ ∫ t in Ioo F.θMin x, ‖t * H_D t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo F.θMin x, K := by
          refine setIntegral_mono_on
            (((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp (htH_iv x hx)).norm)
            (integrableOn_const (hs := hfin.ne)) measurableSet_Ioo fun t ht ↦ ?_
          rw [Real.norm_eq_abs]; exact (hH_int_and_bdd t (hsub ht)).2
      _ = K * (x - F.θMin) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1), smul_eq_mul, mul_comm]
  have hB_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt B_D (x * H_D x) x := by
    intro x hx
    have hcont : ContinuousOn (fun t ↦ t * H_D t) F.interiorInterval :=
      continuousOn_id.mul hH_cont
    exact intervalIntegral.integral_hasDerivAt_right (htH_iv x ⟨hx.1.le, hx.2⟩)
      (hcont.stronglyMeasurableAtFilter F.isOpen_interiorInterval x hx)
      (hcont.continuousAt (F.isOpen_interiorInterval.mem_nhds hx))
  refine ⟨hd_cont, hd_min, hd_bdd, fun x hx ↦ ?_, hH_cont, hB_cont, hB_min, hB_bdd, hB_deriv⟩
  obtain ⟨hd_int, hxH_le⟩ := hH_int_and_bdd x hx
  have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
  have hxJ_le : |x * J_dot x| ≤ 2 * K := by
    have heq : x * J_dot x = d x - x * H_D x := by
      dsimp [J_dot]; field_simp [hx_pos.ne']
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [hd_bdd x ⟨hx.1.le, hx.2⟩, hxH_le])
  exact ⟨hd_int, hH_deriv x hx, hxH_le, hxJ_le⟩

private theorem matchingShift_stage1_pointwise (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ directionCdfShift F δ x / (x ^ 2 * F.survivalFn x))
        F.interiorInterval volume)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    let x₀_η : ℝ → ℝ := fun η ↦
      (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
    let y_η : ℝ → ℝ → ℝ := fun η x ↦
      F.quantileFn (limitRankMatch (F_can η).quantileFn F.quantileFn ((F_can η).cdfFn x))
    let b_η : ℝ → ℝ → ℝ := fun η x ↦
      ∫ t in x₀_η η..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t)
    let B_0 : ℝ → ℝ → ℝ := fun η x ↦
      plannedExposure (F_can η) x - plannedExposure (F_can η) (x₀_η η)
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let g_stage1 : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (w_F x * (F.survivalFn x - x * F.f x) * J_dot x -
          w_F x * F.f x * ((∫ t in F.θMin..x, d t) - B_D x))
    ∀ x ∈ F.interiorInterval,
      Tendsto (fun η ↦ y_η η x) (𝓝[≠] 0) (𝓝 x) ∧
      Tendsto (fun η ↦ (b_η η x - B_0 η x) / η) (𝓝[≠] 0)
        (𝓝 ((∫ t in F.θMin..x, d t) - B_D x)) ∧
      Tendsto (fun η ↦
        (w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x) -
          w_F x * (F_can η).f x * Real.exp (-B_0 η x)) / η)
        (𝓝[≠] 0) (𝓝 (g_stage1 x)) := by
  intro D d H_D B_D J_dot x₀_η y_η b_η B_0 w_F g_stage1
  obtain ⟨hd_cont, _, hd_bdd, hH_props, hH_cont, _, _, _, _⟩ :=
    nonlocal_shift_kernels_props F δ hK hD_min hD_cont hD_bounds
  obtain ⟨_, _, _, _, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  obtain ⟨L_inv, _, hL_inv_left, _, _, hL_inv_reg⟩ := matchingIndex_type_inv_props F
  obtain ⟨_, hdis_props⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  obtain ⟨hx₀_tendsto, _, _, _, hβ_x₀_asymp⟩ :=
    lowerCutoff_asymptotics F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds
      hD_atom_int hF_can hF_can_zero_μ
  obtain ⟨_, _, _, _, hstage1_bounds⟩ := stage1_interpolation_bounds F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hD_atom_int hF_can hF_can_zero_μ
  have hβ_diff := plannedExposure_perturbed_deriv F δ hδ_cont hK hηBar_pos hηBar_leK
    hδ_bdd hD_min hD_cont hD_deriv hD_bounds hF_can
  let x_m := F.quantileFn (1 / 2)
  let L_F : ℝ → ℝ := fun z ↦ ∫ t in x_m..z, F.f t / (t * F.survivalFn t)
  let R_η : ℝ → ℝ → ℝ := fun η z ↦ Real.log (F.survivalFn z / (F_can η).survivalFn z)
  let J_η : ℝ → ℝ → ℝ := fun η z ↦
    R_η η z / z - ∫ t in {t : ℝ | z < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  -- First prove `J_η η z / η → J_dot z`, `(y_η η z - z) / η → ...`, and `y_η η z → z` for all `z`
  have hy_quot_all : ∀ z ∈ F.interiorInterval,
      Tendsto (fun η ↦ J_η η z / η) (𝓝[≠] 0) (𝓝 (J_dot z)) ∧
      Tendsto (fun η ↦ J_η η z) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun η ↦ (y_η η z - z) / η) (𝓝[≠] 0)
        (𝓝 ((z * F.survivalFn z / F.f z) * J_dot z)) ∧
      Tendsto (fun η ↦ y_η η z) (𝓝[≠] 0) (𝓝 z) := by
    intro z hz
    have hz_pos : 0 < z := F.θMin_nonneg.trans_lt hz.1
    obtain ⟨hd_inv2_int, _, _, _⟩ := hH_props z hz
    have hJ_quot : Tendsto (fun η ↦ J_η η z / η) (𝓝[≠] 0) (𝓝 (J_dot z)) := by
      rw [ ← tendsto_sub_nhds_zero_iff]
      have hub : Tendsto (fun η : ℝ ↦ (4 * K ^ 2 / z) * |η|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
          (4 * K ^ 2 / z)
      refine squeeze_zero_norm' ?_ hub
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)] with η hη_ne hη
      have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
      let T_z := {t : ℝ | z < t ∧ ENNReal.ofReal t < F.θMax}
      have hTz_meas : MeasurableSet T_z :=
        measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      have hR_int := (hshift_props η hη z hz).2.2.1
      have hR_quad : ∀ t ∈ F.interiorInterval,
          |R_η η t / η - d t| ≤ 2 * K ^ 2 * |η| := by
        intro t ht
        have hq := (hshift_props η hη t ht).2.1
        have hdt_le : (d t) ^ 2 ≤ K ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hK]; exact hd_bdd t ⟨ht.1.le, ht.2⟩)
        have h1 : |R_η η t / η - d t| * |η| = |R_η η t - η * d t| := by
          rw [← abs_mul]; congr 1
          rw [sub_mul, div_mul_cancel₀ _ hη_ne, mul_comm (d t) η]
        have h2 : 2 * η ^ 2 * (d t) ^ 2 ≤ (2 * K ^ 2 * |η|) * |η| := by
          calc 2 * η ^ 2 * (d t) ^ 2 ≤ 2 * η ^ 2 * K ^ 2 :=
                mul_le_mul_of_nonneg_left hdt_le (by positivity)
            _ = (2 * K ^ 2 * |η|) * |η| := by
                have hsq : |η| * |η| = η ^ 2 := by rw [← sq, sq_abs]
                nlinarith [hsq]
        exact le_of_mul_le_mul_right (by linarith [h1, hq, h2]) habs_pos
      have hrpow_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi z) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz_pos
      have hrpow_Tz : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) T_z volume :=
        hrpow_Ioi.mono_set fun _ ht ↦ ht.1
      have hrpow_le : ∫ t in T_z, t ^ (-2 : ℝ) ≤ 1 / z := by
        have heq := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz_pos
        have hval : -z ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = 1 / z := by
          rw [show (-2 : ℝ) + 1 = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le,
            Real.rpow_natCast, pow_one, one_div]; ring
        rw [hval] at heq; rw [← heq]
        exact setIntegral_mono_set hrpow_Ioi
          (ae_restrict_iff' measurableSet_Ioi |>.mpr (Eventually.of_forall fun t ht ↦
            Real.rpow_nonneg (hz_pos.trans ht).le _))
          (show T_z ⊆ Ioi z from fun _ ht ↦ ht.1).eventuallyLE
      have htail_diff : |((∫ t in T_z, R_η η t / t ^ 2) / η) - H_D z| ≤
          (2 * K ^ 2 / z) * |η| := by
        have hdiv_eq : (∫ t in T_z, R_η η t / t ^ 2) / η - H_D z =
            ∫ t in T_z, (R_η η t / η - d t) / t ^ 2 := by
          dsimp only [H_D]
          rw [← integral_div, ← integral_sub (hR_int.div_const η) hd_inv2_int]
          exact setIntegral_congr_fun hTz_meas fun t _ ↦ by
            dsimp only [R_η, d, D]; field_simp [hη_ne]
        rw [hdiv_eq, ← Real.norm_eq_abs]
        calc ‖∫ t in T_z, (R_η η t / η - d t) / t ^ 2‖
            ≤ ∫ t in T_z, ‖(R_η η t / η - d t) / t ^ 2‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in T_z, (2 * K ^ 2 * |η|) * t ^ (-2 : ℝ) := by
              refine setIntegral_mono_on
                (IntegrableOn.congr_fun ((hR_int.div_const η).sub hd_inv2_int)
                  (fun t _ ↦ by dsimp only [Pi.sub_apply, R_η, d, D]; field_simp [hη_ne])
                  hTz_meas).norm
                (hrpow_Tz.const_mul _) hTz_meas fun t ht ↦ ?_
              have ht_pos : 0 < t := hz_pos.trans ht.1
              have hrpow_eq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
                  Real.rpow_natCast]
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos), hrpow_eq,
                div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (hR_quad t ⟨hz.1.trans ht.1, ht.2⟩)
                (inv_nonneg.mpr (sq_nonneg t))
          _ = (2 * K ^ 2 * |η|) * ∫ t in T_z, t ^ (-2 : ℝ) := integral_const_mul _ _
          _ ≤ (2 * K ^ 2 * |η|) * (1 / z) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          _ = (2 * K ^ 2 / z) * |η| := by ring
      have hpt_diff : |(R_η η z / z) / η - d z / z| ≤ (2 * K ^ 2 / z) * |η| := by
        rw [show (R_η η z / z) / η - d z / z = (R_η η z / η - d z) / z by field_simp [hη_ne],
          abs_div, abs_of_pos hz_pos]
        calc |R_η η z / η - d z| / z ≤ (2 * K ^ 2 * |η|) / z :=
              div_le_div_of_nonneg_right (hR_quad z hz) hz_pos.le
          _ = (2 * K ^ 2 / z) * |η| := by ring
      rw [Real.norm_eq_abs]
      have hsplit_J : J_η η z / η - J_dot z =
          ((R_η η z / z) / η - d z / z) - (((∫ t in T_z, R_η η t / t ^ 2) / η) - H_D z) := by
        dsimp only [J_η, J_dot]; ring
      have h4K_eq : (4 * K ^ 2 / z) * |η| =
          (2 * K ^ 2 / z) * |η| + (2 * K ^ 2 / z) * |η| := by ring
      rw [hsplit_J, h4K_eq]
      exact (abs_sub _ _).trans (add_le_add hpt_diff htail_diff)
    have hJ_zero : Tendsto (fun η ↦ J_η η z) (𝓝[≠] 0) (𝓝 0) := by
      have hprod := hJ_quot.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
      simp only [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη_ne
      dsimp only [Function.comp_apply, id]; exact div_mul_cancel₀ _ hη_ne
    have hLz_RL : L_F z ∈ L_F '' F.interiorInterval := ⟨z, hz, rfl⟩
    have hd_Linv : HasDerivAt L_inv (z * F.survivalFn z / F.f z) (L_F z) := by
      have hd := (hL_inv_reg (L_F z) hLz_RL).2
      rwa [hL_inv_left z hz] at hd
    have hLinv_quot := tendsto_quot_comp_of_hasDerivAt hd_Linv hJ_zero hJ_quot
    have hy_quot : Tendsto (fun η ↦ (y_η η z - z) / η) (𝓝[≠] 0)
        (𝓝 ((z * F.survivalFn z / F.f z) * J_dot z)) := by
      refine hLinv_quot.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos),
        nhdsWithin_le_nhds (hx₀_tendsto.eventually (gt_mem_nhds hz.1))] with η hη hx₀_lt
      obtain ⟨hy_int, hLy, _⟩ := (hdis_props η hη).2.2.2.1 z ⟨hx₀_lt, hz.2⟩
      have hLy' : L_F (y_η η z) = L_F z + J_η η z := hLy
      have hy_eq : L_inv (L_F z + J_η η z) = y_η η z := by
        rw [← hLy', hL_inv_left (y_η η z) hy_int]
      rw [hy_eq, hL_inv_left z hz]
    have hy_lim : Tendsto (fun η ↦ y_η η z) (𝓝[≠] 0) (𝓝 z) := by
      have hprod := hy_quot.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
      simp only [mul_zero] at hprod
      have hsub : Tendsto (fun η ↦ y_η η z - z) (𝓝[≠] 0) (𝓝 0) := by
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η hη_ne
        dsimp only [id]; exact div_mul_cancel₀ _ hη_ne
      simpa using hsub.add (tendsto_const_nhds (x := z))
    exact ⟨hJ_quot, hJ_zero, hy_quot, hy_lim⟩
  -- Now prove the 3 pointwise limits at `x ∈ F.interiorInterval`
  intro x hx
  obtain ⟨_, _, hy_quot_x, hy_lim_x⟩ := hy_quot_all x hx
  -- Limit `(b_η η x - B_0 η x) / η → (∫ t in F.θMin..x, d t) - B_D x`
  have hd_iv_x : IntervalIntegrable d volume F.θMin x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
    have hsub : Ioo F.θMin x ⊆ F.halfOpenSupport := fun t ht ↦
      ⟨ht.1.le, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
    have hfin : volume (Ioo F.θMin x) < ⊤ := by simp
    refine (integrableOn_const (hs := hfin.ne) (C := K)).mono'
      ((hd_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact hd_bdd t (hsub ht)
  have htH_iv_x : IntervalIntegrable (fun t ↦ t * H_D t) volume F.θMin x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
    have hsub : Ioo F.θMin x ⊆ F.interiorInterval := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
    have hfin : volume (Ioo F.θMin x) < ⊤ := by simp
    refine (integrableOn_const (hs := hfin.ne) (C := K)).mono'
      (((continuousOn_id.mul hH_cont).mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact (hH_props t (hsub ht)).2.2.1
  have hb_quot_x : Tendsto (fun η ↦ (b_η η x - B_0 η x) / η) (𝓝[≠] 0)
      (𝓝 ((∫ t in F.θMin..x, d t) - B_D x)) := by
    have htarget_eq : (∫ t in F.θMin..x, d t) - B_D x =
        ∫ t in F.θMin..x, (d t - t * H_D t) :=
      (intervalIntegral.integral_sub hd_iv_x htH_iv_x).symm
    rw [htarget_eq, Metric.tendsto_nhds]
    intro ε hε
    let step := min ((x - F.θMin) / 2) (ε / (96 * (K + 1)))
    have hstep_pos : 0 < step :=
      lt_min (half_pos (sub_pos.mpr hx.1)) (div_pos hε (by positivity))
    let r := F.θMin + step
    have hr_Ioo : r ∈ Ioo F.θMin x := by
      refine ⟨by dsimp [r]; linarith, ?_⟩
      have hle : step ≤ (x - F.θMin) / 2 := min_le_left _ _
      dsimp [r]; linarith [hx.1, hle]
    have hr_int : r ∈ F.interiorInterval :=
      ⟨hr_Ioo.1, (ENNReal.ofReal_le_ofReal hr_Ioo.2.le).trans_lt hx.2⟩
    have hr_sub_le : r - F.θMin ≤ ε / (96 * (K + 1)) := by
      have hle : step ≤ ε / (96 * (K + 1)) := min_le_right _ _
      dsimp [r]; linarith [hle]
    obtain ⟨δ_rx, hδ_rx_pos, C_rx, hC_rx_nn, hlip_rx⟩ :=
      (hstage1_bounds 0 h0_mem).2.2.2 r x hr_Ioo.2 hr_int hx
    -- Compact `[r, x]` limit via dominated convergence on `[r, x]`
    have hmid_lim : Tendsto
        (fun η ↦ ∫ t in r..x, ((y_η η t - t) / η) * ((F_can η).f t / (F_can η).survivalFn t))
        (𝓝[≠] 0) (𝓝 (∫ t in r..x, (d t - t * H_D t))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ C_rx) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_rx_pos)] with η _ hη_ball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη_ball
        obtain ⟨hη_Ioo, hx₀_lt_r, _, _⟩ := hlip_rx η hη_ball
        have hIcc_U : Icc r x ⊆ {z : ℝ | x₀_η η < z ∧ ENNReal.ofReal z < F.θMax} := fun t ht ↦
          ⟨hx₀_lt_r.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
        have hIcc_int : Icc r x ⊆ F.interiorInterval := fun t ht ↦
          ⟨hr_int.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
        obtain ⟨_, _, _, _, _, _, _, hη_c⟩ := stage1_dom_and_interp_curve F δ hK hηBar_pos
          hηBar_leK hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
        obtain ⟨y_s, _, _, _, hy_s_c, _, _, _, hys_p⟩ := hη_c η hη_Ioo
        have hy_c : ContinuousOn (y_η η) (Icc r x) :=
          (hy_s_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨⟨zero_le_one, le_rfl⟩, hIcc_U ht⟩).congr
            fun t ht ↦ (hys_p t (hIcc_U ht)).2.1.symm
        have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
          unfold RegularValueDist.interiorInterval
          rw [(hF_can η hη_Ioo).2.1, (hF_can η hη_Ioo).2.2.1]
        have ha_c : ContinuousOn (fun t ↦ (F_can η).f t / (F_can η).survivalFn t) (Icc r x) :=
          ((F_can η).f_continuousOn.div (F_can η).continuous_survivalFn.continuousOn fun t ht ↦
            ((F_can η).survivalFn_pos ht.2).ne').mono (hIcc_int.trans hint_eq.symm.subset)
        have htot_c : ContinuousOn
            (fun t ↦ ((y_η η t - t) / η) * ((F_can η).f t / (F_can η).survivalFn t))
            (uIoc r x) :=
          ((((hy_c.sub continuousOn_id).div_const η).mul ha_c).mono
            (uIoc_of_le hr_Ioo.2.le ▸ Ioc_subset_Icc_self))
        exact htot_c.aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_rx_pos)] with η hη_ne hη_ball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη_ball
        have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
        obtain ⟨_, _, hlip_t, _⟩ := hlip_rx η hη_ball
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [uIoc_of_le hr_Ioo.2.le] at ht
        have ht_Icc : t ∈ Icc r x := ⟨ht.1.le, ht.2⟩
        have hb_t := hlip_t t ht_Icc
        rw [Real.norm_eq_abs, abs_mul, abs_div,
          show |(F_can η).f t / (F_can η).survivalFn t| =
            (F_can η).f t / (F_can η).survivalFn t from abs_of_nonneg (by
            have hη_Ioo := (hlip_rx η hη_ball).1
            have ht_G₁ : t ∈ (F_can η).interiorInterval := by
              unfold RegularValueDist.interiorInterval
              rw [(hF_can η hη_Ioo).2.1, (hF_can η hη_Ioo).2.2.1]
              exact ⟨hr_int.1.trans_le ht_Icc.1,
                (ENNReal.ofReal_le_ofReal ht_Icc.2).trans_lt hx.2⟩
            exact div_nonneg ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
              ((F_can η).survivalFn_pos ht_G₁.2).le),
          div_mul_eq_mul_div, div_le_iff₀ habs_pos]
        exact hb_t
      · refine Eventually.of_forall fun t ht ↦ ?_
        rw [uIoc_of_le hr_Ioo.2.le] at ht
        have ht_int : t ∈ F.interiorInterval :=
          ⟨hr_int.1.trans ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
        have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
        have hf_pos := F.f_pos t ht_int.1 ht_int.2
        have hS_pos := F.survivalFn_pos ht_int.2
        obtain ⟨_, _, hy_q_t, _⟩ := hy_quot_all t ht_int
        have ha_lim_t : Tendsto (fun η ↦ (F_can η).f t / (F_can η).survivalFn t)
            (𝓝[≠] 0) (𝓝 (F.f t / F.survivalFn t)) := by
          have hf_c : Continuous (fun η : ℝ ↦ F.f t + η * δ t) := by fun_prop
          have hS_c : Continuous (fun η : ℝ ↦ F.survivalFn t - η * D t) := by fun_prop
          have hf_l : Tendsto (fun η : ℝ ↦ F.f t + η * δ t) (𝓝 0) (𝓝 (F.f t)) := by
            simpa using hf_c.tendsto 0
          have hS_l : Tendsto (fun η : ℝ ↦ F.survivalFn t - η * D t) (𝓝 0)
              (𝓝 (F.survivalFn t)) := by
            simpa using hS_c.tendsto 0
          refine ((hf_l.div hS_l hS_pos.ne').mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)]
            with η hη
          rw [(hF_can η hη).2.2.2.1, ((hF_can η hη).2.2.2.2.2 t ⟨ht_int.1.le, ht_int.2.le⟩).2]
          rfl
        have hmul_l := hy_q_t.mul ha_lim_t
        have hval : ((t * F.survivalFn t / F.f t) * J_dot t) * (F.f t / F.survivalFn t) =
            d t - t * H_D t := by
          dsimp [J_dot]; field_simp [hf_pos.ne', hS_pos.ne', ht_pos.ne']
        rwa [hval] at hmul_l
    -- Bound `(F.θMin, r)` on target: `|∫ t in F.θMin..r, (d t - t * H_D t)| < ε / 3`
    have hlo_target : |∫ t in F.θMin..r, (d t - t * H_D t)| < ε / 3 := by
      have hsub_r : Ioo F.θMin r ⊆ F.interiorInterval := fun t ht ↦
        ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hr_int.2⟩
      have hfin_r : volume (Ioo F.θMin r) < ⊤ := by simp
      have hd_iv_r : IntervalIntegrable d volume F.θMin r :=
        hd_iv_x.mono_set (uIcc_of_le hr_Ioo.1.le ▸ uIcc_of_le hx.1.le ▸
          Icc_subset_Icc_right hr_Ioo.2.le)
      have htH_iv_r : IntervalIntegrable (fun t ↦ t * H_D t) volume F.θMin r :=
        htH_iv_x.mono_set (uIcc_of_le hr_Ioo.1.le ▸ uIcc_of_le hx.1.le ▸
          Icc_subset_Icc_right hr_Ioo.2.le)
      rw [intervalIntegral.integral_of_le hr_Ioo.1.le, integral_Ioc_eq_integral_Ioo,
        ← Real.norm_eq_abs]
      calc ‖∫ t in Ioo F.θMin r, (d t - t * H_D t)‖
          ≤ ∫ t in Ioo F.θMin r, ‖d t - t * H_D t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo F.θMin r, (2 * K) := by
            refine setIntegral_mono_on
              (((intervalIntegrable_iff_integrableOn_Ioo_of_le hr_Ioo.1.le).mp
                (hd_iv_r.sub htH_iv_r)).norm)
              (integrableOn_const (hs := hfin_r.ne)) measurableSet_Ioo fun t ht ↦ ?_
            have ht_i := hsub_r ht
            rw [Real.norm_eq_abs]
            exact (abs_sub _ _).trans (by
              linarith [hd_bdd t ⟨ht_i.1.le, ht_i.2⟩, (hH_props t ht_i).2.2.1])
        _ = (2 * K) * (r - F.θMin) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hr_Ioo.1.le), smul_eq_mul, mul_comm]
        _ ≤ (2 * (K + 1)) * (ε / (96 * (K + 1))) := by
            refine mul_le_mul (by linarith) hr_sub_le (sub_nonneg.mpr hr_Ioo.1.le) (by positivity)
        _ = ε / 48 := by field_simp [(by positivity : (0 : ℝ) < K + 1).ne']; ring
        _ < ε / 3 := by linarith
    -- Combine on `𝓝[≠] 0`
    have hy_r_ev := (Metric.tendsto_nhds.mp (hy_quot_all r hr_int).2.2.2 (r - F.θMin)
      (sub_pos.mpr hr_Ioo.1))
    have hmid_ev := Metric.tendsto_nhds.mp hmid_lim (ε / 3) (by linarith)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_rx_pos),
      hy_r_ev, hmid_ev] with η hη_ne hη_ball hy_r_dist hmid_dist
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη_ball
    obtain ⟨hη_Ioo, hx₀_lt_r, _, _⟩ := hlip_rx η hη_ball
    have hr_U : r ∈ {z : ℝ | x₀_η η < z ∧ ENNReal.ofReal z < F.θMax} := ⟨hx₀_lt_r, hr_int.2⟩
    have hx_U : x ∈ {z : ℝ | x₀_η η < z ∧ ENNReal.ofReal z < F.θMax} :=
      ⟨hx₀_lt_r.trans hr_Ioo.2, hx.2⟩
    have hlo_η : |(b_η η r - B_0 η r) / η| < ε / 3 := by
      have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
      have hb_r := ((hstage1_bounds η hη_Ioo).1 r hr_U).2.2
      rw [Real.dist_eq] at hy_r_dist
      have hy_r_le : max r (y_η η r) - F.θMin ≤ 2 * (r - F.θMin) := by
        have h1 : y_η η r ≤ 2 * r - F.θMin := by linarith [(abs_lt.mp hy_r_dist).2]
        have h2 : max r (y_η η r) ≤ 2 * r - F.θMin := max_le (by linarith [hr_Ioo.1]) h1
        linarith
      rw [abs_div, div_lt_iff₀ habs_pos]
      calc |b_η η r - B_0 η r|
          ≤ 12 * K * |η| * (max r (y_η η r) - F.θMin) := hb_r
        _ ≤ 12 * K * |η| * (2 * (r - F.θMin)) :=
            mul_le_mul_of_nonneg_left hy_r_le (by positivity)
        _ ≤ 24 * (K + 1) * |η| * (ε / (96 * (K + 1))) := by
            have hK1 : 24 * K * |η| ≤ 24 * (K + 1) * |η| := by nlinarith [abs_nonneg η]
            calc 12 * K * |η| * (2 * (r - F.θMin))
                = (24 * K * |η|) * (r - F.θMin) := by ring
              _ ≤ (24 * (K + 1) * |η|) * (ε / (96 * (K + 1))) :=
                  mul_le_mul hK1 hr_sub_le (sub_nonneg.mpr hr_Ioo.1.le) (by positivity)
        _ = (ε / 4) * |η| := by field_simp [(by positivity : (0 : ℝ) < K + 1).ne']; ring
        _ < (ε / 3) * |η| := mul_lt_mul_of_pos_right (by linarith) habs_pos
    -- Split `(b_η η x - B_0 η x) / η` and `∫_{F.θMin}^x (d - t H_D)` at `r`
    have hsplit_η : (b_η η x - B_0 η x) / η =
        (b_η η r - B_0 η r) / η +
          ∫ t in r..x, ((y_η η t - t) / η) * ((F_can η).f t / (F_can η).survivalFn t) := by
      have hB0_r := ((hstage1_bounds η hη_Ioo).1 r hr_U).1
      have hB0_x := ((hstage1_bounds η hη_Ioo).1 x hx_U).1
      -- `b_η η x - b_η η r = ∫ t in r..x, y_η η t * a_η t`
      have hIcc_U : Icc r x ⊆ {z : ℝ | x₀_η η < z ∧ ENNReal.ofReal z < F.θMax} := fun t ht ↦
        ⟨hx₀_lt_r.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
      have hIcc_int : Icc r x ⊆ F.interiorInterval := fun t ht ↦
        ⟨hr_int.1.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx.2⟩
      have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
        unfold RegularValueDist.interiorInterval
        rw [(hF_can η hη_Ioo).2.1, (hF_can η hη_Ioo).2.2.1]
      -- Use `b_η` integrability via `asymDisaster_type_formula` / `stage1_dom_and_interp_curve`
      obtain ⟨_, _, _, _, _, _, _, hη_c⟩ := stage1_dom_and_interp_curve F δ hK hηBar_pos
        hηBar_leK hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
      obtain ⟨y_s, _, dy_dt, _, hy_s_c, _, hdy_dt_c, _, hys_p⟩ := hη_c η hη_Ioo
      have hy_cont_U : ContinuousOn (y_η η) {z : ℝ | x₀_η η < z ∧ ENNReal.ofReal z < F.θMax} :=
        (hy_s_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨⟨zero_le_one, le_rfl⟩, ht⟩).congr fun t ht ↦ (hys_p t ht).2.1.symm
      have hy_mono_x : ∀ t ∈ Ioo (x₀_η η) x, y_η η t ≤ y_η η x := by
        intro t ht
        have ht_U : t ∈ {z : ℝ | x₀_η η < z ∧ ENNReal.ofReal z < F.θMax} :=
          ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
        have hsub_tx : Icc t x ⊆ {z : ℝ | x₀_η η < z ∧ ENNReal.ofReal z < F.θMax} := fun z hz ↦
          ⟨ht.1.trans_le hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hx.2⟩
        have hy1_c : ContinuousOn (fun z ↦ y_s 1 z) [[t, x]] := by
          rw [uIcc_of_le ht.2.le]
          exact hy_s_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hsub_tx hz⟩
        have hdt1_c : ContinuousOn (fun z ↦ dy_dt 1 z) [[t, x]] := by
          rw [uIcc_of_le ht.2.le]
          exact hdy_dt_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hsub_tx hz⟩
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hy1_c
          (fun z hz ↦ by
            rw [min_eq_left ht.2.le, max_eq_right ht.2.le] at hz
            exact ((hys_p z (hsub_tx ⟨hz.1.le, hz.2.le⟩)).2.2 1 ⟨zero_le_one, le_rfl⟩)
              |>.2.2.2.2.1.hasDerivWithinAt)
          (hdt1_c.intervalIntegrable (μ := volume))
        rw [(hys_p x hx_U).2.1, (hys_p t ht_U).2.1] at hftc
        have hnn := intervalIntegral.integral_nonneg (μ := volume) ht.2.le fun z hz ↦
          (((hys_p z (hsub_tx hz)).2.2 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.2.1).le
        linarith
      have hsub_x_G₁ : Ioo (x₀_η η) x ⊆ (F_can η).interiorInterval := fun t ht ↦
        hint_eq.symm ▸ ⟨(hdis_props η hη_Ioo).1.1.trans_lt ht.1,
          (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
      have hSx_pos : 0 < (F_can η).survivalFn x :=
        (F_can η).survivalFn_pos (hint_eq.symm ▸ hx).2
      have hya_int_x : IntegrableOn
          (fun t ↦ y_η η t * ((F_can η).f t / (F_can η).survivalFn t))
          (Ioo (x₀_η η) x) volume := by
        have ha_c_U : ContinuousOn (fun t ↦ (F_can η).f t / (F_can η).survivalFn t)
            (Ioo (x₀_η η) x) :=
          ((F_can η).f_continuousOn.div (F_can η).continuous_survivalFn.continuousOn fun t ht ↦
            ((F_can η).survivalFn_pos ht.2).ne').mono hsub_x_G₁
        refine (((F_can η).integrableOn_f.mono_set hsub_x_G₁).const_mul
          (y_η η x / (F_can η).survivalFn x)).mono'
          (((hy_cont_U.mono fun t ht ↦ ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩)
            |>.mul ha_c_U).aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_G₁ := hsub_x_G₁ ht
        have hSt_pos := (F_can η).survivalFn_pos ht_G₁.2
        have hSt_ge : (F_can η).survivalFn x ≤ (F_can η).survivalFn t :=
          sub_le_sub_left ((cdf (F_can η).μ).mono ht.2.le) 1
        have hyt_nn : 0 ≤ y_η η t := F.θMin_nonneg.trans
          ((hdis_props η hη_Ioo).2.2.2.1 t
            ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩).1.1.le
        have hyx_nn : 0 ≤ y_η η x :=
          F.θMin_nonneg.trans ((hdis_props η hη_Ioo).2.2.2.1 x hx_U).1.1.le
        have hft_nn : 0 ≤ (F_can η).f t := ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
        rw [Real.norm_of_nonneg (mul_nonneg hyt_nn (div_nonneg hft_nn hSt_pos.le)),
          show y_η η t * ((F_can η).f t / (F_can η).survivalFn t) =
            (y_η η t / (F_can η).survivalFn t) * (F_can η).f t by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div₀ hyx_nn (hy_mono_x t ht) hSx_pos hSt_ge) hft_nn
      have hta_int_x : IntegrableOn
          (fun t ↦ t * ((F_can η).f t / (F_can η).survivalFn t))
          (Ioo (x₀_η η) x) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (show (F_can η).θMin ≤ x by
          rw [(hF_can η hη_Ioo).2.1]; exact hx.1.le)).mp
          (intervalIntegrable_mul_hazardRate (F_can η) (by
            unfold RegularValueDist.halfOpenSupport
            rw [(hF_can η hη_Ioo).2.1, (hF_can η hη_Ioo).2.2.1]
            exact ⟨hx.1.le, hx.2⟩))).mono_set
          (Ioo_subset_Ioo_left (by rw [(hF_can η hη_Ioo).2.1]; exact (hdis_props η hη_Ioo).1.1))
      have hya_iv1 : IntervalIntegrable
          (fun t ↦ y_η η t * ((F_can η).f t / (F_can η).survivalFn t)) volume (x₀_η η) r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₀_lt_r.le).mpr
          (hya_int_x.mono_set (Ioo_subset_Ioo_right hr_Ioo.2.le))
      have hya_iv2 : IntervalIntegrable
          (fun t ↦ y_η η t * ((F_can η).f t / (F_can η).survivalFn t)) volume r x :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr_Ioo.2.le).mpr
          (hya_int_x.mono_set (Ioo_subset_Ioo_left hx₀_lt_r.le))
      have hta_iv1 : IntervalIntegrable
          (fun t ↦ t * ((F_can η).f t / (F_can η).survivalFn t)) volume (x₀_η η) r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₀_lt_r.le).mpr
          (hta_int_x.mono_set (Ioo_subset_Ioo_right hr_Ioo.2.le))
      have hta_iv2 : IntervalIntegrable
          (fun t ↦ t * ((F_can η).f t / (F_can η).survivalFn t)) volume r x :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr_Ioo.2.le).mpr
          (hta_int_x.mono_set (Ioo_subset_Ioo_left hx₀_lt_r.le))
      have hadd_b : b_η η r + ∫ t in r..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t) =
          b_η η x := intervalIntegral.integral_add_adjacent_intervals hya_iv1 hya_iv2
      have hadd_B : B_0 η r + ∫ t in r..x, t * ((F_can η).f t / (F_can η).survivalFn t) =
          B_0 η x := by
        dsimp only [B_0, x₀_η] at hB0_r hB0_x ⊢
        rw [hB0_r, hB0_x]
        exact intervalIntegral.integral_add_adjacent_intervals hta_iv1 hta_iv2
      have hsub_rx : (b_η η x - B_0 η x) - (b_η η r - B_0 η r) =
          ∫ t in r..x, (y_η η t - t) * ((F_can η).f t / (F_can η).survivalFn t) := by
        have hc : (∫ t in r..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t)) -
            ∫ t in r..x, t * ((F_can η).f t / (F_can η).survivalFn t) =
          ∫ t in r..x, (y_η η t - t) * ((F_can η).f t / (F_can η).survivalFn t) := by
          rw [← intervalIntegral.integral_sub hya_iv2 hta_iv2]
          exact intervalIntegral.integral_congr fun t _ ↦ by ring
        linarith [hadd_b, hadd_B, hc]
      have hdiv_rx : (∫ t in r..x, (y_η η t - t) * ((F_can η).f t / (F_can η).survivalFn t)) / η =
          ∫ t in r..x, ((y_η η t - t) / η) * ((F_can η).f t / (F_can η).survivalFn t) := by
        rw [← intervalIntegral.integral_div]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [← hdiv_rx, ← hsub_rx]; field_simp [hη_ne]; ring
    have hsplit_lim : ∫ t in F.θMin..x, (d t - t * H_D t) =
        (∫ t in F.θMin..r, (d t - t * H_D t)) + ∫ t in r..x, (d t - t * H_D t) := by
      have hiv1 := (hd_iv_x.sub htH_iv_x).mono_set
        (uIcc_of_le hr_Ioo.1.le ▸ uIcc_of_le hx.1.le ▸ Icc_subset_Icc_right hr_Ioo.2.le)
      have hiv2 := (hd_iv_x.sub htH_iv_x).mono_set
        (uIcc_of_le hr_Ioo.2.le ▸ uIcc_of_le hx.1.le ▸ Icc_subset_Icc_left hr_Ioo.1.le)
      exact (intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2).symm
    rw [Real.dist_eq, hsplit_η, hsplit_lim]
    rw [Real.dist_eq] at hmid_dist
    have htri : |(b_η η r - B_0 η r) / η +
        (∫ t in r..x, ((y_η η t - t) / η) * ((F_can η).f t / (F_can η).survivalFn t)) -
        ((∫ t in F.θMin..r, (d t - t * H_D t)) + ∫ t in r..x, (d t - t * H_D t))| ≤
      |(b_η η r - B_0 η r) / η| + |∫ t in F.θMin..r, (d t - t * H_D t)| +
        |(∫ t in r..x, ((y_η η t - t) / η) * ((F_can η).f t / (F_can η).survivalFn t)) -
          ∫ t in r..x, (d t - t * H_D t)| := by
      have heq : (b_η η r - B_0 η r) / η +
          (∫ t in r..x, ((y_η η t - t) / η) * ((F_can η).f t / (F_can η).survivalFn t)) -
          ((∫ t in F.θMin..r, (d t - t * H_D t)) + ∫ t in r..x, (d t - t * H_D t)) =
        ((b_η η r - B_0 η r) / η - ∫ t in F.θMin..r, (d t - t * H_D t)) +
          ((∫ t in r..x, ((y_η η t - t) / η) * ((F_can η).f t / (F_can η).survivalFn t)) -
            ∫ t in r..x, (d t - t * H_D t)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    linarith
  -- Pointwise limit of `(Φ₁ η x - Φ₀ η x) / η`
  have hw_quot_x : Tendsto (fun η ↦ (w_F (y_η η x) - w_F x) / η) (𝓝[≠] 0)
      (𝓝 ((F.survivalFn x - x * F.f x) * ((x * F.survivalFn x / F.f x) * J_dot x))) := by
    have hd_w : HasDerivAt w_F (F.survivalFn x - x * F.f x) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_survivalFn F hx)).congr_deriv (by dsimp; ring)
    have hu_z : Tendsto (fun η ↦ y_η η x - x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hy_lim_x.sub (tendsto_const_nhds (x := x))
    have hq := tendsto_quot_comp_of_hasDerivAt hd_w hu_z hy_quot_x
    exact hq.congr fun η ↦ by rw [add_sub_cancel]
  have hB0_lim_x : Tendsto (fun η ↦ B_0 η x) (𝓝[≠] 0) (𝓝 (plannedExposure F x)) := by
    obtain ⟨hβ_p, hβ0_eq, _⟩ := hβ_diff x hx
    have hβx_cont : Tendsto (fun η ↦ plannedExposure (F_can η) x) (𝓝[≠] 0)
        (𝓝 (plannedExposure F x)) :=
      (hβ0_eq ▸ (hβ_p 0 h0_mem).2.1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    -- `plannedExposure (F_can η) (x₀_η η) → 0` on `𝓝[≠] 0`
    let S_0 : ℝ := if 0 < F.θMin then -∫ t in F.interiorInterval, D t / (t ^ 2 * F.survivalFn t)
      else 0
    let kink_η : ℝ → ℝ := fun η ↦ if 0 < F.θMin then F.θMin ^ 2 * max (-η * S_0) 0 else 0
    have hkink_lim0 : Tendsto kink_η (𝓝[≠] 0) (𝓝 0) := by
      by_cases hθ : 0 < F.θMin
      · have hm : Tendsto (fun η : ℝ ↦ max (-η * S_0) 0) (𝓝 0) (𝓝 0) := by
          have h1c : Continuous (fun η : ℝ ↦ -η * S_0) := by fun_prop
          have h1 : Tendsto (fun η : ℝ ↦ -η * S_0) (𝓝 0) (𝓝 0) := by
            simpa using h1c.tendsto 0
          simpa using h1.max (tendsto_const_nhds (x := (0 : ℝ)))
        have hc : Tendsto (fun η : ℝ ↦ F.θMin ^ 2 * max (-η * S_0) 0) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (hm.const_mul (F.θMin ^ 2)).mono_left nhdsWithin_le_nhds
        exact hc.congr fun η ↦ by simp [kink_η, hθ]
      · exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun η ↦ by simp [kink_η, hθ]
    have hsub_zero : Tendsto (fun η ↦ plannedExposure (F_can η) (x₀_η η) - kink_η η)
        (𝓝[≠] 0) (𝓝 0) := by
      have hp := hβ_x₀_asymp.mul
        ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      simp only [zero_mul] at hp
      refine hp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη_ne
      dsimp only [x₀_η, kink_η, S_0, D]
      exact div_mul_cancel₀ _ (abs_ne_zero.mpr hη_ne)
    have hβ_x₀_lim0 : Tendsto (fun η ↦ plannedExposure (F_can η) (x₀_η η)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hsub_zero.add hkink_lim0
    simpa [B_0] using hβx_cont.sub hβ_x₀_lim0
  have hb_lim_x : Tendsto (fun η ↦ b_η η x) (𝓝[≠] 0) (𝓝 (plannedExposure F x)) := by
    have hp := hb_quot_x.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
    simp only [mul_zero] at hp
    have hsub : Tendsto (fun η ↦ b_η η x - B_0 η x) (𝓝[≠] 0) (𝓝 0) := by
      refine hp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη_ne
      dsimp only [id]; exact div_mul_cancel₀ _ hη_ne
    simpa using hsub.add hB0_lim_x
  have hexp_quot_x : Tendsto (fun η ↦ (Real.exp (-b_η η x) - Real.exp (-B_0 η x)) / η)
      (𝓝[≠] 0) (𝓝 (-Real.exp (-plannedExposure F x) * ((∫ t in F.θMin..x, d t) - B_D x))) := by
    have hd_e : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).exp
    have hu_z : Tendsto (fun η ↦ b_η η x - B_0 η x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hb_lim_x.sub hB0_lim_x
    have hq := tendsto_quot_comp_of_hasDerivAt hd_e hu_z hb_quot_x
    have hexp_B0 : Tendsto (fun η ↦ Real.exp (-B_0 η x)) (𝓝[≠] 0)
        (𝓝 (Real.exp (-plannedExposure F x))) :=
      (Real.continuous_exp.tendsto _).comp hB0_lim_x.neg
    have hmul := hexp_B0.mul hq
    refine (hmul.congr fun η ↦ ?_).trans (by
      rw [show Real.exp (-plannedExposure F x) * (-1 * ((∫ t in F.θMin..x, d t) - B_D x)) =
          -Real.exp (-plannedExposure F x) * ((∫ t in F.θMin..x, d t) - B_D x) by ring])
    rw [zero_add, neg_zero, Real.exp_zero,
      show Real.exp (-B_0 η x) * ((Real.exp (-(b_η η x - B_0 η x)) - 1) / η) =
        (Real.exp (-B_0 η x) * Real.exp (-(b_η η x - B_0 η x)) - Real.exp (-B_0 η x)) / η by ring,
      ← Real.exp_add, show -B_0 η x + -(b_η η x - B_0 η x) = -b_η η x by ring]
  have hfη_lim_x : Tendsto (fun η ↦ (F_can η).f x) (𝓝[≠] 0) (𝓝 (F.f x)) := by
    have hlc : Continuous (fun η : ℝ ↦ F.f x + η * δ x) := by fun_prop
    have hl : Tendsto (fun η : ℝ ↦ F.f x + η * δ x) (𝓝[≠] 0) (𝓝 (F.f x)) := by
      simpa using (hlc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hl.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)]
      with η hη
    rw [(hF_can η hη).2.2.2.1]
  have hexp_b_lim_x : Tendsto (fun η ↦ Real.exp (-b_η η x)) (𝓝[≠] 0)
      (𝓝 (Real.exp (-plannedExposure F x))) :=
    (Real.continuous_exp.tendsto _).comp hb_lim_x.neg
  have htot := ((hw_quot_x.mul hfη_lim_x).mul hexp_b_lim_x).add
    (((tendsto_const_nhds (x := w_F x)).mul hfη_lim_x).mul hexp_quot_x)
  have hf_ne : F.f x ≠ 0 := (F.f_pos x hx.1 hx.2).ne'
  have htot_val :
      ((F.survivalFn x - x * F.f x) * ((x * F.survivalFn x / F.f x) * J_dot x)) * F.f x *
          Real.exp (-plannedExposure F x) +
        w_F x * F.f x * (-Real.exp (-plannedExposure F x) * ((∫ t in F.θMin..x, d t) - B_D x)) =
      g_stage1 x := by
    dsimp only [g_stage1, w_F]; field_simp [hf_ne]; ring
  rw [htot_val] at htot
  refine ⟨hy_lim_x, hb_quot_x, htot.congr fun η ↦ ?_⟩
  ring

private theorem matchingShift_stage1_integrable (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    let x₀_η : ℝ → ℝ := fun η ↦
      (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
    let y_η : ℝ → ℝ → ℝ := fun η x ↦
      F.quantileFn (limitRankMatch (F_can η).quantileFn F.quantileFn ((F_can η).cdfFn x))
    let b_η : ℝ → ℝ → ℝ := fun η x ↦
      ∫ t in x₀_η η..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t)
    let B_0 : ℝ → ℝ → ℝ := fun η x ↦
      plannedExposure (F_can η) x - plannedExposure (F_can η) (x₀_η η)
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let g_stage1 : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (w_F x * (F.survivalFn x - x * F.f x) * J_dot x -
          w_F x * F.f x * ((∫ t in F.θMin..x, d t) - B_D x))
    let M_K : ℝ := (15 * K + 1) * (F.mean + 1)
    IntegrableOn g_stage1 F.interiorInterval volume ∧
      (∀ x ∈ F.interiorInterval, |g_stage1 x| ≤ M_K * (F.survivalFn x + x * F.f x)) ∧
      ∀ η ∈ Ioo (-ηBar) ηBar,
        IntegrableOn (fun x ↦ w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x))
          {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} volume ∧
        IntegrableOn (fun x ↦ w_F x * (F_can η).f x * Real.exp (-B_0 η x))
          {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} volume := by
  intro D d H_D B_D J_dot x₀_η y_η b_η B_0 w_F g_stage1 M_K
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨_, _, hβ_nn, hβ_cont⟩ := plannedExposure_props F
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨hd_cont, _, hd_bdd, hH_props, hH_cont, hB_cont, _, hB_bdd, _⟩ :=
    nonlocal_shift_kernels_props F δ hK hD_min hD_cont hD_bounds
  obtain ⟨hdom_int, _, _, _, _, _, _, hη_interp⟩ := stage1_dom_and_interp_curve F δ hK hηBar_pos
    hηBar_leK hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  obtain ⟨_, hdis_props⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  -- 1. Continuity, pointwise bound, and integrability of `g_stage1`
  have hg1_cont : ContinuousOn g_stage1 F.interiorInterval := by
    have hprim_d : ContinuousOn (fun x ↦ ∫ t in F.θMin..x, d t) F.interiorInterval :=
      (continuousOn_primitive_halfOpenSupport F fun x₁ hx₁ ↦ by
        refine (hd_cont.mono ?_).intervalIntegrable
        rw [uIcc_of_le hx₁.1.le]
        exact fun y hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt hx₁.2⟩).mono
        (interior_sub_ho F)
    have hJ_cont : ContinuousOn J_dot F.interiorInterval :=
      ((hd_cont.mono (interior_sub_ho F)).div continuousOn_id fun x hx ↦
        (F.θMin_nonneg.trans_lt hx.1).ne').sub hH_cont
    have hw_cont : ContinuousOn w_F F.interiorInterval :=
      continuousOn_id.mul F.continuous_survivalFn.continuousOn
    exact (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg).mul
      (((hw_cont.mul (F.continuous_survivalFn.continuousOn.sub
        (continuousOn_id.mul F.f_continuousOn))).mul hJ_cont).sub
        ((hw_cont.mul F.f_continuousOn).mul
          (hprim_d.sub (hB_cont.mono (interior_sub_ho F)))))
  have hg1_bound : ∀ x ∈ F.interiorInterval,
      |g_stage1 x| ≤ M_K * (F.survivalFn x + x * F.f x) := by
    intro x hx
    have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
    have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
    have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx.1 hx.2).le
    have hxf_nn : 0 ≤ x * F.f x := mul_nonneg hx_pos.le hf_nn
    have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
    have ht1 : |w_F x * (F.survivalFn x - x * F.f x) * J_dot x| ≤
        2 * K * (F.survivalFn x + x * F.f x) := by
      have heq : w_F x * (F.survivalFn x - x * F.f x) * J_dot x =
          (x * J_dot x) * F.survivalFn x * (F.survivalFn x - x * F.f x) := by
        dsimp [w_F]; ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg hS_nn]
      have hsub_le : |F.survivalFn x - x * F.f x| ≤ F.survivalFn x + x * F.f x :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hS_nn, abs_of_nonneg hxf_nn])
      calc |x * J_dot x| * F.survivalFn x * |F.survivalFn x - x * F.f x|
          ≤ (2 * K) * 1 * (F.survivalFn x + x * F.f x) :=
            mul_le_mul (mul_le_mul (hH_props x hx).2.2.2 hS_le1 hS_nn (by positivity))
              hsub_le (abs_nonneg _) (by positivity)
        _ = 2 * K * (F.survivalFn x + x * F.f x) := by ring
    have hd_int_le : |∫ t in F.θMin..x, d t| ≤ K * x := by
      have hsub : Ioo F.θMin x ⊆ F.halfOpenSupport := fun t ht ↦
        ⟨ht.1.le, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
      have hfin : volume (Ioo F.θMin x) < ⊤ := by simp
      have hd_i : IntegrableOn d (Ioo F.θMin x) volume :=
        (integrableOn_const (hs := hfin.ne) (C := K)).mono'
          ((hd_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo)
          (ae_restrict_iff' measurableSet_Ioo |>.mpr (Eventually.of_forall fun t ht ↦ by
            rw [Real.norm_eq_abs]; exact hd_bdd t (hsub ht)))
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        ← Real.norm_eq_abs]
      calc ‖∫ t in Ioo F.θMin x, d t‖
          ≤ ∫ t in Ioo F.θMin x, ‖d t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo F.θMin x, K :=
            setIntegral_mono_on hd_i.norm (integrableOn_const (hs := hfin.ne)) measurableSet_Ioo
              fun t ht ↦ by rw [Real.norm_eq_abs]; exact hd_bdd t (hsub ht)
        _ = K * (x - F.θMin) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1.le), smul_eq_mul, mul_comm]
        _ ≤ K * x := mul_le_mul_of_nonneg_left (by linarith [F.θMin_nonneg]) hK
    have hB_le : |B_D x| ≤ K * x :=
      (hB_bdd x ⟨hx.1.le, hx.2⟩).trans
        (mul_le_mul_of_nonneg_left (by linarith [F.θMin_nonneg]) hK)
    have ht2 : |w_F x * F.f x * ((∫ t in F.θMin..x, d t) - B_D x)| ≤
        2 * K * F.mean * (F.survivalFn x + x * F.f x) := by
      have hw_nn : 0 ≤ w_F x := mul_nonneg hx_pos.le hS_nn
      have hw_le : w_F x ≤ F.mean := hmean_le x ⟨hx.1.le, hx.2⟩
      have hdiff_le : |(∫ t in F.θMin..x, d t) - B_D x| ≤ 2 * K * x :=
        (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_nonneg hf_nn]
      calc w_F x * F.f x * |(∫ t in F.θMin..x, d t) - B_D x|
          ≤ F.mean * F.f x * (2 * K * x) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw_le hf_nn) hdiff_le (abs_nonneg _)
              (mul_nonneg F.mean_nonneg hf_nn)
        _ = 2 * K * F.mean * (x * F.f x) := by ring
        _ ≤ 2 * K * F.mean * (F.survivalFn x + x * F.f x) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) F.mean_nonneg)
    dsimp only [g_stage1]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcoef : 2 * K + 2 * K * F.mean ≤ M_K := by
      dsimp only [M_K]; nlinarith [hK, F.mean_nonneg]
    calc Real.exp (-plannedExposure F x) *
            |w_F x * (F.survivalFn x - x * F.f x) * J_dot x -
              w_F x * F.f x * ((∫ t in F.θMin..x, d t) - B_D x)|
        ≤ 1 * (2 * K * (F.survivalFn x + x * F.f x) +
            2 * K * F.mean * (F.survivalFn x + x * F.f x)) :=
          mul_le_mul hexp_le1 ((abs_sub _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _) zero_le_one
      _ = (2 * K + 2 * K * F.mean) * (F.survivalFn x + x * F.f x) := by ring
      _ ≤ M_K * (F.survivalFn x + x * F.f x) :=
          mul_le_mul_of_nonneg_right hcoef (add_nonneg hS_nn hxf_nn)
  have hg1_int : IntegrableOn g_stage1 F.interiorInterval volume :=
    (hdom_int.const_mul M_K).mono' (hg1_cont.aestronglyMeasurable hm)
      (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hg1_bound x hx))
  -- 2. Integrability of `Φ₁ η` and `Φ₀ η` on `U_η` for `η ∈ (-ηBar, ηBar)`
  let Φ₁ : ℝ → ℝ → ℝ := fun η x ↦ w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x)
  let Φ₀ : ℝ → ℝ → ℝ := fun η x ↦ w_F x * (F_can η).f x * Real.exp (-B_0 η x)
  refine ⟨hg1_int, hg1_bound, ?_⟩
  have hΦ_int_U : ∀ η ∈ Ioo (-ηBar) ηBar,
      IntegrableOn (Φ₁ η) {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} volume ∧
      IntegrableOn (Φ₀ η) {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} volume := by
    intro η hη
    let U_η := {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}
    have hU_meas : MeasurableSet U_η :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    obtain ⟨hx₀_ho, _, _, hy_U_props, _⟩ := hdis_props η hη
    obtain ⟨y_s, _, dy_dt, hB0_props, hy_s_cont, _, hdy_dt_cont, _, hys_pt⟩ := hη_interp η hη
    have hU_sub : U_η ⊆ F.interiorInterval := fun x hx ↦ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
    have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
      unfold RegularValueDist.interiorInterval
      rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
    have hy_cont_U : ContinuousOn (y_η η) U_η :=
      (hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, hx⟩).congr fun x hx ↦ (hys_pt x hx).2.1.symm
    have hb_cont_U : ContinuousOn (b_η η) U_η := by
      intro x hx
      obtain ⟨x₂, hx₂, hlt⟩ := exists_gt_mem_interiorInterval F ⟨(hU_sub hx).1.le, hx.2⟩
      have hx₂_U : x₂ ∈ U_η := ⟨hx.1.trans hlt, hx₂.2⟩
      have hy_mono_x₂ : ∀ t ∈ Ioo (x₀_η η) x₂, y_η η t ≤ y_η η x₂ := by
        intro t ht
        have ht_U : t ∈ U_η := ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx₂.2⟩
        have hsub_tx : Icc t x₂ ⊆ U_η := fun z hz ↦
          ⟨ht.1.trans_le hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hx₂.2⟩
        have hy1_c : ContinuousOn (fun z ↦ y_s 1 z) [[t, x₂]] :=
          uIcc_of_le ht.2.le ▸ hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hsub_tx hz⟩
        have hdt1_c : ContinuousOn (fun z ↦ dy_dt 1 z) [[t, x₂]] :=
          uIcc_of_le ht.2.le ▸ hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hsub_tx hz⟩
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hy1_c
          (fun z hz ↦ by
            rw [min_eq_left ht.2.le, max_eq_right ht.2.le] at hz
            exact ((hys_pt z (hsub_tx ⟨hz.1.le, hz.2.le⟩)).2.2 1 ⟨zero_le_one, le_rfl⟩)
              |>.2.2.2.2.1.hasDerivWithinAt)
          (hdt1_c.intervalIntegrable (μ := volume))
        rw [(hys_pt x₂ hx₂_U).2.1, (hys_pt t ht_U).2.1] at hftc
        have hnn := intervalIntegral.integral_nonneg (μ := volume) ht.2.le fun z hz ↦
          (((hys_pt z (hsub_tx hz)).2.2 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.2.1).le
        linarith
      have hsub_G₁ : Ioo (x₀_η η) x₂ ⊆ (F_can η).interiorInterval := fun t ht ↦
        hint_eq.symm ▸ ⟨hx₀_ho.1.trans_lt ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx₂.2⟩
      have hSx₂_pos : 0 < (F_can η).survivalFn x₂ :=
        (F_can η).survivalFn_pos (hint_eq.symm ▸ hx₂).2
      have hya_int : IntegrableOn (fun t ↦ y_η η t * ((F_can η).f t / (F_can η).survivalFn t))
          (Ioo (x₀_η η) x₂) volume := by
        have ha_c : ContinuousOn (fun t ↦ (F_can η).f t / (F_can η).survivalFn t)
            (Ioo (x₀_η η) x₂) :=
          ((F_can η).f_continuousOn.div (F_can η).continuous_survivalFn.continuousOn fun t ht ↦
            ((F_can η).survivalFn_pos ht.2).ne').mono hsub_G₁
        refine (((F_can η).integrableOn_f.mono_set hsub_G₁).const_mul
          (y_η η x₂ / (F_can η).survivalFn x₂)).mono'
          (((hy_cont_U.mono fun t ht ↦ ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx₂.2⟩)
            |>.mul ha_c).aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_G₁ := hsub_G₁ ht
        have hSt_pos := (F_can η).survivalFn_pos ht_G₁.2
        have hSt_ge : (F_can η).survivalFn x₂ ≤ (F_can η).survivalFn t :=
          sub_le_sub_left ((cdf (F_can η).μ).mono ht.2.le) 1
        have hyt_nn : 0 ≤ y_η η t := F.θMin_nonneg.trans
          (hy_U_props t ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx₂.2⟩).1.1.le
        have hyx₂_nn : 0 ≤ y_η η x₂ := F.θMin_nonneg.trans (hy_U_props x₂ hx₂_U).1.1.le
        have hft_nn : 0 ≤ (F_can η).f t := ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
        rw [Real.norm_of_nonneg (mul_nonneg hyt_nn (div_nonneg hft_nn hSt_pos.le)),
          show y_η η t * ((F_can η).f t / (F_can η).survivalFn t) =
            (y_η η t / (F_can η).survivalFn t) * (F_can η).f t by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div₀ hyx₂_nn (hy_mono_x₂ t ht) hSx₂_pos hSt_ge) hft_nn
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx₂_U.1.le).mpr hya_int) left_mem_uIcc
      rw [uIcc_of_le hx₂_U.1.le] at hprim
      refine (hprim x ⟨hx.1.le, hlt.le⟩).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨Ioo (x₀_η η) x₂, isOpen_Ioo, ⟨hx.1, hlt⟩, fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩⟩
    have hB0_cont_U : ContinuousOn (B_0 η) U_η :=
      (((plannedExposure_props (F_can η)).2.2.2).mono fun x hx ↦ by
        unfold RegularValueDist.halfOpenSupport
        rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
        exact ⟨(hU_sub hx).1.le, hx.2⟩).sub continuousOn_const
    have hfη_cont_U : ContinuousOn (F_can η).f U_η :=
      (F_can η).f_continuousOn.mono (hU_sub.trans hint_eq.symm.subset)
    have hdom_U : IntegrableOn (fun x ↦ F.mean * (F_can η).f x) U_η volume :=
      ((F_can η).integrableOn_f.mono_set (hU_sub.trans hint_eq.symm.subset)).const_mul F.mean
    refine ⟨hdom_U.mono'
      ((((hy_cont_U.mul (F.continuous_survivalFn.comp_continuousOn hy_cont_U)).mul
        hfη_cont_U).mul (Real.continuous_exp.comp_continuousOn hb_cont_U.neg)).aestronglyMeasurable
          hU_meas) ?_,
      hdom_U.mono'
        ((((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mono fun _ _ ↦ trivial)
          |>.mul hfη_cont_U |>.mul (Real.continuous_exp.comp_continuousOn
            hB0_cont_U.neg)).aestronglyMeasurable hU_meas) ?_⟩
    · filter_upwards [ae_restrict_mem hU_meas] with x hx
      have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx
      have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
      have hy_i := (hy_U_props x hx).1
      have hnn : 0 ≤ Φ₁ η x :=
        mul_nonneg (mul_nonneg (mul_nonneg (F.θMin_nonneg.trans hy_i.1.le)
          (F.survivalFn_pos hy_i.2).le) hfη_nn) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (hmean_le _ ⟨hy_i.1.le, hy_i.2⟩) hfη_nn)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hy_U_props x hx).2.2)) (Real.exp_pos _).le
        (mul_nonneg F.mean_nonneg hfη_nn)).trans_eq (mul_one _)
    · filter_upwards [ae_restrict_mem hU_meas] with x hx
      have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx
      have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
      have hnn : 0 ≤ Φ₀ η x :=
        mul_nonneg (mul_nonneg (mul_nonneg (F.θMin_nonneg.trans (hU_sub hx).1.le)
          (F.survivalFn_pos hx.2).le) hfη_nn) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (hmean_le _ ⟨(hU_sub hx).1.le, hx.2⟩) hfη_nn)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB0_props x hx).2)) (Real.exp_pos _).le
        (mul_nonneg F.mean_nonneg hfη_nn)).trans_eq (mul_one _)
  exact hΦ_int_U

private theorem matchingShift_stage1_limit (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ directionCdfShift F δ x / (x ^ 2 * F.survivalFn x))
        F.interiorInterval volume)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    let x₀_η : ℝ → ℝ := fun η ↦
      (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
    let y_η : ℝ → ℝ → ℝ := fun η x ↦
      F.quantileFn (limitRankMatch (F_can η).quantileFn F.quantileFn ((F_can η).cdfFn x))
    let b_η : ℝ → ℝ → ℝ := fun η x ↦
      ∫ t in x₀_η η..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t)
    let B_0 : ℝ → ℝ → ℝ := fun η x ↦
      plannedExposure (F_can η) x - plannedExposure (F_can η) (x₀_η η)
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let g_stage1 : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (w_F x * (F.survivalFn x - x * F.f x) * J_dot x -
          w_F x * F.f x * ((∫ t in F.θMin..x, d t) - B_D x))
    IntegrableOn g_stage1 F.interiorInterval volume ∧
      Tendsto (fun η ↦
        ((∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
            w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x)) -
          ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
            w_F x * (F_can η).f x * Real.exp (-B_0 η x)) / η)
        (𝓝[≠] 0) (𝓝 (∫ x in F.interiorInterval, g_stage1 x)) := by
  intro D d H_D B_D J_dot x₀_η y_η b_η B_0 w_F g_stage1
  obtain ⟨hg1_int, hg1_bound, hΦ_int_U⟩ := matchingShift_stage1_integrable F δ hK hηBar_pos
    hηBar_leK hδ_bdd hD_min hD_cont hD_bounds hF_can hF_can_zero_μ
  obtain ⟨hdom_int, hG_dom_cont, hG_dom_min, hG_dom_top, hstage1_bounds⟩ :=
    stage1_interpolation_bounds F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds
      hD_atom_int hF_can hF_can_zero_μ
  obtain ⟨_, hdis_props⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  have hpt := matchingShift_stage1_pointwise F δ hδ_cont hK hηBar_pos hηBar_leK
    hδ_bdd hD_min hD_cont hD_deriv hD_bounds hD_atom_int hF_can hF_can_zero_μ
  let G_dom : ℝ → ℝ := fun y ↦ ∫ z in F.θMin..y, (F.survivalFn z + z * F.f z)
  let C_dom : ℝ := ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z)
  let M_K : ℝ := (15 * K + 1) * (F.mean + 1)
  have hMK_pos : 0 < M_K := mul_pos (by positivity) (by linarith [F.mean_nonneg])
  let Φ₁ : ℝ → ℝ → ℝ := fun η x ↦ w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x)
  let Φ₀ : ℝ → ℝ → ℝ := fun η x ↦ w_F x * (F_can η).f x * Real.exp (-B_0 η x)
  refine ⟨hg1_int, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ_tail := ε / (16 * M_K)
  have hδ_tail_pos : 0 < δ_tail := div_pos hε (mul_pos (by norm_num) hMK_pos)
  have hMK_δ : M_K * δ_tail = ε / 16 := by
    dsimp [δ_tail]; field_simp [hMK_pos.ne']
  -- Choose upper cutoff `R ∈ F.interiorInterval`
  let r_n : ℕ → ℝ := fun n ↦ F.quantileFn (1 - 1 / ((n : ℝ) + 2))
  have hr_n_props : ∀ n : ℕ, r_n n ∈ F.interiorInterval ∧
      F.survivalFn (r_n n) = 1 / ((n : ℝ) + 2) := by
    intro n
    have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hd0 : (0 : ℝ) < (n : ℝ) + 2 := zero_lt_one.trans hd
    have hu : 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [div_lt_self zero_lt_one hd], by linarith [div_pos zero_lt_one hd0]⟩
    refine ⟨F.quantileFn_mem_interiorInterval hu, ?_⟩
    change 1 - F.cdfFn (F.quantileFn (1 - 1 / ((n : ℝ) + 2))) = _
    rw [F.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩]; ring
  have hsurv_rn_lim : Tendsto (fun n : ℕ ↦ F.survivalFn (r_n n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    exact h0.congr fun n ↦ (hr_n_props n).2.symm
  have hG_rn_sub : Tendsto (fun n : ℕ ↦ C_dom - G_dom (r_n n)) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := C_dom)).sub hG_dom_top
    rwa [show C_dom - ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z) = 0 from
      sub_self C_dom] at hsub
  obtain ⟨N, hN_G, hN_S⟩ := ((hG_rn_sub.eventually (gt_mem_nhds hδ_tail_pos)).and
    (hsurv_rn_lim.eventually (gt_mem_nhds hδ_tail_pos))).exists
  let R := r_n N
  have hR_int : R ∈ F.interiorInterval := (hr_n_props N).1
  -- Choose lower cutoff `R_low ∈ Ioo F.θMin R`
  let z_n : ℕ → ℝ := fun n ↦ F.θMin + (R - F.θMin) / ((n : ℝ) + 2)
  have hz_n_mem : ∀ n : ℕ, z_n n ∈ Ioo F.θMin R := by
    intro n
    have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : 0 < R - F.θMin := sub_pos.mpr hR_int.1
    exact ⟨by dsimp [z_n]; linarith [div_pos hpos (zero_lt_one.trans hd)],
      by dsimp [z_n]; linarith [div_lt_self hpos hd]⟩
  have hz_n_lim : Tendsto z_n atTop (𝓝 F.θMin) := by
    have h0 : Tendsto (fun n : ℕ ↦ (R - F.θMin) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
      simpa using hi.const_mul (R - F.θMin)
    have hs : Tendsto (fun n : ℕ ↦ F.θMin + (R - F.θMin) * (1 / ((n : ℝ) + 2)))
        atTop (𝓝 F.θMin) := by
      simpa using (tendsto_const_nhds (x := F.θMin)).add h0
    exact hs.congr fun n ↦ by dsimp [z_n]; ring
  have hG_zn_lim : Tendsto (fun n : ℕ ↦ G_dom (z_n n)) atTop (𝓝 0) := by
    rw [← hG_dom_min]
    refine (hG_dom_cont F.θMin ⟨le_rfl, F.θMin_lt_θMax⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz_n_lim, Eventually.of_forall fun n ↦
        ⟨(hz_n_mem n).1.le, (ENNReal.ofReal_le_ofReal (hz_n_mem n).2.le).trans_lt hR_int.2⟩⟩)
  have hsub_zn_lim : Tendsto (fun n : ℕ ↦ z_n n - F.θMin) atTop (𝓝 0) := by
    simpa using hz_n_lim.sub (tendsto_const_nhds (x := F.θMin))
  obtain ⟨M, hM_G, hM_sub⟩ := ((hG_zn_lim.eventually (gt_mem_nhds hδ_tail_pos)).and
    (hsub_zn_lim.eventually (gt_mem_nhds hδ_tail_pos))).exists
  let R_low := z_n M
  have hR_low_Ioo : R_low ∈ Ioo F.θMin R := hz_n_mem M
  have hR_low_int : R_low ∈ F.interiorInterval :=
    ⟨hR_low_Ioo.1, (ENNReal.ofReal_le_ofReal hR_low_Ioo.2.le).trans_lt hR_int.2⟩
  -- Target tail bounds (`g_stage1` on `Ioo F.θMin R_low` and `{x | R < x ∧ ofReal x < F.θMax}`)
  have hg1_lo_lt : |∫ x in Ioo F.θMin R_low, g_stage1 x| < ε / 8 := by
    have hdom_lo : IntegrableOn (fun z ↦ F.survivalFn z + z * F.f z) (Ioo F.θMin R_low) volume :=
      hdom_int.mono_set fun z hz ↦ ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hR_low_int.2⟩
    have hG_eq : ∫ z in Ioo F.θMin R_low, (F.survivalFn z + z * F.f z) = G_dom R_low := by
      dsimp only [G_dom]
      rw [intervalIntegral.integral_of_le hR_low_Ioo.1.le, integral_Ioc_eq_integral_Ioo]
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in Ioo F.θMin R_low, g_stage1 x‖
        ≤ ∫ x in Ioo F.θMin R_low, ‖g_stage1 x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioo F.θMin R_low, M_K * (F.survivalFn x + x * F.f x) :=
          setIntegral_mono_on
            ((hg1_int.mono_set fun z hz ↦
              ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hR_low_int.2⟩).norm)
            (hdom_lo.const_mul M_K) measurableSet_Ioo fun x hx ↦ by
              rw [Real.norm_eq_abs]
              exact hg1_bound x ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hR_low_int.2⟩
      _ = M_K * G_dom R_low := by rw [integral_const_mul, hG_eq]
      _ < M_K * δ_tail := mul_lt_mul_of_pos_left hM_G hMK_pos
      _ = ε / 16 := hMK_δ
      _ < ε / 8 := by linarith
  have hg1_hi_lt : |∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, g_stage1 x| < ε / 8 := by
    let T_R := {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}
    have hTR_meas : MeasurableSet T_R :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hTR_sub : T_R ⊆ F.interiorInterval := fun x hx ↦ ⟨hR_int.1.trans hx.1, hx.2⟩
    have hsplit_dom := setIntegral_split_at hR_int.1.le hR_int.2 hdom_int
    have hG_R_eq : ∫ z in Ioo F.θMin R, (F.survivalFn z + z * F.f z) = G_dom R := by
      dsimp only [G_dom]
      rw [intervalIntegral.integral_of_le hR_int.1.le, integral_Ioc_eq_integral_Ioo]
    have hTR_dom_eq : ∫ z in T_R, (F.survivalFn z + z * F.f z) = C_dom - G_dom R := by
      change C_dom = _ at hsplit_dom
      linarith
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in T_R, g_stage1 x‖
        ≤ ∫ x in T_R, ‖g_stage1 x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in T_R, M_K * (F.survivalFn x + x * F.f x) :=
          setIntegral_mono_on ((hg1_int.mono_set hTR_sub).norm)
            ((hdom_int.mono_set hTR_sub).const_mul M_K) hTR_meas fun x hx ↦ by
              rw [Real.norm_eq_abs]; exact hg1_bound x (hTR_sub hx)
      _ = M_K * (C_dom - G_dom R) := by rw [integral_const_mul, hTR_dom_eq]
      _ < M_K * δ_tail := mul_lt_mul_of_pos_left hN_G hMK_pos
      _ = ε / 16 := hMK_δ
      _ < ε / 8 := by linarith
  -- Compact middle `[R_low, R]` convergence via DCT
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  obtain ⟨δ_mid, hδ_mid_pos, C_mid, _, hlip_mid⟩ :=
    (hstage1_bounds 0 h0_mem).2.2.2 R_low R hR_low_Ioo.2 hR_low_int hR_int
  have hmid_lim : Tendsto
      (fun η ↦ ∫ x in Ioo R_low R, (Φ₁ η x - Φ₀ η x) / η)
      (𝓝[≠] 0) (𝓝 (∫ x in Ioo R_low R, g_stage1 x)) := by
    have hfin_mid : volume (Ioo R_low R) < ⊤ := by simp
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C_mid) ?_ ?_ (integrableOn_const (hs := hfin_mid.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_mid_pos)] with η _ hη_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη_ball
      obtain ⟨hη_Ioo, hx₀_lt_Rlow, _, _⟩ := hlip_mid η hη_ball
      have hsub_U : Ioo R_low R ⊆ {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} := fun x hx ↦
        ⟨hx₀_lt_Rlow.trans hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hR_int.2⟩
      obtain ⟨hi1, hi0⟩ := hΦ_int_U η hη_Ioo
      exact (((hi1.mono_set hsub_U).sub (hi0.mono_set hsub_U)).div_const η).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_mid_pos)] with η hη_ne hη_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη_ball
      have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
      obtain ⟨_, _, _, hΦ_lip⟩ := hlip_mid η hη_ball
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_div, div_le_iff₀ habs_pos]
      exact hΦ_lip x ⟨hx.1.le, hx.2.le⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (hpt x ⟨hR_low_int.1.trans hx.1,
        (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hR_int.2⟩).2.2
  -- Eventual `η`-dependent tail bounds on `𝓝[≠] 0`
  have hG_at_R : ContinuousAt G_dom R :=
    (hG_dom_cont.mono (interior_sub_ho F)).continuousAt (F.isOpen_interiorInterval.mem_nhds hR_int)
  have hG_at_Rlow : ContinuousAt G_dom R_low :=
    (hG_dom_cont.mono (interior_sub_ho F)).continuousAt
      (F.isOpen_interiorInterval.mem_nhds hR_low_int)
  have hmin_R_lim : Tendsto (fun η ↦ C_dom - G_dom (min R (y_η η R)))
      (𝓝[≠] 0) (𝓝 (C_dom - G_dom R)) := by
    have hm : Tendsto (fun η ↦ min R (y_η η R)) (𝓝[≠] 0) (𝓝 R) := by
      simpa [min_self] using (tendsto_const_nhds (x := R)).min (hpt R hR_int).1
    exact (tendsto_const_nhds (x := C_dom)).sub (hG_at_R.tendsto.comp hm)
  have hmax_Rlow_lim : Tendsto (fun η ↦ G_dom (max R_low (y_η η R_low)))
      (𝓝[≠] 0) (𝓝 (G_dom R_low)) := by
    have hm : Tendsto (fun η ↦ max R_low (y_η η R_low)) (𝓝[≠] 0) (𝓝 R_low) := by
      simpa [max_self] using (tendsto_const_nhds (x := R_low)).max (hpt R_low hR_low_int).1
    exact hG_at_Rlow.tendsto.comp hm
  have hmax_sub_lim : Tendsto (fun η ↦ max R_low (y_η η R_low) - F.θMin)
      (𝓝[≠] 0) (𝓝 (R_low - F.θMin)) := by
    have hm : Tendsto (fun η ↦ max R_low (y_η η R_low)) (𝓝[≠] 0) (𝓝 R_low) := by
      simpa [max_self] using (tendsto_const_nhds (x := R_low)).max (hpt R_low hR_low_int).1
    exact hm.sub (tendsto_const_nhds (x := F.θMin))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_mid_pos),
    hmin_R_lim.eventually (gt_mem_nhds hN_G),
    hmax_Rlow_lim.eventually (gt_mem_nhds hM_G),
    hmax_sub_lim.eventually (gt_mem_nhds hM_sub),
    Metric.tendsto_nhds.mp hmid_lim (ε / 4) (by linarith)]
    with η hη_ne hη_ball hη_upG hη_loG hη_losub hmid_dist
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη_ball
  have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
  obtain ⟨hη_Ioo, hx₀_lt_Rlow, _, _⟩ := hlip_mid η hη_ball
  obtain ⟨hΦ₁_int, hΦ₀_int⟩ := hΦ_int_U η hη_Ioo
  have hΦ_sub_int : IntegrableOn (fun x ↦ Φ₁ η x - Φ₀ η x)
      {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} volume := hΦ₁_int.sub hΦ₀_int
  have hRlow_U : R_low ∈ {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} :=
    ⟨hx₀_lt_Rlow, hR_low_int.2⟩
  have hR_U : R ∈ {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} :=
    ⟨hx₀_lt_Rlow.trans hR_low_Ioo.2, hR_int.2⟩
  -- Split `U_η` and `F.interiorInterval` into 3 pieces
  have hsplit_U1 := setIntegral_split_at hx₀_lt_Rlow.le hR_low_int.2 hΦ_sub_int
  have hsplit_U2 := setIntegral_split_at hR_low_Ioo.2.le hR_int.2
    (hΦ_sub_int.mono_set fun x hx ↦ ⟨hx₀_lt_Rlow.trans hx.1, hx.2⟩)
  have hquot_U_eq :
      ((∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}, Φ₁ η x) -
          ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}, Φ₀ η x) / η =
        (∫ x in Ioo (x₀_η η) R_low, (Φ₁ η x - Φ₀ η x)) / η +
          (∫ x in Ioo R_low R, (Φ₁ η x - Φ₀ η x) / η) +
          (∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, (Φ₁ η x - Φ₀ η x)) / η := by
    rw [← integral_sub hΦ₁_int hΦ₀_int, hsplit_U1, hsplit_U2, integral_div]
    ring
  have hsplit_F1 := setIntegral_split_at hR_low_Ioo.1.le hR_low_int.2 hg1_int
  have hsplit_F2 := setIntegral_split_at hR_low_Ioo.2.le hR_int.2
    (hg1_int.mono_set fun x hx ↦ ⟨hR_low_Ioo.1.trans hx.1, hx.2⟩)
  have hint_F_eq : ∫ x in F.interiorInterval, g_stage1 x =
      (∫ x in Ioo F.θMin R_low, g_stage1 x) + (∫ x in Ioo R_low R, g_stage1 x) +
        ∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, g_stage1 x := by
    change ∫ x in {x : ℝ | F.θMin < x ∧ ENNReal.ofReal x < F.θMax}, g_stage1 x = _
    rw [hsplit_F1, hsplit_F2, add_assoc]
  -- Bound the `η`-lower and `η`-upper tails by `ε / 8`
  have hη_lo_lt : |(∫ x in Ioo (x₀_η η) R_low, (Φ₁ η x - Φ₀ η x)) / η| ≤ ε / 8 := by
    have hb_lo := (hstage1_bounds η hη_Ioo).2.2.1 R_low hRlow_U
    rw [abs_div, div_le_iff₀ habs_pos]
    have h1 : |∫ x in Ioo (x₀_η η) R_low, (Φ₁ η x - Φ₀ η x)| ≤
        ∫ x in Ioo (x₀_η η) R_low, |Φ₁ η x - Φ₀ η x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun x ↦ Φ₁ η x - Φ₀ η x)
          (μ := volume.restrict (Ioo (x₀_η η) R_low)))
    have h12 : |∫ x in Ioo (x₀_η η) R_low, (Φ₁ η x - Φ₀ η x)| ≤
        12 * K * |η| * G_dom (max R_low (y_η η R_low)) +
          15 * K * |η| * F.mean * (max R_low (y_η η R_low) - F.θMin) := by
      dsimp only [Φ₁, Φ₀] at h1
      exact h1.trans hb_lo
    have hG_nn : 0 ≤ G_dom (max R_low (y_η η R_low)) := by
      have hm_ge : F.θMin ≤ max R_low (y_η η R_low) := hR_low_Ioo.1.le.trans (le_max_left _ _)
      have hy_i := ((hdis_props η hη_Ioo).2.2.2.1 R_low hRlow_U).1
      have hm_lt : ENNReal.ofReal (max R_low (y_η η R_low)) < F.θMax := by
        rcases max_choice R_low (y_η η R_low) with h | h <;> rw [h]
        · exact hR_low_int.2
        · exact hy_i.2
      dsimp only [G_dom]
      rw [intervalIntegral.integral_of_le hm_ge, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun z hz ↦ by
        have hz_lt : ENNReal.ofReal z < F.θMax :=
          (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hm_lt
        exact add_nonneg (F.survivalFn_pos hz_lt).le
          (mul_nonneg (F.θMin_nonneg.trans hz.1.le) (F.f_pos z hz.1 hz_lt).le)
    have hsub_nn : 0 ≤ max R_low (y_η η R_low) - F.θMin :=
      sub_nonneg.mpr (hR_low_Ioo.1.le.trans (le_max_left _ _))
    have hc1 : 12 * K ≤ M_K := by
      dsimp [M_K]
      calc 12 * K = (12 * K) * 1 := (mul_one _).symm
        _ ≤ (15 * K + 1) * (F.mean + 1) :=
          mul_le_mul (by linarith) (by linarith [F.mean_nonneg]) zero_le_one (by positivity)
    have hc2 : 15 * K * F.mean ≤ M_K := by
      dsimp [M_K]
      exact mul_le_mul (by linarith) (by linarith) F.mean_nonneg (by positivity)
    calc |∫ x in Ioo (x₀_η η) R_low, (Φ₁ η x - Φ₀ η x)|
        ≤ 12 * K * |η| * G_dom (max R_low (y_η η R_low)) +
            15 * K * |η| * F.mean * (max R_low (y_η η R_low) - F.θMin) := h12
      _ ≤ M_K * δ_tail * |η| + M_K * δ_tail * |η| := by
          have hp1 : 12 * K * G_dom (max R_low (y_η η R_low)) ≤ M_K * δ_tail :=
            mul_le_mul hc1 hη_loG.le hG_nn hMK_pos.le
          have hp2 : (15 * K * F.mean) * (max R_low (y_η η R_low) - F.θMin) ≤ M_K * δ_tail :=
            mul_le_mul hc2 hη_losub.le hsub_nn hMK_pos.le
          have hm1 := mul_le_mul_of_nonneg_right hp1 (abs_nonneg η)
          have hm2 := mul_le_mul_of_nonneg_right hp2 (abs_nonneg η)
          linarith
      _ = (ε / 8) * |η| := by rw [hMK_δ]; ring
  have hη_hi_lt :
      |(∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, (Φ₁ η x - Φ₀ η x)) / η| ≤ ε / 8 := by
    have hb_hi := (hstage1_bounds η hη_Ioo).2.1 R hR_U
    rw [abs_div, div_le_iff₀ habs_pos]
    have h1 : |∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, (Φ₁ η x - Φ₀ η x)| ≤
        ∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, |Φ₁ η x - Φ₀ η x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun x ↦ Φ₁ η x - Φ₀ η x)
          (μ := volume.restrict {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}))
    have h12 : |∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, (Φ₁ η x - Φ₀ η x)| ≤
        12 * K * |η| * (C_dom - G_dom (min R (y_η η R))) +
          15 * K * |η| * F.mean * F.survivalFn R := by
      dsimp only [Φ₁, Φ₀] at h1
      exact h1.trans hb_hi
    have hyR_i := ((hdis_props η hη_Ioo).2.2.2.1 R hR_U).1
    have hmin_int : min R (y_η η R) ∈ F.interiorInterval := by
      rcases min_choice R (y_η η R) with h | h <;> rw [h]
      · exact hR_int
      · exact hyR_i
    have hCG_nn : 0 ≤ C_dom - G_dom (min R (y_η η R)) := by
      let mR := min R (y_η η R)
      have hsp := setIntegral_split_at hmin_int.1.le hmin_int.2 hdom_int
      have hGm : ∫ z in Ioo F.θMin mR, (F.survivalFn z + z * F.f z) = G_dom mR := by
        dsimp only [G_dom]
        rw [intervalIntegral.integral_of_le hmin_int.1.le, integral_Ioc_eq_integral_Ioo]
      have hTR_nn : 0 ≤ ∫ z in {z : ℝ | mR < z ∧ ENNReal.ofReal z < F.θMax},
          (F.survivalFn z + z * F.f z) :=
        setIntegral_nonneg (measurableSet_Ioi.inter
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const)) fun z hz ↦
            add_nonneg (F.survivalFn_pos hz.2).le
              (mul_nonneg (F.θMin_nonneg.trans (hmin_int.1.trans hz.1).le)
                (F.f_pos z (hmin_int.1.trans hz.1) hz.2).le)
      change C_dom = _ at hsp
      linarith
    have hc1 : 12 * K ≤ M_K := by
      dsimp [M_K]
      calc 12 * K = (12 * K) * 1 := (mul_one _).symm
        _ ≤ (15 * K + 1) * (F.mean + 1) :=
          mul_le_mul (by linarith) (by linarith [F.mean_nonneg]) zero_le_one (by positivity)
    have hc2 : 15 * K * F.mean ≤ M_K := by
      dsimp [M_K]
      exact mul_le_mul (by linarith) (by linarith) F.mean_nonneg (by positivity)
    calc |∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, (Φ₁ η x - Φ₀ η x)|
        ≤ 12 * K * |η| * (C_dom - G_dom (min R (y_η η R))) +
            15 * K * |η| * F.mean * F.survivalFn R := h12
      _ ≤ M_K * δ_tail * |η| + M_K * δ_tail * |η| := by
          have hp1 : 12 * K * (C_dom - G_dom (min R (y_η η R))) ≤ M_K * δ_tail :=
            mul_le_mul hc1 hη_upG.le hCG_nn hMK_pos.le
          have hp2 : (15 * K * F.mean) * F.survivalFn R ≤ M_K * δ_tail :=
            mul_le_mul hc2 hN_S.le (F.survivalFn_pos hR_int.2).le hMK_pos.le
          have hm1 := mul_le_mul_of_nonneg_right hp1 (abs_nonneg η)
          have hm2 := mul_le_mul_of_nonneg_right hp2 (abs_nonneg η)
          linarith
      _ = (ε / 8) * |η| := by rw [hMK_δ]; ring
  rw [Real.dist_eq, hquot_U_eq, hint_F_eq]
  rw [Real.dist_eq] at hmid_dist
  have htri :
      |((∫ x in Ioo (x₀_η η) R_low, (Φ₁ η x - Φ₀ η x)) / η +
          (∫ x in Ioo R_low R, (Φ₁ η x - Φ₀ η x) / η) +
          (∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, (Φ₁ η x - Φ₀ η x)) / η) -
        ((∫ x in Ioo F.θMin R_low, g_stage1 x) + (∫ x in Ioo R_low R, g_stage1 x) +
          ∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, g_stage1 x)| ≤
      |(∫ x in Ioo (x₀_η η) R_low, (Φ₁ η x - Φ₀ η x)) / η| +
        |∫ x in Ioo F.θMin R_low, g_stage1 x| +
        |(∫ x in Ioo R_low R, (Φ₁ η x - Φ₀ η x) / η) - ∫ x in Ioo R_low R, g_stage1 x| +
        |(∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, (Φ₁ η x - Φ₀ η x)) / η| +
        |∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, g_stage1 x| := by
    set A1 := (∫ x in Ioo (x₀_η η) R_low, (Φ₁ η x - Φ₀ η x)) / η
    set A2 := ∫ x in Ioo R_low R, (Φ₁ η x - Φ₀ η x) / η
    set A3 := (∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, (Φ₁ η x - Φ₀ η x)) / η
    set B1 := ∫ x in Ioo F.θMin R_low, g_stage1 x
    set B2 := ∫ x in Ioo R_low R, g_stage1 x
    set B3 := ∫ x in {x : ℝ | R < x ∧ ENNReal.ofReal x < F.θMax}, g_stage1 x
    have heq : (A1 + A2 + A3) - (B1 + B2 + B3) = (A1 - B1) + (A2 - B2) + (A3 - B3) := by ring
    rw [heq]
    have h12 := abs_add_le ((A1 - B1) + (A2 - B2)) (A3 - B3)
    have h1 := abs_add_le (A1 - B1) (A2 - B2)
    linarith [abs_sub A1 B1, abs_sub A3 B3]
  linarith

private theorem twoStage_interpolation_limit (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ directionCdfShift F δ x / (x ^ 2 * F.survivalFn x))
        F.interiorInterval volume)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    let S_0 : ℝ := if 0 < F.θMin then -∫ t in F.interiorInterval, D t / (t ^ 2 * F.survivalFn t)
      else 0
    let kink_η : ℝ → ℝ := fun η ↦ if 0 < F.θMin then F.θMin ^ 2 * max (-η * S_0) 0 else 0
    let g_L0 : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (x * F.survivalFn x * δ x +
          x * F.survivalFn x * (F.survivalFn x - x * F.f x) * J_dot x -
          x * F.survivalFn x * F.f x * (x * d x - B_D x))
    let L_0 : ℝ := ∫ x in F.interiorInterval, g_L0 x
    IntegrableOn g_L0 F.interiorInterval volume ∧
      Tendsto (fun η ↦
        ((1 - asymPeaceProb expTech (F_can η) F) - (1 - peaceProb expTech F) -
          (η * L_0 - peaceProb expTech F * kink_η η)) / |η|)
        (𝓝[≠] 0) (𝓝 0) := by
  intro D d H_D B_D J_dot S_0 kink_η g_L0 L_0
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨hβ0_min, hβ_mono, hβ_nn, hβ_cont⟩ := plannedExposure_props F
  obtain ⟨_, hint2_F, _, hdis_F, _, _⟩ := peaceProb_and_tail_type_formulas F
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  have hβ_diff := plannedExposure_perturbed_deriv F δ hδ_cont hK hηBar_pos hηBar_leK
    hδ_bdd hD_min hD_cont hD_deriv hD_bounds hF_can
  obtain ⟨hd_cont, _, _, _, _, _, _, _, _⟩ :=
    nonlocal_shift_kernels_props F δ hK hD_min hD_cont hD_bounds
  obtain ⟨_, hdis_props⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  obtain ⟨hx₀_tendsto, _, hcdf_le_4K, hg0_kink, hβ_x₀_asymp⟩ :=
    lowerCutoff_asymptotics F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds
      hD_atom_int hF_can hF_can_zero_μ
  obtain ⟨hg1_int, hstage1_lim⟩ := matchingShift_stage1_limit F δ hδ_cont hK hηBar_pos hηBar_leK
    hδ_bdd hD_min hD_cont hD_deriv hD_bounds hD_atom_int hF_can hF_can_zero_μ
  let x₀_η : ℝ → ℝ := fun η ↦
    (F_can η).quantileFn (lowestEscalatingRank₁ (F_can η).quantileFn F.quantileFn)
  let y_η : ℝ → ℝ → ℝ := fun η x ↦
    F.quantileFn (limitRankMatch (F_can η).quantileFn F.quantileFn ((F_can η).cdfFn x))
  let b_η : ℝ → ℝ → ℝ := fun η x ↦
    ∫ t in x₀_η η..x, y_η η t * ((F_can η).f t / (F_can η).survivalFn t)
  let B_0 : ℝ → ℝ → ℝ := fun η x ↦
    plannedExposure (F_can η) x - plannedExposure (F_can η) (x₀_η η)
  let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
  let β_η_deriv : ℝ → ℝ → ℝ := fun η x ↦
    ∫ t in F.θMin..x,
      t * ((δ t * (F_can η).survivalFn t + (F_can η).f t * D t) / (F_can η).survivalFn t ^ 2)
  -- 1. Differentiate `J_2 η := ∫_{F.interiorInterval} w_F x * (F_can η).f x * exp(-β_η x)` at `0`
  let ψ : ℝ → ℝ → ℝ := fun η x ↦
    w_F x * (F_can η).f x * Real.exp (-plannedExposure (F_can η) x)
  let ψ' : ℝ → ℝ → ℝ := fun η x ↦
    w_F x * (δ x - (F_can η).f x * β_η_deriv η x) * Real.exp (-plannedExposure (F_can η) x)
  let g_stage2 : ℝ → ℝ := fun x ↦
    w_F x * (δ x - F.f x * (x * d x - ∫ t in F.θMin..x, d t)) * Real.exp (-plannedExposure F x)
  let I_rad := Ioo (-ηBar / 2) (ηBar / 2)
  have hI_rad_nhds : I_rad ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (half_pos hηBar_pos)
  have hI_rad_sub : I_rad ⊆ Ioo (-ηBar) ηBar :=
    Ioo_subset_Ioo (by linarith) (half_lt_self hηBar_pos).le
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  have hexp_bound_2 : ∀ z : ℝ, 0 ≤ z → z * Real.exp (-z / 2) ≤ 2 := by
    intro z _
    have h1 : 1 + z / 2 ≤ Real.exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (Real.exp_pos (-z / 2)).le)
    have hprod : Real.exp (z / 2) * (2 * Real.exp (-z / 2)) = 2 := by
      rw [show Real.exp (z / 2) * (2 * Real.exp (-z / 2)) =
        2 * (Real.exp (z / 2) * Real.exp (-z / 2)) by ring, ← Real.exp_add,
        show z / 2 + -z / 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [hprod] at hmul
    nlinarith [Real.exp_pos (-z / 2)]
  have hψ_int : ∀ η ∈ Ioo (-ηBar) ηBar, IntegrableOn (ψ η) F.interiorInterval volume := by
    intro η hη
    have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
      unfold RegularValueDist.interiorInterval
      rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]
    have hβ_c : ContinuousOn (plannedExposure (F_can η)) F.interiorInterval :=
      (plannedExposure_props (F_can η)).2.2.2.mono fun x hx ↦ by
        unfold RegularValueDist.halfOpenSupport
        rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact ⟨hx.1.le, hx.2⟩
    have hf_c : ContinuousOn (F_can η).f F.interiorInterval :=
      hint_eq ▸ (F_can η).f_continuousOn
    refine (F.integrableOn_f.const_mul ((5 / 4 : ℝ) * F.mean)).mono'
      ((((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mul hf_c).mul
        (Real.continuous_exp.comp_continuousOn hβ_c.neg)).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hfb := hf_surv_bounds η hη x hx
    have hfη_nn : 0 ≤ (F_can η).f x := by linarith [hfb.1, F.f_pos x hx.1 hx.2]
    have hw_nn : 0 ≤ w_F x := mul_nonneg (F.θMin_nonneg.trans hx.1.le) (F.survivalFn_pos hx.2).le
    have hβ_nn_η : 0 ≤ plannedExposure (F_can η) x :=
      ((div_nonneg (hβ_nn x ⟨hx.1.le, hx.2⟩) zero_le_two).trans ((hβ_diff x hx).1 η hη).1)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw_nn hfη_nn) (Real.exp_pos _).le)]
    calc w_F x * (F_can η).f x * Real.exp (-plannedExposure (F_can η) x)
        ≤ F.mean * ((5 / 4 : ℝ) * F.f x) * 1 :=
          mul_le_mul (mul_le_mul (hmean_le x ⟨hx.1.le, hx.2⟩) hfb.2.1 hfη_nn F.mean_nonneg)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ_nn_η)) (Real.exp_pos _).le
            (mul_nonneg F.mean_nonneg (mul_nonneg (by norm_num) (F.f_pos x hx.1 hx.2).le))
      _ = ((5 / 4 : ℝ) * F.mean) * F.f x := by ring
  have hψ'0_eq : ∀ x ∈ F.interiorInterval, ψ' 0 x = g_stage2 x := by
    intro x hx
    obtain ⟨_, hβ0_eq, hβ'0_eq⟩ := hβ_diff x hx
    dsimp only [ψ', g_stage2, β_η_deriv, d, D] at hβ'0_eq ⊢
    rw [hβ0_eq, hβ'0_eq, (hF_can 0 h0_mem).2.2.2.1]
    simp only [zero_mul, add_zero]
  have hψ'0_meas : AEStronglyMeasurable (ψ' 0) (volume.restrict F.interiorInterval) := by
    have hprim_d : ContinuousOn (fun x ↦ ∫ t in F.θMin..x, d t) F.interiorInterval :=
      (continuousOn_primitive_halfOpenSupport F fun x₁ hx₁ ↦ by
        refine (hd_cont.mono ?_).intervalIntegrable
        rw [uIcc_of_le hx₁.1.le]
        exact fun y hy ↦ ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt hx₁.2⟩).mono
        (interior_sub_ho F)
    have hcont_g2 : ContinuousOn g_stage2 F.interiorInterval :=
      (((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mul
        (hδ_cont.sub (F.f_continuousOn.mul
          ((continuousOn_id.mul (hd_cont.mono (interior_sub_ho F))).sub hprim_d)))).mul
        (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg))
    exact (hcont_g2.aestronglyMeasurable hm).congr
      (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun x hx ↦ (hψ'0_eq x hx).symm))
  have hψ'_bound : ∀ᵐ x ∂volume.restrict F.interiorInterval,
      ∀ η ∈ I_rad, ‖ψ' η x‖ ≤ (14 * K * F.mean) * F.f x := by
    filter_upwards [ae_restrict_mem hm] with x hx η hη_rad
    have hη := hI_rad_sub hη_rad
    have hfb := hf_surv_bounds η hη x hx
    obtain ⟨hβ_props, _, _⟩ := hβ_diff x hx
    obtain ⟨hβ_lo, _, hβ'_le⟩ := hβ_props η hη
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx.1 hx.2).le
    have hfη_nn : 0 ≤ (F_can η).f x := by linarith [hfb.1]
    have hw_nn : 0 ≤ w_F x := mul_nonneg (F.θMin_nonneg.trans hx.1.le) (F.survivalFn_pos hx.2).le
    have hw_le : w_F x ≤ F.mean := hmean_le x ⟨hx.1.le, hx.2⟩
    have hβ_F_nn : 0 ≤ plannedExposure F x := hβ_nn x ⟨hx.1.le, hx.2⟩
    have hexp_le1 : Real.exp (-plannedExposure (F_can η) x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((div_nonneg hβ_F_nn zero_le_two).trans hβ_lo))
    have hexp_le_half : Real.exp (-plannedExposure (F_can η) x) ≤
        Real.exp (-plannedExposure F x / 2) := Real.exp_le_exp.mpr (by linarith)
    have ht1 : |δ x| * Real.exp (-plannedExposure (F_can η) x) ≤ K * F.f x :=
      (mul_le_mul (hδ_bdd x hx) hexp_le1 (Real.exp_pos _).le (mul_nonneg hK hf_nn)).trans_eq
        (mul_one _)
    have ht2 : |(F_can η).f x * β_η_deriv η x| * Real.exp (-plannedExposure (F_can η) x) ≤
        13 * K * F.f x := by
      rw [abs_mul, abs_of_nonneg hfη_nn]
      have hβ_exp := hexp_bound_2 (plannedExposure F x) hβ_F_nn
      calc (F_can η).f x * |β_η_deriv η x| * Real.exp (-plannedExposure (F_can η) x)
          ≤ ((5 / 4 : ℝ) * F.f x) * (5 * K * plannedExposure F x) *
              Real.exp (-plannedExposure F x / 2) :=
            mul_le_mul (mul_le_mul hfb.2.1 hβ'_le (abs_nonneg _) (by positivity))
              hexp_le_half (Real.exp_pos _).le (by positivity)
        _ = ((25 / 4 : ℝ) * K * F.f x) *
              (plannedExposure F x * Real.exp (-plannedExposure F x / 2)) := by ring
        _ ≤ ((25 / 4 : ℝ) * K * F.f x) * 2 :=
            mul_le_mul_of_nonneg_left hβ_exp (by positivity)
        _ ≤ 13 * K * F.f x := by nlinarith [mul_nonneg hK hf_nn]
    rw [Real.norm_eq_abs]
    dsimp only [ψ']
    rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_pos (Real.exp_pos _)]
    have hmid : |δ x - (F_can η).f x * β_η_deriv η x| *
        Real.exp (-plannedExposure (F_can η) x) ≤ 14 * K * F.f x := by
      calc |δ x - (F_can η).f x * β_η_deriv η x| * Real.exp (-plannedExposure (F_can η) x)
          ≤ (|δ x| + |(F_can η).f x * β_η_deriv η x|) *
              Real.exp (-plannedExposure (F_can η) x) :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
        _ ≤ 14 * K * F.f x := by linarith
    calc w_F x * |δ x - (F_can η).f x * β_η_deriv η x| * Real.exp (-plannedExposure (F_can η) x)
        = w_F x * (|δ x - (F_can η).f x * β_η_deriv η x| *
            Real.exp (-plannedExposure (F_can η) x)) := by ring
      _ ≤ F.mean * (14 * K * F.f x) :=
          mul_le_mul hw_le hmid (by positivity) F.mean_nonneg
      _ = (14 * K * F.mean) * F.f x := by ring
  have hψ_diff : ∀ᵐ x ∂volume.restrict F.interiorInterval,
      ∀ η ∈ I_rad, HasDerivAt (fun η' ↦ ψ η' x) (ψ' η x) η := by
    filter_upwards [ae_restrict_mem hm] with x hx η hη_rad
    have hη := hI_rad_sub hη_rad
    have hnhds_η : Ioo (-ηBar) ηBar ∈ 𝓝 η := isOpen_Ioo.mem_nhds hη
    obtain ⟨hβ_props, _, _⟩ := hβ_diff x hx
    have hd_f : HasDerivAt (fun η' ↦ (F_can η').f x) (δ x) η := by
      have hd0 : HasDerivAt (fun η' ↦ F.f x + η' * δ x) (δ x) η :=
        ((hasDerivAt_const η (F.f x)).add
          ((hasDerivAt_id η).mul_const (δ x))).congr_deriv (by ring)
      exact hd0.congr_of_eventuallyEq (eventually_of_mem hnhds_η fun η' hη' ↦ by
        dsimp only; rw [(hF_can η' hη').2.2.2.1])
    have hd_exp : HasDerivAt (fun η' ↦ Real.exp (-plannedExposure (F_can η') x))
        (Real.exp (-plannedExposure (F_can η) x) * (-β_η_deriv η x)) η :=
      (hβ_props η hη).2.1.neg.exp
    exact (((hasDerivAt_const η (w_F x)).mul hd_f).mul hd_exp).congr_deriv
      (by dsimp only [ψ', Pi.mul_apply]; ring)
  obtain ⟨hψ'0_int, hJ2_deriv_raw⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hI_rad_nhds (eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun η hη ↦
      (hψ_int η hη).aestronglyMeasurable)
    (hψ_int 0 h0_mem) hψ'0_meas hψ'_bound
    (F.integrableOn_f.const_mul (14 * K * F.mean)) hψ_diff
  have hg2_int : IntegrableOn g_stage2 F.interiorInterval volume :=
    hψ'0_int.congr (ae_restrict_iff' hm |>.mpr (Eventually.of_forall hψ'0_eq))
  have hgL0_eq : ∀ x ∈ F.interiorInterval,
      g_L0 x = (Real.exp (-plannedExposure F x) *
          (w_F x * (F.survivalFn x - x * F.f x) * J_dot x -
            w_F x * F.f x * ((∫ t in F.θMin..x, d t) - B_D x))) + g_stage2 x := by
    intro x _; dsimp only [g_L0, g_stage2, w_F]; ring
  have hgL0_int : IntegrableOn g_L0 F.interiorInterval volume :=
    (hg1_int.add hg2_int).congr
      (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun x hx ↦ (hgL0_eq x hx).symm))
  have hL0_split : L_0 =
      (∫ x in F.interiorInterval,
        Real.exp (-plannedExposure F x) *
          (w_F x * (F.survivalFn x - x * F.f x) * J_dot x -
            w_F x * F.f x * ((∫ t in F.θMin..x, d t) - B_D x))) +
        ∫ x in F.interiorInterval, g_stage2 x := by
    dsimp only [L_0]
    rw [setIntegral_congr_fun hm hgL0_eq, integral_add hg1_int hg2_int]
  refine ⟨hgL0_int, ?_⟩
  -- 2. Stage-2 expansion of `(∫_{U_η} Φ₀ η x) - (1 - peaceProb expTech F)`
  let J_2 : ℝ → ℝ := fun η ↦ ∫ x in F.interiorInterval, ψ η x
  let J_2' : ℝ := ∫ x in F.interiorInterval, g_stage2 x
  have hJ2_zero : J_2 0 = 1 - peaceProb expTech F := by
    rw [hdis_F]
    refine setIntegral_congr_fun hm fun x hx ↦ ?_
    dsimp only [ψ, w_F]
    rw [(hF_can 0 h0_mem).2.2.2.1, (hβ_diff x hx).2.1]
    simp only [zero_mul, add_zero]
  have hJ2_deriv : HasDerivAt J_2 J_2' 0 := by
    have heq : ∫ x in F.interiorInterval, ψ' 0 x = J_2' :=
      setIntegral_congr_fun hm hψ'0_eq
    rwa [heq] at hJ2_deriv_raw
  let g0_dis : ℝ → ℝ := fun x ↦ x * F.survivalFn x * F.f x * Real.exp (-plannedExposure F x)
  let β₀ : ℝ → ℝ := fun η ↦ plannedExposure (F_can η) (x₀_η η)
  let E_0 : ℝ → ℝ := fun η ↦ Real.exp (β₀ η)
  let I_cut : ℝ → ℝ := fun η ↦ ∫ x in F.θMin..x₀_η η, ψ η x
  let I_cut0 : ℝ → ℝ := fun η ↦ ∫ x in F.θMin..x₀_η η, g0_dis x
  -- Asymptotics of `β₀ η` and `E_0 η`
  have hkink_le : ∀ η : ℝ, |kink_η η| ≤ (F.θMin ^ 2 * |S_0|) * |η| := by
    intro η
    by_cases hθ : 0 < F.θMin
    · simp only [kink_η, hθ, ↓reduceIte]
      have hm_nn : 0 ≤ max (-η * S_0) 0 := le_max_right _ _
      have hm_le : max (-η * S_0) 0 ≤ |S_0| * |η| :=
        max_le ((le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, mul_comm])) (by positivity)
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hm_nn]
      calc F.θMin ^ 2 * max (-η * S_0) 0 ≤ F.θMin ^ 2 * (|S_0| * |η|) :=
            mul_le_mul_of_nonneg_left hm_le (sq_nonneg _)
        _ = (F.θMin ^ 2 * |S_0|) * |η| := by ring
    · simp only [kink_η, hθ, ↓reduceIte, abs_zero]; positivity
  have hβ0_O : ∀ᶠ η in 𝓝[≠] (0 : ℝ), 0 ≤ β₀ η ∧ β₀ η ≤ (F.θMin ^ 2 * |S_0| + 1) * |η| := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos),
      Metric.tendsto_nhds.mp hβ_x₀_asymp 1 zero_lt_one] with η hη_ne hη hdist
    have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
    have hx₀_ho := (hdis_props η hη).1
    have hnn : 0 ≤ β₀ η :=
      (plannedExposure_props (F_can η)).2.2.1 (x₀_η η) (by
        unfold RegularValueDist.halfOpenSupport
        rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact hx₀_ho)
    rw [Real.dist_eq, sub_zero, abs_div, abs_abs, div_lt_iff₀ habs_pos] at hdist
    have h1 : β₀ η - kink_η η < 1 * |η| := (abs_lt.mp hdist).2
    have h2 : kink_η η ≤ (F.θMin ^ 2 * |S_0|) * |η| := (le_abs_self _).trans (hkink_le η)
    exact ⟨hnn, by linarith⟩
  have hβ0_lim0 : Tendsto β₀ (𝓝[≠] 0) (𝓝 0) := by
    let C_0 := F.θMin ^ 2 * |S_0| + 1
    have hub : Tendsto (fun η : ℝ ↦ C_0 * |η|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul C_0
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [hβ0_O] with η ⟨hnn, hle⟩
    rw [Real.norm_of_nonneg hnn]; exact hle
  have hE0_lim1 : Tendsto E_0 (𝓝[≠] 0) (𝓝 1) := by
    simpa [E_0, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hβ0_lim0
  have hE0_sub1_kink : Tendsto (fun η ↦ (E_0 η - 1 - kink_η η) / |η|) (𝓝[≠] 0) (𝓝 0) := by
    have hexp_quad : Tendsto (fun η ↦ (E_0 η - 1 - β₀ η) / |η|) (𝓝[≠] 0) (𝓝 0) := by
      let C_β := F.θMin ^ 2 * |S_0| + 1
      have hub : Tendsto (fun η : ℝ ↦ (2 * C_β ^ 2) * |η|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using
          ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul (2 * C_β ^ 2)
      refine squeeze_zero_norm' ?_ hub
      filter_upwards [self_mem_nhdsWithin, hβ0_O,
        hβ0_lim0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with η hη_ne ⟨hβ_nn_η, hβ_le_η⟩ hβ_lt_half
      have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
      have hlo : 0 ≤ Real.exp (β₀ η) - 1 - β₀ η := by
        linarith [Real.add_one_le_exp (β₀ η)]
      have hhi : Real.exp (β₀ η) - 1 - β₀ η ≤ 2 * (β₀ η) ^ 2 := by
        have h1m : 1 - β₀ η ≤ Real.exp (-β₀ η) := by linarith [Real.add_one_le_exp (-β₀ η)]
        have h1m_pos : 0 < 1 - β₀ η := by linarith
        have hexp_inv : Real.exp (β₀ η) ≤ 1 / (1 - β₀ η) := by
          have heq : Real.exp (β₀ η) = 1 / Real.exp (-β₀ η) := by
            rw [Real.exp_neg, one_div, inv_inv]
          rw [heq]
          exact one_div_le_one_div_of_le h1m_pos h1m
        have hrat : 1 / (1 - β₀ η) - 1 - β₀ η = (β₀ η) ^ 2 / (1 - β₀ η) := by
          field_simp [h1m_pos.ne']; ring
        have hdiv2 : (β₀ η) ^ 2 / (1 - β₀ η) ≤ 2 * (β₀ η) ^ 2 := by
          rw [div_le_iff₀ h1m_pos]
          have hm := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 2 * (1 - β₀ η))
            (sq_nonneg (β₀ η))
          linarith
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_nonneg hlo, div_le_iff₀ habs_pos]
      have hsq : (β₀ η) ^ 2 ≤ (C_β * |η|) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hβ_nn_η, abs_of_nonneg (by positivity)]; exact hβ_le_η)
      have hm := mul_le_mul_of_nonneg_left hsq (zero_le_two : (0 : ℝ) ≤ 2)
      have habs_sq : 2 * (C_β * |η|) ^ 2 = (2 * C_β ^ 2 * |η|) * |η| := by ring
      linarith
    have hsum := hexp_quad.add hβ_x₀_asymp
    simp only [add_zero] at hsum
    exact hsum.congr fun η ↦ by dsimp only [E_0, β₀]; ring
  -- Piece 2: `(E_0 η * (J_2 η - J_2 0) - η * J_2') / |η| → 0`
  have hJ2_quot : Tendsto (fun η ↦ (J_2 η - J_2 0) / η) (𝓝[≠] 0) (𝓝 J_2') :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hJ2_deriv).congr fun _ ↦ by
      rw [zero_add, smul_eq_mul, inv_mul_eq_div]
  have hpiece2 : Tendsto (fun η ↦ (E_0 η * (J_2 η - J_2 0) - η * J_2') / |η|)
      (𝓝[≠] 0) (𝓝 0) := by
    have hp_lin : Tendsto (fun η ↦ ((J_2 η - J_2 0) - η * J_2') / |η|) (𝓝[≠] 0) (𝓝 0) := by
      have hdiff0 : Tendsto (fun η ↦ |(J_2 η - J_2 0) / η - J_2'|) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [abs_zero] using (tendsto_sub_nhds_zero_iff.mpr hJ2_quot).abs
      refine squeeze_zero_norm' ?_ hdiff0
      filter_upwards [self_mem_nhdsWithin] with η hη_ne
      rw [Real.norm_eq_abs, abs_div, abs_abs, ← abs_div]
      exact le_of_eq (by congr 1; rw [sub_div, mul_div_cancel_left₀ _ hη_ne])
    have hp_rem : Tendsto (fun η ↦ (E_0 η - 1) * (J_2 η - J_2 0) / |η|) (𝓝[≠] 0) (𝓝 0) := by
      have he0 : Tendsto (fun η ↦ |E_0 η - 1| * |(J_2 η - J_2 0) / η|) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun η ↦ |E_0 η - 1|) (𝓝[≠] 0) (𝓝 0) := by
          simpa only [abs_zero] using (tendsto_sub_nhds_zero_iff.mpr hE0_lim1).abs
        have h2 : Tendsto (fun η ↦ |(J_2 η - J_2 0) / η|) (𝓝[≠] 0) (𝓝 |J_2'|) :=
          hJ2_quot.abs
        simpa using h1.mul h2
      refine squeeze_zero_norm' ?_ he0
      filter_upwards [self_mem_nhdsWithin] with η hη_ne
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_mul, abs_div, mul_div_assoc]
    have hsum := hp_rem.add hp_lin
    simp only [add_zero] at hsum
    exact hsum.congr fun η ↦ by ring
  -- Piece 3: `(kink_η η - E_0 η * I_cut0 η) / |η| → 0`
  have hpiece3 : Tendsto (fun η ↦ (kink_η η - E_0 η * I_cut0 η) / |η|) (𝓝[≠] 0) (𝓝 0) := by
    have hI0_O : ∀ᶠ η in 𝓝[≠] (0 : ℝ), |I_cut0 η| / |η| ≤ F.θMin ^ 2 * |S_0| + 1 := by
      filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hg0_kink 1 zero_lt_one]
        with η hη_ne hdist
      have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
      rw [Real.dist_eq, sub_zero, abs_div, abs_abs, div_lt_iff₀ habs_pos] at hdist
      rw [div_le_iff₀ habs_pos]
      have h1 : |I_cut0 η| - |kink_η η| ≤ |I_cut0 η - kink_η η| := abs_sub_abs_le_abs_sub _ _
      linarith [hkink_le η]
    have hp_rem : Tendsto (fun η ↦ -(E_0 η - 1) * I_cut0 η / |η|) (𝓝[≠] 0) (𝓝 0) := by
      have he0 : Tendsto (fun η ↦ |E_0 η - 1| * (F.θMin ^ 2 * |S_0| + 1)) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun η ↦ |E_0 η - 1|) (𝓝[≠] 0) (𝓝 0) := by
          simpa only [abs_zero] using (tendsto_sub_nhds_zero_iff.mpr hE0_lim1).abs
        simpa using h1.mul_const (F.θMin ^ 2 * |S_0| + 1)
      refine squeeze_zero_norm' ?_ he0
      filter_upwards [hI0_O] with η hle
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_mul, abs_neg, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have hsum := hp_rem.sub hg0_kink
    simp only [sub_zero] at hsum
    exact hsum.congr fun η ↦ by dsimp only [I_cut0, g0_dis, kink_η, S_0, D, x₀_η]; ring
  -- Piece 4: `-(E_0 η * (I_cut η - I_cut0 η)) / |η| → 0`
  have hpiece4 : Tendsto (fun η ↦ -(E_0 η * (I_cut η - I_cut0 η)) / |η|) (𝓝[≠] 0) (𝓝 0) := by
    have hβF_x₀_lim0 : Tendsto (fun η ↦ plannedExposure F (x₀_η η)) (𝓝[≠] 0) (𝓝 0) := by
      have hx₀_nhds : Tendsto x₀_η (𝓝[≠] 0) (𝓝[F.halfOpenSupport] F.θMin) :=
        tendsto_nhdsWithin_iff.mpr ⟨hx₀_tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos)
            hηBar_pos)] with η hη; exact (hdis_props η hη).1⟩
      have hcomp := (hβ_cont F.θMin ⟨le_rfl, F.θMin_lt_θMax⟩).tendsto.comp hx₀_nhds
      rwa [hβ0_min] at hcomp
    have hI_diff_lim0 : Tendsto (fun η ↦ (I_cut η - I_cut0 η) / |η|) (𝓝[≠] 0) (𝓝 0) := by
      let ub : ℝ → ℝ := fun η ↦ 4 * K * F.mean * (K * |η| + β₀ η + plannedExposure F (x₀_η η))
      have hub_lim0 : Tendsto ub (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun η : ℝ ↦ K * |η|) (𝓝[≠] 0) (𝓝 0) := by
          simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul K
        simpa [ub] using ((h1.add hβ0_lim0).add hβF_x₀_lim0).const_mul (4 * K * F.mean)
      refine squeeze_zero_norm' ?_ hub_lim0
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)]
        with η hη_ne hη
      have habs_pos : 0 < |η| := abs_pos.mpr hη_ne
      have hx₀_ho := (hdis_props η hη).1
      have hsub_int : Ioo F.θMin (x₀_η η) ⊆ F.interiorInterval := fun t ht ↦
        ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx₀_ho.2⟩
      have hψ_i : IntegrableOn (ψ η) (Ioo F.θMin (x₀_η η)) volume :=
        (hψ_int η hη).mono_set hsub_int
      have hg0_i : IntegrableOn g0_dis (Ioo F.θMin (x₀_η η)) volume :=
        hint2_F.mono_set hsub_int
      have hsub_eq : I_cut η - I_cut0 η = ∫ t in Ioo F.θMin (x₀_η η), (ψ η t - g0_dis t) := by
        dsimp only [I_cut, I_cut0]
        rw [intervalIntegral.integral_of_le hx₀_ho.1, intervalIntegral.integral_of_le hx₀_ho.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_sub hψ_i hg0_i]
      have hcdf_eq : ∫ t in Ioo F.θMin (x₀_η η), F.f t = F.cdfFn (x₀_η η) := by
        have h1 := F.cdfFn_eq_integral ⟨hx₀_ho.1, hx₀_ho.2.le⟩
        dsimp only [x₀_η] at *
        rw [intervalIntegral.integral_of_le hx₀_ho.1, integral_Ioc_eq_integral_Ioo] at h1
        exact h1.symm
      have hβ₀_nn : 0 ≤ β₀ η :=
        (plannedExposure_props (F_can η)).2.2.1 (x₀_η η) (by
          unfold RegularValueDist.halfOpenSupport
          rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact hx₀_ho)
      have hβF_x₀_nn : 0 ≤ plannedExposure F (x₀_η η) := hβ_nn (x₀_η η) hx₀_ho
      let M_η := K * |η| + β₀ η + plannedExposure F (x₀_η η)
      have hM_η_nn : 0 ≤ M_η := by positivity
      have hpt_diff : ∀ t ∈ Ioo F.θMin (x₀_η η),
          ‖ψ η t - g0_dis t‖ ≤ (F.mean * M_η) * F.f t := by
        intro t ht
        have ht_i := hsub_int ht
        have hf_nn : 0 ≤ F.f t := (F.f_pos t ht_i.1 ht_i.2).le
        have hw_nn : 0 ≤ w_F t := mul_nonneg (F.θMin_nonneg.trans ht_i.1.le)
          (F.survivalFn_pos ht_i.2).le
        have hw_le : w_F t ≤ F.mean := hmean_le t ⟨ht_i.1.le, ht_i.2⟩
        have hβ_t_η_nn : 0 ≤ plannedExposure (F_can η) t :=
          (plannedExposure_props (F_can η)).2.2.1 t (by
            unfold RegularValueDist.halfOpenSupport
            rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact ⟨ht_i.1.le, ht_i.2⟩)
        have hβ_t_η_le : plannedExposure (F_can η) t ≤ β₀ η :=
          (plannedExposure_props (F_can η)).2.1
            (by unfold RegularValueDist.halfOpenSupport
                rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact ⟨ht_i.1.le, ht_i.2⟩)
            (by unfold RegularValueDist.halfOpenSupport
                rw [(hF_can η hη).2.1, (hF_can η hη).2.2.1]; exact hx₀_ho)
            ht.2.le
        have hβ_t_F_nn : 0 ≤ plannedExposure F t := hβ_nn t ⟨ht_i.1.le, ht_i.2⟩
        have hβ_t_F_le : plannedExposure F t ≤ plannedExposure F (x₀_η η) :=
          hβ_mono ⟨ht_i.1.le, ht_i.2⟩ hx₀_ho ht.2.le
        have hexp_diff : |Real.exp (-plannedExposure (F_can η) t) -
            Real.exp (-plannedExposure F t)| ≤ β₀ η + plannedExposure F (x₀_η η) := by
          refine (exp_neg_sub_abs_le hβ_t_η_nn hβ_t_F_nn).trans ?_
          exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg hβ_t_η_nn, abs_of_nonneg hβ_t_F_nn]; linarith)
        have hf_eq : (F_can η).f t = F.f t + η * δ t := by rw [(hF_can η hη).2.2.2.1]
        have hsp : ψ η t - g0_dis t =
            w_F t * (η * δ t) * Real.exp (-plannedExposure (F_can η) t) +
              w_F t * F.f t * (Real.exp (-plannedExposure (F_can η) t) -
                Real.exp (-plannedExposure F t)) := by
          dsimp only [ψ, g0_dis, w_F]; rw [hf_eq]; ring
        rw [Real.norm_eq_abs, hsp]
        refine (abs_add_le _ _).trans ?_
        have hp1 : |w_F t * (η * δ t) * Real.exp (-plannedExposure (F_can η) t)| ≤
            F.mean * (K * |η|) * F.f t := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc w_F t * (|η| * |δ t|) * Real.exp (-plannedExposure (F_can η) t)
              ≤ F.mean * (|η| * (K * F.f t)) * 1 :=
                mul_le_mul (mul_le_mul hw_le
                  (mul_le_mul_of_nonneg_left (hδ_bdd t ht_i) (abs_nonneg _)) (by positivity)
                  F.mean_nonneg)
                  (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ_t_η_nn)) (Real.exp_pos _).le
                  (mul_nonneg F.mean_nonneg (by positivity))
            _ = F.mean * (K * |η|) * F.f t := by ring
        have hp2 : |w_F t * F.f t * (Real.exp (-plannedExposure (F_can η) t) -
            Real.exp (-plannedExposure F t))| ≤
            F.mean * (β₀ η + plannedExposure F (x₀_η η)) * F.f t := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_nonneg hf_nn]
          calc w_F t * F.f t * |Real.exp (-plannedExposure (F_can η) t) -
                Real.exp (-plannedExposure F t)|
              ≤ (F.mean * F.f t) * (β₀ η + plannedExposure F (x₀_η η)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hw_le hf_nn) hexp_diff (abs_nonneg _)
                  (mul_nonneg F.mean_nonneg hf_nn)
            _ = F.mean * (β₀ η + plannedExposure F (x₀_η η)) * F.f t := by ring
        calc |w_F t * (η * δ t) * Real.exp (-plannedExposure (F_can η) t)| +
                |w_F t * F.f t * (Real.exp (-plannedExposure (F_can η) t) -
                  Real.exp (-plannedExposure F t))|
            ≤ F.mean * (K * |η|) * F.f t +
                F.mean * (β₀ η + plannedExposure F (x₀_η η)) * F.f t := add_le_add hp1 hp2
          _ = (F.mean * M_η) * F.f t := by dsimp [M_η]; ring
      rw [Real.norm_eq_abs, abs_div, abs_abs, div_le_iff₀ habs_pos, hsub_eq, ← Real.norm_eq_abs]
      calc ‖∫ t in Ioo F.θMin (x₀_η η), (ψ η t - g0_dis t)‖
          ≤ ∫ t in Ioo F.θMin (x₀_η η), ‖ψ η t - g0_dis t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioo F.θMin (x₀_η η), (F.mean * M_η) * F.f t :=
            setIntegral_mono_on (hψ_i.sub hg0_i).norm
              ((F.integrableOn_f.mono_set hsub_int).const_mul _) measurableSet_Ioo hpt_diff
        _ = (F.mean * M_η) * F.cdfFn (x₀_η η) := by rw [integral_const_mul, hcdf_eq]
        _ ≤ (F.mean * M_η) * (4 * K * |η|) :=
            mul_le_mul_of_nonneg_left (hcdf_le_4K η hη) (mul_nonneg F.mean_nonneg hM_η_nn)
        _ = ub η * |η| := by dsimp [ub, M_η]; ring
    have hprod := hE0_lim1.neg.mul hI_diff_lim0
    simp only [mul_zero] at hprod
    exact hprod.congr fun η ↦ by ring
  -- Combine Stage 1 and Stage 2!
  have hstage2_lim : Tendsto (fun η ↦
      ((∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
          w_F x * (F_can η).f x * Real.exp (-B_0 η x)) -
        (1 - peaceProb expTech F) -
        (η * J_2' - peaceProb expTech F * kink_η η)) / |η|)
      (𝓝[≠] 0) (𝓝 0) := by
    have hp1 : Tendsto (fun η ↦ J_2 0 * ((E_0 η - 1 - kink_η η) / |η|)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hE0_sub1_kink.const_mul (J_2 0)
    have hsum4 := ((hp1.add hpiece2).add hpiece3).add hpiece4
    simp only [add_zero] at hsum4
    refine hsum4.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)]
      with η hη
    have hx₀_ho := (hdis_props η hη).1
    have hU_meas : MeasurableSet {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax} :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hΦ₀_eq : ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
        w_F x * (F_can η).f x * Real.exp (-B_0 η x) =
      E_0 η * (J_2 η - I_cut η) := by
      have hcongr : ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
          w_F x * (F_can η).f x * Real.exp (-B_0 η x) =
        ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax}, E_0 η * ψ η x := by
        refine setIntegral_congr_fun hU_meas fun x _ ↦ ?_
        dsimp only [B_0, E_0, β₀, ψ]
        rw [show -(plannedExposure (F_can η) x - plannedExposure (F_can η) (x₀_η η)) =
          plannedExposure (F_can η) (x₀_η η) + (-plannedExposure (F_can η) x) by ring,
          Real.exp_add]
        ring
      have hsp := setIntegral_split_at hx₀_ho.1 hx₀_ho.2 (hψ_int η hη)
      have hlo_eq : ∫ x in Ioo F.θMin (x₀_η η), ψ η x = I_cut η := by
        dsimp only [I_cut]
        rw [intervalIntegral.integral_of_le hx₀_ho.1, integral_Ioc_eq_integral_Ioo]
      change J_2 η = _ at hsp
      rw [hcongr, integral_const_mul, show ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
        ψ η x = J_2 η - I_cut η by linarith]
    have hJ2_p : peaceProb expTech F = 1 - J_2 0 := by linarith [hJ2_zero]
    rw [hΦ₀_eq, hJ2_p]
    ring
  -- Convert `hstage1_lim` from `(Φ₁ - Φ₀) / η → J_1'` to `((Φ₁ - Φ₀) - η * J_1') / |η| → 0`
  let J_1' : ℝ := ∫ x in F.interiorInterval,
    Real.exp (-plannedExposure F x) *
      (w_F x * (F.survivalFn x - x * F.f x) * J_dot x -
        w_F x * F.f x * ((∫ t in F.θMin..x, d t) - B_D x))
  have hstage1_o : Tendsto (fun η ↦
      (((∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
          w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x)) -
        ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
          w_F x * (F_can η).f x * Real.exp (-B_0 η x)) - η * J_1') / |η|)
      (𝓝[≠] 0) (𝓝 0) := by
    have hdiff0 : Tendsto (fun η ↦
        |((∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
            w_F (y_η η x) * (F_can η).f x * Real.exp (-b_η η x)) -
          ∫ x in {x : ℝ | x₀_η η < x ∧ ENNReal.ofReal x < F.θMax},
            w_F x * (F_can η).f x * Real.exp (-B_0 η x)) / η - J_1'|)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using (tendsto_sub_nhds_zero_iff.mpr hstage1_lim).abs
    refine squeeze_zero_norm' ?_ hdiff0
    filter_upwards [self_mem_nhdsWithin] with η hη_ne
    rw [Real.norm_eq_abs, abs_div, abs_abs, ← abs_div]
    exact le_of_eq (by congr 1; rw [sub_div, mul_div_cancel_left₀ _ hη_ne])
  have htot := hstage1_o.add hstage2_lim
  simp only [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hηBar_pos) hηBar_pos)]
    with η hη
  have hdis_η := (hdis_props η hη).2.2.2.2
  dsimp only [w_F, x₀_η, y_η, b_η] at hdis_η ⊢
  rw [← hdis_η, hL0_split]
  dsimp only [J_1', J_2', w_F]
  ring

private theorem interior_firstVariation_ibp (F : RegularValueDist) (δ : ℝ → ℝ) {K : ℝ}
    (hδ_cont : ContinuousOn δ F.interiorInterval) (hK : 0 ≤ K)
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ directionCdfShift F δ x / (x ^ 2 * F.survivalFn x))
        F.interiorInterval volume) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    let Theta_F : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
        F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
    let S_0 : ℝ := if 0 < F.θMin then -∫ t in F.interiorInterval, D t / (t ^ 2 * F.survivalFn t)
      else 0
    let g_L0 : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (x * F.survivalFn x * δ x +
          x * F.survivalFn x * (F.survivalFn x - x * F.f x) * J_dot x -
          x * F.survivalFn x * F.f x * (x * d x - B_D x))
    ∫ x in F.interiorInterval, g_L0 x =
      -(if 0 < F.θMin then (F.θMin ^ 2 / 2) * peaceProb expTech F * S_0 else 0) -
        ∫ x in F.interiorInterval, D x * Theta_F x / F.survivalFn x := by
  intro D d H_D B_D J_dot Theta_F S_0 g_L0
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨_, hβ_mono, hβ_nn, hβ_cont⟩ := plannedExposure_props F
  obtain ⟨hint1_F, hint2_F, hp_F, _, htail_xSf, htail_S2_F⟩ := peaceProb_and_tail_type_formulas F
  obtain ⟨hS_int_F, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨hxf_int, _⟩ := integrableOn_mul_f_and_mean F
  obtain ⟨hd_cont, _, hd_bdd, hH_props, hH_cont, hB_cont, _, hB_bdd, _⟩ :=
    nonlocal_shift_kernels_props F δ hK hD_min hD_cont hD_bounds
  -- Properties of `Theta_F` (`0 ≤ Theta_F ≤ (1 / 2) * S ^ 2 * exp(-β)`, continuous, derivative)
  let g0 : ℝ → ℝ := fun t ↦ F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
  have hTheta_bounds : ∀ x ∈ F.halfOpenSupport,
      0 ≤ Theta_F x ∧ Theta_F x ≤ (1 / 2 : ℝ) * F.survivalFn x ^ 2 := by
    intro x hx
    let U := {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}
    have hU_sub : U ⊆ F.interiorInterval := fun t ht ↦ ⟨hx.1.trans_lt ht.1, ht.2⟩
    have hU_meas : MeasurableSet U :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hnn : 0 ≤ Theta_F x := setIntegral_nonneg hU_meas fun t ht ↦
      mul_nonneg (mul_nonneg (F.survivalFn_pos ht.2).le
        (F.f_pos t (hU_sub ht).1 ht.2).le) (Real.exp_pos _).le
    have hSF_int : IntegrableOn (fun t ↦ F.survivalFn t * F.f t) U volume :=
      (F.integrableOn_f.mono_set hU_sub).mono'
        (((F.continuous_survivalFn.continuousOn.mul F.f_continuousOn).mono
          hU_sub).aestronglyMeasurable hU_meas)
        (ae_restrict_iff' hU_meas |>.mpr (Eventually.of_forall fun t ht ↦ by
          have ht_i := hU_sub ht
          have hS_nn := (F.survivalFn_pos ht_i.2).le
          have hf_nn := (F.f_pos t ht_i.1 ht_i.2).le
          rw [Real.norm_of_nonneg (mul_nonneg hS_nn hf_nn)]
          exact (mul_le_mul_of_nonneg_right
            (sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)) hf_nn).trans_eq (one_mul _)))
    have hhi : Theta_F x ≤ (1 / 2 : ℝ) * F.survivalFn x ^ 2 := by
      calc Theta_F x
          ≤ ∫ t in U, F.survivalFn t * F.f t :=
            setIntegral_mono_on (hint1_F.mono_set hU_sub) hSF_int hU_meas fun t ht ↦
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn t ⟨(hU_sub ht).1.le, ht.2⟩)))
                (mul_nonneg (F.survivalFn_pos ht.2).le
                  (F.f_pos t (hU_sub ht).1 ht.2).le)).trans_eq (mul_one _)
        _ = (1 / 2 : ℝ) * F.survivalFn x ^ 2 := by rw [htail_S2_F x hx]; ring
    exact ⟨hnn, hhi⟩
  have hTheta_split_ho : ∀ x ∈ F.halfOpenSupport,
      Theta_F x = Theta_F F.θMin - ∫ t in F.θMin..x, g0 t := by
    intro x hx
    have hsp := setIntegral_split_at hx.1 hx.2 hint1_F
    change Theta_F F.θMin = (∫ t in Ioo F.θMin x, g0 t) + Theta_F x at hsp
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    linarith
  have hg0_iv : ∀ x₁ ∈ F.interiorInterval, IntervalIntegrable g0 volume F.θMin x₁ :=
    fun x₁ hx₁ ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁.1.le).mpr
      (hint1_F.mono_set fun z hz ↦ ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hx₁.2⟩)
  have hTheta_cont : ContinuousOn Theta_F F.halfOpenSupport :=
    ((continuousOn_const (c := Theta_F F.θMin)).sub
      (continuousOn_primitive_halfOpenSupport F hg0_iv)).congr
      fun x hx ↦ hTheta_split_ho x hx
  have hTheta_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt Theta_F (-g0 x) x := by
    intro x hx
    have hg0_cont : ContinuousOn g0 F.interiorInterval :=
      (F.continuous_survivalFn.continuousOn.mul F.f_continuousOn).mul
        (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg)
    have hnhds := F.isOpen_interiorInterval.mem_nhds hx
    have hprim := intervalIntegral.integral_hasDerivAt_right (hg0_iv x hx)
      (hg0_cont.stronglyMeasurableAtFilter F.isOpen_interiorInterval x hx)
      (hg0_cont.continuousAt hnhds)
    have hd : HasDerivAt (fun u ↦ Theta_F F.θMin - ∫ t in F.θMin..u, g0 t) (-g0 x) x :=
      ((hasDerivAt_const x (Theta_F F.θMin)).sub hprim).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem hnhds fun y hy ↦ hTheta_split_ho y ⟨hy.1.le, hy.2⟩)
  -- Step 1: Cancel `δ` and `d` terms via `upperTail_integral_eq_of_hasDerivAt`
  let w_1 : ℝ → ℝ := fun x ↦
    Real.exp (-plannedExposure F x) *
      (x * F.survivalFn x * δ x + (F.survivalFn x - x * F.f x - x ^ 2 * F.f x) * D x)
  let g_remA : ℝ → ℝ := fun x ↦
    -x * H_D x * F.survivalFn x * (F.survivalFn x - x * F.f x) * Real.exp (-plannedExposure F x)
  let g_remB : ℝ → ℝ := fun x ↦
    B_D x * (x * F.survivalFn x * F.f x * Real.exp (-plannedExposure F x))
  have hgL0_decomp : ∀ x ∈ F.interiorInterval, g_L0 x = w_1 x + (g_remA x + g_remB x) := by
    intro x hx
    have hx_ne : x ≠ 0 := (F.θMin_nonneg.trans_lt hx.1).ne'
    have hS_ne : F.survivalFn x ≠ 0 := (F.survivalFn_pos hx.2).ne'
    dsimp only [g_L0, w_1, g_remA, g_remB, J_dot, d]
    field_simp [hx_ne, hS_ne]
    ring
  have hw_1_int : IntegrableOn w_1 F.interiorInterval volume := by
    have hdom1 : IntegrableOn
        (fun x ↦ (2 * K * F.mean) * F.f x + K * F.survivalFn x + (K * F.mean) * (x * F.f x))
        F.interiorInterval volume :=
      ((F.integrableOn_f.const_mul (2 * K * F.mean)).add (hS_int_F.const_mul K)).add
        (hxf_int.const_mul (K * F.mean))
    have hD_ci := hD_cont.mono (interior_sub_supp F)
    have hβ_ci := hβ_cont.mono (interior_sub_ho F)
    have hcont1 : ContinuousOn w_1 F.interiorInterval :=
      (Real.continuous_exp.comp_continuousOn hβ_ci.neg).mul
        (((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mul hδ_cont).add
          (((F.continuous_survivalFn.continuousOn.sub (continuousOn_id.mul F.f_continuousOn)).sub
            ((continuousOn_id.pow 2).mul F.f_continuousOn)).mul hD_ci))
    refine hdom1.mono' (hcont1.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
    have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
    have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx.1 hx.2).le
    have hxS_le : x * F.survivalFn x ≤ F.mean := hmean_le x ⟨hx.1.le, hx.2⟩
    have hD_S : |D x| ≤ K * F.survivalFn x := (hD_bounds x ⟨hx.1.le, hx.2.le⟩).2
    have hxD_le : x * |D x| ≤ K * F.mean := by
      calc x * |D x| ≤ x * (K * F.survivalFn x) := mul_le_mul_of_nonneg_left hD_S hx_nn
        _ = K * (x * F.survivalFn x) := by ring
        _ ≤ K * F.mean := mul_le_mul_of_nonneg_left hxS_le hK
    have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
    have ht1 : |x * F.survivalFn x * δ x| ≤ (K * F.mean) * F.f x := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx_nn hS_nn)]
      calc (x * F.survivalFn x) * |δ x| ≤ F.mean * (K * F.f x) :=
            mul_le_mul hxS_le (hδ_bdd x hx) (abs_nonneg _) F.mean_nonneg
        _ = (K * F.mean) * F.f x := by ring
    have ht2 : |F.survivalFn x * D x| ≤ K * F.survivalFn x := by
      rw [abs_mul, abs_of_nonneg hS_nn]
      calc F.survivalFn x * |D x| ≤ 1 * (K * F.survivalFn x) :=
            mul_le_mul hS_le1 hD_S (abs_nonneg _) zero_le_one
        _ = K * F.survivalFn x := one_mul _
    have ht3 : |x * F.f x * D x| ≤ (K * F.mean) * F.f x := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx_nn, abs_of_nonneg hf_nn]
      calc x * F.f x * |D x| = (x * |D x|) * F.f x := by ring
        _ ≤ (K * F.mean) * F.f x := mul_le_mul_of_nonneg_right hxD_le hf_nn
    have ht4 : |x ^ 2 * F.f x * D x| ≤ (K * F.mean) * (x * F.f x) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg hf_nn]
      calc x ^ 2 * F.f x * |D x| = (x * |D x|) * (x * F.f x) := by ring
        _ ≤ (K * F.mean) * (x * F.f x) := mul_le_mul_of_nonneg_right hxD_le (mul_nonneg hx_nn hf_nn)
    have hsum_in : |x * F.survivalFn x * δ x +
          (F.survivalFn x - x * F.f x - x ^ 2 * F.f x) * D x| ≤
        (2 * K * F.mean) * F.f x + K * F.survivalFn x + (K * F.mean) * (x * F.f x) := by
      have heq : x * F.survivalFn x * δ x + (F.survivalFn x - x * F.f x - x ^ 2 * F.f x) * D x =
          (x * F.survivalFn x * δ x + F.survivalFn x * D x) - x * F.f x * D x -
            x ^ 2 * F.f x * D x := by ring
      rw [heq]
      have ha1 := abs_sub ((x * F.survivalFn x * δ x + F.survivalFn x * D x) - x * F.f x * D x)
        (x ^ 2 * F.f x * D x)
      have ha2 := abs_sub (x * F.survivalFn x * δ x + F.survivalFn x * D x) (x * F.f x * D x)
      have ha3 := abs_add_le (x * F.survivalFn x * δ x) (F.survivalFn x * D x)
      linarith
    rw [Real.norm_eq_abs]
    dsimp only [w_1]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hexp_le1 hsum_in (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hw_1_zero : ∫ x in F.interiorInterval, w_1 x = 0 := by
    let W_1 : ℝ → ℝ := fun x ↦ -x * F.survivalFn x * D x * Real.exp (-plannedExposure F x)
    have hW1_eq : ∫ x in {x : ℝ | F.θMin < x ∧ ENNReal.ofReal x < F.θMax}, w_1 x = W_1 F.θMin := by
      refine upperTail_integral_eq_of_hasDerivAt F (W := W_1) ⟨le_rfl, F.θMin_lt_θMax⟩
        ((((continuousOn_id.neg.mul F.continuous_survivalFn.continuousOn).mul
          (hD_cont.mono fun x hx ↦ ⟨hx.1, hx.2.le⟩)).mul
          (Real.continuous_exp.comp_continuousOn hβ_cont.neg)))
        (fun x hx ↦ ?_) hw_1_int ⟨K * F.mean, mul_nonneg hK F.mean_nonneg, fun x hx ↦ ?_⟩
      · have hexp_d : HasDerivAt (fun z ↦ Real.exp (-plannedExposure F z))
            (Real.exp (-plannedExposure F x) * (-(x * F.hazardRate x))) x :=
          (hasDerivAt_plannedExposure F hx).neg.exp
        have hp := ((((hasDerivAt_id x).neg.mul (hasDerivAt_survivalFn F hx)).mul
          (hD_deriv x hx)).mul hexp_d)
        refine hp.congr_deriv ?_
        have hS_ne : F.survivalFn x ≠ 0 := (F.survivalFn_pos hx.2).ne'
        dsimp only [w_1, RegularValueDist.hazardRate, Pi.mul_apply, Pi.neg_apply, id]
        field_simp [hS_ne]
        ring
      · have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
        have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
        have hD_S : |D x| ≤ K * F.survivalFn x := (hD_bounds x ⟨hx.1.le, hx.2.le⟩).2
        have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
        dsimp only [W_1]
        rw [show -x * F.survivalFn x * D x * Real.exp (-plannedExposure F x) =
            -(x * D x * F.survivalFn x * Real.exp (-plannedExposure F x)) by ring,
          abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hx_nn, abs_of_nonneg hS_nn,
          abs_of_pos (Real.exp_pos _)]
        calc x * |D x| * F.survivalFn x * Real.exp (-plannedExposure F x)
            ≤ x * (K * F.survivalFn x) * F.survivalFn x * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_S hx_nn) hS_nn)
                hexp_le1 (Real.exp_pos _).le (by positivity)
          _ = K * (x * F.survivalFn x) * F.survivalFn x := by ring
          _ ≤ (K * F.mean) * F.survivalFn x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hmean_le x ⟨hx.1.le, hx.2⟩) hK) hS_nn
    change ∫ x in {x : ℝ | F.θMin < x ∧ ENNReal.ofReal x < F.θMax}, w_1 x = 0
    rw [hW1_eq]
    dsimp only [W_1, D]
    rw [hD_min]; ring
  have hg_remA_int : IntegrableOn g_remA F.interiorInterval volume := by
    have hcontA : ContinuousOn g_remA F.interiorInterval :=
      ((((continuousOn_id.neg.mul hH_cont).mul F.continuous_survivalFn.continuousOn).mul
        (F.continuous_survivalFn.continuousOn.sub (continuousOn_id.mul F.f_continuousOn))).mul
        (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg))
    refine ((hS_int_F.add hxf_int).const_mul K).mono' (hcontA.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
    have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
    have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
    have hxf_nn : 0 ≤ x * F.f x := mul_nonneg hx_nn (F.f_pos x hx.1 hx.2).le
    have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
    have hsub_le : |F.survivalFn x - x * F.f x| ≤ F.survivalFn x + x * F.f x :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hS_nn, abs_of_nonneg hxf_nn])
    rw [Real.norm_eq_abs]
    dsimp only [g_remA]
    rw [show -x * H_D x * F.survivalFn x * (F.survivalFn x - x * F.f x) *
          Real.exp (-plannedExposure F x) =
        -(x * H_D x) * F.survivalFn x * (F.survivalFn x - x * F.f x) *
          Real.exp (-plannedExposure F x) by ring,
      abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hS_nn, abs_of_pos (Real.exp_pos _)]
    calc |x * H_D x| * F.survivalFn x * |F.survivalFn x - x * F.f x| *
            Real.exp (-plannedExposure F x)
        ≤ K * 1 * (F.survivalFn x + x * F.f x) * 1 :=
          mul_le_mul
            (mul_le_mul (mul_le_mul (hH_props x hx).2.2.1 hS_le1 hS_nn hK) hsub_le
              (abs_nonneg _) (by positivity))
            hexp_le1 (Real.exp_pos _).le (by positivity)
      _ = K * (F.survivalFn x + x * F.f x) := by ring
  have hg_remB_int : IntegrableOn g_remB F.interiorInterval volume := by
    have hcontB : ContinuousOn g_remB F.interiorInterval :=
      (hB_cont.mono (interior_sub_ho F)).mul
        (((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mul F.f_continuousOn).mul
          (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg))
    refine (hxf_int.const_mul (K * F.mean)).mono' (hcontB.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
    have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx.1 hx.2).le
    have hB_le : |B_D x| ≤ K * x :=
      (hB_bdd x ⟨hx.1.le, hx.2⟩).trans
        (mul_le_mul_of_nonneg_left (by linarith [F.θMin_nonneg]) hK)
    have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
    rw [Real.norm_eq_abs]
    dsimp only [g_remB]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hx_nn hS_nn), abs_of_nonneg hf_nn,
      abs_of_pos (Real.exp_pos _)]
    calc |B_D x| * ((x * F.survivalFn x) * F.f x * Real.exp (-plannedExposure F x))
        ≤ (K * x) * (F.mean * F.f x * 1) :=
          mul_le_mul hB_le
            (mul_le_mul (mul_le_mul_of_nonneg_right (hmean_le x ⟨hx.1.le, hx.2⟩) hf_nn) hexp_le1
              (Real.exp_pos _).le (mul_nonneg F.mean_nonneg hf_nn))
            (by positivity) (mul_nonneg hK hx_nn)
      _ = (K * F.mean) * (x * F.f x) := by ring
  -- Step 2: Fubini on `g_remB` via `upperTriangle_fubini`
  have hfub_B : ∫ t in F.interiorInterval, g_remB t =
      ∫ x in F.interiorInterval,
        (x * H_D x) * (F.survivalFn x ^ 2 * Real.exp (-plannedExposure F x) - 2 * Theta_F x) := by
    let g_fub : ℝ → ℝ := fun s ↦ s * H_D s
    let h_fub : ℝ → ℝ := fun t ↦ t * F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
    have hg_loc : ∀ t ∈ F.interiorInterval, IntegrableOn g_fub (Ioo F.θMin t) volume := by
      intro t ht
      have hsub : Ioo F.θMin t ⊆ F.interiorInterval := fun s hs ↦
        ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt ht.2⟩
      have hfin : volume (Ioo F.θMin t) < ⊤ := by simp
      refine (integrableOn_const (hs := hfin.ne) (C := K)).mono'
        (((continuousOn_id.mul hH_cont).mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]; exact (hH_props s (hsub hs)).2.2.1
    have hdom_fub : IntegrableOn (fun t ↦ (∫ s in Ioo F.θMin t, |g_fub s|) * |h_fub t|)
        F.interiorInterval volume := by
      have hmeas_lhs : ContinuousOn (fun t ↦ ∫ s in F.θMin..t, |g_fub s|) F.interiorInterval :=
        (continuousOn_primitive_halfOpenSupport F fun x₁ hx₁ ↦ by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁.1.le]
          exact (hg_loc x₁ hx₁).abs).mono (interior_sub_ho F)
      have hmeas_tot : AEStronglyMeasurable
          (fun t ↦ (∫ s in F.θMin..t, |g_fub s|) * |h_fub t|)
          (volume.restrict F.interiorInterval) :=
        (hmeas_lhs.aestronglyMeasurable hm).mul hint2_F.abs.aestronglyMeasurable
      refine (hxf_int.const_mul (K * F.mean)).mono'
        (hmeas_tot.congr (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun t ht ↦ by
          dsimp only
          rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]))) ?_
      filter_upwards [ae_restrict_mem hm] with t ht
      have ht_nn : 0 ≤ t := F.θMin_nonneg.trans ht.1.le
      have hS_nn : 0 ≤ F.survivalFn t := (F.survivalFn_pos ht.2).le
      have hf_nn : 0 ≤ F.f t := (F.f_pos t ht.1 ht.2).le
      have hfin : volume (Ioo F.θMin t) < ⊤ := by simp
      have hg_le : ∫ s in Ioo F.θMin t, |g_fub s| ≤ K * t := by
        calc ∫ s in Ioo F.θMin t, |g_fub s|
            ≤ ∫ _ in Ioo F.θMin t, K :=
              setIntegral_mono_on (hg_loc t ht).abs (integrableOn_const (hs := hfin.ne))
                measurableSet_Ioo fun s hs ↦
                  (hH_props s ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt ht.2⟩).2.2.1
          _ = K * (t - F.θMin) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioo,
                ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1.le), smul_eq_mul, mul_comm]
          _ ≤ K * t := mul_le_mul_of_nonneg_left (by linarith [F.θMin_nonneg]) hK
      have hh_nn : 0 ≤ h_fub t := mul_nonneg (mul_nonneg (mul_nonneg ht_nn hS_nn) hf_nn)
        (Real.exp_pos _).le
      have hh_le : |h_fub t| ≤ F.mean * F.f t := by
        rw [abs_of_nonneg hh_nn]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (hmean_le t ⟨ht.1.le, ht.2⟩) hf_nn)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn t ⟨ht.1.le, ht.2⟩))) (Real.exp_pos _).le
          (mul_nonneg F.mean_nonneg hf_nn)).trans_eq (mul_one _)
      have hint_nn : 0 ≤ ∫ s in Ioo F.θMin t, |g_fub s| :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg hint_nn (abs_nonneg _))]
      calc (∫ s in Ioo F.θMin t, |g_fub s|) * |h_fub t|
          ≤ (K * t) * (F.mean * F.f t) :=
            mul_le_mul hg_le hh_le (abs_nonneg _) (mul_nonneg hK ht_nn)
        _ = (K * F.mean) * (t * F.f t) := by ring
    have hswap := upperTriangle_fubini F (g := g_fub) (h := h_fub)
      ((continuousOn_id.mul hH_cont).aestronglyMeasurable hm)
      hint2_F.aestronglyMeasurable hg_loc hdom_fub
    rw [show ∫ t in F.interiorInterval, g_remB t =
        ∫ t in F.interiorInterval, (∫ s in F.θMin..t, g_fub s) * h_fub t from rfl,
      ← hswap]
    refine setIntegral_congr_fun hm fun x hx ↦ ?_
    rw [htail_xSf x ⟨hx.1.le, hx.2⟩]
  let g_coll : ℝ → ℝ := fun x ↦
    x * H_D x * (x * F.survivalFn x * F.f x * Real.exp (-plannedExposure F x) - 2 * Theta_F x)
  have hg_coll_eq : ∀ x ∈ F.interiorInterval,
      g_remA x + (x * H_D x) * (F.survivalFn x ^ 2 * Real.exp (-plannedExposure F x) -
        2 * Theta_F x) = g_coll x := by
    intro x _; dsimp only [g_remA, g_coll]; ring
  have hg_coll_int : IntegrableOn g_coll F.interiorInterval volume := by
    have hcont_c : ContinuousOn g_coll F.interiorInterval :=
      (continuousOn_id.mul hH_cont).mul
        ((((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mul F.f_continuousOn).mul
          (Real.continuous_exp.comp_continuousOn (hβ_cont.mono (interior_sub_ho F)).neg)).sub
          (continuousOn_const.mul (hTheta_cont.mono (interior_sub_ho F))))
    refine ((hint2_F.add hS_int_F).const_mul K).mono' (hcont_c.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
    have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
    have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx.1 hx.2).le
    have h1_nn : 0 ≤ x * F.survivalFn x * F.f x * Real.exp (-plannedExposure F x) :=
      mul_nonneg (mul_nonneg (mul_nonneg hx_nn hS_nn) hf_nn) (Real.exp_pos _).le
    obtain ⟨hTh_nn, hTh_hi⟩ := hTheta_bounds x ⟨hx.1.le, hx.2⟩
    have h2Th_le : 2 * Theta_F x ≤ F.survivalFn x := by
      calc 2 * Theta_F x ≤ 2 * ((1 / 2 : ℝ) * F.survivalFn x ^ 2) :=
            mul_le_mul_of_nonneg_left hTh_hi zero_le_two
        _ = F.survivalFn x * F.survivalFn x := by ring
        _ ≤ 1 * F.survivalFn x := mul_le_mul_of_nonneg_right hS_le1 hS_nn
        _ = F.survivalFn x := one_mul _
    have hsub_le : |x * F.survivalFn x * F.f x * Real.exp (-plannedExposure F x) - 2 * Theta_F x| ≤
        x * F.survivalFn x * F.f x * Real.exp (-plannedExposure F x) + F.survivalFn x := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h1_nn, abs_of_nonneg (mul_nonneg zero_le_two hTh_nn)]
      linarith
    rw [Real.norm_eq_abs]
    dsimp only [g_coll]
    rw [abs_mul]
    exact mul_le_mul (hH_props x hx).2.2.1 hsub_le (abs_nonneg _) hK
  have hL0_step2 : ∫ x in F.interiorInterval, g_L0 x = ∫ x in F.interiorInterval, g_coll x := by
    have hrhs_int : IntegrableOn
        (fun x ↦ (x * H_D x) * (F.survivalFn x ^ 2 * Real.exp (-plannedExposure F x) -
          2 * Theta_F x)) F.interiorInterval volume :=
      (hg_coll_int.sub hg_remA_int).congr
        (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun x hx ↦ by
          dsimp only [Pi.sub_apply]; rw [← hg_coll_eq x hx]; ring))
    have hremAB_int : IntegrableOn (fun x ↦ g_remA x + g_remB x) F.interiorInterval volume :=
      hg_remA_int.add hg_remB_int
    rw [setIntegral_congr_fun hm hgL0_decomp,
      integral_add hw_1_int hremAB_int, hw_1_zero, zero_add,
      integral_add hg_remA_int hg_remB_int, hfub_B, ← integral_add hg_remA_int hrhs_int]
    exact setIntegral_congr_fun hm hg_coll_eq
  -- Step 3: Final IBP on `W_2`
  let g_d₂ : ℝ → ℝ := fun x ↦ D x * Theta_F x / F.survivalFn x
  have hgd₂_int : IntegrableOn g_d₂ F.interiorInterval volume := by
    have hcont_d₂ : ContinuousOn g_d₂ F.interiorInterval :=
      ((hD_cont.mono (interior_sub_supp F)).mul (hTheta_cont.mono (interior_sub_ho F))).div
        F.continuous_survivalFn.continuousOn fun x hx ↦ (F.survivalFn_pos hx.2).ne'
    refine (hS_int_F.const_mul K).mono' (hcont_d₂.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hS_pos := F.survivalFn_pos hx.2
    have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
    obtain ⟨hTh_nn, hTh_hi⟩ := hTheta_bounds x ⟨hx.1.le, hx.2⟩
    have hTh_div_le : Theta_F x / F.survivalFn x ≤ F.survivalFn x := by
      rw [div_le_iff₀ hS_pos]
      calc Theta_F x ≤ (1 / 2 : ℝ) * F.survivalFn x ^ 2 := hTh_hi
        _ ≤ F.survivalFn x ^ 2 := by linarith [sq_nonneg (F.survivalFn x)]
        _ = F.survivalFn x * F.survivalFn x := sq _
    rw [Real.norm_eq_abs]
    dsimp only [g_d₂]
    rw [show D x * Theta_F x / F.survivalFn x = D x * (Theta_F x / F.survivalFn x) by ring,
      abs_mul, abs_of_nonneg (div_nonneg hTh_nn hS_pos.le)]
    calc |D x| * (Theta_F x / F.survivalFn x)
        ≤ (K * F.survivalFn x) * F.survivalFn x :=
          mul_le_mul (hD_bounds x ⟨hx.1.le, hx.2.le⟩).2 hTh_div_le
            (div_nonneg hTh_nn hS_pos.le) (mul_nonneg hK hS_pos.le)
      _ = K * (F.survivalFn x * F.survivalFn x) := by ring
      _ ≤ K * (1 * F.survivalFn x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_le1 hS_pos.le) hK
      _ = K * F.survivalFn x := by ring
  let W_2 : ℝ → ℝ := fun x ↦
    if x = F.θMin then (if 0 < F.θMin then -S_0 * F.θMin ^ 2 * Theta_F F.θMin else 0)
    else H_D x * x ^ 2 * Theta_F x
  have hW2_cont : ContinuousOn W_2 F.halfOpenSupport := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hlt
    · -- Right-continuity of `W_2` at `F.θMin`
      have hlim_int : Tendsto (fun y ↦ H_D y * y ^ 2 * Theta_F y)
          (𝓝[F.interiorInterval] F.θMin) (𝓝 (W_2 F.θMin)) := by
        dsimp only [W_2]
        rw [if_pos rfl]
        by_cases hθ : 0 < F.θMin
        · rw [if_pos hθ]
          have hatom_i := hD_atom_int hθ
          have hH_lim : Tendsto H_D (𝓝[F.interiorInterval] F.θMin) (𝓝 (-S_0)) := by
            have hS0_eq : -S_0 = ∫ t in F.interiorInterval, d t / t ^ 2 := by
              dsimp only [S_0]; rw [if_pos hθ, neg_neg]
              refine setIntegral_congr_fun hm fun t _ ↦ ?_
              dsimp only [d, D]; ring
            rw [hS0_eq]
            have hH_ind : ∀ y ∈ F.interiorInterval, H_D y =
                ∫ t in F.interiorInterval, (Ioi y).indicator (fun t ↦ d t / t ^ 2) t := by
              intro y hy
              dsimp only [H_D]
              rw [setIntegral_indicator measurableSet_Ioi]
              have hinter : F.interiorInterval ∩ Ioi y =
                  {t : ℝ | y < t ∧ ENNReal.ofReal t < F.θMax} := by
                ext t
                simp only [RegularValueDist.interiorInterval, mem_inter_iff, mem_ofPred_eq, mem_Ioi]
                exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hy.1.trans h.1, h.2⟩, h.1⟩⟩
              rw [hinter]
            have hatom_d : IntegrableOn (fun t ↦ d t / t ^ 2) F.interiorInterval volume :=
              hatom_i.congr_fun (fun t _ ↦ by dsimp only [d, D]; ring) hm
            have hdct : Tendsto
                (fun y ↦ ∫ t in F.interiorInterval, (Ioi y).indicator (fun t ↦ d t / t ^ 2) t)
                (𝓝[F.interiorInterval] F.θMin)
                (𝓝 (∫ t in F.interiorInterval, d t / t ^ 2)) := by
              refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
                (fun t ↦ ‖d t / t ^ 2‖) ?_ ?_ hatom_d.norm ?_
              · exact Eventually.of_forall fun _ ↦
                  hatom_d.aestronglyMeasurable.indicator measurableSet_Ioi
              · exact Eventually.of_forall fun _ ↦
                  Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ t
              · filter_upwards [ae_restrict_mem hm] with t ht
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds ht.1)] with y hy
                exact (indicator_of_mem (s := Ioi y) hy (fun t ↦ d t / t ^ 2)).symm
            exact hdct.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hH_ind y hy).symm)
          have hy2_lim : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[F.interiorInterval] F.θMin)
              (𝓝 (F.θMin ^ 2)) :=
            ((continuous_pow 2).tendsto F.θMin).mono_left nhdsWithin_le_nhds
          have hTh_lim : Tendsto Theta_F (𝓝[F.interiorInterval] F.θMin)
              (𝓝 (Theta_F F.θMin)) :=
            ((hTheta_cont F.θMin ⟨le_rfl, F.θMin_lt_θMax⟩).mono (interior_sub_ho F)).tendsto
          exact (hH_lim.mul hy2_lim).mul hTh_lim
        · rw [if_neg hθ]
          have hθ0 : F.θMin = 0 := le_antisymm (not_lt.mp hθ) F.θMin_nonneg
          have hub : Tendsto (fun y : ℝ ↦ K * y) (𝓝[F.interiorInterval] F.θMin) (𝓝 0) := by
            have hid : Tendsto (fun y : ℝ ↦ y) (𝓝[F.interiorInterval] F.θMin) (𝓝 0) :=
              hθ0 ▸ tendsto_id.mono_left nhdsWithin_le_nhds
            simpa using hid.const_mul K
          refine squeeze_zero_norm' ?_ hub
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hy_pos : 0 < y := F.θMin_nonneg.trans_lt hy.1
          obtain ⟨hTh_nn, hTh_hi⟩ := hTheta_bounds y ⟨hy.1.le, hy.2⟩
          have hTh_le1 : Theta_F y ≤ 1 := by
            have hS1 : F.survivalFn y ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ y)
            have hS2 : F.survivalFn y ^ 2 ≤ 1 := by
              calc F.survivalFn y ^ 2 = F.survivalFn y * F.survivalFn y := sq _
                _ ≤ 1 * 1 := mul_le_mul hS1 hS1 (F.survivalFn_pos hy.2).le zero_le_one
                _ = 1 := one_mul 1
            linarith
          rw [Real.norm_eq_abs,
            show H_D y * y ^ 2 * Theta_F y = (y * H_D y) * y * Theta_F y by ring,
            abs_mul, abs_mul, abs_of_pos hy_pos, abs_of_nonneg hTh_nn]
          calc |y * H_D y| * y * Theta_F y
              ≤ K * y * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hH_props y hy).2.2.1 hy_pos.le)
                  hTh_le1 hTh_nn (mul_nonneg hK hy_pos.le)
            _ = K * y := mul_one _
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hlim_int) ε hε
      refine ⟨δ_w, hδ_w_pos, fun y hy_ho hy_dist ↦ ?_⟩
      rcases hy_ho.1.eq_or_lt with rfl | hy_gt
      · simpa using hε
      · have hy_int : y ∈ F.interiorInterval := ⟨hy_gt, hy_ho.2⟩
        have hW_y : W_2 y = H_D y * y ^ 2 * Theta_F y := if_neg hy_gt.ne'
        rw [hW_y]
        exact hδ_w hy_int hy_dist
    · -- Continuity at `x ∈ F.interiorInterval`
      have hx_int : x ∈ F.interiorInterval := ⟨hlt, hx.2⟩
      have hnhds := F.isOpen_interiorInterval.mem_nhds hx_int
      have hcont_int : ContinuousOn (fun y ↦ H_D y * y ^ 2 * Theta_F y) F.interiorInterval :=
        (hH_cont.mul (continuousOn_id.pow 2)).mul (hTheta_cont.mono (interior_sub_ho F))
      have hat : ContinuousAt W_2 x :=
        (hcont_int.continuousAt hnhds).congr_of_eventuallyEq
          (eventually_of_mem hnhds fun y hy ↦ by dsimp only [W_2]; exact if_neg hy.1.ne')
      exact hat.continuousWithinAt
  have hW2_tail := upperTail_integral_eq_of_hasDerivAt F (W := W_2) (w := fun x ↦ g_coll x + g_d₂ x)
    ⟨le_rfl, F.θMin_lt_θMax⟩ hW2_cont (fun x hx ↦ ?_) (hg_coll_int.add hgd₂_int)
    ⟨K * F.mean, mul_nonneg hK F.mean_nonneg, fun x hx ↦ ?_⟩
  · change ∫ x in F.interiorInterval, (g_coll x + g_d₂ x) = W_2 F.θMin at hW2_tail
    rw [integral_add hg_coll_int hgd₂_int] at hW2_tail
    have hW2_min : W_2 F.θMin =
        -(if 0 < F.θMin then (F.θMin ^ 2 / 2) * peaceProb expTech F * S_0 else 0) := by
      dsimp only [W_2]
      rw [if_pos rfl]
      by_cases hθ : 0 < F.θMin
      · rw [if_pos hθ, if_pos hθ, hp_F]
        change -S_0 * F.θMin ^ 2 * Theta_F F.θMin =
          -(F.θMin ^ 2 / 2 * (2 * Theta_F F.θMin) * S_0)
        ring
      · rw [if_neg hθ, if_neg hθ, neg_zero]
    rw [hL0_step2]
    linarith [hW2_tail, hW2_min]
  · have hnhds := F.isOpen_interiorInterval.mem_nhds hx
    have hx_ne : x ≠ 0 := (F.θMin_nonneg.trans_lt hx.1).ne'
    have hS_ne : F.survivalFn x ≠ 0 := (F.survivalFn_pos hx.2).ne'
    have hHd : HasDerivAt H_D (-(d x / x ^ 2)) x := (hH_props x hx).2.1
    have hd_prod := ((hHd.mul (hasDerivAt_pow 2 x)).mul (hTheta_deriv x hx))
    have hd_congr : HasDerivAt (fun y ↦ H_D y * y ^ 2 * Theta_F y) (-(g_coll x + g_d₂ x)) x := by
      refine hd_prod.congr_deriv ?_
      dsimp only [g_coll, g_d₂, g0, d, Pi.mul_apply]
      field_simp [hx_ne, hS_ne]
      ring
    exact hd_congr.congr_of_eventuallyEq
      (eventually_of_mem hnhds fun y hy ↦ by dsimp only [W_2]; exact if_neg hy.1.ne')
  · have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
    have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
    obtain ⟨hTh_nn, hTh_hi⟩ := hTheta_bounds x ⟨hx.1.le, hx.2⟩
    have hTh_le_S2 : Theta_F x ≤ F.survivalFn x ^ 2 := by
      linarith [sq_nonneg (F.survivalFn x)]
    dsimp only [W_2]
    rw [if_neg hx.1.ne', show H_D x * x ^ 2 * Theta_F x = (x * H_D x) * x * Theta_F x by ring,
      abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_nonneg hTh_nn]
    calc |x * H_D x| * x * Theta_F x
        ≤ K * x * F.survivalFn x ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hH_props x hx).2.2.1 hx_pos.le)
            hTh_le_S2 hTh_nn (mul_nonneg hK hx_pos.le)
      _ = K * (x * F.survivalFn x) * F.survivalFn x := by ring
      _ ≤ (K * F.mean) * F.survivalFn x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hmean_le x ⟨hx.1.le, hx.2⟩) hK) hS_nn

private theorem asymPeaceProb_onesided_derivs (F : RegularValueDist) (δ : ℝ → ℝ)
    {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ directionCdfShift F δ x / (x ^ 2 * F.survivalFn x))
        F.interiorInterval volume)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hF_can_zero_μ : (F_can 0).μ = F.μ) :
    let D := directionCdfShift F δ
    let Theta_F : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
        F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
    let d₁_int : ℝ := ∫ x in F.interiorInterval, D x * Theta_F x / F.survivalFn x
    let atomTerm : ℝ :=
      if 0 < F.θMin then
        (F.θMin ^ 2 / 2) * peaceProb expTech F *
          |∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)|
      else 0
    asymPeaceProb expTech (F_can 0) F = peaceProb expTech F ∧
      HasDerivWithinAt (fun η ↦ asymPeaceProb expTech (F_can η) F)
        (d₁_int + atomTerm) (Ioi 0) 0 ∧
      HasDerivWithinAt (fun η ↦ asymPeaceProb expTech (F_can η) F)
        (d₁_int - atomTerm) (Iio 0) 0 ∧
      (F.θMin = 0 →
        HasDerivAt (fun η ↦ asymPeaceProb expTech (F_can η) F) d₁_int 0) := by
  intro D Theta_F d₁_int atomTerm
  obtain ⟨hq0_eq, _⟩ := asymDisaster_type_formula F δ hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hF_can_zero_μ
  obtain ⟨_, hdis_o⟩ := twoStage_interpolation_limit F δ hδ_cont hK hηBar_pos hηBar_leK
    hδ_bdd hD_min hD_cont hD_deriv hD_bounds hD_atom_int hF_can hF_can_zero_μ
  have hibp := interior_firstVariation_ibp F δ hδ_cont hK hδ_bdd hD_min hD_cont hD_deriv
    hD_bounds hD_atom_int
  let q₁ : ℝ → ℝ := fun η ↦ asymPeaceProb expTech (F_can η) F
  -- Unified `o(|η|)` expansion for `q₁ η - q₁ 0` on `𝓝[≠] 0`
  have hq₁_o : Tendsto
      (fun η ↦ (q₁ η - q₁ 0 - (η * d₁_int + atomTerm * |η|)) / |η|)
      (𝓝[≠] 0) (𝓝 0) := by
    have hneg := hdis_o.neg
    simp only [neg_zero] at hneg
    refine hneg.congr fun η ↦ ?_
    dsimp only [q₁]
    rw [hq0_eq, hibp]
    dsimp only [atomTerm, d₁_int, Theta_F, D]
    by_cases hθ : 0 < F.θMin
    · simp only [hθ, ↓reduceIte]
      set I_atom := ∫ x in F.interiorInterval,
        directionCdfShift F δ x / (x ^ 2 * F.survivalFn x)
      set I_d₁ := ∫ x in F.interiorInterval,
        directionCdfShift F δ x *
          (∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
            F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)) / F.survivalFn x
      set q₀ := peaceProb expTech F
      set q_η := asymPeaceProb expTech (F_can η) F
      have hkink_id : η * (-I_atom) + 2 * max (-η * (-I_atom)) 0 = |η| * |I_atom| := by
        have h1 : (η * (-I_atom)) + 2 * max (-(η * (-I_atom))) 0 = |η * (-I_atom)| := by
          rcases le_or_gt 0 (η * (-I_atom)) with hz | hz
          · rw [max_eq_right (by linarith), abs_of_nonneg hz]; ring
          · rw [max_eq_left (by linarith), abs_of_neg hz]; ring
        have h2 : -η * (-I_atom) = -(η * (-I_atom)) := by ring
        rw [h2, h1, abs_mul, abs_neg]
      have hlin : -(((1 - q_η) - (1 - q₀) -
          (η * (-((F.θMin ^ 2 / 2) * q₀ * (-I_atom)) - I_d₁) -
            q₀ * (F.θMin ^ 2 * max (-η * (-I_atom)) 0))) / |η|) =
        (q_η - q₀ -
          (η * I_d₁ + (F.θMin ^ 2 / 2) * q₀ * (η * (-I_atom) +
            2 * max (-η * (-I_atom)) 0))) / |η| := by ring
      rw [hlin, hkink_id]
      ring
    · simp only [hθ, ↓reduceIte]
      set I_d₁ := ∫ x in F.interiorInterval,
        directionCdfShift F δ x *
          (∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
            F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)) / F.survivalFn x
      ring
  have h0_not_Ioi : (0 : ℝ) ∉ Ioi (0 : ℝ) := by simp
  have h0_not_Iio : (0 : ℝ) ∉ Iio (0 : ℝ) := by simp
  have hright : HasDerivWithinAt q₁ (d₁_int + atomTerm) (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' h0_not_Ioi, ← tendsto_sub_nhds_zero_iff]
    refine (hq₁_o.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη_pos : 0 < η)
    rw [slope_def_field, sub_zero, abs_of_pos hη_pos]
    field_simp [hη_pos.ne']
  have hleft : HasDerivWithinAt q₁ (d₁_int - atomTerm) (Iio 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' h0_not_Iio, ← tendsto_sub_nhds_zero_iff]
    have hneg_o := (hq₁_o.mono_left (nhdsWithin_mono 0 fun x (hx : x < 0) ↦ hx.ne)).neg
    simp only [neg_zero] at hneg_o
    refine hneg_o.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη_neg : η < 0)
    rw [slope_def_field, sub_zero, abs_of_neg hη_neg]
    field_simp [hη_neg.ne]
    ring
  refine ⟨hq0_eq, hright, hleft, fun hθ0 ↦ ?_⟩
  have hatom0 : atomTerm = 0 := by simp [atomTerm, hθ0]
  rw [hatom0, add_zero] at hright
  rw [hatom0, sub_zero] at hleft
  exact hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' h0_not_Iio).mp hleft,
     (hasDerivWithinAt_iff_tendsto_slope' h0_not_Ioi).mp hright⟩

/-- **Remark OD.3 (part 1, core `IsNontrivialComparison` form)** (`\ref{rem:onesided-reverse}`,
Less information near symmetry; `online.tex`, Online Appendix OD). -/
theorem remOnesidedReverse_part1_core :
    ∀ (F : RegularValueDist) (δ : ℝ → ℝ),
      IsLocalOnesidedDirection F δ →
        (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
          let μ_η := perturbedDensityMeasure F δ η
          IsProbabilityMeasure μ_η ∧
            IsMeanPreservingSpread F.μ μ_η ∧
            IsNontrivialComparison F.μ μ_η) →
        let D := directionCdfShift F δ
        (0 < F.θMin →
          IntegrableOn (fun x ↦ D x / (x ^ 2 * F.survivalFn x)) F.interiorInterval volume) ∧
          ∃ ηBar > 0,
            (∀ η ∈ Ioo (-ηBar) ηBar,
              ∃ F_η : RegularValueDist,
                F_η.μ = perturbedDensityMeasure F δ η ∧
                  F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧
                  HasComparableUpperTails F_η F) ∧
            (∀ η ∈ Ioo (-ηBar) 0,
              let μ_η := perturbedDensityMeasure F δ η
              IsProbabilityMeasure μ_η ∧
                IsMeanPreservingSpread μ_η F.μ ∧
                IsNontrivialComparison μ_η F.μ) ∧
            ∀ G : EscalationTech,
              (∀ η ∈ Ioo (-ηBar) 0, ∀ F_η : RegularValueDist,
                F_η.μ = perturbedDensityMeasure F δ η →
                IsAsymWildTypeSelectedProfile G F_η F
                  (asymSelectedPhysicalStrategy₁ G F_η F)
                  (asymSelectedPhysicalStrategy₂ G F_η F) ∧
                  ∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                    (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F_η F c (s₁ c) (s₂ c)) →
                    Tendsto (fun c ↦ perturbedStrategyPeaceProb G F_η.μ F.μ c (s₁ c) (s₂ c))
                      (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F_η F))) ∧
              ∃ (q₁ q₂ : ℝ → ℝ) (d₂ : ℝ),
                (∀ η ∈ Ioo (-ηBar) ηBar, ∀ F_η : RegularValueDist,
                  F_η.μ = perturbedDensityMeasure F δ η →
                  q₁ η = asymPeaceProb G F_η F ∧ q₂ η = peaceProb G F_η) ∧
                0 < d₂ ∧
                let atomTerm :=
                  if 0 < F.θMin then
                    (F.θMin ^ 2 / 2) * peaceProb G F *
                      |∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)|
                  else 0
                HasDerivAt q₂ d₂ 0 ∧
                  (F.θMin = 0 → HasDerivAt q₁ (d₂ / 2) 0) ∧
                  HasDerivWithinAt q₁ (d₂ / 2 - atomTerm) (Iio 0) 0 ∧
                  ((F.θMin = 0 ∨ atomTerm < d₂ / 2) →
                    ∃ η₀ ∈ Ioo (0 : ℝ) ηBar, ∀ η ∈ Ioo (-η₀) 0, ∀ F_η : RegularValueDist,
                      F_η.μ = perturbedDensityMeasure F δ η →
                      asymPeaceProb G F_η F < peaceProb G F) ∧
                  (d₂ / 2 < atomTerm →
                    ∃ η₀ ∈ Ioo (0 : ℝ) ηBar, ∀ η ∈ Ioo (-η₀) 0, ∀ F_η : RegularValueDist,
                      F_η.μ = perturbedDensityMeasure F δ η →
                      peaceProb G F < asymPeaceProb G F_η F) := by
  intro F δ hδ hmps_pos D
  obtain ⟨hD_atom_int, K, ηBar, F_can, hK, hηBar_pos, hηBar_leK, hδ_bdd, _, _, _, _,
    hD_min, hD_cont, hD_deriv, hD_bounds, hM_nn, hM_cont, _, hM_pos, hF_can,
    hF_can_zero_μ, hmps_neg⟩ := localDirection_props F δ hδ hmps_pos
  obtain ⟨hδ_cont, _, _, _⟩ := hδ
  obtain ⟨d₂, hd₂_pos, hq₂_deriv, hd₂_eq, _⟩ := symmetric_twoSided_deriv_pos F δ hδ_cont hK
    hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hM_nn hM_cont hM_pos hF_can
  obtain ⟨hq0_eq, _, hq₁_left, hq₁_full⟩ := asymPeaceProb_onesided_derivs F δ hδ_cont hK
    hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hD_atom_int hF_can hF_can_zero_μ
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  obtain ⟨_, _, _, _, hneut0⟩ := comparableUpperTails_transfer_and_neutrality
    hF_can_zero_μ.symm (hF_can 0 h0_mem).2.2.2.2.1
  refine ⟨hD_atom_int, ηBar, hηBar_pos,
    fun η hη ↦ ⟨F_can η, (hF_can η hη).1, (hF_can η hη).2.1, (hF_can η hη).2.2.1,
      (hF_can η hη).2.2.2.2.1⟩,
    hmps_neg, fun G ↦ ?_⟩
  have hp_GF : peaceProb G F = peaceProb expTech F :=
    (hneut0 G).2.2.2.trans (hneut0 expTech).2.2.2.symm
  let q₁ : ℝ → ℝ := fun η ↦ asymPeaceProb expTech (F_can η) F
  let q₂ : ℝ → ℝ := fun η ↦ peaceProb expTech (F_can η)
  have hrep : ∀ η ∈ Ioo (-ηBar) ηBar, ∀ F_η : RegularValueDist,
      F_η.μ = perturbedDensityMeasure F δ η →
      q₁ η = asymPeaceProb G F_η F ∧ q₂ η = peaceProb G F_η := by
    intro η hη F_η hμ_η
    obtain ⟨_, _, _, _, hneut⟩ := comparableUpperTails_transfer_and_neutrality
      (hμ_η.trans (hF_can η hη).1.symm) (hF_can η hη).2.2.2.2.1
    exact ⟨(hneut G).2.2.1.symm, (hneut G).2.2.2.symm⟩
  refine ⟨fun η hη F_η hμ_η ↦ ?_, q₁, q₂, d₂, hrep, hd₂_pos, ?_⟩
  · have hη' : η ∈ Ioo (-ηBar) ηBar := ⟨hη.1, hη.2.trans hηBar_pos⟩
    obtain ⟨_, _, _, _, hneut⟩ := comparableUpperTails_transfer_and_neutrality
      (hμ_η.trans (hF_can η hη').1.symm) (hF_can η hη').2.2.2.2.1
    exact ⟨(hneut G).1, (hneut G).2.1⟩
  · intro atomTerm
    have hd₁_eq : ∫ x in F.interiorInterval,
        D x * (∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
          F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)) / F.survivalFn x = d₂ / 2 := by
      linarith [hd₂_eq]
    have hatom_eq : (if 0 < F.θMin then
          (F.θMin ^ 2 / 2) * peaceProb expTech F *
            |∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)|
        else 0) = atomTerm := by
      dsimp only [atomTerm, D]; rw [hp_GF]
    have hq₁_left' : HasDerivWithinAt q₁ (d₂ / 2 - atomTerm) (Iio 0) 0 := by
      rwa [hd₁_eq, hatom_eq] at hq₁_left
    have hq₁_full' : F.θMin = 0 → HasDerivAt q₁ (d₂ / 2) 0 := fun hθ0 ↦ by
      have hf := hq₁_full hθ0
      rwa [hd₁_eq] at hf
    have h0_not_Iio : (0 : ℝ) ∉ Iio (0 : ℝ) := by simp
    have hslope_left := (hasDerivWithinAt_iff_tendsto_slope' h0_not_Iio).mp hq₁_left'
    refine ⟨hq₂_deriv, hq₁_full', hq₁_left', fun hcond ↦ ?_, fun hcond ↦ ?_⟩
    · have hpos_deriv : 0 < d₂ / 2 - atomTerm := by
        rcases hcond with hθ0 | hlt
        · have ha0 : atomTerm = 0 := by simp [atomTerm, hθ0]
          linarith
        · linarith
      obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.mem_nhdsWithin_iff.mp
        (hslope_left.eventually (lt_mem_nhds hpos_deriv))
      let η₀ := min (ηBar / 2) δ_s
      have hη₀_mem : η₀ ∈ Ioo (0 : ℝ) ηBar :=
        ⟨lt_min (half_pos hηBar_pos) hδ_s_pos,
          (min_le_left _ _).trans_lt (half_lt_self hηBar_pos)⟩
      refine ⟨η₀, hη₀_mem, fun η hη F_η hμ_η ↦ ?_⟩
      have hη_Ioo : η ∈ Ioo (-ηBar) ηBar :=
        ⟨by linarith [hη.1, hη₀_mem.2], hη.2.trans hηBar_pos⟩
      have hdist_η : η ∈ Metric.ball (0 : ℝ) δ_s ∩ Iio 0 := by
        refine ⟨?_, hη.2⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hη.2]
        have hle : η₀ ≤ δ_s := min_le_right _ _
        linarith [hη.1]
      have hsl : 0 < slope q₁ 0 η := hδ_s hdist_η
      rw [slope_def_field, sub_zero] at hsl
      have hdiff_neg : q₁ η - q₁ 0 < 0 := by
        have hm := mul_neg_of_pos_of_neg hsl hη.2
        rwa [div_mul_cancel₀ _ hη.2.ne] at hm
      rw [← (hrep η hη_Ioo F_η hμ_η).1, hp_GF, ← hq0_eq]
      linarith
    · have hneg_deriv : d₂ / 2 - atomTerm < 0 := by linarith
      obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.mem_nhdsWithin_iff.mp
        (hslope_left.eventually (gt_mem_nhds hneg_deriv))
      let η₀ := min (ηBar / 2) δ_s
      have hη₀_mem : η₀ ∈ Ioo (0 : ℝ) ηBar :=
        ⟨lt_min (half_pos hηBar_pos) hδ_s_pos,
          (min_le_left _ _).trans_lt (half_lt_self hηBar_pos)⟩
      refine ⟨η₀, hη₀_mem, fun η hη F_η hμ_η ↦ ?_⟩
      have hη_Ioo : η ∈ Ioo (-ηBar) ηBar :=
        ⟨by linarith [hη.1, hη₀_mem.2], hη.2.trans hηBar_pos⟩
      have hdist_η : η ∈ Metric.ball (0 : ℝ) δ_s ∩ Iio 0 := by
        refine ⟨?_, hη.2⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hη.2]
        have hle : η₀ ≤ δ_s := min_le_right _ _
        linarith [hη.1]
      have hsl : slope q₁ 0 η < 0 := hδ_s hdist_η
      rw [slope_def_field, sub_zero] at hsl
      have hdiff_pos : 0 < q₁ η - q₁ 0 := by
        have hm := mul_pos_of_neg_of_neg hsl hη.2
        rwa [div_mul_cancel₀ _ hη.2.ne] at hm
      rw [← (hrep η hη_Ioo F_η hμ_η).1, hp_GF, ← hq0_eq]
      linarith

/-- **Lemma OD.2 (core `IsNontrivialComparison` form)** (`\ref{onesided-half}`, First-order
comparison of one-sided and two-sided effects; `online.tex`, Online Appendix OD). -/
theorem lemmaOnesidedHalfComparison_core :
    ∀ (F : RegularValueDist) (δ : ℝ → ℝ),
      IsLocalOnesidedDirection F δ →
        (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
          let μ_η := perturbedDensityMeasure F δ η
          IsProbabilityMeasure μ_η ∧
            IsMeanPreservingSpread F.μ μ_η ∧
            IsNontrivialComparison F.μ μ_η) →
        let D := directionCdfShift F δ
        (0 < F.θMin →
          IntegrableOn (fun x ↦ D x / (x ^ 2 * F.survivalFn x)) F.interiorInterval volume) ∧
          ∃ ηBar > 0,
            (∀ η ∈ Ioo (-ηBar) ηBar,
              ∃ F_η : RegularValueDist,
                F_η.μ = perturbedDensityMeasure F δ η ∧
                  F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧
                  HasComparableUpperTails F_η F) ∧
            ∀ G : EscalationTech,
              ∃ (q₁ q₂ : ℝ → ℝ) (d₂ : ℝ),
                (∀ η ∈ Ioo (-ηBar) ηBar, ∀ F_η : RegularValueDist,
                  F_η.μ = perturbedDensityMeasure F δ η →
                  q₁ η = asymPeaceProb G F_η F ∧ q₂ η = peaceProb G F_η) ∧
                0 < d₂ ∧
                ∀ (q₁' q₂' : ℝ → ℝ),
                  (∀ η ∈ Ioo (-ηBar) ηBar, ∀ F_η : RegularValueDist,
                    F_η.μ = perturbedDensityMeasure F δ η →
                    q₁' η = asymPeaceProb G F_η F ∧ q₂' η = peaceProb G F_η) →
                  let atomTerm :=
                    if 0 < F.θMin then
                      (F.θMin ^ 2 / 2) * peaceProb G F *
                        |∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)|
                    else 0
                  HasDerivAt q₂' d₂ 0 ∧
                    (F.θMin = 0 → HasDerivAt q₁' (d₂ / 2) 0) ∧
                    HasDerivWithinAt q₁' (d₂ / 2 + atomTerm) (Ioi 0) 0 ∧
                    d₂ / 2 ≤ d₂ / 2 + atomTerm := by
  intro F δ hδ hmps_pos D
  obtain ⟨hD_atom_int, K, ηBar, F_can, hK, hηBar_pos, hηBar_leK, hδ_bdd, _, _, _, _,
    hD_min, hD_cont, hD_deriv, hD_bounds, hM_nn, hM_cont, _, hM_pos, hF_can,
    hF_can_zero_μ, _⟩ := localDirection_props F δ hδ hmps_pos
  obtain ⟨hδ_cont, _, _, _⟩ := hδ
  obtain ⟨d₂, hd₂_pos, hq₂_deriv, hd₂_eq, _⟩ := symmetric_twoSided_deriv_pos F δ hδ_cont hK
    hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hM_nn hM_cont hM_pos hF_can
  obtain ⟨_, hq₁_right, _, hq₁_full⟩ := asymPeaceProb_onesided_derivs F δ hδ_cont hK
    hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hD_atom_int hF_can hF_can_zero_μ
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  obtain ⟨_, _, _, _, hneut0⟩ := comparableUpperTails_transfer_and_neutrality
    hF_can_zero_μ.symm (hF_can 0 h0_mem).2.2.2.2.1
  refine ⟨hD_atom_int, ηBar, hηBar_pos,
    fun η hη ↦ ⟨F_can η, (hF_can η hη).1, (hF_can η hη).2.1, (hF_can η hη).2.2.1,
      (hF_can η hη).2.2.2.2.1⟩,
    fun G ↦ ?_⟩
  have hp_GF : peaceProb G F = peaceProb expTech F :=
    (hneut0 G).2.2.2.trans (hneut0 expTech).2.2.2.symm
  have hp_F_nn : 0 ≤ peaceProb expTech F := by
    obtain ⟨_, _, hp_eq, _, _, _⟩ := peaceProb_and_tail_type_formulas F
    obtain ⟨_, _, hβ_nn, _⟩ := plannedExposure_props F
    rw [hp_eq]
    exact mul_nonneg zero_le_two (setIntegral_nonneg F.isOpen_interiorInterval.measurableSet
      fun x hx ↦ mul_nonneg (mul_nonneg (F.survivalFn_pos hx.2).le (F.f_pos x hx.1 hx.2).le)
        (Real.exp_pos _).le)
  let q₁ : ℝ → ℝ := fun η ↦ asymPeaceProb expTech (F_can η) F
  let q₂ : ℝ → ℝ := fun η ↦ peaceProb expTech (F_can η)
  have hrep : ∀ η ∈ Ioo (-ηBar) ηBar, ∀ F_η : RegularValueDist,
      F_η.μ = perturbedDensityMeasure F δ η →
      q₁ η = asymPeaceProb G F_η F ∧ q₂ η = peaceProb G F_η := by
    intro η hη F_η hμ_η
    obtain ⟨_, _, _, _, hneut⟩ := comparableUpperTails_transfer_and_neutrality
      (hμ_η.trans (hF_can η hη).1.symm) (hF_can η hη).2.2.2.2.1
    exact ⟨(hneut G).2.2.1.symm, (hneut G).2.2.2.symm⟩
  refine ⟨q₁, q₂, d₂, hrep, hd₂_pos, fun q₁' q₂' hrep' ↦ ?_⟩
  intro atomTerm
  have hnhds0 : Ioo (-ηBar) ηBar ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0_mem
  have heq1 : q₁' =ᶠ[𝓝 0] q₁ := eventually_of_mem hnhds0 fun η hη ↦
    ((hrep' η hη (F_can η) (hF_can η hη).1).1).trans (hrep η hη (F_can η) (hF_can η hη).1).1.symm
  have heq2 : q₂' =ᶠ[𝓝 0] q₂ := eventually_of_mem hnhds0 fun η hη ↦
    ((hrep' η hη (F_can η) (hF_can η hη).1).2).trans (hrep η hη (F_can η) (hF_can η hη).1).2.symm
  have hd₁_eq : ∫ x in F.interiorInterval,
      D x * (∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
        F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)) / F.survivalFn x = d₂ / 2 := by
    linarith [hd₂_eq]
  have hatom_eq : (if 0 < F.θMin then
        (F.θMin ^ 2 / 2) * peaceProb expTech F *
          |∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)|
      else 0) = atomTerm := by
    dsimp only [atomTerm, D]; rw [hp_GF]
  have hq₁_right' : HasDerivWithinAt q₁ (d₂ / 2 + atomTerm) (Ioi 0) 0 := by
    rwa [hd₁_eq, hatom_eq] at hq₁_right
  have hatom_nn : 0 ≤ atomTerm := by
    dsimp only [atomTerm]
    rw [hp_GF]
    split_ifs with hθ
    · exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) hp_F_nn) (abs_nonneg _)
    · exact le_rfl
  refine ⟨hq₂_deriv.congr_of_eventuallyEq heq2, fun hθ0 ↦ ?_,
    hq₁_right'.congr_of_eventuallyEq (nhdsWithin_le_nhds heq1) (heq1.eq_of_nhds),
    by linarith⟩
  have hf := hq₁_full hθ0
  rw [hd₁_eq] at hf
  exact hf.congr_of_eventuallyEq heq1

private theorem uniform23_mps_witness {F : RegularValueDist} (hF : IsUniformDist F 2 3) :
    let δ : ℝ → ℝ := fun x ↦
      if x ∈ Ioo (2 : ℝ) 3 then 6 * (x - 2) - 24 * (x - 2) ^ 2 + 20 * (x - 2) ^ 3 else 0
    F.θMin = 2 ∧ F.θMax = ENNReal.ofReal 3 ∧ F.interiorInterval = Ioo 2 3 ∧
      (∀ x ∈ Ioo (2 : ℝ) 3, F.f x = 1 ∧ F.cdfFn x = x - 2 ∧ F.survivalFn x = 3 - x) ∧
      IsLocalOnesidedDirection F δ ∧
      (∀ x ∈ Icc (2 : ℝ) 3,
        directionCdfShift F δ x = (x - 2) ^ 2 * (3 - x) * (13 - 5 * x)) ∧
      ∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
        let μ_η := perturbedDensityMeasure F δ η
        IsProbabilityMeasure μ_η ∧
          IsMeanPreservingSpread F.μ μ_η ∧
          IsNontrivialComparison F.μ μ_η := by
  intro δ
  have ⟨_, _, hmin, hmax, _⟩ := hF
  have hS : F.interiorInterval = Ioo 2 3 := by
    ext x
    simp only [RegularValueDist.interiorInterval, hmin, hmax, mem_ofPred_eq, mem_Ioo]
    exact and_congr_right fun _ ↦ ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3)
  have hF_vals : ∀ x ∈ Ioo (2 : ℝ) 3,
      F.f x = 1 ∧ F.cdfFn x = x - 2 ∧ F.survivalFn x = 3 - x := by
    intro x hx
    have hf1 : F.f x = 1 := by rw [hF.f_eq hx]; norm_num
    have hcdf1 : F.cdfFn x = x - 2 := by rw [hF.cdfFn_eq ⟨hx.1.le, hx.2.le⟩]; ring
    have hsurv1 : F.survivalFn x = 3 - x := by
      change 1 - F.cdfFn x = 3 - x; rw [hcdf1]; ring
    exact ⟨hf1, hcdf1, hsurv1⟩
  let P : ℝ → ℝ := fun x ↦ (x - 2) ^ 3 * (3 - x) ^ 2
  let P1 : ℝ → ℝ := fun x ↦ (x - 2) ^ 2 * (3 - x) * (13 - 5 * x)
  let P2 : ℝ → ℝ := fun x ↦ 6 * (x - 2) - 24 * (x - 2) ^ 2 + 20 * (x - 2) ^ 3
  have hP_deriv : ∀ x : ℝ, HasDerivAt P (P1 x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - 2) ^ 3) (3 * (x - 2) ^ 2) x :=
      (((hasDerivAt_id x).sub_const 2).pow 3).congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun z : ℝ ↦ (3 - z) ^ 2) (-2 * (3 - x)) x :=
      (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).pow 2).congr_deriv
        (by dsimp; ring)
    exact (h1.mul h2).congr_deriv (by dsimp [P1]; ring)
  have hP1_deriv : ∀ x : ℝ, HasDerivAt P1 (P2 x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - 2) ^ 2) (2 * (x - 2)) x :=
      (((hasDerivAt_id x).sub_const 2).pow 2).congr_deriv (by dsimp; ring)
    have ha : HasDerivAt (fun z : ℝ ↦ 3 - z) (-1) x :=
      ((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hb : HasDerivAt (fun z : ℝ ↦ 13 - 5 * z) (-5) x :=
      ((hasDerivAt_const x (13 : ℝ)).sub ((hasDerivAt_id x).const_mul 5)).congr_deriv
        (by ring)
    exact ((h1.mul ha).mul hb).congr_deriv (by dsimp [P2]; ring)
  have hP2_bdd : ∀ x ∈ Icc (2 : ℝ) 3, |P2 x| ≤ 50 := by
    intro x hx
    have hu0 : 0 ≤ x - 2 := sub_nonneg.mpr hx.1
    have hu1 : x - 2 ≤ 1 := by linarith [hx.2]
    have hu2 : (x - 2) ^ 2 ≤ 1 := by
      calc (x - 2) ^ 2 = (x - 2) * (x - 2) := sq _
        _ ≤ 1 * 1 := mul_le_mul hu1 hu1 hu0 zero_le_one
        _ = 1 := one_mul 1
    have hu3 : (x - 2) ^ 3 ≤ 1 := by
      calc (x - 2) ^ 3 = (x - 2) ^ 2 * (x - 2) := pow_succ _ 2
        _ ≤ 1 * 1 := mul_le_mul hu2 hu1 hu0 zero_le_one
        _ = 1 := one_mul 1
    have hlo : -50 ≤ P2 x := by
      dsimp [P2]; linarith [pow_nonneg hu0 3]
    have hhi : P2 x ≤ 50 := by
      dsimp [P2]; linarith [sq_nonneg (x - 2)]
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hδ_cont : ContinuousOn δ F.interiorInterval := by
    rw [hS]
    have hc : ContinuousOn P2 (Ioo 2 3) := by fun_prop
    exact hc.congr fun x hx ↦ if_pos hx
  have hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ 50 * F.f x := by
    intro x hx
    rw [hS] at hx
    rw [(hF_vals x hx).1, mul_one]
    dsimp only [δ]; rw [if_pos hx]
    exact hP2_bdd x ⟨hx.1.le, hx.2.le⟩
  have hdir : IsLocalOnesidedDirection F δ := ⟨hδ_cont, 50, by norm_num, hδ_bdd⟩
  have hD_eq : ∀ x ∈ Icc (2 : ℝ) 3, directionCdfShift F δ x = P1 x := by
    intro x hx
    unfold directionCdfShift
    rw [hmin, intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ z in Ioo (2 : ℝ) x, δ z = ∫ z in Ioo (2 : ℝ) x, P2 z :=
      setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ if_pos ⟨hz.1, hz.2.trans_le hx.2⟩
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by fun_prop : Continuous P1).continuousOn
      (fun z _ ↦ (hP1_deriv z).hasDerivWithinAt)
      ((by fun_prop : Continuous P2).intervalIntegrable 2 x)
    have hP1_2 : P1 2 = 0 := by dsimp [P1]; norm_num
    linarith [hftc, hP1_2]
  have hδ_zero : ∫ x in F.interiorInterval, δ x = 0 := by
    rw [hS, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hc := hD_eq 3 ⟨by norm_num, le_rfl⟩
    unfold directionCdfShift at hc
    rw [hmin] at hc
    have hP1_3 : P1 3 = 0 := by dsimp [P1]; norm_num
    linarith
  -- Key convexity integral: `∀ φ, ConvexOn ℝ univ φ → 0 ≤ ∫ x in Ioo 2 3, φ x * δ x`
  have hφ_δ_nn : ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → 0 ≤ ∫ x in Ioo (2 : ℝ) 3, φ x * δ x := by
    intro φ hφ
    have hφ_cont : Continuous φ := hφ.locallyLipschitz.continuous
    let clamp : ℝ → ℝ := fun x ↦ max 2 (min 3 x)
    let M_ext : ℝ → ℝ := fun x ↦ P (clamp x)
    let D_ext : ℝ → ℝ := fun x ↦ P1 (clamp x)
    have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc (2 : ℝ) 3 := fun x ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hclamp_lip : ∀ a b : ℝ, |clamp a - clamp b| ≤ |a - b| := by
      intro a b
      have hmin_lip : |min 3 a - min 3 b| ≤ |a - b| := by
        rcases le_total 3 a with ha | ha <;> rcases le_total 3 b with hb | hb
        · simp [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
        · simp [min_eq_right ha, min_eq_right hb]
      dsimp only [clamp]
      rcases le_total 2 (min 3 a) with ha2 | ha2 <;> rcases le_total 2 (min 3 b) with hb2 | hb2
      · rwa [max_eq_right ha2, max_eq_right hb2]
      · rw [max_eq_right ha2, max_eq_left hb2, abs_of_nonneg (by linarith)]
        have h1 : min 3 a - 2 ≤ |min 3 a - min 3 b| :=
          (by linarith : min 3 a - 2 ≤ min 3 a - min 3 b).trans (le_abs_self _)
        exact h1.trans hmin_lip
      · rw [max_eq_left ha2, max_eq_right hb2, abs_of_nonpos (by linarith)]
        have h1 : -(2 - min 3 b) ≤ |min 3 a - min 3 b| :=
          (by linarith : -(2 - min 3 b) ≤ -(min 3 a - min 3 b)).trans (neg_le_abs _)
        exact h1.trans hmin_lip
      · simp [max_eq_left ha2, max_eq_left hb2]
    have hD_ext_lip : ∀ a b : ℝ, |D_ext a - D_ext b| ≤ 50 * |a - b| := by
      intro a b
      let ca := clamp a
      let cb := clamp b
      rcases le_total ca cb with hle | hge
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (by fun_prop : Continuous P1).continuousOn
          (fun z _ ↦ (hP1_deriv z).hasDerivWithinAt)
          ((by fun_prop : Continuous P2).intervalIntegrable ca cb)
        have hb1 : |P1 cb - P1 ca| ≤ 50 * (cb - ca) := by
          rw [← hftc, ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
          calc ∫ z in ca..cb, ‖P2 z‖
              ≤ ∫ _ in ca..cb, (50 : ℝ) :=
                intervalIntegral.integral_mono_on hle
                  ((by fun_prop : Continuous fun z ↦ ‖P2 z‖).intervalIntegrable ca cb)
                  intervalIntegrable_const fun z hz ↦ by
                    rw [Real.norm_eq_abs]
                    exact hP2_bdd z ⟨(hclamp_mem a).1.trans hz.1, hz.2.trans (hclamp_mem b).2⟩
            _ = 50 * (cb - ca) := by simp [mul_comm]
        rw [abs_sub_comm]
        exact hb1.trans (by
          have hl := hclamp_lip a b
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hl
          exact mul_le_mul_of_nonneg_left hl (by norm_num))
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (by fun_prop : Continuous P1).continuousOn
          (fun z _ ↦ (hP1_deriv z).hasDerivWithinAt)
          ((by fun_prop : Continuous P2).intervalIntegrable cb ca)
        have hb1 : |P1 ca - P1 cb| ≤ 50 * (ca - cb) := by
          rw [← hftc, ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_integral_norm hge).trans ?_
          calc ∫ z in cb..ca, ‖P2 z‖
              ≤ ∫ _ in cb..ca, (50 : ℝ) :=
                intervalIntegral.integral_mono_on hge
                  ((by fun_prop : Continuous fun z ↦ ‖P2 z‖).intervalIntegrable cb ca)
                  intervalIntegrable_const fun z hz ↦ by
                    rw [Real.norm_eq_abs]
                    exact hP2_bdd z ⟨(hclamp_mem b).1.trans hz.1, hz.2.trans (hclamp_mem a).2⟩
            _ = 50 * (ca - cb) := by simp [mul_comm]
        exact hb1.trans (by
          have hl := hclamp_lip a b
          rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hl
          exact mul_le_mul_of_nonneg_left hl (by norm_num))
    have hM_prim : ∀ x : ℝ, ∫ t in (2 : ℝ)..x, D_ext t = M_ext x := by
      intro x
      have hP20 : P 2 = 0 ∧ P 3 = 0 ∧ P1 2 = 0 ∧ P1 3 = 0 := by dsimp [P, P1]; norm_num
      rcases le_or_gt x 2 with hx2 | hx2
      · have hcl : clamp x = 2 := by
          dsimp [clamp]; rw [min_eq_right (by linarith), max_eq_left hx2]
        have hzero : ∫ t in (2 : ℝ)..x, D_ext t = ∫ _ in (2 : ℝ)..x, (0 : ℝ) := by
          refine intervalIntegral.integral_congr ?_
          rw [uIcc_of_ge hx2]
          intro t ht
          dsimp [D_ext, clamp]
          rw [min_eq_right (by linarith [ht.2]), max_eq_left ht.2, hP20.2.2.1]
        rw [hzero, intervalIntegral.integral_zero]
        dsimp [M_ext]; rw [hcl, hP20.1]
      · rcases le_or_gt x 3 with hx3 | hx3
        · have hcl : clamp x = x := by dsimp [clamp]; rw [min_eq_right hx3, max_eq_right hx2.le]
          have hcongr : ∫ t in (2 : ℝ)..x, D_ext t = ∫ t in (2 : ℝ)..x, P1 t := by
            refine intervalIntegral.integral_congr ?_
            rw [uIcc_of_le hx2.le]
            intro t ht
            dsimp [D_ext, clamp]
            rw [min_eq_right (ht.2.trans hx3), max_eq_right ht.1]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
            (by fun_prop : Continuous P).continuousOn
            (fun z _ ↦ (hP_deriv z).hasDerivWithinAt)
            ((by fun_prop : Continuous P1).intervalIntegrable 2 x)
          rw [hcongr, hftc]
          dsimp [M_ext]; rw [hcl, hP20.1, sub_zero]
        · have hcl : clamp x = 3 := by
            dsimp [clamp]; rw [min_eq_left hx3.le, max_eq_right (by norm_num)]
          have hD_cont_R : Continuous D_ext := by fun_prop
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hD_cont_R.intervalIntegrable 2 3) (hD_cont_R.intervalIntegrable 3 x)]
          have hi1 : ∫ t in (2 : ℝ)..3, D_ext t = 0 := by
            have hc : ∫ t in (2 : ℝ)..3, D_ext t = ∫ t in (2 : ℝ)..3, P1 t := by
              refine intervalIntegral.integral_congr ?_
              rw [uIcc_of_le (by norm_num)]
              intro t ht; dsimp [D_ext, clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
            have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
              (by fun_prop : Continuous P).continuousOn
              (fun z _ ↦ (hP_deriv z).hasDerivWithinAt)
              ((by fun_prop : Continuous P1).intervalIntegrable 2 3)
            rw [hc, hftc, hP20.2.1, hP20.1, sub_zero]
          have hi2 : ∫ t in (3 : ℝ)..x, D_ext t = 0 := by
            have hc : ∫ t in (3 : ℝ)..x, D_ext t = ∫ _ in (3 : ℝ)..x, (0 : ℝ) := by
              refine intervalIntegral.integral_congr ?_
              rw [uIcc_of_le hx3.le]
              intro t ht; dsimp [D_ext, clamp]
              rw [min_eq_left ht.1, max_eq_right (by norm_num), hP20.2.2.2]
            rw [hc, intervalIntegral.integral_zero]
          rw [hi1, hi2, add_zero]
          dsimp [M_ext]; rw [hcl, hP20.2.1]
    have hD_ext_cont : Continuous D_ext := by fun_prop
    have hM_deriv : ∀ x : ℝ, HasDerivAt M_ext (D_ext x) x := by
      intro x
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hD_ext_cont.intervalIntegrable 2 x)
        (hD_ext_cont.stronglyMeasurableAtFilter volume (𝓝 x))
        hD_ext_cont.continuousAt
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hM_prim y).symm)
    have hΔ₂_bdd : ∀ (y h : ℝ), 0 < h →
        |(M_ext (y + h) - 2 * M_ext y + M_ext (y - h)) / h ^ 2| ≤ 50 := by
      intro y h hh
      have hf1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by fun_prop : Continuous fun s ↦ M_ext (y + s)).continuousOn
        (fun s _ ↦ ((hM_deriv (y + s)).comp s ((hasDerivAt_id s).const_add y)).congr_deriv
          (by simp) |>.hasDerivWithinAt)
        ((by fun_prop : Continuous fun s ↦ D_ext (y + s)).intervalIntegrable 0 h)
      have hf2 := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by fun_prop : Continuous fun s ↦ M_ext (y - h + s)).continuousOn
        (fun s _ ↦ ((hM_deriv (y - h + s)).comp s
          ((hasDerivAt_id s).const_add (y - h))).congr_deriv (by simp) |>.hasDerivWithinAt)
        ((by fun_prop : Continuous fun s ↦ D_ext (y - h + s)).intervalIntegrable 0 h)
      have hsub := intervalIntegral.integral_sub (μ := volume)
        ((by fun_prop : Continuous fun s ↦ D_ext (y + s)).intervalIntegrable 0 h)
        ((by fun_prop : Continuous fun s ↦ D_ext (y - h + s)).intervalIntegrable 0 h)
      have heq : M_ext (y + h) - 2 * M_ext y + M_ext (y - h) =
          ∫ s in (0 : ℝ)..h, (D_ext (y + s) - D_ext (y - h + s)) := by
        simp only [add_zero, sub_add_cancel] at hf1 hf2
        linarith
      rw [abs_div, abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh), heq,
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hh.le).trans ?_
      calc ∫ s in (0 : ℝ)..h, ‖D_ext (y + s) - D_ext (y - h + s)‖
          ≤ ∫ _ in (0 : ℝ)..h, (50 * h) :=
            intervalIntegral.integral_mono_on hh.le
              ((by fun_prop : Continuous fun s ↦
                ‖D_ext (y + s) - D_ext (y - h + s)‖).intervalIntegrable 0 h)
              intervalIntegrable_const fun s _ ↦ by
                rw [Real.norm_eq_abs]
                refine (hD_ext_lip (y + s) (y - h + s)).trans ?_
                rw [show (y + s) - (y - h + s) = h by ring, abs_of_pos hh]
        _ = 50 * h ^ 2 := by simp [sq, mul_comm h]
    -- Translation identity & nonnegativity for `0 < h ≤ 1 / 4`
    have hM_out : ∀ z : ℝ, (z ≤ 2 ∨ 3 ≤ z) → M_ext z = 0 := by
      intro z hz
      rcases hz with hle2 | hge3
      · dsimp [M_ext, clamp, P]
        rw [min_eq_right (by linarith), max_eq_left hle2]; norm_num
      · dsimp [M_ext, clamp, P]
        rw [min_eq_left hge3, max_eq_right (by norm_num)]; norm_num
    have htrim : ∀ (g : ℝ → ℝ) (a b : ℝ), Continuous g → a ≤ 2 → 3 ≤ b →
        ∫ z in a..b, g z * M_ext z = ∫ z in (2 : ℝ)..3, g z * M_ext z := by
      intro g a b hg ha hb
      have hc : Continuous (fun z ↦ g z * M_ext z) := hg.mul (by fun_prop)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a 2)
          (hc.intervalIntegrable 2 b),
        ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 2 3)
          (hc.intervalIntegrable 3 b)]
      have hi1 : ∫ z in a..2, g z * M_ext z = 0 := by
        have h0 : ∫ z in a..2, g z * M_ext z = ∫ _ in a..2, (0 : ℝ) := by
          refine intervalIntegral.integral_congr ?_
          rw [uIcc_of_le ha]; intro z hz; dsimp only; rw [hM_out z (Or.inl hz.2), mul_zero]
        rw [h0, intervalIntegral.integral_zero]
      have hi2 : ∫ z in (3 : ℝ)..b, g z * M_ext z = 0 := by
        have h0 : ∫ z in (3 : ℝ)..b, g z * M_ext z = ∫ _ in (3 : ℝ)..b, (0 : ℝ) := by
          refine intervalIntegral.integral_congr ?_
          rw [uIcc_of_le hb]; intro z hz; dsimp only; rw [hM_out z (Or.inr hz.1), mul_zero]
        rw [h0, intervalIntegral.integral_zero]
      rw [hi1, hi2, zero_add, add_zero]
    have hΔ₂_int_nn : ∀ h : ℝ, 0 < h → h ≤ 1 / 4 →
        0 ≤ ∫ y in (1 : ℝ)..4, φ y * ((M_ext (y + h) - 2 * M_ext y + M_ext (y - h)) / h ^ 2) := by
      intro h hh hh_le
      have hc_p : Continuous (fun y ↦ φ y * M_ext (y + h)) := by fun_prop
      have hc_0 : Continuous (fun y ↦ φ y * M_ext y) := by fun_prop
      have hc_m : Continuous (fun y ↦ φ y * M_ext (y - h)) := by fun_prop
      have hsh_p : ∫ y in (1 : ℝ)..4, φ y * M_ext (y + h) =
          ∫ z in (2 : ℝ)..3, φ (z - h) * M_ext z := by
        have h1 := intervalIntegral.integral_comp_add_right (fun z ↦ φ (z - h) * M_ext z) h
          (a := 1) (b := 4)
        simp only [add_sub_cancel_right] at h1
        rw [h1]
        exact htrim (fun z ↦ φ (z - h)) (1 + h) (4 + h) (by fun_prop) (by linarith) (by linarith)
      have hsh_0 : ∫ y in (1 : ℝ)..4, φ y * M_ext y = ∫ z in (2 : ℝ)..3, φ z * M_ext z :=
        htrim φ 1 4 hφ_cont (by norm_num) (by norm_num)
      have hsh_m : ∫ y in (1 : ℝ)..4, φ y * M_ext (y - h) =
          ∫ z in (2 : ℝ)..3, φ (z + h) * M_ext z := by
        have h1 := intervalIntegral.integral_comp_sub_right (fun z ↦ φ (z + h) * M_ext z) h
          (a := 1) (b := 4)
        simp only [sub_add_cancel] at h1
        rw [h1]
        exact htrim (fun z ↦ φ (z + h)) (1 - h) (4 - h) (by fun_prop) (by linarith) (by linarith)
      have hlin1 : ∫ y in (1 : ℝ)..4,
          φ y * ((M_ext (y + h) - 2 * M_ext y + M_ext (y - h)) / h ^ 2) =
        ((∫ y in (1 : ℝ)..4, φ y * M_ext (y + h)) - 2 * (∫ y in (1 : ℝ)..4, φ y * M_ext y) +
          ∫ y in (1 : ℝ)..4, φ y * M_ext (y - h)) / h ^ 2 := by
        have hcongr : ∫ y in (1 : ℝ)..4,
            φ y * ((M_ext (y + h) - 2 * M_ext y + M_ext (y - h)) / h ^ 2) =
          ∫ y in (1 : ℝ)..4,
            (φ y * M_ext (y + h) - 2 * (φ y * M_ext y) + φ y * M_ext (y - h)) / h ^ 2 :=
          intervalIntegral.integral_congr fun y _ ↦ by ring
        have ha1 := intervalIntegral.integral_add (μ := volume)
          (f := fun y ↦ φ y * M_ext (y + h) - 2 * (φ y * M_ext y))
          (g := fun y ↦ φ y * M_ext (y - h))
          ((hc_p.sub (hc_0.const_mul 2)).intervalIntegrable 1 4) (hc_m.intervalIntegrable 1 4)
        have ha2 := intervalIntegral.integral_sub (μ := volume)
          (f := fun y ↦ φ y * M_ext (y + h)) (g := fun y ↦ 2 * (φ y * M_ext y))
          (hc_p.intervalIntegrable 1 4) ((hc_0.const_mul 2).intervalIntegrable 1 4)
        have ha3 := intervalIntegral.integral_const_mul (a := (1 : ℝ)) (b := 4) (μ := volume) 2
          (fun y ↦ φ y * M_ext y)
        rw [hcongr, intervalIntegral.integral_div, ha1, ha2, ha3]
      have hlin2 : ((∫ z in (2 : ℝ)..3, φ (z - h) * M_ext z) -
          2 * (∫ z in (2 : ℝ)..3, φ z * M_ext z) +
          ∫ z in (2 : ℝ)..3, φ (z + h) * M_ext z) / h ^ 2 =
        ∫ z in (2 : ℝ)..3, ((φ (z - h) + φ (z + h) - 2 * φ z) / h ^ 2) * M_ext z := by
        have hc1 : Continuous (fun z ↦ φ (z - h) * M_ext z) := by fun_prop
        have hc2 : Continuous (fun z ↦ φ z * M_ext z) := by fun_prop
        have hc3 : Continuous (fun z ↦ φ (z + h) * M_ext z) := by fun_prop
        symm
        have hcongr : ∫ z in (2 : ℝ)..3,
            ((φ (z - h) + φ (z + h) - 2 * φ z) / h ^ 2) * M_ext z =
          ∫ z in (2 : ℝ)..3,
            (φ (z - h) * M_ext z - 2 * (φ z * M_ext z) + φ (z + h) * M_ext z) / h ^ 2 :=
          intervalIntegral.integral_congr fun z _ ↦ by ring
        have hb1 := intervalIntegral.integral_add (μ := volume)
          (f := fun z ↦ φ (z - h) * M_ext z - 2 * (φ z * M_ext z))
          (g := fun z ↦ φ (z + h) * M_ext z)
          ((hc1.sub (hc2.const_mul 2)).intervalIntegrable 2 3) (hc3.intervalIntegrable 2 3)
        have hb2 := intervalIntegral.integral_sub (μ := volume)
          (f := fun z ↦ φ (z - h) * M_ext z) (g := fun z ↦ 2 * (φ z * M_ext z))
          (hc1.intervalIntegrable 2 3) ((hc2.const_mul 2).intervalIntegrable 2 3)
        have hb3 := intervalIntegral.integral_const_mul (a := (2 : ℝ)) (b := 3) (μ := volume) 2
          (fun z ↦ φ z * M_ext z)
        rw [hcongr, intervalIntegral.integral_div, hb1, hb2, hb3]
      rw [hlin1, hsh_p, hsh_0, hsh_m, hlin2]
      refine intervalIntegral.integral_nonneg (μ := volume) (by norm_num) fun z hz ↦ ?_
      have hmid := hφ.2 (mem_univ (z - h)) (mem_univ (z + h))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hmid
      rw [show (1 / 2 : ℝ) * (z - h) + (1 / 2 : ℝ) * (z + h) = z by ring] at hmid
      have hnum_nn : 0 ≤ φ (z - h) + φ (z + h) - 2 * φ z := by linarith
      have hM_nn : 0 ≤ M_ext z := by
        dsimp [M_ext, clamp, P]
        rw [min_eq_right hz.2, max_eq_right hz.1]
        exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hz.1) 3) (sq_nonneg _)
      exact mul_nonneg (div_nonneg hnum_nn (sq_nonneg h)) hM_nn
    -- Pass `h_n = 1 / (n + 4) → 0` via DCT on `Ioo 1 4`
    obtain ⟨y_max, _, hy_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 4)) hφ_cont.norm.continuousOn
    let C_φ := ‖φ y_max‖
    have hC_φ_nn : 0 ≤ C_φ := norm_nonneg _
    let h_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 4)
    have hh_pos : ∀ n : ℕ, 0 < h_seq n ∧ h_seq n ≤ 1 / 4 := by
      intro n
      have hd : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact ⟨div_pos zero_lt_one (by linarith),
        one_div_le_one_div_of_le (by norm_num) hd⟩
    have hh_lim : Tendsto h_seq atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr fun n ↦ by
        dsimp only [Function.comp_apply, h_seq, one_div]; congr 1; push_cast; ring
    let f_n : ℕ → ℝ → ℝ := fun n y ↦
      φ y * ((M_ext (y + h_seq n) - 2 * M_ext y + M_ext (y - h_seq n)) / (h_seq n) ^ 2)
    have hfin14 : volume (Ioo (1 : ℝ) 4) < ⊤ := by simp
    have hae_ne23 : ∀ᵐ y ∂volume.restrict (Ioo (1 : ℝ) 4), y ≠ 2 ∧ y ≠ 3 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have h2 : ∀ᵐ y : ℝ, y ≠ 2 := by simp [ae_iff]
      have h3 : ∀ᵐ y : ℝ, y ≠ 3 := by simp [ae_iff]
      filter_upwards [h2, h3] with y hy2 hy3 _ using ⟨hy2, hy3⟩
    have hdct := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo (1 : ℝ) 4))
      (f := fun y ↦ φ y * δ y) (fun _ ↦ 50 * C_φ)
      (fun n ↦ (by fun_prop : Continuous (f_n n)).aestronglyMeasurable)
      (integrableOn_const (hs := hfin14.ne))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hφ_le : ‖φ y‖ ≤ C_φ := hy_max ⟨hy.1.le, hy.2.le⟩
        dsimp only [f_n]
        rw [norm_mul, Real.norm_eq_abs (_ / _), mul_comm 50 C_φ]
        exact mul_le_mul hφ_le (hΔ₂_bdd y (h_seq n) (hh_pos n).1) (abs_nonneg _) hC_φ_nn)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne23] with y hy ⟨hy2, hy3⟩
        rcases lt_trichotomy y 2 with hlt2 | rfl | hgt2
        · have h0 : δ y = 0 := if_neg fun h ↦ not_lt_of_gt hlt2 h.1
          rw [h0, mul_zero]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hh_lim.eventually (gt_mem_nhds (sub_pos.mpr hlt2))] with n hn
          have hp := (hh_pos n).1
          dsimp only [f_n]
          rw [hM_out (y + h_seq n) (Or.inl (by linarith)),
            hM_out y (Or.inl hlt2.le), hM_out (y - h_seq n) (Or.inl (by linarith))]
          ring
        · exact absurd rfl hy2
        · rcases lt_trichotomy y 3 with hlt3 | rfl | hgt3
          · have hy_Ioo : y ∈ Ioo (2 : ℝ) 3 := ⟨hgt2, hlt3⟩
            have hδ_y : δ y = P2 y := if_pos hy_Ioo
            rw [hδ_y]
            have hpoly_lim : Tendsto
                (fun n : ℕ ↦ φ y * (P2 y + (-4 + 10 * (y - 2)) * (h_seq n) ^ 2))
                atTop (𝓝 (φ y * P2 y)) := by
              have hsq0 : Tendsto (fun n : ℕ ↦ (h_seq n) ^ 2) atTop (𝓝 0) := by
                simpa using hh_lim.pow 2
              have hlin0 : Tendsto (fun n : ℕ ↦ P2 y + (-4 + 10 * (y - 2)) * (h_seq n) ^ 2)
                  atTop (𝓝 (P2 y)) := by
                simpa using (tendsto_const_nhds (x := P2 y)).add
                  (hsq0.const_mul (-4 + 10 * (y - 2)))
              exact hlin0.const_mul (φ y)
            refine hpoly_lim.congr' ?_
            filter_upwards [hh_lim.eventually (gt_mem_nhds (sub_pos.mpr hgt2)),
              hh_lim.eventually (gt_mem_nhds (sub_pos.mpr hlt3))] with n hn1 hn2
            have hp := (hh_pos n).1
            have hm1 : M_ext (y + h_seq n) = P (y + h_seq n) := by
              dsimp [M_ext, clamp]
              rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            have hm0 : M_ext y = P y := by
              dsimp [M_ext, clamp]; rw [min_eq_right hlt3.le, max_eq_right hgt2.le]
            have hm2 : M_ext (y - h_seq n) = P (y - h_seq n) := by
              dsimp [M_ext, clamp]
              rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            dsimp only [f_n]
            rw [hm1, hm0, hm2]
            congr 1
            dsimp only [P, P2]
            field_simp [hp.ne']
            ring
          · exact absurd rfl hy3
          · have h0 : δ y = 0 := if_neg fun h ↦ not_lt_of_gt hgt3 h.2
            rw [h0, mul_zero]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hh_lim.eventually (gt_mem_nhds (sub_pos.mpr hgt3))] with n hn
            have hp := (hh_pos n).1
            dsimp only [f_n]
            rw [hM_out (y + h_seq n) (Or.inr (by linarith)),
              hM_out y (Or.inr hgt3.le), hM_out (y - h_seq n) (Or.inr (by linarith))]
            ring)
    have hlim_eq : ∫ y in Ioo (1 : ℝ) 4, φ y * δ y = ∫ y in Ioo (2 : ℝ) 3, φ y * δ y := by
      have hind : EqOn (fun y ↦ φ y * δ y) ((Ioo (2 : ℝ) 3).indicator (fun y ↦ φ y * δ y))
          (Ioo (1 : ℝ) 4) := by
        intro y _
        by_cases hy : y ∈ Ioo (2 : ℝ) 3
        · exact (indicator_of_mem hy (fun z ↦ φ z * δ z)).symm
        · rw [indicator_of_notMem hy]; dsimp only [δ]; rw [if_neg hy, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hind, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo (by norm_num) (by norm_num))]
    rw [hlim_eq] at hdct
    refine ge_of_tendsto hdct (Eventually.of_forall fun n ↦ ?_)
    have hnn := hΔ₂_int_nn (h_seq n) (hh_pos n).1 (hh_pos n).2
    rwa [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 4),
      integral_Ioc_eq_integral_Ioo] at hnn
  -- Assemble `hmps_pos` on `Ioo 0 (1 / 300)`
  refine ⟨hmin, hmax, hS, hF_vals, hdir, hD_eq, 1 / 300, by norm_num, fun η hη ↦ ?_⟩
  have hη_small : |η| < 1 / (4 * ((50 : ℝ) + 1)) := by
    rw [abs_of_pos hη.1]; linarith [hη.2]
  let G_η := mkPerturbedDist F δ hδ_cont (by norm_num : (0 : ℝ) ≤ 50) hδ_bdd hδ_zero η hη_small
  have hGη_μ : G_η.μ = perturbedDensityMeasure F δ η := rfl
  have hGη_S : G_η.interiorInterval = Ioo 2 3 := hS
  have hprob : IsProbabilityMeasure (perturbedDensityMeasure F δ η) := G_η.isProb
  -- Integrability of any continuous `φ` under `F.μ` and `G_η.μ`
  have hint_cont : ∀ (φ : ℝ → ℝ) (G₀ : RegularValueDist),
      Continuous φ → G₀.interiorInterval = Ioo 2 3 →
      (∀ x ∈ Ioo (2 : ℝ) 3, |G₀.f x| ≤ 2) → Integrable φ G₀.μ := by
    intro φ G₀ hφc hGS hfb
    obtain ⟨x_m, _, hx_m⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (2 : ℝ) ≤ 3)) hφc.norm.continuousOn
    have hfin : volume (Ioo (2 : ℝ) 3) < ⊤ := by simp
    have hprod_int : IntegrableOn (fun x ↦ G₀.f x * φ x) G₀.interiorInterval volume := by
      rw [hGS]
      have hG_fc : ContinuousOn G₀.f (Ioo 2 3) :=
        G₀.f_continuousOn.mono (by rw [← RegularValueDist.interiorInterval, hGS])
      refine (integrableOn_const (hs := hfin.ne) (C := 2 * ‖φ x_m‖)).mono'
        ((hG_fc.mul hφc.continuousOn).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, Real.norm_eq_abs (G₀.f x)]
      exact mul_le_mul (hfb x hx) (hx_m ⟨hx.1.le, hx.2.le⟩) (norm_nonneg _) zero_le_two
    have hmG := G₀.isOpen_interiorInterval.measurableSet
    have hfm : AEMeasurable (fun x ↦ ENNReal.ofReal (G₀.f x))
        (volume.restrict G₀.interiorInterval) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (G₀.f_continuousOn.aemeasurable hmG)
    have hφm : AEMeasurable (fun a ↦ ‖φ a‖ₑ) (volume.restrict G₀.interiorInterval) :=
      (continuous_enorm.comp hφc).measurable.aemeasurable
    refine ⟨hφc.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, G₀.μ_eq_withDensity, ← RegularValueDist.interiorInterval,
      lintegral_withDensity_eq_lintegral_mul₀ hfm hφm]
    have hcongr_e : ((fun x ↦ ENNReal.ofReal (G₀.f x)) * fun x ↦ ‖φ x‖ₑ) =ᵐ[volume.restrict
        G₀.interiorInterval] fun x ↦ ‖G₀.f x * φ x‖ₑ := by
      filter_upwards [ae_restrict_mem hmG] with x hx
      simp only [Pi.mul_apply, enorm_mul, Real.enorm_eq_ofReal (G₀.f_pos x hx.1 hx.2).le]
    rw [lintegral_congr_ae hcongr_e]
    exact hprod_int.hasFiniteIntegral
  have hmps : IsMeanPreservingSpread F.μ (perturbedDensityMeasure F δ η) := by
    intro φ hφ
    have hφc : Continuous φ := hφ.locallyLipschitz.continuous
    have hiF : Integrable φ F.μ := hint_cont φ F hφc hS fun x hx ↦ by
      rw [(hF_vals x hx).1, abs_one]; norm_num
    have hiG : Integrable φ G_η.μ := hint_cont φ G_η hφc hGη_S fun x hx ↦ by
      change |F.f x + η * δ x| ≤ 2
      have hb := hδ_bdd x (hS.symm ▸ hx)
      rw [(hF_vals x hx).1, mul_one] at hb
      rw [(hF_vals x hx).1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_pos hη.1]
      have hm := mul_le_mul_of_nonneg_left hb hη.1.le
      linarith [hη.2]
    rw [← hGη_μ, upperExpectation_eq_coe_integral_of_integrable φ F.μ hiF,
      upperExpectation_eq_coe_integral_of_integrable φ G_η.μ hiG, EReal.coe_le_coe_iff,
      F.integral_eq_integral_f, G_η.integral_eq_integral_f, hS, hGη_S]
    have hφf_int : IntegrableOn (fun x ↦ φ x * F.f x) (Ioo 2 3) volume := by
      obtain ⟨x_m, _, hx_m⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (by norm_num : (2 : ℝ) ≤ 3)) hφc.norm.continuousOn
      have hfin : volume (Ioo (2 : ℝ) 3) < ⊤ := by simp
      have hF_fc : ContinuousOn F.f (Ioo 2 3) :=
        F.f_continuousOn.mono (by rw [← RegularValueDist.interiorInterval, hS])
      refine (integrableOn_const (hs := hfin.ne) (C := ‖φ x_m‖)).mono'
        ((hφc.continuousOn.mul hF_fc).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, (hF_vals x hx).1, norm_one, mul_one]
      exact hx_m ⟨hx.1.le, hx.2.le⟩
    have hφδ_int : IntegrableOn (fun x ↦ φ x * δ x) (Ioo 2 3) volume := by
      obtain ⟨x_m, _, hx_m⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (by norm_num : (2 : ℝ) ≤ 3)) hφc.norm.continuousOn
      have hfin : volume (Ioo (2 : ℝ) 3) < ⊤ := by simp
      refine (integrableOn_const (hs := hfin.ne) (C := 50 * ‖φ x_m‖)).mono'
        ((hφc.continuousOn.mul (hδ_cont.mono hS.symm.subset)).aestronglyMeasurable
          measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hb := hδ_bdd x (hS.symm ▸ hx)
      rw [(hF_vals x hx).1, mul_one] at hb
      rw [norm_mul, Real.norm_eq_abs (δ x), mul_comm 50]
      exact mul_le_mul (hx_m ⟨hx.1.le, hx.2.le⟩) hb (abs_nonneg _) (norm_nonneg _)
    have hsplit : ∫ x in Ioo (2 : ℝ) 3, φ x * G_η.f x =
        (∫ x in Ioo (2 : ℝ) 3, φ x * F.f x) + η * ∫ x in Ioo (2 : ℝ) 3, φ x * δ x := by
      have hc : ∫ x in Ioo (2 : ℝ) 3, φ x * G_η.f x =
          ∫ x in Ioo (2 : ℝ) 3, (φ x * F.f x + η * (φ x * δ x)) :=
        setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
          change φ x * (F.f x + η * δ x) = _; ring
      rw [hc, integral_add hφf_int (hφδ_int.const_mul η), integral_const_mul]
    rw [hsplit]
    linarith [mul_nonneg hη.1.le (hφ_δ_nn φ hφ)]
  have hnt : IsNontrivialComparison F.μ (perturbedDensityMeasure F δ η) := by
    by_contra htriv
    unfold IsNontrivialComparison at htriv
    have hzero_vol : volume {u ∈ Ioo (0 : ℝ) 1 |
        quantile F.μ u ≠ quantile (perturbedDensityMeasure F δ η) u} = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp htriv)
    have hae_q : quantile F.μ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quantile G_η.μ := by
      rw [hGη_μ, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
      have hset : {u : ℝ | ¬(u ∈ Ioo (0 : ℝ) 1 →
          quantile F.μ u = quantile (perturbedDensityMeasure F δ η) u)} =
          {u ∈ Ioo (0 : ℝ) 1 |
            quantile F.μ u ≠ quantile (perturbedDensityMeasure F δ η) u} := by
        ext u; simp [and_assoc]
      rwa [hset]
    have hμ_eq : F.μ = G_η.μ :=
      (map_quantile_eq F.measure_compl_Ici_θMin).symm.trans
        ((Measure.map_congr hae_q).trans (map_quantile_eq G_η.measure_compl_Ici_θMin))
    have hx_supp_F : (5 / 2 : ℝ) ∈ F.supportInterval :=
      ⟨by rw [hmin]; norm_num, by rw [hmax]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
    have hx_supp_G : (5 / 2 : ℝ) ∈ G_η.supportInterval := hx_supp_F
    have hcdf_eq : F.cdfFn (5 / 2) = G_η.cdfFn (5 / 2) := by
      unfold RegularValueDist.cdfFn; rw [hμ_eq]
    have hG_cdf : G_η.cdfFn (5 / 2) = F.cdfFn (5 / 2) + η * directionCdfShift F δ (5 / 2) := by
      rw [G_η.cdfFn_eq_integral hx_supp_G, F.cdfFn_eq_integral hx_supp_F]
      change ∫ t in F.θMin..(5 / 2 : ℝ), (F.f t + η * δ t) = _
      have hf_iv : IntervalIntegrable F.f volume F.θMin (5 / 2) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx_supp_F.1).mpr
          (F.integrableOn_f.mono_set fun z hz ↦
            ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt (by
              rw [hmax]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))⟩)
      have hδ_iv : IntervalIntegrable δ volume F.θMin (5 / 2) := by
        rw [hmin]
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr ?_
        have hfin : volume (Ioo (2 : ℝ) (5 / 2)) < ⊤ := by simp
        refine (integrableOn_const (hs := hfin.ne) (C := 50)).mono'
          ((hδ_cont.mono (by
            rw [hS]; exact Ioo_subset_Ioo_right (by norm_num))).aestronglyMeasurable
            measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        have hz_i : z ∈ Ioo (2 : ℝ) 3 := ⟨hz.1, hz.2.trans (by norm_num)⟩
        rw [Real.norm_eq_abs]
        have hb := hδ_bdd z (hS.symm ▸ hz_i)
        rwa [(hF_vals z hz_i).1, mul_one] at hb
      rw [intervalIntegral.integral_add hf_iv (hδ_iv.const_mul η),
        intervalIntegral.integral_const_mul]
      rfl
    have hD_val : directionCdfShift F δ (5 / 2) = 1 / 16 := by
      rw [hD_eq (5 / 2) ⟨by norm_num, by norm_num⟩]
      dsimp [P1]; norm_num
    rw [hD_val, ← hcdf_eq] at hG_cdf
    linarith [hη.1]
  exact ⟨hprob, hmps, hnt⟩

/-- **Remark OD.3 (uniform-on-$[2, 3]$ polynomial witness)** (`\ref{rem:onesided-reverse}`, Less
information near symmetry; `online.tex`, Online Appendix OD). -/
theorem remOnesidedReverse_uniform23 (F : RegularValueDist) (hF : IsUniformDist F 2 3) :
    let δ : ℝ → ℝ := fun x ↦
      if x ∈ Ioo (2 : ℝ) 3 then 6 * (x - 2) - 24 * (x - 2) ^ 2 + 20 * (x - 2) ^ 3 else 0
    0 < F.θMin ∧
      IsLocalOnesidedDirection F δ ∧
      (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
        let μ_η := perturbedDensityMeasure F δ η
        IsProbabilityMeasure μ_η ∧
          IsMeanPreservingSpread F.μ μ_η ∧
          IsNontrivialComparison F.μ μ_η) ∧
      ∃ η₀ > 0, ∀ η ∈ Ioo (-η₀) 0,
        (∃ F_η : RegularValueDist,
          F_η.μ = perturbedDensityMeasure F δ η ∧
            F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧ HasComparableUpperTails F_η F) ∧
          ∀ (F_η : RegularValueDist) (G : EscalationTech),
            F_η.μ = perturbedDensityMeasure F δ η →
            HasComparableUpperTails F_η F ∧
              IsAsymWildTypeSelectedProfile G F_η F
                (asymSelectedPhysicalStrategy₁ G F_η F)
                (asymSelectedPhysicalStrategy₂ G F_η F) ∧
              (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F_η F c (s₁ c) (s₂ c)) →
                Tendsto (fun c ↦ perturbedStrategyPeaceProb G F_η.μ F.μ c (s₁ c) (s₂ c))
                  (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F_η F))) ∧
              peaceProb G F < asymPeaceProb G F_η F := by
  intro δ
  obtain ⟨hmin, hmax, hS, hF_vals, hdir, hD_eq, hmps_pos⟩ := uniform23_mps_witness hF
  have hθMin_pos : 0 < F.θMin := by rw [hmin]; norm_num
  obtain ⟨hD_atom_int, K, ηBar, F_can, hK, hηBar_pos, hηBar_leK, hδ_bdd, _, _, _, _,
    hD_min, hD_cont, hD_deriv, hD_bounds, hM_nn, hM_cont, _, hM_pos, hF_can,
    hF_can_zero_μ, _⟩ := localDirection_props F δ hdir hmps_pos
  have ⟨hδ_cont, _, _, _⟩ := hdir
  obtain ⟨d₂, _, _, hd₂_eq, hd₂_half_le⟩ := symmetric_twoSided_deriv_pos F δ hδ_cont hK
    hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hM_nn hM_cont hM_pos hF_can
  obtain ⟨hq0_eq, _, hq₁_left, _⟩ := asymPeaceProb_onesided_derivs F δ hδ_cont hK
    hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hD_atom_int hF_can hF_can_zero_μ
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  obtain ⟨_, _, _, _, hneut0⟩ := comparableUpperTails_transfer_and_neutrality
    hF_can_zero_μ.symm (hF_can 0 h0_mem).2.2.2.2.1
  -- 1. Formula `Real.exp (-plannedExposure F x) = Real.exp (x - 2) * (3 - x) ^ 3` on `Ioo 2 3`
  have hexp_β : ∀ x ∈ Ioo (2 : ℝ) 3,
      Real.exp (-plannedExposure F x) = Real.exp (x - 2) * (3 - x) ^ 3 := by
    intro x hx
    unfold plannedExposure RegularValueDist.hazardRate
    rw [hmin, intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Ioo (2 : ℝ) x, t * (F.f t / F.survivalFn t) =
        ∫ t in Ioo (2 : ℝ) x, (-1 + 3 / (3 - t)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_i : t ∈ Ioo (2 : ℝ) 3 := ⟨ht.1, ht.2.trans hx.2⟩
      rw [(hF_vals t ht_i).1, (hF_vals t ht_i).2.2]
      have h3t : 3 - t ≠ 0 := sub_ne_zero.mpr ht_i.2.ne'
      field_simp [h3t]; ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
    let B_u : ℝ → ℝ := fun t ↦ (2 - t) - 3 * Real.log (3 - t)
    have hBu_cont : ContinuousOn B_u (uIcc (2 : ℝ) x) := by
      rw [uIcc_of_le hx.1.le]
      exact (continuousOn_const.sub continuousOn_id).sub
        (continuousOn_const.mul (ContinuousOn.log (continuousOn_const.sub continuousOn_id)
          fun t ht ↦ (sub_pos.mpr (ht.2.trans_lt hx.2)).ne'))
    have hBu_deriv : ∀ t ∈ Ioo (min 2 x) (max 2 x),
        HasDerivWithinAt B_u (-1 + 3 / (3 - t)) (Ioi t) t := by
      intro t ht
      rw [min_eq_left hx.1.le, max_eq_right hx.1.le] at ht
      have h3t_pos : 0 < 3 - t := sub_pos.mpr (ht.2.trans hx.2)
      have hd1 : HasDerivAt (fun z : ℝ ↦ 2 - z) (-1) t :=
        ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun z : ℝ ↦ 3 * Real.log (3 - z)) (-3 / (3 - t)) t := by
        have hsub_d : HasDerivAt (fun z : ℝ ↦ 3 - z) (-1) t :=
          ((hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
        exact ((hsub_d.log h3t_pos.ne').const_mul 3).congr_deriv (by ring)
      exact ((hd1.sub hd2).congr_deriv (by ring)).hasDerivWithinAt
    have hBu_iv : IntervalIntegrable (fun t ↦ -1 + 3 / (3 - t)) volume 2 x := by
      refine (ContinuousOn.intervalIntegrable ?_)
      rw [uIcc_of_le hx.1.le]
      exact continuousOn_const.add (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ (sub_pos.mpr (ht.2.trans_lt hx.2)).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hBu_cont hBu_deriv hBu_iv
    have hBu2 : B_u 2 = 0 := by
      dsimp [B_u]; rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.log_one]; norm_num
    have hβ_val : -(∫ t in (2 : ℝ)..x, (-1 + 3 / (3 - t))) =
        (x - 2) + (3 : ℕ) * Real.log (3 - x) := by
      rw [hftc, hBu2, sub_zero]
      dsimp [B_u]; ring
    rw [hβ_val, Real.exp_add, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hx.2)]
  -- 2. Upper bound `d₂ / 2 < 1 / 160`
  have hd₂_lt : d₂ / 2 < 1 / 160 := by
    let M_fn : ℝ → ℝ := fun x ↦ ∫ y in F.θMin..x, directionCdfShift F δ y
    have hM_eq : ∀ x ∈ Ioo (2 : ℝ) 3, M_fn x = (x - 2) ^ 3 * (3 - x) ^ 2 := by
      intro x hx
      dsimp only [M_fn]
      rw [hmin]
      have hc : ∫ y in (2 : ℝ)..x, directionCdfShift F δ y =
          ∫ y in (2 : ℝ)..x, (y - 2) ^ 2 * (3 - y) * (13 - 5 * y) := by
        refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le hx.1.le]
        exact fun y hy ↦ hD_eq y ⟨hy.1, hy.2.trans hx.2.le⟩
      let P : ℝ → ℝ := fun z ↦ (z - 2) ^ 3 * (3 - z) ^ 2
      have hPd : ∀ z : ℝ, HasDerivAt P ((z - 2) ^ 2 * (3 - z) * (13 - 5 * z)) z := by
        intro z
        have h1 : HasDerivAt (fun u : ℝ ↦ (u - 2) ^ 3) (3 * (z - 2) ^ 2) z :=
          (((hasDerivAt_id z).sub_const 2).pow 3).congr_deriv (by dsimp; ring)
        have h2 : HasDerivAt (fun u : ℝ ↦ (3 - u) ^ 2) (-2 * (3 - z)) z :=
          (((hasDerivAt_const z (3 : ℝ)).sub (hasDerivAt_id z)).pow 2).congr_deriv
            (by dsimp; ring)
        exact (h1.mul h2).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by fun_prop : Continuous P).continuousOn
        (fun z _ ↦ (hPd z).hasDerivWithinAt)
        ((by fun_prop : Continuous fun z : ℝ ↦
          (z - 2) ^ 2 * (3 - z) * (13 - 5 * z)).intervalIntegrable 2 x)
      have hP2 : P 2 = 0 := by dsimp [P]; norm_num
      rw [hc, hftc, hP2, sub_zero]
    let Q_M : ℝ → ℝ := fun x ↦
      (x - 2) ^ 4 / 4 - (x - 2) ^ 5 + (5 / 3 : ℝ) * (x - 2) ^ 6 -
        (10 / 7 : ℝ) * (x - 2) ^ 7 + (5 / 8 : ℝ) * (x - 2) ^ 8 - (x - 2) ^ 9 / 9
    have hQM_deriv : ∀ x : ℝ, HasDerivAt Q_M ((x - 2) ^ 3 * (3 - x) ^ 5) x := by
      intro x
      have hd_pow : ∀ k : ℕ,
          HasDerivAt (fun z : ℝ ↦ (z - 2) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (x - 2) ^ k) x :=
        fun k ↦ (((hasDerivAt_id x).sub_const 2).pow (k + 1)).congr_deriv
          (by dsimp; push_cast; ring)
      have htot := ((((((hd_pow 3).div_const 4).sub (hd_pow 4)).add
        ((hd_pow 5).const_mul (5 / 3 : ℝ))).sub
        ((hd_pow 6).const_mul (10 / 7 : ℝ))).add
        ((hd_pow 7).const_mul (5 / 8 : ℝ))).sub ((hd_pow 8).div_const 9)
      refine htot.congr_deriv ?_
      dsimp; ring
    have hpoly_int : ∫ x in Ioo (2 : ℝ) 3, (x - 2) ^ 3 * (3 - x) ^ 5 = 1 / 504 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by fun_prop : Continuous Q_M).continuousOn
        (fun x _ ↦ (hQM_deriv x).hasDerivWithinAt)
        ((by fun_prop : Continuous fun x : ℝ ↦ (x - 2) ^ 3 * (3 - x) ^ 5).intervalIntegrable 2 3)
      rw [hftc]
      dsimp [Q_M]; norm_num
    have hint_lhs : IntegrableOn
        (fun x ↦ M_fn x * F.f x * Real.exp (-plannedExposure F x)) (Ioo 2 3) volume := by
      have hc : ContinuousOn (fun x ↦ Real.exp (x - 2) * ((x - 2) ^ 3 * (3 - x) ^ 5))
          (Icc 2 3) := by fun_prop
      exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun x hx ↦ by rw [hM_eq x hx, (hF_vals x hx).1, hexp_β x hx]; ring)
        measurableSet_Ioo
    have hint_rhs : IntegrableOn
        (fun x ↦ Real.exp 1 * ((x - 2) ^ 3 * (3 - x) ^ 5)) (Ioo 2 3) volume :=
      ((by fun_prop : ContinuousOn (fun x ↦ Real.exp 1 * ((x - 2) ^ 3 * (3 - x) ^ 5))
        (Icc 2 3)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hle_exp : ∫ x in F.interiorInterval, M_fn x * F.f x * Real.exp (-plannedExposure F x) ≤
        Real.exp 1 / 504 := by
      rw [hS]
      calc ∫ x in Ioo (2 : ℝ) 3, M_fn x * F.f x * Real.exp (-plannedExposure F x)
          ≤ ∫ x in Ioo (2 : ℝ) 3, Real.exp 1 * ((x - 2) ^ 3 * (3 - x) ^ 5) := by
            refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun x hx ↦ ?_
            rw [hM_eq x hx, (hF_vals x hx).1, hexp_β x hx, mul_one,
              show (x - 2) ^ 3 * (3 - x) ^ 2 * (Real.exp (x - 2) * (3 - x) ^ 3) =
                Real.exp (x - 2) * ((x - 2) ^ 3 * (3 - x) ^ 5) by ring]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by linarith [hx.2]))
              (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.1.le) 3)
                (pow_nonneg (sub_nonneg.mpr hx.2.le) 5))
        _ = Real.exp 1 * (1 / 504) := by rw [integral_const_mul, hpoly_int]
        _ = Real.exp 1 / 504 := by ring
    linarith [hd₂_half_le, hle_exp, Real.exp_one_lt_three]
  -- 3. Lower bound `peaceProb expTech F > 9 / 20`
  have hp_gt : 9 / 20 < peaceProb expTech F := by
    obtain ⟨_, _, hp_eq, _, _, _⟩ := peaceProb_and_tail_type_formulas F
    let Q_p : ℝ → ℝ := fun x ↦
      ((3 - x) ^ 4 + 4 * (3 - x) ^ 3 + 12 * (3 - x) ^ 2 + 24 * (3 - x) + 24) * Real.exp (x - 2)
    have hQp_deriv : ∀ x : ℝ, HasDerivAt Q_p ((3 - x) ^ 4 * Real.exp (x - 2)) x := by
      intro x
      have hv : ∀ k : ℕ,
          HasDerivAt (fun z : ℝ ↦ (3 - z) ^ (k + 1)) (-(((k + 1 : ℕ) : ℝ) * (3 - x) ^ k)) x :=
        fun k ↦ (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).pow (k + 1)).congr_deriv
          (by dsimp; push_cast; ring)
      have hv1 : HasDerivAt (fun z : ℝ ↦ 3 - z) (-1) x :=
        ((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hpoly_d := ((((hv 3).add ((hv 2).const_mul 4)).add
        ((hv 1).const_mul 12)).add (hv1.const_mul 24)).add (hasDerivAt_const x (24 : ℝ))
      have hexp_d : HasDerivAt (fun z : ℝ ↦ Real.exp (z - 2)) (Real.exp (x - 2)) x :=
        ((hasDerivAt_id x).sub_const 2).exp.congr_deriv (by dsimp; ring)
      refine (hpoly_d.mul hexp_d).congr_deriv ?_
      dsimp; ring
    have hint_p : ∫ x in F.interiorInterval,
        F.survivalFn x * F.f x * Real.exp (-plannedExposure F x) = 24 * Real.exp 1 - 65 := by
      rw [hS]
      have hc : ∫ x in Ioo (2 : ℝ) 3,
          F.survivalFn x * F.f x * Real.exp (-plannedExposure F x) =
        ∫ x in Ioo (2 : ℝ) 3, (3 - x) ^ 4 * Real.exp (x - 2) :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [(hF_vals x hx).2.2, (hF_vals x hx).1, hexp_β x hx]; ring
      rw [hc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by fun_prop : Continuous Q_p).continuousOn
        (fun x _ ↦ (hQp_deriv x).hasDerivWithinAt)
        ((by fun_prop : Continuous fun x ↦ (3 - x) ^ 4 * Real.exp (x - 2)).intervalIntegrable 2 3)
      rw [hftc]
      dsimp [Q_p]
      rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.exp_zero, show (3 : ℝ) - 2 = 1 by norm_num]
      ring_nf
    rw [hp_eq, hint_p]
    linarith [Real.exp_one_gt_d9]
  -- 4. Lower bound `|∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)| > 1 / 40`
  have hatom_int_gt :
      1 / 40 < |∫ x in F.interiorInterval, directionCdfShift F δ x / (x ^ 2 * F.survivalFn x)| := by
    let Q_a : ℝ → ℝ := fun x ↦ -(5 / 2 : ℝ) * x ^ 2 + 33 * x - 72 * Real.log x - 52 / x
    have hQa_cont : ContinuousOn Q_a (uIcc (2 : ℝ) 3) := by
      rw [uIcc_of_le (by norm_num)]
      exact ((((continuousOn_const.mul (continuousOn_id.pow 2)).add
        (continuousOn_const.mul continuousOn_id)).sub
        (continuousOn_const.mul (ContinuousOn.log continuousOn_id
          fun x hx ↦ (by linarith [hx.1] : (0 : ℝ) < x).ne'))).sub
        (continuousOn_const.div continuousOn_id
          fun x hx ↦ (by linarith [hx.1] : (0 : ℝ) < x).ne'))
    have hQa_deriv : ∀ x ∈ Ioo (min (2 : ℝ) 3) (max 2 3),
        HasDerivWithinAt Q_a (-5 * x + 33 - 72 / x + 52 / x ^ 2) (Ioi x) x := by
      intro x hx
      rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun z : ℝ ↦ -(5 / 2 : ℝ) * z ^ 2 + 33 * z) (-5 * x + 33) x := by
        have hp := (((hasDerivAt_pow 2 x).const_mul (-(5 / 2 : ℝ))).add
          ((hasDerivAt_id x).const_mul 33))
        exact hp.congr_deriv (by push_cast; ring)
      have hd2 : HasDerivAt (fun z : ℝ ↦ 72 * Real.log z) (72 / x) x := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx_pos.ne').const_mul 72
      have hd3 : HasDerivAt (fun z : ℝ ↦ 52 / z) (-52 / x ^ 2) x := by
        have hi := (hasDerivAt_inv hx_pos.ne').const_mul 52
        exact (hi.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)).congr_deriv
          (by ring)
      exact (((hd1.sub hd2).sub hd3).congr_deriv (by ring)).hasDerivWithinAt
    have hQa_iv : IntervalIntegrable (fun x ↦ -5 * x + 33 - 72 / x + 52 / x ^ 2) volume 2 3 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      exact ((((continuousOn_const.mul continuousOn_id).add continuousOn_const).sub
        (continuousOn_const.div continuousOn_id
          fun x hx ↦ (by linarith [hx.1] : (0 : ℝ) < x).ne')).add
        (continuousOn_const.div (continuousOn_id.pow 2)
          fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1] : (0 : ℝ) < x).ne'))
    have hint_val : ∫ x in F.interiorInterval,
        directionCdfShift F δ x / (x ^ 2 * F.survivalFn x) =
      175 / 6 - 72 * (Real.log 3 - Real.log 2) := by
      rw [hS]
      have hc : ∫ x in Ioo (2 : ℝ) 3, directionCdfShift F δ x / (x ^ 2 * F.survivalFn x) =
          ∫ x in Ioo (2 : ℝ) 3, (-5 * x + 33 - 72 / x + 52 / x ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hx_ne : x ≠ 0 := (by linarith [hx.1] : (0 : ℝ) < x).ne'
        have h3x_ne : 3 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
        rw [hD_eq x ⟨hx.1.le, hx.2.le⟩, (hF_vals x hx).2.2]
        field_simp [hx_ne, h3x_ne]; ring
      rw [hc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hQa_cont hQa_deriv hQa_iv
      rw [hftc]
      dsimp [Q_a]; ring
    rw [hint_val]
    have hlt_neg : 1 / 40 < -(175 / 6 - 72 * (Real.log 3 - Real.log 2)) := by
      linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
    exact hlt_neg.trans_le (neg_le_abs _)
  -- 5. Conclude `d₂ / 2 < atomTerm` and obtain uniform `η₀ > 0` across all `G : EscalationTech`
  let atomTerm :=
    if 0 < F.θMin then
      (F.θMin ^ 2 / 2) * peaceProb expTech F *
        |∫ x in F.interiorInterval, directionCdfShift F δ x / (x ^ 2 * F.survivalFn x)|
    else 0
  have hatom_gt : 1 / 160 < atomTerm := by
    dsimp only [atomTerm]
    rw [if_pos hθMin_pos, hmin]
    have hcoef : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
    rw [hcoef]
    have hp1 : (9 / 10 : ℝ) < 2 * peaceProb expTech F := by linarith
    have hp2 : (9 / 10 : ℝ) * (1 / 40) <
        (2 * peaceProb expTech F) *
          |∫ x in F.interiorInterval, directionCdfShift F δ x / (x ^ 2 * F.survivalFn x)| :=
      mul_lt_mul'' hp1 hatom_int_gt (by norm_num) (by norm_num)
    linarith
  have hneg_deriv : (∫ x in F.interiorInterval,
      directionCdfShift F δ x * (∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
        F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)) / F.survivalFn x) -
      atomTerm < 0 := by
    linarith [hd₂_eq, hd₂_lt, hatom_gt]
  let q₁ : ℝ → ℝ := fun η ↦ asymPeaceProb expTech (F_can η) F
  have h0_not_Iio : (0 : ℝ) ∉ Iio (0 : ℝ) := by simp
  have hslope_left := (hasDerivWithinAt_iff_tendsto_slope' h0_not_Iio).mp hq₁_left
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.mem_nhdsWithin_iff.mp
    (hslope_left.eventually (gt_mem_nhds hneg_deriv))
  let η₀ := min (ηBar / 2) δ_s
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hηBar_pos) hδ_s_pos
  refine ⟨hθMin_pos, hdir, hmps_pos, η₀, hη₀_pos, fun η hη ↦ ?_⟩
  have hη_Ioo : η ∈ Ioo (-ηBar) ηBar :=
    ⟨by linarith [hη.1, (min_le_left (ηBar / 2) δ_s).trans_lt (half_lt_self hηBar_pos)],
      hη.2.trans hηBar_pos⟩
  refine ⟨⟨F_can η, (hF_can η hη_Ioo).1, (hF_can η hη_Ioo).2.1, (hF_can η hη_Ioo).2.2.1,
    (hF_can η hη_Ioo).2.2.2.2.1⟩, fun F_η G hμ_η ↦ ?_⟩
  obtain ⟨_, _, htail_η, _, hneut_η⟩ := comparableUpperTails_transfer_and_neutrality
    (hμ_η.trans (hF_can η hη_Ioo).1.symm) (hF_can η hη_Ioo).2.2.2.2.1
  have hdist_η : η ∈ Metric.ball (0 : ℝ) δ_s ∩ Iio 0 := by
    refine ⟨?_, hη.2⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hη.2]
    have hle : η₀ ≤ δ_s := min_le_right _ _
    linarith [hη.1]
  have hsl : slope q₁ 0 η < 0 := hδ_s hdist_η
  rw [slope_def_field, sub_zero] at hsl
  have hdiff_pos : 0 < q₁ η - q₁ 0 := by
    have hm := mul_pos_of_neg_of_neg hsl hη.2
    rwa [div_mul_cancel₀ _ hη.2.ne] at hm
  have hp_GF : peaceProb G F = peaceProb expTech F :=
    (hneut0 G).2.2.2.trans (hneut0 expTech).2.2.2.symm
  refine ⟨htail_η, (hneut_η G).1, (hneut_η G).2.1, ?_⟩
  rw [(hneut_η G).2.2.1, hp_GF, ← hq0_eq]
  dsimp only [q₁] at hdiff_pos
  linarith

/-- **Theorem 3(i) (core `IsNontrivialComparison` form)** (`\ref{onesided}`, Local improvements and
reversals — part (i); `main.tex`, Section 2.3, proved in Appendix D). -/
theorem thmLocalOnesidedPartOne :
    ∀ (F : RegularValueDist) (δ : ℝ → ℝ),
      IsLocalOnesidedDirection F δ →
        (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
          let μ_η := perturbedDensityMeasure F δ η
          IsProbabilityMeasure μ_η ∧
            IsMeanPreservingSpread F.μ μ_η ∧
            IsNontrivialComparison F.μ μ_η) →
        ∃ ηBar > 0, ∀ η ∈ Ioo (0 : ℝ) ηBar,
          (∃ F_η : RegularValueDist,
            F_η.μ = perturbedDensityMeasure F δ η ∧
              F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧
              EqOn F_η.f (fun x ↦ F.f x + η * δ x) F.interiorInterval) ∧
            ∀ (F_η : RegularValueDist) (G : EscalationTech),
              F_η.μ = perturbedDensityMeasure F δ η →
              HasComparableUpperTails F_η F ∧
                IsAsymWildTypeSelectedProfile G F_η F
                  (asymSelectedPhysicalStrategy₁ G F_η F)
                  (asymSelectedPhysicalStrategy₂ G F_η F) ∧
                (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                  (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F_η F c (s₁ c) (s₂ c)) →
                  Tendsto (fun c ↦ perturbedStrategyPeaceProb G F_η.μ F.μ c (s₁ c) (s₂ c))
                    (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F_η F))) ∧
                peaceProb G F < asymPeaceProb G F_η F := by
  intro F δ hδ hmps_pos
  obtain ⟨hD_atom_int, K, ηBar, F_can, hK, hηBar_pos, hηBar_leK, hδ_bdd, _, _, _, _,
    hD_min, hD_cont, hD_deriv, hD_bounds, hM_nn, hM_cont, _, hM_pos, hF_can,
    hF_can_zero_μ, _⟩ := localDirection_props F δ hδ hmps_pos
  obtain ⟨hδ_cont, _, _, _⟩ := hδ
  obtain ⟨d₂, hd₂_pos, _, hd₂_eq, _⟩ := symmetric_twoSided_deriv_pos F δ hδ_cont hK
    hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hM_nn hM_cont hM_pos hF_can
  obtain ⟨hq0_eq, hq₁_right, _, _⟩ := asymPeaceProb_onesided_derivs F δ hδ_cont hK
    hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hD_atom_int hF_can hF_can_zero_μ
  have h0_mem : (0 : ℝ) ∈ Ioo (-ηBar) ηBar := ⟨neg_lt_zero.mpr hηBar_pos, hηBar_pos⟩
  obtain ⟨_, _, _, _, hneut0⟩ := comparableUpperTails_transfer_and_neutrality
    hF_can_zero_μ.symm (hF_can 0 h0_mem).2.2.2.2.1
  have hp_F_nn : 0 ≤ peaceProb expTech F := by
    obtain ⟨_, _, hp_eq, _, _, _⟩ := peaceProb_and_tail_type_formulas F
    rw [hp_eq]
    exact mul_nonneg zero_le_two (setIntegral_nonneg F.isOpen_interiorInterval.measurableSet
      fun x hx ↦ mul_nonneg (mul_nonneg (F.survivalFn_pos hx.2).le (F.f_pos x hx.1 hx.2).le)
        (Real.exp_pos _).le)
  let D := directionCdfShift F δ
  let atomTerm :=
    if 0 < F.θMin then
      (F.θMin ^ 2 / 2) * peaceProb expTech F *
        |∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)|
    else 0
  have hatom_nn : 0 ≤ atomTerm := by
    dsimp only [atomTerm]
    split_ifs with hθ
    · exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) hp_F_nn) (abs_nonneg _)
    · exact le_rfl
  have hd₁_pos : 0 < (∫ x in F.interiorInterval,
      D x * (∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
        F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)) / F.survivalFn x) + atomTerm := by
    linarith [hd₂_pos, hd₂_eq, hatom_nn]
  let q₁ : ℝ → ℝ := fun η ↦ asymPeaceProb expTech (F_can η) F
  have h0_not_Ioi : (0 : ℝ) ∉ Ioi (0 : ℝ) := by simp
  have hslope_right := (hasDerivWithinAt_iff_tendsto_slope' h0_not_Ioi).mp hq₁_right
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.mem_nhdsWithin_iff.mp
    (hslope_right.eventually (lt_mem_nhds hd₁_pos))
  let ηBar' := min ηBar δ_s
  refine ⟨ηBar', lt_min hηBar_pos hδ_s_pos, fun η hη ↦ ?_⟩
  have hη_Ioo : η ∈ Ioo (-ηBar) ηBar :=
    ⟨(neg_lt_zero.mpr hηBar_pos).trans hη.1, hη.2.trans_le (min_le_left _ _)⟩
  refine ⟨⟨F_can η, (hF_can η hη_Ioo).1, (hF_can η hη_Ioo).2.1, (hF_can η hη_Ioo).2.2.1,
    fun x _ ↦ congr_fun (hF_can η hη_Ioo).2.2.2.1 x⟩, fun F_η G hμ_η ↦ ?_⟩
  obtain ⟨_, _, htail_η, _, hneut_η⟩ := comparableUpperTails_transfer_and_neutrality
    (hμ_η.trans (hF_can η hη_Ioo).1.symm) (hF_can η hη_Ioo).2.2.2.2.1
  have hdist_η : η ∈ Metric.ball (0 : ℝ) δ_s ∩ Ioi 0 := by
    refine ⟨?_, hη.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]
    exact hη.2.trans_le (min_le_right _ _)
  have hsl : 0 < slope q₁ 0 η := hδ_s hdist_η
  rw [slope_def_field, sub_zero] at hsl
  have hdiff_pos : 0 < q₁ η - q₁ 0 := by
    have hm := mul_pos hsl hη.1
    rwa [div_mul_cancel₀ _ hη.1.ne'] at hm
  have hp_GF : peaceProb G F = peaceProb expTech F :=
    (hneut0 G).2.2.2.trans (hneut0 expTech).2.2.2.symm
  refine ⟨htail_η, (hneut_η G).1, (hneut_η G).2.1, ?_⟩
  rw [(hneut_η G).2.2.1, hp_GF, ← hq0_eq]
  dsimp only [q₁] at hdiff_pos
  linarith

end

end Escalation
