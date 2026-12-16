/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.SymmetricPeace
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Information Accuracy and Equilibrium Welfare

Proves (`main.tex`, Section 2.3 & Appendix B):
* **Theorem 1(ii)** (`thmInformationWelfare`, `\ref{thm:info}` / `\ref{welfare}`).
-/

namespace Escalation

open MeasureTheory Set

section WelfareHelpers

open Filter
open scoped Topology Interval ENNReal

private noncomputable def welfareUnitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure welfareUnitMeasure :=
  ⟨by rw [welfareUnitMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private noncomputable def tailInt (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in u..1, g v

private noncomputable def allocFunctional (ν : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, quantileSurvival ν u * tailInt ν u

private noncomputable def νPath (ν₀ ν₁ : ℝ → ℝ) (ξ v : ℝ) : ℝ :=
  (1 - ξ) * ν₀ v + ξ * ν₁ v

private theorem ae_ne_one : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (1 : ℝ) :=
  ae_iff.mpr (by simp)

private theorem intervalIntegrable_of_continuousOn_Ioo_bdd {g : ℝ → ℝ} {a b : ℝ} (B : ℝ)
    (hab : a ≤ b) (hg_cont : ContinuousOn g (Ioo a b))
    (hg_bdd : ∀ u ∈ Ioo a b, ‖g u‖ ≤ B) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound (hg_cont.aestronglyMeasurable measurableSet_Ioo) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact hg_bdd u hu

private theorem intervalIntegrable_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 1) volume) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable g volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hg.mono_set (Ioo_subset_Ioo ha.1 hb.2))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (hg.mono_set (Ioo_subset_Ioo hb.1 ha.2))).symm

private theorem intervalIntegrable_div_one_sub {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ico 0 1)) {a b : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun v ↦ g v / (1 - v)) volume a b := by
  have hsub_Ico : uIcc a b ⊆ Ico 0 1 := by
    intro v hv
    rw [mem_uIcc] at hv
    rcases hv with h | h
    · exact ⟨ha.1.trans h.1, h.2.trans_lt hb.2⟩
    · exact ⟨hb.1.trans h.1, h.2.trans_lt ha.2⟩
  refine ((hg.mono hsub_Ico).div
    (continuousOn_const.sub continuousOn_id) ?_).intervalIntegrable
  intro v hv
  exact sub_ne_zero.mpr (hsub_Ico hv).2.ne'

private theorem continuousOn_quantileExposure_of_cont {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ico 0 1)) :
    ContinuousOn (quantileExposure g) (Ico 0 1) := by
  intro u hu
  set u₁ := (u + 1) / 2 with hu₁_def
  have hu_lt : u < u₁ := by linarith [hu.2, hu₁_def]
  have hu₁ : u₁ ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [hu.1, hu.2, hu₁_def], by linarith [hu.2, hu₁_def]⟩
  have hcont_u₁ : ContinuousOn (quantileExposure g) (uIcc 0 u₁) :=
    intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_div_one_sub hg ⟨le_rfl, zero_lt_one⟩ hu₁) left_mem_uIcc
  rw [uIcc_of_le hu₁.1] at hcont_u₁
  refine (hcont_u₁ u ⟨hu.1, hu_lt.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio u₁, isOpen_Iio, hu_lt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩

private theorem monotoneOn_quantileExposure_of_nonneg {ν : ℝ → ℝ}
    (hν_cont : ContinuousOn ν (Ico 0 1)) (hν_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν u) :
    MonotoneOn (quantileExposure ν) (Ico 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  have hint₁ := intervalIntegrable_div_one_sub hν_cont ⟨le_rfl, zero_lt_one⟩ hu₁
  have hint₂ := intervalIntegrable_div_one_sub hν_cont hu₁ hu₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  have hnn : 0 ≤ ∫ v in u₁..u₂, ν v / (1 - v) := by
    refine intervalIntegral.integral_nonneg hle fun v hv ↦ ?_
    exact div_nonneg (hν_nonneg v ⟨hu₁.1.trans hv.1, hv.2.trans_lt hu₂.2⟩)
      (sub_nonneg.mpr (hv.2.trans hu₂.2.le))
  change quantileExposure ν u₁ ≤ quantileExposure ν u₂
  unfold quantileExposure
  linarith

private theorem quantileExposure_nonneg_of_nonneg {ν : ℝ → ℝ}
    (hν_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν u) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 ≤ quantileExposure ν u := by
  refine intervalIntegral.integral_nonneg hu.1 fun v hv ↦ ?_
  exact div_nonneg (hν_nonneg v ⟨hv.1, hv.2.trans_lt hu.2⟩)
    (sub_nonneg.mpr (hv.2.trans hu.2.le))

private theorem quantileSurvival_pos (ν : ℝ → ℝ) (u : ℝ) :
    0 < quantileSurvival ν u :=
  Real.exp_pos _

private theorem quantileSurvival_le_one_of_nonneg {ν : ℝ → ℝ}
    (hν_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν u) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    quantileSurvival ν u ≤ 1 := by
  rw [quantileSurvival, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact quantileExposure_nonneg_of_nonneg hν_nonneg hu

private theorem continuousOn_quantileSurvival_of_cont {ν : ℝ → ℝ}
    (hν_cont : ContinuousOn ν (Ico 0 1)) :
    ContinuousOn (quantileSurvival ν) (Ico 0 1) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_quantileExposure_of_cont hν_cont).neg

private theorem antitoneOn_quantileSurvival_of_nonneg {ν : ℝ → ℝ}
    (hν_cont : ContinuousOn ν (Ico 0 1)) (hν_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν u) :
    AntitoneOn (quantileSurvival ν) (Ico 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  rw [quantileSurvival, quantileSurvival, Real.exp_le_exp, neg_le_neg_iff]
  exact monotoneOn_quantileExposure_of_nonneg hν_cont hν_nonneg hu₁ hu₂ hle

private theorem continuousOn_tailInt_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 1) volume) :
    ContinuousOn (tailInt g) (Icc 0 1) := by
  have heq : EqOn (tailInt g) (fun u ↦ (∫ v in (0 : ℝ)..1, g v) - ∫ v in (0 : ℝ)..u, g v)
      (Icc 0 1) := by
    intro u hu
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn hg ⟨le_rfl, zero_le_one⟩ hu)
      (intervalIntegrable_of_integrableOn hg hu ⟨zero_le_one, le_rfl⟩)
    dsimp [tailInt]
    linarith
  refine ContinuousOn.congr ?_ heq
  have hprim : ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..u, g v) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_of_integrableOn hg ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
      left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hprim
  exact continuousOn_const.sub hprim

private theorem tailInt_nonneg_of_nonneg {ν : ℝ → ℝ}
    (hν_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν u) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ tailInt ν u := by
  rw [tailInt, intervalIntegral.integral_of_le hu.2, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun v hv ↦ hν_nonneg v ⟨hu.1.trans hv.1.le, hv.2⟩

private theorem antitoneOn_tailInt_of_nonneg {ν : ℝ → ℝ}
    (hν_int : IntegrableOn ν (Ioo 0 1) volume) (hν_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν u) :
    AntitoneOn (tailInt ν) (Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn hν_int hu₁ hu₂)
    (intervalIntegrable_of_integrableOn hν_int hu₂ ⟨zero_le_one, le_rfl⟩)
  have hnn : 0 ≤ ∫ v in u₁..u₂, ν v := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun v hv ↦
      hν_nonneg v ⟨hu₁.1.trans hv.1.le, hv.2.trans_le hu₂.2⟩
  change tailInt ν u₂ ≤ tailInt ν u₁
  unfold tailInt
  linarith

private theorem tailInt_le_integral_of_nonneg {ν : ℝ → ℝ}
    (hν_int : IntegrableOn ν (Ioo 0 1) volume) (hν_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν u)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    tailInt ν u ≤ ∫ v in (0 : ℝ)..1, ν v :=
  antitoneOn_tailInt_of_nonneg hν_int hν_nonneg ⟨le_rfl, zero_le_one⟩ hu hu.1

private theorem cumul_abs_le_integral_norm {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo 0 1) volume) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |∫ v in (0 : ℝ)..u, g v| ≤ ∫ v in (0 : ℝ)..1, ‖g v‖ := by
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) hu.1
  rw [Real.norm_eq_abs] at hn
  refine hn.trans ?_
  rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_set hg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun v hv ↦ ⟨hv.1, hv.2.trans_le hu.2⟩)

private theorem quantileSurvival_le_rpow_of_ge_half {ν : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hν_cont : ContinuousOn ν (Ico 0 1))
    (hν_nn : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ ν v)
    (hν_ge : ∀ v ∈ Ico (1 / 2 : ℝ) 1, c₀ ≤ ν v) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    quantileSurvival ν u ≤ 2 ^ c₀ * (1 - u) ^ c₀ := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  rw [← Real.mul_rpow zero_le_two h1u.le]
  rcases lt_or_ge u (1 / 2) with hlt | hge
  · exact (quantileSurvival_le_one_of_nonneg hν_nn hu).trans
      (Real.one_le_rpow (by linarith) hc₀.le)
  · have hhalf : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
    have hint1 := intervalIntegrable_div_one_sub hν_cont ⟨le_rfl, zero_lt_one⟩ hhalf
    have hint2 := intervalIntegrable_div_one_sub hν_cont hhalf hu
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hnn1 : 0 ≤ ∫ v in (0 : ℝ)..(1 / 2), ν v / (1 - v) :=
      quantileExposure_nonneg_of_nonneg hν_nn hhalf
    have hconst_int : ∫ v in (1 / 2 : ℝ)..u, c₀ / (1 - v) =
        c₀ * (-Real.log 2 - Real.log (1 - u)) := by
      have hd : ∀ v ∈ uIcc (1 / 2 : ℝ) u,
          HasDerivAt (fun w ↦ -c₀ * Real.log (1 - w)) (c₀ / (1 - v)) v := by
        intro v hv
        rw [uIcc_of_le hge] at hv
        have hv1 : 0 < 1 - v := by linarith [hv.2, hu.2]
        have h1 : HasDerivAt (fun w ↦ 1 - w) (-1) v := (hasDerivAt_id' v).const_sub 1
        have h2 := (h1.log hv1.ne').const_mul (-c₀)
        exact h2.congr_deriv (by ring)
      have hc : ContinuousOn (fun v ↦ c₀ / (1 - v)) (uIcc (1 / 2 : ℝ) u) := by
        rw [uIcc_of_le hge]
        exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun v hv ↦ (by linarith [hv.2, hu.2] : (0 : ℝ) < 1 - v).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
        show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
      ring
    have hge2 : c₀ * (-Real.log 2 - Real.log (1 - u)) ≤
        ∫ v in (1 / 2 : ℝ)..u, ν v / (1 - v) := by
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on hge ?_ hint2 fun v hv ↦ ?_
      · refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun v hv ↦ ?_).intervalIntegrable_of_Icc hge
        exact (by linarith [hv.2, hu.2] : (0 : ℝ) < 1 - v).ne'
      · exact div_le_div_of_nonneg_right (hν_ge v ⟨hv.1, hv.2.trans_lt hu.2⟩)
          (by linarith [hv.2, hu.2])
    have hZ_ge : -Real.log (2 * (1 - u)) * c₀ ≤ quantileExposure ν u := by
      rw [Real.log_mul two_ne_zero h1u.ne']
      unfold quantileExposure
      linarith
    rw [quantileSurvival, Real.rpow_def_of_pos (mul_pos zero_lt_two h1u), Real.exp_le_exp]
    linarith

private theorem integral_one_sub_rpow_tail {v c₀ : ℝ} (_hv : v ∈ Ico (0 : ℝ) 1) (hc₀ : 0 < c₀) :
    ∫ u in v..(1 : ℝ), (1 - u) ^ c₀ = (1 - v) ^ (1 + c₀) / (1 + c₀) := by
  have hc1 : (1 : ℝ) + c₀ ≠ 0 := by linarith
  have hd : ∀ u ∈ uIcc v (1 : ℝ),
      HasDerivAt (fun w ↦ -(1 - w) ^ (1 + c₀) / (1 + c₀)) ((1 - u) ^ c₀) u := by
    intro u _
    have h1 : HasDerivAt (fun w ↦ 1 - w) (-1) u := (hasDerivAt_id' u).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (1 + c₀)) ((1 + c₀) * (1 - u) ^ (1 + c₀ - 1)) (1 - u) :=
      Real.hasDerivAt_rpow_const (Or.inr (by linarith))
    have h3 := (h2.comp u h1).neg.div_const (1 + c₀)
    refine h3.congr_deriv ?_
    rw [show (1 : ℝ) + c₀ - 1 = c₀ by ring]
    field_simp [hc1]
  have hcont : Continuous (fun u : ℝ ↦ (1 - u) ^ c₀) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hc₀.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable v 1),
    sub_self, Real.zero_rpow hc1]
  ring

private theorem rpow_one_add_div_le_self {x c₀ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hc₀ : 0 < c₀) :
    x ^ (1 + c₀) / (1 + c₀) ≤ x := by
  have hpow : x ^ (1 + c₀) ≤ x := by
    rw [Real.rpow_add hx0 1 c₀, Real.rpow_one]
    exact mul_le_of_le_one_right hx0.le (Real.rpow_le_one hx0.le hx1 hc₀.le)
  exact (div_le_self (Real.rpow_nonneg hx0.le _) (by linarith)).trans hpow

private theorem integrableOn_rpow_mul_quantileExposure {g : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hg_cont : ContinuousOn g (Ico 0 1))
    (hg_nn : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Ioo 0 1) volume) :
    IntegrableOn (fun u ↦ (1 - u) ^ c₀ * quantileExposure g u) (Ioo 0 1) volume := by
  have hc_prod : ContinuousOn (fun u ↦ (1 - u) ^ c₀ * quantileExposure g u) (Ioo 0 1) :=
    (((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hc₀.le).mono
      Ioo_subset_Ico_self).mul
      ((continuousOn_quantileExposure_of_cont hg_cont).mono Ioo_subset_Ico_self)
  refine ⟨hc_prod.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  let cG : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise g (fun _ ↦ 0)
  have hcG_meas : Measurable cG :=
    hg_cont.measurable_piecewise continuousOn_const measurableSet_Ico
  let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p ↦ ENNReal.ofReal ((1 - p.1) ^ c₀ * (cG p.2 / (1 - p.2))))
  have hK_meas : Measurable K := by
    refine (ENNReal.measurable_ofReal.comp ?_).indicator
      (measurableSet_lt measurable_snd measurable_fst)
    exact ((continuous_const.sub continuous_fst).rpow_const fun _ ↦ Or.inr hc₀.le).measurable.mul
      ((hcG_meas.comp measurable_snd).div (measurable_const.sub measurable_snd))
  have hslice_u : ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖(1 - u) ^ c₀ * quantileExposure g u‖ₑ = ∫⁻ v, K (u, v) ∂welfareUnitMeasure := by
    intro u hu
    have h1u_pow : 0 ≤ (1 - u) ^ c₀ := Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) c₀
    have hnn_prod := mul_nonneg h1u_pow (quantileExposure_nonneg_of_nonneg hg_nn ⟨hu.1.le, hu.2⟩)
    have hint_u : IntegrableOn (fun v ↦ g v / (1 - v)) (Ioo 0 u) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mp
        (intervalIntegrable_div_one_sub hg_cont ⟨le_rfl, zero_lt_one⟩ ⟨hu.1.le, hu.2⟩)
    have hnn_int : 0 ≤ᵐ[volume.restrict (Ioo 0 u)]
        fun v ↦ (1 - u) ^ c₀ * (g v / (1 - v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact mul_nonneg h1u_pow
        (div_nonneg (hg_nn v ⟨hv.1.le, hv.2.trans hu.2⟩) (by linarith [hv.2, hu.2]))
    rw [Real.enorm_eq_ofReal hnn_prod, quantileExposure,
      intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hint_u.const_mul ((1 - u) ^ c₀)) hnn_int]
    have hsub : Iio u ∩ Ioo (0 : ℝ) 1 = Ioo 0 u := by
      ext v; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    have hcongr : ∀ v ∈ Ioo (0 : ℝ) 1, K (u, v) =
        (Iio u).indicator (fun v ↦ ENNReal.ofReal ((1 - u) ^ c₀ * (g v / (1 - v)))) v := by
      intro v hv
      have hgv : cG v = g v := piecewise_eq_of_mem _ _ _ ⟨hv.1.le, hv.2⟩
      by_cases hvu : v < u <;> simp [K, hvu, hgv]
    rw [welfareUnitMeasure, setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hsub]
  have hae_u : (fun u ↦ ‖(1 - u) ^ c₀ * quantileExposure g u‖ₑ) =ᵐ[welfareUnitMeasure]
      fun u ↦ ∫⁻ v, K (u, v) ∂welfareUnitMeasure := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hslice_u u hu
  change (∫⁻ u, ‖(1 - u) ^ c₀ * quantileExposure g u‖ₑ ∂welfareUnitMeasure) < ⊤
  rw [lintegral_congr_ae hae_u, ← lintegral_prod _ hK_meas.aemeasurable,
    lintegral_prod_symm _ hK_meas.aemeasurable]
  have hslice_v : (fun v ↦ ∫⁻ u, K (u, v) ∂welfareUnitMeasure) ≤ᵐ[welfareUnitMeasure]
      fun v ↦ ‖g v‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have hgv : cG v = g v := piecewise_eq_of_mem _ _ _ hv_Ico
    have hgv_nn : 0 ≤ g v := hg_nn v hv_Ico
    have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1, K (u, v) =
        (Ioi v).indicator (fun u ↦ ENNReal.ofReal ((g v / (1 - v)) * (1 - u) ^ c₀)) u := by
      intro u _
      by_cases hvu : v < u
      · simp only [K, mem_ofPred_eq, hvu, indicator_of_mem, mem_Ioi.mpr hvu, hgv]
        rw [mul_comm]
      · simp [K, hvu]
    have hsub : Ioi v ∩ Ioo (0 : ℝ) 1 = Ioo v 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hv.1.trans h.1, h.2⟩⟩
    have hpow_int : IntegrableOn (fun u ↦ (1 - u) ^ c₀) (Ioo v 1) volume :=
      (((continuous_const.sub continuous_id).rpow_const fun _ ↦
        Or.inr hc₀.le).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hnn_pow : 0 ≤ᵐ[volume.restrict (Ioo v 1)]
        fun u ↦ (g v / (1 - v)) * (1 - u) ^ c₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (div_nonneg hgv_nn h1v.le)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) c₀)
    rw [welfareUnitMeasure, setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hsub,
      ← ofReal_integral_eq_lintegral_ofReal (hpow_int.const_mul _) hnn_pow,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv.2.le, integral_one_sub_rpow_tail hv_Ico hc₀]
    rw [Real.enorm_eq_ofReal hgv_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (g v / (1 - v)) * ((1 - v) ^ (1 + c₀) / (1 + c₀))
      _ ≤ (g v / (1 - v)) * (1 - v) :=
        mul_le_mul_of_nonneg_left
          (rpow_one_add_div_le_self h1v (by linarith [hv.1]) hc₀) (div_nonneg hgv_nn h1v.le)
      _ = g v := div_mul_cancel₀ _ h1v.ne'
  exact lt_of_le_of_lt (lintegral_mono_ae hslice_v) hg_int.2

private theorem quantileExposure_νPath {ν₀ ν₁ : ℝ → ℝ}
    (hν₀ : ContinuousOn ν₀ (Ico 0 1)) (hν₁ : ContinuousOn ν₁ (Ico 0 1))
    (ξ : ℝ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    quantileExposure (νPath ν₀ ν₁ ξ) u =
      quantileExposure ν₀ u + ξ * quantileExposure (fun v ↦ ν₁ v - ν₀ v) u := by
  have hΔ : ContinuousOn (fun v ↦ ν₁ v - ν₀ v) (Ico 0 1) := hν₁.sub hν₀
  have hint₀ := intervalIntegrable_div_one_sub hν₀ ⟨le_rfl, zero_lt_one⟩ hu
  have hintΔ := intervalIntegrable_div_one_sub hΔ ⟨le_rfl, zero_lt_one⟩ hu
  have hcongr : ∀ v, νPath ν₀ ν₁ ξ v / (1 - v) =
      ν₀ v / (1 - v) + ξ * ((ν₁ v - ν₀ v) / (1 - v)) := by
    intro v; unfold νPath; ring
  unfold quantileExposure
  simp_rw [hcongr]
  rw [intervalIntegral.integral_add hint₀ (hintΔ.const_mul ξ),
    intervalIntegral.integral_const_mul]

private theorem tailInt_νPath {ν₀ ν₁ : ℝ → ℝ}
    (hν₀ : IntegrableOn ν₀ (Ioo 0 1) volume) (hν₁ : IntegrableOn ν₁ (Ioo 0 1) volume)
    (hmean : ∫ v in (0 : ℝ)..1, (ν₁ v - ν₀ v) = 0)
    (ξ : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    tailInt (νPath ν₀ ν₁ ξ) u =
      tailInt ν₀ u - ξ * ∫ v in (0 : ℝ)..u, (ν₁ v - ν₀ v) := by
  have hΔ : IntegrableOn (fun v ↦ ν₁ v - ν₀ v) (Ioo 0 1) volume := hν₁.sub hν₀
  have hint₀ := intervalIntegrable_of_integrableOn hν₀ hu ⟨zero_le_one, le_rfl⟩
  have hintΔ_u1 := intervalIntegrable_of_integrableOn hΔ hu ⟨zero_le_one, le_rfl⟩
  have hintΔ_0u := intervalIntegrable_of_integrableOn hΔ ⟨le_rfl, zero_le_one⟩ hu
  have hadd := intervalIntegral.integral_add_adjacent_intervals hintΔ_0u hintΔ_u1
  have hu1_eq :
      ∫ v in u..1, (ν₁ v - ν₀ v) = -∫ v in (0 : ℝ)..u, (ν₁ v - ν₀ v) := by
    linarith [hadd, hmean]
  have hcongr : ∀ v, νPath ν₀ ν₁ ξ v = ν₀ v + ξ * (ν₁ v - ν₀ v) := by
    intro v; unfold νPath; ring
  unfold tailInt
  simp_rw [hcongr]
  rw [intervalIntegral.integral_add hint₀ (hintΔ_u1.const_mul ξ),
    intervalIntegral.integral_const_mul, hu1_eq]
  ring

private theorem hasDerivAt_allocIntegrand_ξ {ν₀ ν₁ : ℝ → ℝ}
    (hν₀_cont : ContinuousOn ν₀ (Ico 0 1)) (hν₁_cont : ContinuousOn ν₁ (Ico 0 1))
    (hν₀_int : IntegrableOn ν₀ (Ioo 0 1) volume) (hν₁_int : IntegrableOn ν₁ (Ioo 0 1) volume)
    (hmean : ∫ v in (0 : ℝ)..1, (ν₁ v - ν₀ v) = 0)
    (ξ : ℝ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    let Δν := fun v ↦ ν₁ v - ν₀ v
    let νξ := νPath ν₀ ν₁ ξ
    HasDerivAt
      (fun t ↦ quantileSurvival (νPath ν₀ ν₁ t) u * tailInt (νPath ν₀ ν₁ t) u)
      (-(quantileSurvival νξ u * tailInt νξ u) * quantileExposure Δν u -
        quantileSurvival νξ u * ∫ v in (0 : ℝ)..u, Δν v) ξ := by
  intro Δν νξ
  have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have hσ_eq : (fun t ↦ quantileSurvival (νPath ν₀ ν₁ t) u) =
      fun t ↦ Real.exp (-(quantileExposure ν₀ u + t * quantileExposure Δν u)) := by
    ext t
    dsimp only [quantileSurvival, Δν]
    rw [quantileExposure_νPath hν₀_cont hν₁_cont t hu]
  have hN_eq : (fun t ↦ tailInt (νPath ν₀ ν₁ t) u) =
      fun t ↦ tailInt ν₀ u - t * ∫ v in (0 : ℝ)..u, Δν v := by
    ext t
    exact tailInt_νPath hν₀_int hν₁_int hmean t hu_Icc
  have hd_lin : HasDerivAt
      (fun t ↦ quantileExposure ν₀ u + t * quantileExposure Δν u)
      (quantileExposure Δν u) ξ := by
    simpa using ((hasDerivAt_id ξ).mul_const (quantileExposure Δν u)).const_add
      (quantileExposure ν₀ u)
  have hd_inner : HasDerivAt
      (fun t ↦ -(quantileExposure ν₀ u + t * quantileExposure Δν u))
      (-quantileExposure Δν u) ξ :=
    hd_lin.neg
  have hd_σ : HasDerivAt (fun t ↦ quantileSurvival (νPath ν₀ ν₁ t) u)
      (-quantileSurvival νξ u * quantileExposure Δν u) ξ := by
    rw [hσ_eq]
    have hexp := hd_inner.exp
    have hval : Real.exp (-(quantileExposure ν₀ u + ξ * quantileExposure Δν u)) *
        (-quantileExposure Δν u) = -quantileSurvival νξ u * quantileExposure Δν u := by
      dsimp only [νξ, Δν, quantileSurvival]
      rw [quantileExposure_νPath hν₀_cont hν₁_cont ξ hu]
      ring
    rwa [hval] at hexp
  have hd_N : HasDerivAt (fun t ↦ tailInt (νPath ν₀ ν₁ t) u)
      (-∫ v in (0 : ℝ)..u, Δν v) ξ := by
    rw [hN_eq]
    simpa using ((hasDerivAt_id ξ).mul_const
      (∫ v in (0 : ℝ)..u, Δν v)).const_sub (tailInt ν₀ u)
  have hmul := hd_σ.mul hd_N
  have heq_d : (-quantileSurvival νξ u * quantileExposure Δν u) * tailInt νξ u +
      quantileSurvival νξ u * (-∫ v in (0 : ℝ)..u, Δν v) =
    -(quantileSurvival νξ u * tailInt νξ u) * quantileExposure Δν u -
      quantileSurvival νξ u * ∫ v in (0 : ℝ)..u, Δν v := by ring
  rwa [heq_d] at hmul

private theorem integral_allocDeriv_nonneg {ν Δν : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hν_cont : ContinuousOn ν (Ico 0 1))
    (hν_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν u)
    (hν_ge : ∀ v ∈ Ico (1 / 2 : ℝ) 1, c₀ ≤ ν v)
    (hν_int : IntegrableOn ν (Ioo 0 1) volume)
    (hΔ_cont : ContinuousOn Δν (Ico 0 1))
    (hΔ_int : IntegrableOn Δν (Ioo 0 1) volume)
    (hcum : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, Δν v ≤ 0) :
    0 ≤ ∫ u in (0 : ℝ)..1,
      (-(quantileSurvival ν u * tailInt ν u) * quantileExposure Δν u -
        quantileSurvival ν u * ∫ v in (0 : ℝ)..u, Δν v) := by
  let σ : ℝ → ℝ := quantileSurvival ν
  let N : ℝ → ℝ := tailInt ν
  let f : ℝ → ℝ := fun u ↦ σ u * N u
  let Q : ℝ → ℝ := quantileExposure Δν
  let Γ : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, Δν v
  let Mν : ℝ := ∫ v in (0 : ℝ)..1, ν v
  have hMν_nn : 0 ≤ Mν := tailInt_nonneg_of_nonneg hν_nn ⟨le_rfl, zero_le_one⟩
  let Cf : ℝ := 2 ^ c₀ * Mν
  have hCf_nn : 0 ≤ Cf := mul_nonneg (Real.rpow_nonneg zero_le_two c₀) hMν_nn
  have hσ_cont : ContinuousOn σ (Ico 0 1) := continuousOn_quantileSurvival_of_cont hν_cont
  have hN_cont : ContinuousOn N (Icc 0 1) := continuousOn_tailInt_of_integrableOn hν_int
  have hf_cont : ContinuousOn f (Ico 0 1) := hσ_cont.mul (hN_cont.mono Ico_subset_Icc_self)
  have hf_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ f u := fun u hu ↦
    mul_nonneg (quantileSurvival_pos ν u).le (tailInt_nonneg_of_nonneg hν_nn ⟨hu.1, hu.2.le⟩)
  have hf_le_Mν : ∀ u ∈ Ico (0 : ℝ) 1, f u ≤ Mν := fun u hu ↦ by
    calc
      σ u * N u ≤ 1 * Mν :=
        mul_le_mul (quantileSurvival_le_one_of_nonneg hν_nn hu)
          (tailInt_le_integral_of_nonneg hν_int hν_nn ⟨hu.1, hu.2.le⟩)
          (tailInt_nonneg_of_nonneg hν_nn ⟨hu.1, hu.2.le⟩) zero_le_one
      _ = Mν := one_mul _
  have hf_le_rpow : ∀ u ∈ Ico (0 : ℝ) 1, f u ≤ Cf * (1 - u) ^ c₀ := fun u hu ↦ by
    calc
      σ u * N u ≤ (2 ^ c₀ * (1 - u) ^ c₀) * Mν :=
        mul_le_mul (quantileSurvival_le_rpow_of_ge_half hc₀ hν_cont hν_nn hν_ge hu)
          (tailInt_le_integral_of_nonneg hν_int hν_nn ⟨hu.1, hu.2.le⟩)
          (tailInt_nonneg_of_nonneg hν_nn ⟨hu.1, hu.2.le⟩)
          (mul_nonneg (Real.rpow_nonneg zero_le_two c₀)
            (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) c₀))
      _ = Cf * (1 - u) ^ c₀ := by dsimp [Cf]; ring
  have hf_anti : AntitoneOn f (Ico 0 1) := fun u₁ hu₁ u₂ hu₂ hle ↦
    mul_le_mul (antitoneOn_quantileSurvival_of_nonneg hν_cont hν_nn hu₁ hu₂ hle)
      (antitoneOn_tailInt_of_nonneg hν_int hν_nn ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩ hle)
      (tailInt_nonneg_of_nonneg hν_nn ⟨hu₂.1, hu₂.2.le⟩) (quantileSurvival_pos ν u₁).le
  have hf_int : ∀ u ∈ Icc (0 : ℝ) 1, IntervalIntegrable f volume u 1 := by
    intro u hu
    refine intervalIntegrable_of_continuousOn_Ioo_bdd Mν hu.2
      (hf_cont.mono (fun w hw ↦ ⟨hu.1.trans hw.1.le, hw.2⟩)) fun w hw ↦ ?_
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hu.1.trans hw.1.le, hw.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn w hw_Ico)]
    exact hf_le_Mν w hw_Ico
  let Ψ : ℝ → ℝ := fun u ↦ ∫ w in u..1, f w
  let R : ℝ → ℝ := fun u ↦ if u < 1 then Ψ u / (1 - u) else 0
  let R' : ℝ → ℝ := fun u ↦ -f u / (1 - u) + Ψ u / (1 - u) ^ 2
  have hΨ_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ u := by
    intro u hu
    rw [show Ψ u = ∫ w in u..1, f w from rfl, intervalIntegral.integral_of_le hu.2,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun w hw ↦ hf_nn w ⟨hu.1.trans hw.1.le, hw.2⟩
  have hΨ_le_rpow : ∀ u ∈ Ico (0 : ℝ) 1,
      Ψ u ≤ Cf * ((1 - u) ^ (1 + c₀) / (1 + c₀)) := by
    intro u hu
    have hrpow_cont : Continuous (fun w : ℝ ↦ Cf * (1 - w) ^ c₀) :=
      continuous_const.mul ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hc₀.le)
    calc
      Ψ u ≤ ∫ w in u..(1 : ℝ), Cf * (1 - w) ^ c₀ := by
        rw [show Ψ u = ∫ w in u..1, f w from rfl, intervalIntegral.integral_of_le hu.2.le,
          intervalIntegral.integral_of_le hu.2.le, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp (hf_int u ⟨hu.1, hu.2.le⟩))
          (hrpow_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          measurableSet_Ioo fun w hw ↦ hf_le_rpow w ⟨hu.1.trans hw.1.le, hw.2⟩
      _ = Cf * ((1 - u) ^ (1 + c₀) / (1 + c₀)) := by
        rw [intervalIntegral.integral_const_mul, integral_one_sub_rpow_tail hu hc₀]
  have hR_bounds : ∀ u ∈ Ico (0 : ℝ) 1,
      0 ≤ R u ∧ R u ≤ Cf * (1 - u) ^ c₀ ∧ R u ≤ Cf := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    simp only [R, if_pos hu.2]
    have h0 : 0 ≤ Ψ u / (1 - u) := div_nonneg (hΨ_nn u ⟨hu.1, hu.2.le⟩) h1u.le
    have h1 : Ψ u / (1 - u) ≤ Cf * (1 - u) ^ c₀ := by
      have hpow_eq : (1 - u) ^ (1 + c₀) = (1 - u) * (1 - u) ^ c₀ := by
        rw [Real.rpow_add h1u 1 c₀, Real.rpow_one]
      have hdiv_le : ((1 - u) ^ (1 + c₀) / (1 + c₀)) / (1 - u) ≤ (1 - u) ^ c₀ := by
        rw [hpow_eq, div_div, mul_comm (1 + c₀), ← div_div,
          mul_div_cancel_left₀ _ h1u.ne']
        exact div_le_self (Real.rpow_nonneg h1u.le c₀) (by linarith)
      calc
        Ψ u / (1 - u) ≤ (Cf * ((1 - u) ^ (1 + c₀) / (1 + c₀))) / (1 - u) :=
          div_le_div_of_nonneg_right (hΨ_le_rpow u hu) h1u.le
        _ = Cf * (((1 - u) ^ (1 + c₀) / (1 + c₀)) / (1 - u)) := mul_div_assoc _ _ _
        _ ≤ Cf * (1 - u) ^ c₀ := mul_le_mul_of_nonneg_left hdiv_le hCf_nn
    have h2 : Cf * (1 - u) ^ c₀ ≤ Cf :=
      mul_le_of_le_one_right hCf_nn (Real.rpow_le_one h1u.le (by linarith [hu.1]) hc₀.le)
    exact ⟨h0, h1, h1.trans h2⟩
  have hΨ_cont : ContinuousOn Ψ (Icc 0 1) := by
    have heq : EqOn Ψ (fun u ↦ (∫ w in (0 : ℝ)..1, f w) - ∫ w in (0 : ℝ)..u, f w)
        (Icc 0 1) := by
      intro u hu
      have h0u : IntervalIntegrable f volume 0 u :=
        (hf_int 0 ⟨le_rfl, zero_le_one⟩).mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right hu.2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0u (hf_int u hu)
      dsimp [Ψ]; linarith
    refine ContinuousOn.congr ?_ heq
    have hprim : ContinuousOn (fun u ↦ ∫ w in (0 : ℝ)..u, f w) (uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval' (hf_int 0 ⟨le_rfl, zero_le_one⟩)
        left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hprim
    exact continuousOn_const.sub hprim
  have hR_cont : ContinuousOn R (Icc 0 1) := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hu_lt
    · have hR1 : R 1 = 0 := by simp [R]
      rw [ContinuousWithinAt, hR1]
      have hup_cont : Continuous (fun w : ℝ ↦ Cf * (1 - w) ^ c₀) :=
        continuous_const.mul
          ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hc₀.le)
      have hup_lim : Tendsto (fun w ↦ Cf * (1 - w) ^ c₀) (𝓝[Icc 0 1] 1) (𝓝 0) := by
        have ht : Tendsto (fun w ↦ Cf * (1 - w) ^ c₀) (𝓝[Icc 0 1] 1)
            (𝓝 (Cf * (1 - 1) ^ c₀)) :=
          (hup_cont.tendsto 1).mono_left nhdsWithin_le_nhds
        rwa [sub_self, Real.zero_rpow hc₀.ne', mul_zero] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw
        rcases hw.2.eq_or_lt with rfl | hw_lt
        · simp [R]
        · exact (hR_bounds w ⟨hw.1, hw_lt⟩).1
      · filter_upwards [self_mem_nhdsWithin] with w hw
        rcases hw.2.eq_or_lt with rfl | hw_lt
        · simp [R, Real.zero_rpow hc₀.ne']
        · exact (hR_bounds w ⟨hw.1, hw_lt⟩).2.1
    · have hdiv_cont : ContinuousWithinAt (fun w ↦ Ψ w / (1 - w)) (Icc 0 1) u :=
        (hΨ_cont u hu).div ((continuousOn_const.sub continuousOn_id) u hu)
          (sub_ne_zero.mpr hu_lt.ne')
      refine hdiv_cont.congr ?_ (by simp [R, hu_lt])
      intro w hw
      by_cases hw1 : w < 1
      · simp [R, hw1]
      · have hweq : w = 1 := le_antisymm hw.2 (not_lt.mp hw1)
        subst hweq
        simp [R, Ψ]
  have hΨ_le_f : ∀ u ∈ Ico (0 : ℝ) 1, Ψ u ≤ (1 - u) * f u := by
    intro u hu
    rw [show Ψ u = ∫ w in u..1, f w from rfl, intervalIntegral.integral_of_le hu.2.le,
      integral_Ioc_eq_integral_Ioo]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ f u) (Ioo u 1) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hf_int_Ioo : IntegrableOn f (Ioo u 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp (hf_int u ⟨hu.1, hu.2.le⟩)
    calc
      ∫ w in Ioo u 1, f w ≤ ∫ _ in Ioo u 1, f u := by
        refine setIntegral_mono_on hf_int_Ioo hconst_int measurableSet_Ioo fun w hw ↦ ?_
        exact hf_anti hu ⟨hu.1.trans hw.1.le, hw.2⟩ hw.1.le
      _ = (1 - u) * f u := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2.le)]
  have hR'_nonpos : ∀ u ∈ Ioo (0 : ℝ) 1, R' u ≤ 0 := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hle := hΨ_le_f u ⟨hu.1.le, hu.2⟩
    have heq : R' u = (Ψ u - (1 - u) * f u) / (1 - u) ^ 2 := by
      dsimp [R']; field_simp [h1u.ne']; ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg _)
  have hR_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt R (R' u) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
    have hf_Ioo : ContinuousOn f (Ioo 0 1) := hf_cont.mono Ioo_subset_Ico_self
    have hd_Ψ : HasDerivAt Ψ (-f u) u :=
      intervalIntegral.integral_hasDerivAt_left (hf_int u ⟨hu.1.le, hu.2.le⟩)
        ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hu, hf_Ioo.aestronglyMeasurable measurableSet_Ioo⟩
        (hf_Ioo.continuousAt (isOpen_Ioo.mem_nhds hu))
    have hd_div := hd_Ψ.div ((hasDerivAt_id' u).const_sub 1) h1u
    have heq_R' : ((-f u) * (1 - u) - Ψ u * (-1)) / (1 - u) ^ 2 = R' u := by
      dsimp only [R']; field_simp [h1u]; ring
    rw [heq_R'] at hd_div
    refine hd_div.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu.2] with w hw
    simp [R, show w < 1 from hw]
  have hR'_int : IntegrableOn R' (Ioo 0 1) volume := by
    have hneg : IntegrableOn (fun u ↦ -R' u) (Ioc 0 1) volume :=
      intervalIntegral.integrableOn_deriv_of_nonneg hR_cont.neg
        (fun u hu ↦ (hR_deriv u hu).neg) (fun u hu ↦ neg_nonneg.mpr (hR'_nonpos u hu))
    have hneg' : IntegrableOn (fun u ↦ -R' u) (Ioo 0 1) volume := by
      rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simpa using hneg'.neg
  -- Double Fubini on welfareUnitMeasure.prod welfareUnitMeasure
  let cf : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise f (fun _ ↦ 0)
  have hcf_meas : Measurable cf :=
    hf_cont.measurable_piecewise continuousOn_const measurableSet_Ico
  let cΔν : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise Δν (fun _ ↦ 0)
  have hcΔν_meas : Measurable cΔν :=
    hΔ_cont.measurable_piecewise continuousOn_const measurableSet_Ico
  have hcΔν_int : Integrable cΔν welfareUnitMeasure := by
    refine hΔ_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hv.1.le, hv.2⟩).symm
  let T : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst
  let H₁ : ℝ × ℝ → ℝ := T.indicator fun p ↦ cf p.1 * (cΔν p.2 / (1 - p.2))
  have hH₁_meas : Measurable H₁ :=
    ((hcf_meas.comp measurable_fst).mul
      ((hcΔν_meas.comp measurable_snd).div (measurable_const.sub measurable_snd))).indicator hT_meas
  have hH₁_int : Integrable H₁ (welfareUnitMeasure.prod welfareUnitMeasure) := by
    refine ⟨hH₁_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hH₁_meas.enorm.aemeasurable]
    have hslice_v : (fun v ↦ ∫⁻ u, ‖H₁ (u, v)‖ₑ ∂welfareUnitMeasure) ≤ᵐ[welfareUnitMeasure]
        fun v ↦ ‖Cf * Δν v‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
      have h1v : 0 < 1 - v := sub_pos.mpr hv.2
      have hΔv : cΔν v = Δν v := piecewise_eq_of_mem _ _ _ hv_Ico
      have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1, ‖H₁ (u, v)‖ₑ =
          (Ioi v).indicator (fun u ↦ ENNReal.ofReal ((|Δν v| / (1 - v)) * f u)) u := by
        intro u hu
        have hfu : cf u = f u := piecewise_eq_of_mem _ _ _ ⟨hu.1.le, hu.2⟩
        by_cases hvu : v < u
        · simp only [H₁, T, mem_ofPred_eq, hvu, indicator_of_mem, mem_Ioi.mpr hvu, hfu, hΔv,
            Real.enorm_eq_ofReal_abs, abs_mul, abs_div,
            abs_of_nonneg (hf_nn u ⟨hu.1.le, hu.2⟩), abs_of_pos h1v, mul_comm]
        · simp [H₁, T, hvu]
      have hsub : Ioi v ∩ Ioo (0 : ℝ) 1 = Ioo v 1 := by
        ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hv.1.trans h.1, h.2⟩⟩
      have hf_int_v : IntegrableOn f (Ioo v 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.2.le).mp (hf_int v ⟨hv.1.le, hv.2.le⟩)
      have hnn_f : 0 ≤ᵐ[volume.restrict (Ioo v 1)] fun u ↦ (|Δν v| / (1 - v)) * f u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (div_nonneg (abs_nonneg _) h1v.le) (hf_nn u ⟨(hv.1.trans hu.1).le, hu.2⟩)
      rw [welfareUnitMeasure, setLIntegral_congr_fun measurableSet_Ioo hcongr,
        lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hsub,
        ← ofReal_integral_eq_lintegral_ofReal (hf_int_v.const_mul _) hnn_f,
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hv.2.le, show ∫ u in v..1, f u = Ψ v from rfl,
        Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hCf_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hRv : Ψ v / (1 - v) ≤ Cf := by
        have hb := (hR_bounds v hv_Ico).2.2
        simpa [R, hv.2] using hb
      calc (|Δν v| / (1 - v)) * Ψ v = (Ψ v / (1 - v)) * |Δν v| := by ring
        _ ≤ Cf * |Δν v| := mul_le_mul_of_nonneg_right hRv (abs_nonneg _)
    exact lt_of_le_of_lt (lintegral_mono_ae hslice_v) (hΔ_int.const_mul Cf).2
  have hfQ_ae : (fun u ↦ ∫ v, H₁ (u, v) ∂welfareUnitMeasure) =ᵐ[welfareUnitMeasure]
      fun u ↦ f u * Q u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hfu : cf u = f u := piecewise_eq_of_mem _ _ _ hu_Ico
    have hind : (fun v ↦ H₁ (u, v)) = (Iio u).indicator (fun v ↦ f u * (cΔν v / (1 - v))) := by
      ext v; by_cases h : v < u <;> simp [H₁, T, h, hfu]
    have hinter : Iio u ∩ Ioo (0 : ℝ) 1 = Ioo 0 u := by
      ext v; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    have hcongr_v : EqOn (fun v ↦ f u * (cΔν v / (1 - v)))
        (fun v ↦ f u * (Δν v / (1 - v))) (Ioo 0 u) := fun v hv ↦ by
      dsimp only [cΔν]
      rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hv.1.le, hv.2.trans hu.2⟩]
    rw [hind, integral_indicator measurableSet_Iio, welfareUnitMeasure,
      Measure.restrict_restrict measurableSet_Iio, hinter,
      setIntegral_congr_fun measurableSet_Ioo hcongr_v, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_const_mul]
    rfl
  have hfub₁_lhs : ∫ p, H₁ p ∂(welfareUnitMeasure.prod welfareUnitMeasure) =
      ∫ u, f u * Q u ∂welfareUnitMeasure := by
    rw [integral_prod _ hH₁_int]
    exact integral_congr_ae hfQ_ae
  have hfub₁_rhs : ∫ p, H₁ p ∂(welfareUnitMeasure.prod welfareUnitMeasure) =
      ∫ v, R v * Δν v ∂welfareUnitMeasure := by
    rw [integral_prod_symm _ hH₁_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have hΔv : cΔν v = Δν v := piecewise_eq_of_mem _ _ _ hv_Ico
    have hind : (fun u ↦ H₁ (u, v)) = (Ioi v).indicator (fun u ↦ (Δν v / (1 - v)) * cf u) := by
      ext u
      by_cases h : v < u
      · simp only [H₁, T, indicator_of_mem (show (u, v) ∈ {q : ℝ × ℝ | q.2 < q.1} from h),
          indicator_of_mem (mem_Ioi.mpr h), hΔv, mul_comm]
      · simp [H₁, T, h]
    have hinter : Ioi v ∩ Ioo (0 : ℝ) 1 = Ioo v 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hv.1.trans h.1, h.2⟩⟩
    have hcongr_u : EqOn (fun u ↦ (Δν v / (1 - v)) * cf u)
        (fun u ↦ (Δν v / (1 - v)) * f u) (Ioo v 1) := fun u hu ↦ by
      dsimp only [cf]
      rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨(hv.1.trans hu.1).le, hu.2⟩]
    rw [hind, integral_indicator measurableSet_Ioi, welfareUnitMeasure,
      Measure.restrict_restrict measurableSet_Ioi, hinter,
      setIntegral_congr_fun measurableSet_Ioo hcongr_u, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv.2.le, intervalIntegral.integral_const_mul]
    simp only [R, if_pos hv.2, Ψ]
    ring
  -- Second Fubini swap on H₂
  have hR'_cont : ContinuousOn R' (Ioo 0 1) := by
    refine (((hf_cont.mono Ioo_subset_Ico_self).neg).div
      (continuousOn_const.sub continuousOn_id) (fun _ hu ↦ sub_ne_zero.mpr hu.2.ne')).add ?_
    exact (hΨ_cont.mono Ioo_subset_Icc_self).div
      ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun _ hu ↦ pow_ne_zero 2 (sub_ne_zero.mpr hu.2.ne'))
  let cR' : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise R' (fun _ ↦ 0)
  have hcR'_meas : Measurable cR' :=
    hR'_cont.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hcR'_int : Integrable cR' welfareUnitMeasure := by
    refine hR'_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (piecewise_eq_of_mem _ _ _ hv).symm
  let H₂ : ℝ × ℝ → ℝ := T.indicator fun p ↦ cR' p.1 * cΔν p.2
  have hH₂_meas : Measurable H₂ :=
    ((hcR'_meas.comp measurable_fst).mul (hcΔν_meas.comp measurable_snd)).indicator hT_meas
  have hH₂_int : Integrable H₂ (welfareUnitMeasure.prod welfareUnitMeasure) := by
    refine (hcR'_int.norm.mul_prod hcΔν_int.norm).mono' hH₂_meas.aestronglyMeasurable ?_
    filter_upwards with p
    exact (norm_indicator_le_norm_self _ _).trans_eq (norm_mul _ _)
  have hR'Γ_ae : (fun v ↦ ∫ s, H₂ (v, s) ∂welfareUnitMeasure) =ᵐ[welfareUnitMeasure]
      fun v ↦ R' v * Γ v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv_R' : cR' v = R' v := piecewise_eq_of_mem _ _ _ hv
    have hind : (fun s ↦ H₂ (v, s)) = (Iio v).indicator (fun s ↦ R' v * cΔν s) := by
      ext s; by_cases h : s < v <;> simp [H₂, T, h, hv_R']
    have hinter : Iio v ∩ Ioo (0 : ℝ) 1 = Ioo 0 v := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hv.2⟩⟩
    have hcongr_s : EqOn (fun s ↦ R' v * cΔν s) (fun s ↦ R' v * Δν s) (Ioo 0 v) := fun s hs ↦ by
      dsimp only [cΔν]
      rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hs.1.le, hs.2.trans hv.2⟩]
    rw [hind, integral_indicator measurableSet_Iio, welfareUnitMeasure,
      Measure.restrict_restrict measurableSet_Iio, hinter,
      setIntegral_congr_fun measurableSet_Ioo hcongr_s, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv.1.le, intervalIntegral.integral_const_mul]
  have hfub₂_lhs : ∫ p, H₂ p ∂(welfareUnitMeasure.prod welfareUnitMeasure) =
      ∫ v, R' v * Γ v ∂welfareUnitMeasure := by
    rw [integral_prod _ hH₂_int]
    exact integral_congr_ae hR'Γ_ae
  have hfub₂_rhs : ∫ p, H₂ p ∂(welfareUnitMeasure.prod welfareUnitMeasure) =
      -∫ s, R s * Δν s ∂welfareUnitMeasure := by
    rw [integral_prod_symm _ hH₂_int, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Δ : cΔν s = Δν s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hs.1.le, hs.2⟩
    have hind : (fun v ↦ H₂ (v, s)) = (Ioi s).indicator (fun v ↦ Δν s * cR' v) := by
      ext v
      by_cases h : s < v
      · simp only [H₂, T, indicator_of_mem (show (v, s) ∈ {q : ℝ × ℝ | q.2 < q.1} from h),
          indicator_of_mem (mem_Ioi.mpr h), hs_Δ, mul_comm]
      · simp [H₂, T, h]
    have hinter : Ioi s ∩ Ioo (0 : ℝ) 1 = Ioo s 1 := by
      ext v; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩
    have hcR'_iv : IntervalIntegrable cR' volume s 1 := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr ?_
      exact (show IntegrableOn cR' (Ioo 0 1) volume from hcR'_int).mono_set
        (Ioo_subset_Ioo_left hs.1.le)
    have hftc : ∫ v in s..(1 : ℝ), cR' v = R 1 - R s := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le
        (hR_cont.mono (Icc_subset_Icc_left hs.1.le)) (fun v hv ↦ ?_) hcR'_iv
      have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hv.1, hv.2⟩
      simp only [cR', piecewise_eq_of_mem _ _ _ hv_Ioo]
      exact hR_deriv v hv_Ioo
    have hR1 : R 1 = 0 := by simp [R]
    rw [hind, integral_indicator measurableSet_Ioi, welfareUnitMeasure,
      Measure.restrict_restrict measurableSet_Ioi, hinter, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_const_mul,
      hftc, hR1, zero_sub]
    ring
  -- Assemble the nonnegativity of the derivative integral
  have hfQ_int : Integrable (fun u ↦ f u * Q u) welfareUnitMeasure :=
    hH₁_int.integral_prod_left.congr hfQ_ae
  have hR'Γ_int : Integrable (fun u ↦ R' u * Γ u) welfareUnitMeasure :=
    hH₂_int.integral_prod_left.congr hR'Γ_ae
  have hΓ_cont : ContinuousOn Γ (Icc 0 1) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_of_integrableOn hΔ_int ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
      left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at hp
  let MΓ : ℝ := ∫ v in (0 : ℝ)..1, ‖Δν v‖
  have hσΓ_int : Integrable (fun u ↦ σ u * Γ u) welfareUnitMeasure := by
    have hc : ContinuousOn (fun u ↦ σ u * Γ u) (Ioo 0 1) :=
      (hσ_cont.mono Ioo_subset_Ico_self).mul (hΓ_cont.mono Ioo_subset_Icc_self)
    refine Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) MΓ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (quantileSurvival_pos ν u)]
    calc
      σ u * |Γ u| ≤ 1 * MΓ :=
        mul_le_mul (quantileSurvival_le_one_of_nonneg hν_nn ⟨hu.1.le, hu.2⟩)
          (cumul_abs_le_integral_norm hΔ_int ⟨hu.1.le, hu.2.le⟩) (abs_nonneg _) zero_le_one
      _ = MΓ := one_mul _
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← welfareUnitMeasure]
  have hsub_eq : (∫ u, (-(f u) * Q u - σ u * Γ u) ∂welfareUnitMeasure) =
      (-∫ u, f u * Q u ∂welfareUnitMeasure) - ∫ u, σ u * Γ u ∂welfareUnitMeasure := by
    have hneg_int : Integrable (fun u ↦ -(f u * Q u)) welfareUnitMeasure := hfQ_int.neg
    rw [← integral_neg, ← integral_sub hneg_int hσΓ_int]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp; ring)
  change 0 ≤ ∫ u, (-(f u) * Q u - σ u * Γ u) ∂welfareUnitMeasure
  rw [hsub_eq, ← hfub₁_lhs, hfub₁_rhs, ← hfub₂_rhs, hfub₂_lhs,
    ← integral_sub hR'Γ_int hσΓ_int]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have h1 : R' u - σ u ≤ 0 := by linarith [hR'_nonpos u hu, quantileSurvival_pos ν u]
  have h2 : Γ u ≤ 0 := hcum u ⟨hu.1.le, hu.2.le⟩
  have h3 : R' u * Γ u - σ u * Γ u = (R' u - σ u) * Γ u := by ring
  rw [h3]
  exact mul_nonneg_of_nonpos_of_nonpos h1 h2

private theorem allocFunctional_le_of_cumul_nonpos {ν₀ ν₁ : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hν₀_cont : ContinuousOn ν₀ (Ico 0 1)) (hν₁_cont : ContinuousOn ν₁ (Ico 0 1))
    (hν₀_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν₀ u) (hν₁_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ν₁ u)
    (hν₀_ge : ∀ v ∈ Ico (1 / 2 : ℝ) 1, c₀ ≤ ν₀ v)
    (hν₁_ge : ∀ v ∈ Ico (1 / 2 : ℝ) 1, c₀ ≤ ν₁ v)
    (hν₀_int : IntegrableOn ν₀ (Ioo 0 1) volume) (hν₁_int : IntegrableOn ν₁ (Ioo 0 1) volume)
    (hmean : ∫ v in (0 : ℝ)..1, (ν₁ v - ν₀ v) = 0)
    (hcum : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, (ν₁ v - ν₀ v) ≤ 0) :
    allocFunctional ν₀ ≤ allocFunctional ν₁ := by
  let Δν : ℝ → ℝ := fun v ↦ ν₁ v - ν₀ v
  have hΔ_cont : ContinuousOn Δν (Ico 0 1) := hν₁_cont.sub hν₀_cont
  have hΔ_int : IntegrableOn Δν (Ioo 0 1) volume := hν₁_int.sub hν₀_int
  let νSum : ℝ → ℝ := fun v ↦ ν₀ v + ν₁ v
  have hνSum_cont : ContinuousOn νSum (Ico 0 1) := hν₀_cont.add hν₁_cont
  have hνSum_nn : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ νSum v := fun v hv ↦
    add_nonneg (hν₀_nn v hv) (hν₁_nn v hv)
  have hνSum_int : IntegrableOn νSum (Ioo 0 1) volume := hν₀_int.add hν₁_int
  let M₀ : ℝ := ∫ v in (0 : ℝ)..1, νSum v
  have hM₀_nn : 0 ≤ M₀ := tailInt_nonneg_of_nonneg hνSum_nn ⟨le_rfl, zero_le_one⟩
  let M₁ : ℝ := ∫ v in (0 : ℝ)..1, ‖Δν v‖
  let F : ℝ → ℝ → ℝ :=
    fun ξ u ↦ quantileSurvival (νPath ν₀ ν₁ ξ) u * tailInt (νPath ν₀ ν₁ ξ) u
  let F' : ℝ → ℝ → ℝ := fun ξ u ↦
    -(F ξ u) * quantileExposure Δν u -
      quantileSurvival (νPath ν₀ ν₁ ξ) u * ∫ v in (0 : ℝ)..u, Δν v
  have hνξ_cont : ∀ ξ : ℝ, ContinuousOn (νPath ν₀ ν₁ ξ) (Ico 0 1) := fun ξ ↦
    (continuousOn_const.mul hν₀_cont).add (continuousOn_const.mul hν₁_cont)
  have hνξ_int : ∀ ξ : ℝ, IntegrableOn (νPath ν₀ ν₁ ξ) (Ioo 0 1) volume := fun ξ ↦
    (hν₀_int.const_mul (1 - ξ)).add (hν₁_int.const_mul ξ)
  have hνξ_nn : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ νPath ν₀ ν₁ ξ v :=
    fun ξ hξ v hv ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hξ.2) (hν₀_nn v hv))
      (mul_nonneg hξ.1 (hν₁_nn v hv))
  have hνξ_ge : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ico (1 / 2 : ℝ) 1, c₀ ≤ νPath ν₀ ν₁ ξ v := by
    intro ξ hξ v hv
    have h0 := hν₀_ge v hv
    have h1 := hν₁_ge v hv
    dsimp [νPath]
    nlinarith [hξ.1, hξ.2]
  have htail_le_M₀ : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      tailInt (νPath ν₀ ν₁ ξ) u ≤ M₀ := by
    intro ξ hξ u hu
    refine (tailInt_le_integral_of_nonneg (hνξ_int ξ) (hνξ_nn ξ hξ) hu).trans ?_
    rw [show M₀ = ∫ v in (0 : ℝ)..1, νSum v from rfl,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on (hνξ_int ξ) hνSum_int measurableSet_Ioo fun v hv ↦ ?_
    have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have h0 := hν₀_nn v hv_Ico
    have h1 := hν₁_nn v hv_Ico
    dsimp [νPath, νSum]
    nlinarith [hξ.1, hξ.2]
  have hF_cont : ∀ ξ : ℝ, ContinuousOn (F ξ) (Ico 0 1) := fun ξ ↦
    (continuousOn_quantileSurvival_of_cont (hνξ_cont ξ)).mul
      ((continuousOn_tailInt_of_integrableOn (hνξ_int ξ)).mono Ico_subset_Icc_self)
  have hF_meas_Ioc :
      ∀ ξ : ℝ, AEStronglyMeasurable (F ξ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro ξ
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ((hF_cont ξ).mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  have hF_bdd : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1,
      0 ≤ F ξ u ∧ F ξ u ≤ M₀ ∧ F ξ u ≤ 2 ^ c₀ * M₀ * (1 - u) ^ c₀ := by
    intro ξ hξ u hu
    have hnn_N := tailInt_nonneg_of_nonneg (hνξ_nn ξ hξ) ⟨hu.1, hu.2.le⟩
    have hle_N := htail_le_M₀ ξ hξ u ⟨hu.1, hu.2.le⟩
    refine ⟨mul_nonneg (quantileSurvival_pos _ u).le hnn_N, ?_, ?_⟩
    · calc
        F ξ u ≤ 1 * M₀ :=
          mul_le_mul (quantileSurvival_le_one_of_nonneg (hνξ_nn ξ hξ) hu) hle_N hnn_N zero_le_one
        _ = M₀ := one_mul _
    · calc
        F ξ u ≤ (2 ^ c₀ * (1 - u) ^ c₀) * M₀ :=
          mul_le_mul
            (quantileSurvival_le_rpow_of_ge_half hc₀ (hνξ_cont ξ) (hνξ_nn ξ hξ) (hνξ_ge ξ hξ) hu)
            hle_N hnn_N
            (mul_nonneg (Real.rpow_nonneg zero_le_two c₀)
              (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) c₀))
        _ = 2 ^ c₀ * M₀ * (1 - u) ^ c₀ := by ring
  have hF'_meas :
      ∀ ξ : ℝ, AEStronglyMeasurable (F' ξ) (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro ξ
    rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hΓ_cont : ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..u, Δν v) (Icc 0 1) := by
      have hp := intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_of_integrableOn hΔ_int ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        left_mem_uIcc
      rwa [uIcc_of_le zero_le_one] at hp
    have hcont : ContinuousOn (F' ξ) (Ioo 0 1) :=
      (((hF_cont ξ).mono Ioo_subset_Ico_self).neg.mul
        ((continuousOn_quantileExposure_of_cont hΔ_cont).mono Ioo_subset_Ico_self)).sub
        (((continuousOn_quantileSurvival_of_cont (hνξ_cont ξ)).mono Ioo_subset_Ico_self).mul
          (hΓ_cont.mono Ioo_subset_Icc_self))
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  let bound : ℝ → ℝ :=
    fun u ↦ (2 ^ c₀ * M₀) * ((1 - u) ^ c₀ * quantileExposure νSum u) + M₁
  have hbound_iv : IntervalIntegrable bound volume 0 1 := by
    refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_rpow_mul_quantileExposure hc₀ hνSum_cont hνSum_nn hνSum_int)).const_mul
      (2 ^ c₀ * M₀)).add intervalIntegrable_const
  have hQ_le_sum : ∀ u ∈ Ico (0 : ℝ) 1, |quantileExposure Δν u| ≤ quantileExposure νSum u := by
    intro u hu
    have h0_iv := intervalIntegrable_div_one_sub hν₀_cont ⟨le_rfl, zero_lt_one⟩ hu
    have h1_iv := intervalIntegrable_div_one_sub hν₁_cont ⟨le_rfl, zero_lt_one⟩ hu
    have hsub : quantileExposure Δν u = quantileExposure ν₁ u - quantileExposure ν₀ u := by
      dsimp only [quantileExposure, Δν]
      rw [← intervalIntegral.integral_sub h1_iv h0_iv]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring
    have hadd : quantileExposure νSum u = quantileExposure ν₀ u + quantileExposure ν₁ u := by
      dsimp only [quantileExposure, νSum]
      rw [← intervalIntegral.integral_add h0_iv h1_iv]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [hsub, hadd]
    calc
      |quantileExposure ν₁ u - quantileExposure ν₀ u|
          ≤ |quantileExposure ν₁ u| + |quantileExposure ν₀ u| := abs_sub _ _
      _ = quantileExposure ν₀ u + quantileExposure ν₁ u := by
        rw [abs_of_nonneg (quantileExposure_nonneg_of_nonneg hν₁_nn hu),
          abs_of_nonneg (quantileExposure_nonneg_of_nonneg hν₀_nn hu)]
        ring
  have hF'_bdd :
      ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, ‖F' ξ u‖ ≤ bound u := by
    intro ξ hξ u hu
    have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hFb := hF_bdd ξ hξ u hu_Ico
    have hΓb : |∫ v in (0 : ℝ)..u, Δν v| ≤ M₁ :=
      cumul_abs_le_integral_norm hΔ_int ⟨hu.1.le, hu.2.le⟩
    rw [Real.norm_eq_abs]
    have h1 : |-(F ξ u) * quantileExposure Δν u| ≤
        (2 ^ c₀ * M₀) * ((1 - u) ^ c₀ * quantileExposure νSum u) := by
      rw [abs_mul, abs_neg, abs_of_nonneg hFb.1]
      calc
        F ξ u * |quantileExposure Δν u|
            ≤ (2 ^ c₀ * M₀ * (1 - u) ^ c₀) * quantileExposure νSum u :=
          mul_le_mul hFb.2.2 (hQ_le_sum u hu_Ico) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two c₀) hM₀_nn)
              (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) c₀))
        _ = (2 ^ c₀ * M₀) * ((1 - u) ^ c₀ * quantileExposure νSum u) := by ring
    have h2 :
        |quantileSurvival (νPath ν₀ ν₁ ξ) u * ∫ v in (0 : ℝ)..u, Δν v| ≤ M₁ := by
      rw [abs_mul, abs_of_pos (quantileSurvival_pos _ u)]
      calc
        quantileSurvival (νPath ν₀ ν₁ ξ) u * |∫ v in (0 : ℝ)..u, Δν v| ≤ 1 * M₁ :=
          mul_le_mul (quantileSurvival_le_one_of_nonneg (hνξ_nn ξ hξ) hu_Ico)
            hΓb (abs_nonneg _) zero_le_one
        _ = M₁ := one_mul _
    calc
      |F' ξ u| ≤ |-(F ξ u) * quantileExposure Δν u| +
          |quantileSurvival (νPath ν₀ ν₁ ξ) u * ∫ v in (0 : ℝ)..u, Δν v| := abs_sub _ _
      _ ≤ bound u := add_le_add h1 h2
  let g : ℝ → ℝ := fun ξ ↦ allocFunctional (νPath ν₀ ν₁ ξ)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have heq : g = fun ξ ↦ ∫ u, F ξ u ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
      ext ξ
      simp [g, allocFunctional, F, intervalIntegral.integral_of_le zero_le_one]
    rw [heq]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine continuousOn_of_dominated (bound := fun _ ↦ M₀)
      (fun ξ _ ↦ hF_meas_Ioc ξ) ?_ (integrable_const M₀) ?_
    · intro ξ hξ
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ae_ne_one] with u hu hu1
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩
      have hFb := hF_bdd ξ hξ u hu_Ico
      rw [Real.norm_eq_abs, abs_of_nonneg hFb.1]
      exact hFb.2.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ae_ne_one] with u hu hu1
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩
      exact (continuous_iff_continuousAt.mpr fun ξ ↦
        (hasDerivAt_allocIntegrand_ξ hν₀_cont hν₁_cont hν₀_int hν₁_int hmean ξ hu_Ico).continuousAt
        ).continuousOn
  have hg_deriv : ∀ ξ ∈ Ioo (0 : ℝ) 1, HasDerivAt g (∫ u in (0 : ℝ)..1, F' ξ u) ξ := by
    intro ξ hξ
    have hF_int : IntervalIntegrable (F ξ) volume 0 1 := by
      refine intervalIntegrable_of_continuousOn_Ioo_bdd M₀ zero_le_one
        ((hF_cont ξ).mono Ioo_subset_Ico_self) fun u hu ↦ ?_
      have hFb := hF_bdd ξ ⟨hξ.1.le, hξ.2.le⟩ u ⟨hu.1.le, hu.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hFb.1]
      exact hFb.2.1
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Ioo (0 : ℝ) 1) (bound := bound)
      (isOpen_Ioo.mem_nhds hξ) ?_ hF_int (hF'_meas ξ) ?_ hbound_iv ?_).2
    · refine Eventually.of_forall fun x ↦ ?_
      rw [uIoc_of_le zero_le_one]
      exact hF_meas_Ioc x
    · filter_upwards [ae_ne_one] with u hu1 hu x hx
      rw [uIoc_of_le zero_le_one] at hu
      exact hF'_bdd x ⟨hx.1.le, hx.2.le⟩ u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    · filter_upwards [ae_ne_one] with u hu1 hu x _
      rw [uIoc_of_le zero_le_one] at hu
      exact hasDerivAt_allocIntegrand_ξ hν₀_cont hν₁_cont hν₀_int hν₁_int hmean x
        ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩
  have hg_mono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont ?_ ?_
    · rw [interior_Icc]
      exact fun ξ hξ ↦ (hg_deriv ξ hξ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro ξ hξ
      rw [(hg_deriv ξ hξ).deriv]
      exact integral_allocDeriv_nonneg hc₀ (hνξ_cont ξ)
        (hνξ_nn ξ ⟨hξ.1.le, hξ.2.le⟩) (hνξ_ge ξ ⟨hξ.1.le, hξ.2.le⟩) (hνξ_int ξ)
        hΔ_cont hΔ_int hcum
  have hg0 : g 0 = allocFunctional ν₀ := by
    have h0 : νPath ν₀ ν₁ 0 = ν₀ := by ext v; simp [νPath]
    simp [g, h0]
  have hg1 : g 1 = allocFunctional ν₁ := by
    have h1 : νPath ν₀ ν₁ 1 = ν₁ := by ext v; simp [νPath]
    simp [g, h1]
  rw [← hg0, ← hg1]
  exact hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

private theorem quantileFn_nonneg_of_mem_Ico (F : RegularValueDist) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) :
    0 ≤ F.quantileFn u :=
  F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport hu).1

private theorem exAnteUtility_eq_peaceProb_add_alloc (G : EscalationTech) (F : RegularValueDist) :
    exAnteUtility G F = peaceProb G F + allocFunctional F.quantileFn := by
  rw [exAnteUtility_eq_quantileUtility, peaceProb_eq_quantilePeaceProb]
  have hnn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ F.quantileFn u :=
    fun u hu ↦ quantileFn_nonneg_of_mem_Ico F hu
  have hσ_cont := continuousOn_quantileSurvival_of_cont F.continuousOn_quantileFn
  have hN_cont := continuousOn_tailInt_of_integrableOn F.integrableOn_quantileFn
  have hint_peace : IntervalIntegrable (fun u ↦ (1 - u) * quantileSurvival F.quantileFn u)
      volume 0 1 := by
    refine intervalIntegrable_of_continuousOn_Ioo_bdd 1 zero_le_one
      ((continuousOn_const.sub continuousOn_id).mul (hσ_cont.mono Ioo_subset_Ico_self))
      fun u hu ↦ ?_
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1u (quantileSurvival_pos _ u).le)]
    calc
      (1 - u) * quantileSurvival F.quantileFn u ≤ 1 * 1 :=
        mul_le_mul (by linarith [hu.1]) (quantileSurvival_le_one_of_nonneg hnn ⟨hu.1.le, hu.2⟩)
          (quantileSurvival_pos _ u).le zero_le_one
      _ = 1 := one_mul 1
  have hint_alloc : IntervalIntegrable
      (fun u ↦ quantileSurvival F.quantileFn u * tailInt F.quantileFn u) volume 0 1 := by
    refine intervalIntegrable_of_continuousOn_Ioo_bdd F.mean zero_le_one
      ((hσ_cont.mono Ioo_subset_Ico_self).mul (hN_cont.mono Ioo_subset_Icc_self)) fun u hu ↦ ?_
    have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hnn_prod := mul_nonneg (quantileSurvival_pos F.quantileFn u).le
      (tailInt_nonneg_of_nonneg hnn ⟨hu.1.le, hu.2.le⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_prod]
    calc
      quantileSurvival F.quantileFn u * tailInt F.quantileFn u
          ≤ 1 * ∫ v in (0 : ℝ)..1, F.quantileFn v :=
        mul_le_mul (quantileSurvival_le_one_of_nonneg hnn hu_Ico)
          (tailInt_le_integral_of_nonneg F.integrableOn_quantileFn hnn ⟨hu.1.le, hu.2.le⟩)
          (tailInt_nonneg_of_nonneg hnn ⟨hu.1.le, hu.2.le⟩) zero_le_one
      _ = F.mean := by rw [one_mul, F.mean_eq_integral_quantileFn]
  unfold quantileUtilityFunctional quantilePeaceProb quantilePeaceFunctional allocFunctional
  change (∫ u in (0 : ℝ)..1,
      quantileSurvival F.quantileFn u * (2 * (1 - u) + tailInt F.quantileFn u)) =
    2 * (∫ u in (0 : ℝ)..1, (1 - u) * quantileSurvival F.quantileFn u) +
      ∫ u in (0 : ℝ)..1, quantileSurvival F.quantileFn u * tailInt F.quantileFn u
  have hint_eq : (∫ u in (0 : ℝ)..1,
      quantileSurvival F.quantileFn u * (2 * (1 - u) + tailInt F.quantileFn u)) =
    ∫ u in (0 : ℝ)..1, (2 * ((1 - u) * quantileSurvival F.quantileFn u) +
      quantileSurvival F.quantileFn u * tailInt F.quantileFn u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [hint_eq, intervalIntegral.integral_add (hint_peace.const_mul 2) hint_alloc,
    intervalIntegral.integral_const_mul]

end WelfareHelpers

/-- **Theorem 1(ii) (core `IsNontrivialComparison` form)** (`\ref{thm:info}`, alias
`\ref{welfare}`; `main.tex`, Section 2.3, proved in Appendix B). -/
theorem thmInformationWelfare (F₀ F₁ : RegularValueDist) (G : EscalationTech)
    (hmps : IsMeanPreservingSpread F₀.μ F₁.μ) :
    exAnteUtility G F₀ ≤ exAnteUtility G F₁ ∧
      (IsNontrivialComparison F₀.μ F₁.μ → exAnteUtility G F₀ < exAnteUtility G F₁) := by
  obtain ⟨hmean, hcum⟩ := convexOrder_quantile_characterization
    F₀.measure_compl_Ici_zero F₁.measure_compl_Ici_zero
    F₀.integrable_id F₁.integrable_id hmps
  let c₀ : ℝ := min (F₀.quantileFn (1 / 2)) (F₁.quantileFn (1 / 2))
  have hc₀_pos : 0 < c₀ := lt_min
    (F₀.θMin_nonneg.trans_lt (F₀.quantileFn_mem_interiorInterval ⟨by norm_num, by norm_num⟩).1)
    (F₁.θMin_nonneg.trans_lt (F₁.quantileFn_mem_interiorInterval ⟨by norm_num, by norm_num⟩).1)
  have hge₀ : ∀ v ∈ Ico (1 / 2 : ℝ) 1, c₀ ≤ F₀.quantileFn v := fun v hv ↦
    (min_le_left _ _).trans
      (F₀.strictMonoOn_quantileFn.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hv.1], hv.2⟩ hv.1)
  have hge₁ : ∀ v ∈ Ico (1 / 2 : ℝ) 1, c₀ ≤ F₁.quantileFn v := fun v hv ↦
    (min_le_right _ _).trans
      (F₁.strictMonoOn_quantileFn.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hv.1], hv.2⟩ hv.1)
  have halloc : allocFunctional F₀.quantileFn ≤ allocFunctional F₁.quantileFn :=
    allocFunctional_le_of_cumul_nonpos hc₀_pos
      F₀.continuousOn_quantileFn F₁.continuousOn_quantileFn
      (fun u hu ↦ quantileFn_nonneg_of_mem_Ico F₀ hu)
      (fun u hu ↦ quantileFn_nonneg_of_mem_Ico F₁ hu)
      hge₀ hge₁ F₀.integrableOn_quantileFn F₁.integrableOn_quantileFn
      hmean hcum
  have hpeace := thmInformationPeace F₀ F₁ G hmps
  rw [exAnteUtility_eq_peaceProb_add_alloc G F₀, exAnteUtility_eq_peaceProb_add_alloc G F₁]
  refine ⟨add_le_add hpeace.1 halloc, fun hnt ↦ add_lt_add_of_lt_of_le (hpeace.2 hnt) halloc⟩

end Escalation
