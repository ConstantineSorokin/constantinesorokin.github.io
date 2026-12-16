/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.QuantileFoundation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Sufficient Shape Conditions for Convex Baseline Exposure (Proposition OC.1)

Proves `propSufficientShapeConditions : propSufficientShapeConditionsSpec`
(`Proposition \ref{prop:sufficient}`, `online.tex`, Online Appendix OC):

1. Equivalence of `HasConvexBaselineExposure F₀` (nondecreasing generalized failure rate
   $x \lambda_{F_0}(x)$ on $(\underline\theta_0, \bar\theta_0)$) and convexity of
   `plannedExposure F₀` ($\beta_{F_0}$) on `F₀.interiorInterval`;
2. Sufficiency of log-concave interior density (`IsLogConcaveDensity F₀`) via translation of the
   upper-tail survival integral, without smoothness assumptions on $f_0$;
3. Existence as `RegularValueDist` and verification of `HasConvexBaselineExposure` for all seven
   parametric families: rescaled $\mathrm{Beta}(a, b)$ on $[0, \bar\theta_0]$ ($a, b > 0$),
   $\mathrm{Uniform}[\underline\theta_0, \bar\theta_0]$, $\mathrm{Exponential}(r)$ ($r > 0$),
   $\mathrm{Gamma}(a, \theta)$ ($a > 0, \theta > 0$), $\mathrm{Weibull}(k, s)$ ($k, s > 0$),
   $\mathrm{Lognormal}(m, \sigma)$ ($\sigma > 0$), and $\mathrm{Pareto}(\alpha, \underline\theta_0)$
   ($\alpha > 1, \underline\theta_0 > 0$).
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Interval

/-! ## 1. Interior Convexity, Upper-Tail Survival, and Planned Exposure Derivative -/

namespace RegularValueDist

/-- `F.interiorInterval` is convex in $\mathbb R$. -/
theorem convex_interiorInterval (F : RegularValueDist) : Convex ℝ F.interiorInterval := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, interiorInterval, mem_ofPred_eq] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab
      subst hab
      simpa using hy.1
    · calc F.θMin = a * F.θMin + b * F.θMin := by linear_combination -F.θMin * hab
        _ < a * x + b * y := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.1 ha')
            (mul_le_mul_of_nonneg_left hy.1.le hb)
  · have hle : a * x + b * y ≤ max x y := by
      calc a * x + b * y ≤ a * max x y + b * max x y :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
              (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
        _ = max x y := by linear_combination max x y * hab
    refine (ENNReal.ofReal_le_ofReal hle).trans_lt ?_
    rcases max_choice x y with hmax | hmax <;> rw [hmax]
    · exact hx.2
    · exact hy.2

/-- Upper-tail Lebesgue integral representation of `F.survivalFn x` for `x ≥ F.θMin`. -/
theorem survivalFn_eq_setIntegral_upper (F : RegularValueDist) {x : ℝ} (hx : F.θMin ≤ x) :
    F.survivalFn x = ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, F.f t := by
  let U := {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}
  have hset : Ioi x ∩ F.interiorInterval = U := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, interiorInterval, mem_ofPred_eq, U]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hx.trans_lt h.1, h.2⟩⟩
  have hU_meas : MeasurableSet U := by
    rw [← hset]
    exact measurableSet_Ioi.inter F.isOpen_interiorInterval.measurableSet
  have hU_sub : U ⊆ F.interiorInterval := fun _ ht ↦ ⟨hx.trans_lt ht.1, ht.2⟩
  have hint : IntegrableOn F.f U volume := F.integrableOn_f.mono_set hU_sub
  have hnn : 0 ≤ᵐ[volume.restrict U] F.f := by
    filter_upwards [ae_restrict_mem hU_meas] with t ht
    exact (F.f_pos t (hx.trans_lt ht.1) ht.2).le
  have hprob : F.survivalFn x = (F.μ (Ioi x)).toReal := by
    rw [survivalFn, survival, cdf_eq_real, measureReal_def, ← compl_Iic,
      prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hprob, F.μ_eq_withDensity, ← interiorInterval, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hset]
  change (∫⁻ t in U, ENNReal.ofReal (F.f t)).toReal = ∫ t in U, F.f t
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hnn)]

end RegularValueDist

/-- `z ↦ z * F.hazardRate z` is interval-integrable on `[F.θMin, x]` for every
`x ∈ F.halfOpenSupport`. -/
theorem intervalIntegrable_mul_hazardRate (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.halfOpenSupport) :
    IntervalIntegrable (fun z ↦ z * F.hazardRate z) volume F.θMin x := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
  have hsub : Ioo F.θMin x ⊆ F.interiorInterval := fun z hz ↦
    ⟨hz.1, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hx.2⟩
  have hdom : IntegrableOn (fun z ↦ (x / F.survivalFn x) * F.f z) (Ioo F.θMin x) volume :=
    (F.integrableOn_f.mono_set hsub).const_mul _
  have hmeas : AEStronglyMeasurable (fun z ↦ z * F.hazardRate z)
      (volume.restrict (Ioo F.θMin x)) :=
    ((continuousOn_id.mul F.continuousOn_hazardRate).mono hsub).aestronglyMeasurable
      measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hz_int := hsub hz
  have hz_nonneg : 0 ≤ z := F.θMin_nonneg.trans hz.1.le
  have hfz_pos : 0 < F.f z := F.f_pos z hz_int.1 hz_int.2
  have hSx_pos : 0 < F.survivalFn x := F.survivalFn_pos hx.2
  have hS_le : F.survivalFn x ≤ F.survivalFn z :=
    sub_le_sub_left ((cdf F.μ).mono hz.2.le) 1
  have hzh_nn : 0 ≤ z * F.hazardRate z :=
    mul_nonneg hz_nonneg (F.hazardRate_pos hz_int).le
  rw [Real.norm_of_nonneg hzh_nn]
  dsimp only [RegularValueDist.hazardRate]
  calc z * (F.f z / F.survivalFn z)
      ≤ x * (F.f z / F.survivalFn x) := by
        refine mul_le_mul hz.2.le ?_ (div_nonneg hfz_pos.le (F.survivalFn_pos hz_int.2).le)
          (hz_nonneg.trans hz.2.le)
        exact div_le_div_of_nonneg_left hfz_pos.le hSx_pos hS_le
    _ = (x / F.survivalFn x) * F.f z := by ring

/-- `plannedExposure F` has derivative `x * F.hazardRate x` at every interior point
`x ∈ F.interiorInterval`. -/
theorem hasDerivAt_plannedExposure (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.interiorInterval) :
    HasDerivAt (plannedExposure F) (x * F.hazardRate x) x := by
  have hint := intervalIntegrable_mul_hazardRate F ⟨hx.1.le, hx.2⟩
  have hnhds := F.isOpen_interiorInterval.mem_nhds hx
  have hcont_on : ContinuousOn (fun z ↦ z * F.hazardRate z) F.interiorInterval :=
    continuousOn_id.mul F.continuousOn_hazardRate
  have hmeas : StronglyMeasurableAtFilter (fun z ↦ z * F.hazardRate z) (𝓝 x) volume :=
    ⟨F.interiorInterval, hnhds,
      hcont_on.aestronglyMeasurable F.isOpen_interiorInterval.measurableSet⟩
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hcont_on.continuousAt hnhds)

/-- **Conjunct 1 of Proposition OC.1:** `HasConvexBaselineExposure F₀` is equivalent to convexity of
`plannedExposure F₀` on `F₀.interiorInterval`. -/
theorem hasConvexBaselineExposure_iff_convexOn (F₀ : RegularValueDist) :
    HasConvexBaselineExposure F₀ ↔ ConvexOn ℝ F₀.interiorInterval (plannedExposure F₀) := by
  have hdiffAt : ∀ x ∈ F₀.interiorInterval, DifferentiableAt ℝ (plannedExposure F₀) x :=
    fun _ hx ↦ (hasDerivAt_plannedExposure F₀ hx).differentiableAt
  have hdiffOn : DifferentiableOn ℝ (plannedExposure F₀) F₀.interiorInterval :=
    fun x hx ↦ (hdiffAt x hx).differentiableWithinAt
  have hderiv_eq : EqOn (deriv (plannedExposure F₀)) (fun x ↦ x * F₀.hazardRate x)
      F₀.interiorInterval :=
    fun _ hx ↦ (hasDerivAt_plannedExposure F₀ hx).deriv
  have hint_eq : interior F₀.interiorInterval = F₀.interiorInterval :=
    F₀.isOpen_interiorInterval.interior_eq
  refine ⟨fun hmono ↦ ?_, fun hconv ↦ ?_⟩
  · refine MonotoneOn.convexOn_of_deriv F₀.convex_interiorInterval hdiffOn.continuousOn
      (by rwa [hint_eq]) ?_
    rw [hint_eq]
    exact hmono.congr hderiv_eq.symm
  · exact (hconv.monotoneOn_deriv hdiffAt).congr hderiv_eq

/-! ## 2. Log-Concave Densities Imply Increasing Hazard and IGFR -/

/-- If `F₀` has a log-concave density on `F₀.interiorInterval`, then its hazard rate
`F₀.hazardRate` is nondecreasing on `F₀.interiorInterval`. -/
theorem IsLogConcaveDensity.monotoneOn_hazardRate {F₀ : RegularValueDist}
    (hlc : IsLogConcaveDensity F₀) :
    MonotoneOn F₀.hazardRate F₀.interiorInterval := by
  intro x₁ hx₁ x₂ hx₂ hx
  rcases hx.eq_or_lt with rfl | h₁₂
  · rfl
  let Δ := x₂ - x₁
  have hΔ : 0 < Δ := sub_pos.mpr h₁₂
  let S₁ := {s : ℝ | x₁ < s ∧ ENNReal.ofReal s < F₀.θMax}
  let S₂ := {t : ℝ | x₂ < t ∧ ENNReal.ofReal t < F₀.θMax}
  let S₁' := {s : ℝ | x₁ < s ∧ ENNReal.ofReal (s + Δ) < F₀.θMax}
  have hS₁_meas : MeasurableSet S₁ :=
    measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hS₁'_meas : MeasurableSet S₁' :=
    measurableSet_Ioi.inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.add_const Δ))
        measurable_const)
  have hS₁_sub : S₁ ⊆ F₀.interiorInterval := fun _ hs ↦ ⟨hx₁.1.trans hs.1, hs.2⟩
  have hS₂_sub : S₂ ⊆ F₀.interiorInterval := fun _ ht ↦ ⟨hx₂.1.trans ht.1, ht.2⟩
  have hS₁'_sub : S₁' ⊆ S₁ := fun s hs ↦
    ⟨hs.1, (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hs.2⟩
  have himg : (fun s : ℝ ↦ s + Δ) '' S₁' = S₂ := by
    ext t
    simp only [mem_image, S₁', S₂, mem_ofPred_eq]
    refine ⟨fun ⟨s, ⟨hs1, hs2⟩, hst⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ⟨t - Δ, ?_, sub_add_cancel t Δ⟩⟩
    · subst hst; exact ⟨by dsimp [Δ]; linarith, hs2⟩
    · rw [sub_add_cancel]; exact ⟨by dsimp [Δ]; linarith, ht2⟩
  have hφ_deriv : ∀ s ∈ S₁', HasDerivWithinAt (fun u : ℝ ↦ u + Δ) 1 S₁' s :=
    fun s _ ↦ ((hasDerivAt_id s).add_const Δ).hasDerivWithinAt
  have hφ_inj : InjOn (fun u : ℝ ↦ u + Δ) S₁' := (add_left_injective Δ).injOn
  have hshift_eq : ∫ t in S₂, F₀.f t = ∫ s in S₁', F₀.f (s + Δ) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul hS₁'_meas hφ_deriv hφ_inj F₀.f]
    simp
  have hshift_int : IntegrableOn (fun s ↦ F₀.f (s + Δ)) S₁' volume := by
    have hint₂ : IntegrableOn F₀.f ((fun s : ℝ ↦ s + Δ) '' S₁') volume := by
      rw [himg]; exact F₀.integrableOn_f.mono_set hS₂_sub
    simpa using (integrableOn_image_iff_integrableOn_abs_deriv_smul hS₁'_meas hφ_deriv hφ_inj
      F₀.f).mp hint₂
  have hpt : ∀ s ∈ S₁', F₀.f x₁ * F₀.f (s + Δ) ≤ F₀.f x₂ * F₀.f s := by
    intro s hs
    have hs_mem : s ∈ F₀.interiorInterval := hS₁_sub (hS₁'_sub hs)
    have hsΔ_mem : s + Δ ∈ F₀.interiorInterval := ⟨by linarith [hx₁.1, hs.1], hs.2⟩
    let L := s - x₁ + Δ
    have hL : 0 < L := by dsimp [L]; linarith [hs.1]
    let p := (s - x₁) / L
    let q := Δ / L
    have hp_nn : 0 ≤ p := div_nonneg (sub_pos.mpr hs.1).le hL.le
    have hq_nn : 0 ≤ q := div_nonneg hΔ.le hL.le
    have hpq : p + q = 1 := by
      dsimp only [p, q]
      rw [← add_div, div_self hL.ne']
    have hqp : q + p = 1 := by linarith
    have hcomb_s : q • x₁ + p • (s + Δ) = s := by
      simp only [smul_eq_mul, p, q]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL.ne']
      dsimp only [L]
      ring
    have hcomb_x₂ : p • x₁ + q • (s + Δ) = x₂ := by
      simp only [smul_eq_mul, p, q]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL.ne']
      dsimp only [L, Δ]
      ring
    have hc1 := hlc.2 hx₁ hsΔ_mem hq_nn hp_nn hqp
    rw [hcomb_s] at hc1
    have hc2 := hlc.2 hx₁ hsΔ_mem hp_nn hq_nn hpq
    rw [hcomb_x₂] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    have hlog_le : Real.log (F₀.f x₁) + Real.log (F₀.f (s + Δ)) ≤
        Real.log (F₀.f x₂) + Real.log (F₀.f s) := by
      calc Real.log (F₀.f x₁) + Real.log (F₀.f (s + Δ))
          = (q * Real.log (F₀.f x₁) + p * Real.log (F₀.f (s + Δ))) +
              (p * Real.log (F₀.f x₁) + q * Real.log (F₀.f (s + Δ))) := by
              linear_combination (Real.log (F₀.f x₁) + Real.log (F₀.f (s + Δ))) * hpq.symm
        _ ≤ Real.log (F₀.f s) + Real.log (F₀.f x₂) := add_le_add hc1 hc2
        _ = Real.log (F₀.f x₂) + Real.log (F₀.f s) := add_comm _ _
    have hfx₁ := F₀.f_pos x₁ hx₁.1 hx₁.2
    have hfx₂ := F₀.f_pos x₂ hx₂.1 hx₂.2
    have hfs := F₀.f_pos s hs_mem.1 hs_mem.2
    have hfsΔ := F₀.f_pos (s + Δ) hsΔ_mem.1 hsΔ_mem.2
    rw [← Real.log_mul hfx₁.ne' hfsΔ.ne', ← Real.log_mul hfx₂.ne' hfs.ne'] at hlog_le
    exact (Real.log_le_log_iff (mul_pos hfx₁ hfsΔ) (mul_pos hfx₂ hfs)).mp hlog_le
  have hint_S₁ : IntegrableOn (fun s ↦ F₀.f x₂ * F₀.f s) S₁ volume :=
    (F₀.integrableOn_f.mono_set hS₁_sub).const_mul _
  have hnn_S₁ : 0 ≤ᵐ[volume.restrict S₁] fun s ↦ F₀.f x₂ * F₀.f s := by
    filter_upwards [ae_restrict_mem hS₁_meas] with s hs
    exact mul_nonneg (F₀.f_pos x₂ hx₂.1 hx₂.2).le
      (F₀.f_pos s (hS₁_sub hs).1 (hS₁_sub hs).2).le
  have hmul_le : F₀.f x₁ * F₀.survivalFn x₂ ≤ F₀.f x₂ * F₀.survivalFn x₁ := by
    rw [F₀.survivalFn_eq_setIntegral_upper hx₂.1.le, F₀.survivalFn_eq_setIntegral_upper hx₁.1.le]
    change F₀.f x₁ * ∫ t in S₂, F₀.f t ≤ F₀.f x₂ * ∫ s in S₁, F₀.f s
    rw [hshift_eq, ← integral_const_mul, ← integral_const_mul]
    calc ∫ s in S₁', F₀.f x₁ * F₀.f (s + Δ)
        ≤ ∫ s in S₁', F₀.f x₂ * F₀.f s :=
          setIntegral_mono_on (hshift_int.const_mul _) (hint_S₁.mono_set hS₁'_sub) hS₁'_meas hpt
      _ ≤ ∫ s in S₁, F₀.f x₂ * F₀.f s :=
          setIntegral_mono_set hint_S₁ hnn_S₁ hS₁'_sub.eventuallyLE
  exact (div_le_div_iff₀ (F₀.survivalFn_pos hx₁.2) (F₀.survivalFn_pos hx₂.2)).mpr hmul_le

/-- **Conjunct 2 of Proposition OC.1:** Log-concavity of the interior density implies
`HasConvexBaselineExposure`. -/
theorem IsLogConcaveDensity.hasConvexBaselineExposure {F₀ : RegularValueDist}
    (hlc : IsLogConcaveDensity F₀) :
    HasConvexBaselineExposure F₀ := by
  intro x₁ hx₁ x₂ hx₂ hx
  exact mul_le_mul hx (hlc.monotoneOn_hazardRate hx₁ hx₂ hx) (F₀.hazardRate_pos hx₁).le
    (F₀.θMin_nonneg.trans (hx₁.1.le.trans hx))

/-! ## 3. General Constructors for Normalized and Unnormalized Parametric Kernels -/

private theorem mul_rpow_self {x p : ℝ} (hx : 0 < x) : x * x ^ p = x ^ (1 + p) := by
  nth_rw 1 [← Real.rpow_one x]
  rw [← Real.rpow_add hx]

private theorem interiorSet_ofReal_eq_Ioo {a b : ℝ} (hb : 0 < b) :
    {x : ℝ | a < x ∧ ENNReal.ofReal x < ENNReal.ofReal b} = Ioo a b := by
  ext x
  simp [ENNReal.ofReal_lt_ofReal_iff hb]

private theorem interiorSet_top_eq_Ioi (a : ℝ) :
    {x : ℝ | a < x ∧ ENNReal.ofReal x < (⊤ : ℝ≥0∞)} = Ioi a := by
  ext x
  simp [ENNReal.ofReal_lt_top]

/-- Constructs a `RegularValueDist` from an already-normalized positive continuous density `f` on
`{x | θMin < x ∧ ENNReal.ofReal x < θMax}` with finite first moment. -/
private def mkRegularValueDistOfNormalized (θMin : ℝ) (hθMin : 0 ≤ θMin) (θMax : ℝ≥0∞)
    (hθMax : ENNReal.ofReal θMin < θMax) (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax})
    (hf_pos : ∀ x, θMin < x → ENNReal.ofReal x < θMax → 0 < f x)
    (hf_int : IntegrableOn f {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax} volume)
    (hf_prob : ∫ x in {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax}, f x = 1)
    (hf_mean : IntegrableOn (fun x ↦ x * f x)
      {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax} volume) :
    RegularValueDist := by
  let S := {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hnn : 0 ≤ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_mem hS_meas] with x hx using (hf_pos x hx.1 hx.2).le
  refine
    { μ := (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (f x))
      θMin := θMin
      θMax := θMax
      f := f
      isProb := ⟨?_⟩
      θMin_nonneg := hθMin
      θMin_lt_θMax := hθMax
      integrable_id := ?_
      μ_eq_withDensity := rfl
      f_continuousOn := hf_cont
      f_pos := hf_pos }
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hnn, hf_prob, ENNReal.ofReal_one]
  · refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hd_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict S) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hf_cont.aemeasurable hS_meas)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hd_meas continuous_enorm.measurable.aemeasurable]
    have hcongr : ((fun x ↦ ENNReal.ofReal (f x)) * fun x ↦ ‖x‖ₑ) =ᵐ[volume.restrict S]
        fun x ↦ ‖x * f x‖ₑ := by
      filter_upwards [ae_restrict_mem hS_meas] with x hx
      simp only [Pi.mul_apply]
      have hx_nn : 0 ≤ x := hθMin.trans hx.1.le
      have hfx_nn : 0 ≤ f x := (hf_pos x hx.1 hx.2).le
      rw [Real.enorm_eq_ofReal hx_nn, Real.enorm_eq_ofReal (mul_nonneg hx_nn hfx_nn),
        ← ENNReal.ofReal_mul hfx_nn, mul_comm]
    rw [lintegral_congr_ae hcongr]
    exact hf_mean.hasFiniteIntegral

/-- Constructs a `RegularValueDist` and its normalizing constant `c > 0` from an unnormalized
positive continuous kernel `w` with finite integral and finite first-moment integral. -/
private theorem exists_regularValueDist_of_unnormalized (θMin : ℝ) (hθMin : 0 ≤ θMin)
    (θMax : ℝ≥0∞) (hθMax : ENNReal.ofReal θMin < θMax) (w : ℝ → ℝ)
    (hw_cont : ContinuousOn w {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax})
    (hw_pos : ∀ x, θMin < x → ENNReal.ofReal x < θMax → 0 < w x)
    (hw_int : IntegrableOn w {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax} volume)
    (hw_mean : IntegrableOn (fun x ↦ x * w x)
      {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax} volume) :
    ∃ (F₀ : RegularValueDist) (c : ℝ), 0 < c ∧ F₀.θMin = θMin ∧ F₀.θMax = θMax ∧
      ∀ x, θMin < x → ENNReal.ofReal x < θMax → F₀.f x = c * w x := by
  let S := {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hex_Ioo : ∃ b, θMin < b ∧ Ioo θMin b ⊆ S := by
    by_cases htop : θMax = ⊤
    · refine ⟨θMin + 1, lt_add_one θMin, fun t ht ↦ ⟨ht.1, ?_⟩⟩
      simp [htop]
    · have hlt : θMin < θMax.toReal := by
        by_contra hle
        exact not_le_of_gt hθMax
          ((ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hle)))
      refine ⟨θMax.toReal, hlt, fun t ht ↦ ⟨ht.1, ?_⟩⟩
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hθMin.trans ht.1.le)).mpr ht.2
  obtain ⟨b, hb, hsub_b⟩ := hex_Ioo
  let a' := (2 * θMin + b) / 3
  let b' := (θMin + 2 * b) / 3
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hIcc_sub : Icc a' b' ⊆ S := fun t ht ↦
    hsub_b ⟨by dsimp [a'] at ht; linarith [ht.1], by dsimp [b'] at ht; linarith [ht.2]⟩
  have hZ_pos : 0 < ∫ x in S, w x := by
    have hint_ab : IntervalIntegrable w volume a' b' :=
      (hw_cont.mono ((uIcc_of_le ha'b'.le).trans_subset hIcc_sub)).intervalIntegrable
    have hpos_ab : 0 < ∫ x in a'..b', w x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint_ab
        (fun x hx ↦ hw_pos x (hIcc_sub (Ioo_subset_Icc_self hx)).1
          (hIcc_sub (Ioo_subset_Icc_self hx)).2) ha'b'
    rw [intervalIntegral.integral_of_le ha'b'.le] at hpos_ab
    have hnn : 0 ≤ᵐ[volume.restrict S] w := by
      filter_upwards [ae_restrict_mem hS_meas] with x hx using (hw_pos x hx.1 hx.2).le
    exact hpos_ab.trans_le
      (setIntegral_mono_set hw_int hnn (Ioc_subset_Icc_self.trans hIcc_sub).eventuallyLE)
  let c := (∫ x in S, w x)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hZ_pos
  have hf_prob : ∫ x in S, c * w x = 1 := by
    rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
  have hf_mean : IntegrableOn (fun x ↦ x * (c * w x)) S volume := by
    have heq : (fun x ↦ x * (c * w x)) = fun x ↦ c * (x * w x) := by ext x; ring
    rw [heq]
    exact hw_mean.const_mul c
  let F₀ := mkRegularValueDistOfNormalized θMin hθMin θMax hθMax (fun x ↦ c * w x)
    (continuousOn_const.mul hw_cont)
    (fun x hx1 hx2 ↦ mul_pos hc_pos (hw_pos x hx1 hx2))
    (hw_int.const_mul c) hf_prob hf_mean
  exact ⟨F₀, c, hc_pos, rfl, rfl, fun _ _ _ ↦ rfl⟩

/-! ## 4. Parametric Families: Uniform, Exponential, and Gamma (via Log-Concavity) -/

/-- Existence of a `RegularValueDist` realizing `IsUniformDist F₀ θMin θMax`. -/
theorem exists_isUniformDist {θMin θMax : ℝ} (hθMin : 0 ≤ θMin) (hθ : θMin < θMax) :
    ∃ F₀ : RegularValueDist, IsUniformDist F₀ θMin θMax := by
  have hθMax_pos : 0 < θMax := hθMin.trans_lt hθ
  have hS : {x : ℝ | θMin < x ∧ ENNReal.ofReal x < ENNReal.ofReal θMax} = Ioo θMin θMax :=
    interiorSet_ofReal_eq_Ioo hθMax_pos
  have hlt : ENNReal.ofReal θMin < ENNReal.ofReal θMax :=
    (ENNReal.ofReal_lt_ofReal_iff hθMax_pos).mpr hθ
  have hw_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo θMin θMax) volume := by
    rw [integrableOn_const_iff]
    right
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hw_mean : IntegrableOn (fun x : ℝ ↦ x * 1) (Ioo θMin θMax) volume :=
    (continuousOn_id.mul continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨F₀, c, hc, hmin, hmax, hf⟩ := exists_regularValueDist_of_unnormalized
    θMin hθMin (ENNReal.ofReal θMax) hlt (fun _ ↦ 1)
    (by rw [hS]; exact continuousOn_const)
    (fun _ _ _ ↦ zero_lt_one)
    (by rwa [hS]) (by rwa [hS])
  refine ⟨F₀, hθMin, hθ, hmin, hmax, c, hc, fun x hx ↦ ?_⟩
  have hx' : x ∈ {y : ℝ | θMin < y ∧ ENNReal.ofReal y < ENNReal.ofReal θMax} := hS.symm ▸ hx
  simpa using hf x hx'.1 hx'.2

/-- Uniform distributions satisfy `HasConvexBaselineExposure`. -/
theorem IsUniformDist.hasConvexBaselineExposure {F₀ : RegularValueDist} {θMin θMax : ℝ}
    (hF : IsUniformDist F₀ θMin θMax) :
    HasConvexBaselineExposure F₀ := by
  rcases hF with ⟨hθMin, hθ, hmin, hmax, c, _, hfc⟩
  have hθMax_pos : 0 < θMax := hθMin.trans_lt hθ
  have hS : F₀.interiorInterval = Ioo θMin θMax := by
    simp [RegularValueDist.interiorInterval, hmin, hmax, interiorSet_ofReal_eq_Ioo hθMax_pos]
  have hlc : IsLogConcaveDensity F₀ := by
    refine (concaveOn_const (Real.log c) F₀.convex_interiorInterval).congr ?_
    intro x hx
    rw [hS] at hx
    dsimp only
    rw [hfc x hx]
  exact hlc.hasConvexBaselineExposure

/-- Exact density constant `(θMax - θMin)⁻¹` of a `RegularValueDist` satisfying
`IsUniformDist F₀ θMin θMax`. -/
theorem IsUniformDist.f_eq {F₀ : RegularValueDist} {θMin θMax : ℝ}
    (hF : IsUniformDist F₀ θMin θMax) {x : ℝ} (hx : x ∈ Ioo θMin θMax) :
    F₀.f x = (θMax - θMin)⁻¹ := by
  rcases hF with ⟨hθMin, hθ, hmin, hmax, c, _, hfc⟩
  have hθMax_pos : 0 < θMax := hθMin.trans_lt hθ
  have hS : F₀.interiorInterval = Ioo θMin θMax := by
    simp [RegularValueDist.interiorInterval, hmin, hmax, interiorSet_ofReal_eq_Ioo hθMax_pos]
  have h1 : ∫ t in Ioo θMin θMax, F₀.f t = 1 := by
    rw [← hS]; exact F₀.integral_f_eq_one
  have hc_int : ∫ t in Ioo θMin θMax, F₀.f t = c * (θMax - θMin) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hfc t ht), setIntegral_const,
      Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hθ).le, smul_eq_mul,
      mul_comm]
  have hc_eq : c = (θMax - θMin)⁻¹ := by
    rw [hc_int] at h1
    exact eq_inv_of_mul_eq_one_left h1
  rw [hfc x hx, hc_eq]

/-- Exact CDF `(x - θMin) / (θMax - θMin)` on `[θMin, θMax]` for `IsUniformDist`. -/
theorem IsUniformDist.cdfFn_eq {F₀ : RegularValueDist} {θMin θMax : ℝ}
    (hF : IsUniformDist F₀ θMin θMax) {x : ℝ} (hx : x ∈ Icc θMin θMax) :
    F₀.cdfFn x = (x - θMin) / (θMax - θMin) := by
  rcases hF with ⟨hθMin, hθ, hmin, hmax, c, hc, hfc⟩
  have hF' : IsUniformDist F₀ θMin θMax := ⟨hθMin, hθ, hmin, hmax, c, hc, hfc⟩
  have hx_supp : x ∈ F₀.supportInterval :=
    ⟨hmin ▸ hx.1, hmax ▸ ENNReal.ofReal_le_ofReal hx.2⟩
  rw [F₀.cdfFn_eq_integral hx_supp, hmin, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hF'.f_eq ⟨ht.1, ht.2.trans_le hx.2⟩),
    setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1), smul_eq_mul, div_eq_mul_inv]

/-- Exact quantile function `θMin + u * (θMax - θMin)` on `[0, 1]` for `IsUniformDist`. -/
theorem IsUniformDist.quantileFn_eq {F₀ : RegularValueDist} {θMin θMax : ℝ}
    (hF : IsUniformDist F₀ θMin θMax) {u : ℝ} (hu : u ∈ Icc 0 1) :
    F₀.quantileFn u = θMin + u * (θMax - θMin) := by
  rcases hF with ⟨hθMin, hθ, hmin, hmax, c, hc, hfc⟩
  have hF' : IsUniformDist F₀ θMin θMax := ⟨hθMin, hθ, hmin, hmax, c, hc, hfc⟩
  let x := θMin + u * (θMax - θMin)
  have hx : x ∈ Icc θMin θMax :=
    ⟨by dsimp [x]; nlinarith [hu.1], by dsimp [x]; nlinarith [hu.2]⟩
  have hcdf : F₀.cdfFn x = u := by
    rw [hF'.cdfFn_eq hx]
    dsimp [x]
    field_simp [(sub_pos.mpr hθ).ne']
    ring
  conv_lhs => rw [← hcdf]
  exact F₀.quantileFn_cdfFn ⟨hmin ▸ hx.1, hmax ▸ ENNReal.ofReal_le_ofReal hx.2⟩

/-- Exact mean `(θMin + θMax) / 2` for `IsUniformDist` (useful for narrow-interval degenerate
limits as `θMax - θMin → 0`). -/
theorem IsUniformDist.mean_eq {F₀ : RegularValueDist} {θMin θMax : ℝ}
    (hF : IsUniformDist F₀ θMin θMax) :
    F₀.mean = (θMin + θMax) / 2 := by
  rcases hF with ⟨hθMin, hθ, hmin, hmax, c, hc, hfc⟩
  have hF' : IsUniformDist F₀ θMin θMax := ⟨hθMin, hθ, hmin, hmax, c, hc, hfc⟩
  have hθMax_pos : 0 < θMax := hθMin.trans_lt hθ
  have hS : F₀.interiorInterval = Ioo θMin θMax := by
    simp [RegularValueDist.interiorInterval, hmin, hmax, interiorSet_ofReal_eq_Ioo hθMax_pos]
  rw [RegularValueDist.mean, F₀.integral_eq_integral_f (fun x ↦ x), hS,
    setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ congr_arg (x * ·) (hF'.f_eq hx)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.le,
    intervalIntegral.integral_mul_const]
  have hid : ∫ x in θMin..θMax, x = (θMax ^ 2 - θMin ^ 2) / 2 := by
    have hderiv : ∀ x ∈ [[θMin, θMax]], HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.intervalIntegrable θMin θMax)]
    ring
  rw [hid]
  field_simp [(sub_pos.mpr hθ).ne']
  ring

private theorem integrableOn_rpow_mul_exp_div {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    IntegrableOn (fun x ↦ x ^ (s - 1) * Real.exp (-x / θ)) (Ioi 0) volume := by
  have hγ := Real.GammaIntegral_convergent hs
  have hcomp : IntegrableOn (fun x ↦ Real.exp (-(θ⁻¹ * x)) * (θ⁻¹ * x) ^ (s - 1))
      (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun y ↦ Real.exp (-y) * y ^ (s - 1)) 0
      (inv_pos.mpr hθ)).mpr (by simpa [mul_zero] using hγ)
  refine IntegrableOn.congr_fun (hcomp.const_mul (θ ^ (s - 1))) (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : 0 < x := hx
  rw [Real.mul_rpow (inv_pos.mpr hθ).le hx_pos.le, Real.inv_rpow hθ.le]
  have hθ_pow_ne : θ ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hθ (s - 1)).ne'
  have hdiv : -(θ⁻¹ * x) = -x / θ := by ring
  rw [hdiv]
  field_simp [hθ_pow_ne]

/-- Existence of a `RegularValueDist` realizing `IsExponentialDist F₀ r`. -/
theorem exists_isExponentialDist {r : ℝ} (hr : 0 < r) :
    ∃ F₀ : RegularValueDist, IsExponentialDist F₀ r := by
  have hS := interiorSet_top_eq_Ioi 0
  have hf_int : IntegrableOn (fun x ↦ r * Real.exp (-r * x)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).const_mul r
  have hf_prob : ∫ x in Ioi (0 : ℝ), r * Real.exp (-r * x) = 1 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr) 0]
    simp [hr.ne']
  have hf_mean : IntegrableOn (fun x ↦ x * (r * Real.exp (-r * x))) (Ioi 0) volume := by
    have hγ := integrableOn_rpow_mul_exp_div zero_lt_two (inv_pos.mpr hr)
    refine IntegrableOn.congr_fun (hγ.const_mul r) (fun x _ ↦ ?_) measurableSet_Ioi
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    have hdiv : -x / r⁻¹ = -r * x := by field_simp [hr.ne']
    rw [h1, Real.rpow_one, hdiv]
    ring
  let F₀ := mkRegularValueDistOfNormalized 0 le_rfl ⊤ (by simp)
    (fun x ↦ r * Real.exp (-r * x))
    (by
      rw [hS]
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        |>.continuousOn)
    (fun x _ _ ↦ mul_pos hr (Real.exp_pos _))
    (by rwa [hS]) (by rwa [hS]) (by rwa [hS])
  exact ⟨F₀, hr, rfl, rfl, fun _ _ ↦ rfl⟩

/-- Exponential distributions satisfy `HasConvexBaselineExposure`. -/
theorem IsExponentialDist.hasConvexBaselineExposure {F₀ : RegularValueDist} {r : ℝ}
    (hF : IsExponentialDist F₀ r) :
    HasConvexBaselineExposure F₀ := by
  rcases hF with ⟨hr, hmin, hmax, hfr⟩
  have hS : F₀.interiorInterval = Ioi 0 := by
    ext x; simp [RegularValueDist.interiorInterval, hmin, hmax]
  have hlc : IsLogConcaveDensity F₀ := by
    rw [IsLogConcaveDensity, hS]
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hcomb_pos : 0 < a • x + b • y := convex_Ioi (0 : ℝ) hx hy ha hb hab
    simp only [smul_eq_mul] at hcomb_pos ⊢
    rw [hfr x hx_pos, hfr y hy_pos, hfr (a * x + b * y) hcomb_pos,
      Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_mul hr.ne' (Real.exp_pos _).ne',
      Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, Real.log_exp]
    exact le_of_eq (by linear_combination Real.log r * hab)
  exact hlc.hasConvexBaselineExposure

/-- Existence of a `RegularValueDist` realizing `IsGammaDist F₀ a θ`. -/
theorem exists_isGammaDist {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    ∃ F₀ : RegularValueDist, IsGammaDist F₀ a θ := by
  have hS := interiorSet_top_eq_Ioi 0
  let w := fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-x / θ)
  have hw_cont : ContinuousOn w (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).mul
      (Real.continuous_exp.comp (continuous_id.neg.div_const θ)).continuousOn
  have hw_int : IntegrableOn w (Ioi 0) volume := integrableOn_rpow_mul_exp_div ha hθ
  have hw_mean : IntegrableOn (fun x ↦ x * w x) (Ioi 0) volume := by
    have hγ := integrableOn_rpow_mul_exp_div (add_pos ha zero_lt_one) hθ
    refine hγ.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only [w]
    rw [add_sub_cancel_right, ← mul_assoc, mul_rpow_self hx]
    ring_nf
  obtain ⟨F₀, c, hc, hmin, hmax, hf⟩ := exists_regularValueDist_of_unnormalized
    0 le_rfl ⊤ (by simp) w
    (by rwa [hS])
    (fun x hx _ ↦ mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))
    (by rwa [hS]) (by rwa [hS])
  refine ⟨F₀, ha, hθ, hmin, hmax, c, hc, fun x hx ↦ ?_⟩
  simpa [w, mul_assoc] using hf x hx ENNReal.ofReal_lt_top

/-- Gamma distributions with shape `a > 0` and scale `θ > 0` satisfy
`HasConvexBaselineExposure`. -/
theorem IsGammaDist.hasConvexBaselineExposure {F₀ : RegularValueDist} {a θ : ℝ}
    (hF : IsGammaDist F₀ a θ) :
    HasConvexBaselineExposure F₀ := by
  rcases hF with ⟨ha, hθ, hmin, hmax, c, hc, hfg⟩
  have _ := ha
  have hS : F₀.interiorInterval = Ioi 0 := by
    ext x; simp [RegularValueDist.interiorInterval, hmin, hmax]
  let K : ℝ → ℝ → ℝ := fun x u ↦ Real.exp (a * u - x * (Real.exp u - 1) / θ)
  have hinv_rep : ∀ x > 0,
      (x * F₀.hazardRate x)⁻¹ = ∫ u in Ioi (0 : ℝ), K x u ∧
        IntegrableOn (K x) (Ioi 0) volume := by
    intro x hx
    have hsurv : F₀.survivalFn x = ∫ y in Ioi x, F₀.f y := by
      rw [F₀.survivalFn_eq_setIntegral_upper (hmin ▸ hx.le), hmax, interiorSet_top_eq_Ioi]
    have hf_Ioi_x : IntegrableOn F₀.f (Ioi x) volume := by
      refine F₀.integrableOn_f.mono_set (fun y hy ↦ ?_)
      rw [hS]; exact hx.trans hy
    have hf_mul_int : IntegrableOn (fun z ↦ F₀.f (x * z)) (Ioi 1) volume :=
      (integrableOn_Ioi_comp_mul_left_iff F₀.f 1 hx).mpr (by simpa using hf_Ioi_x)
    have hf_exp_int : IntegrableOn (fun u ↦ Real.exp u * F₀.f (x * Real.exp u))
        (Ioi 0) volume := by
      simpa [Real.exp_zero] using
        (integrableOn_comp_exp_Ioi (fun z ↦ F₀.f (x * z)) 0).mpr (by simpa using hf_mul_int)
    have hsub1 : ∫ y in Ioi x, F₀.f y = x * ∫ z in Ioi (1 : ℝ), F₀.f (x * z) := by
      simpa [mul_one] using (integral_comp_mul_left_Ioi' F₀.f 1 hx).symm
    have hsub2 : ∫ z in Ioi (1 : ℝ), F₀.f (x * z) =
        ∫ u in Ioi (0 : ℝ), Real.exp u * F₀.f (x * Real.exp u) := by
      simpa [Real.exp_zero] using (integral_comp_exp_Ioi (fun z ↦ F₀.f (x * z)) 0).symm
    have hrpow_f : ∀ z > 0, z * F₀.f z = c * z ^ a * Real.exp (-z / θ) := by
      intro z hz
      rw [hfg z hz]
      have hrp : z * z ^ (a - 1) = z ^ a := by
        rw [mul_rpow_self hz]
        ring_nf
      calc z * (c * z ^ (a - 1) * Real.exp (-z / θ))
          = c * (z * z ^ (a - 1)) * Real.exp (-z / θ) := by ring
        _ = c * z ^ a * Real.exp (-z / θ) := by rw [hrp]
    have hK_congr : EqOn (fun u ↦ (x * F₀.f x)⁻¹ * (x * (Real.exp u * F₀.f (x * Real.exp u))))
        (K x) (Ioi 0) := by
      intro u _
      have heu_pos : 0 < Real.exp u := Real.exp_pos u
      have hxe_pos : 0 < x * Real.exp u := mul_pos hx heu_pos
      have hnum : x * (Real.exp u * F₀.f (x * Real.exp u)) =
          c * x ^ a * Real.exp (a * u) * Real.exp (-(x * Real.exp u) / θ) := by
        have h1 := hrpow_f (x * Real.exp u) hxe_pos
        have hrp : (x * Real.exp u) ^ a = x ^ a * Real.exp (a * u) := by
          rw [Real.mul_rpow hx.le heu_pos.le, Real.rpow_def_of_pos heu_pos, Real.log_exp,
            mul_comm u a]
        calc x * (Real.exp u * F₀.f (x * Real.exp u))
            = (x * Real.exp u) * F₀.f (x * Real.exp u) := by ring
          _ = c * (x * Real.exp u) ^ a * Real.exp (-(x * Real.exp u) / θ) := h1
          _ = c * x ^ a * Real.exp (a * u) * Real.exp (-(x * Real.exp u) / θ) := by
              rw [hrp]; ring
      dsimp only [K]
      rw [hnum, hrpow_f x hx]
      have hc_ne : c ≠ 0 := hc.ne'
      have hxa_ne : x ^ a ≠ 0 := (Real.rpow_pos_of_pos hx a).ne'
      have hexp_ne : Real.exp (-x / θ) ≠ 0 := (Real.exp_pos _).ne'
      have hratio :
          (c * x ^ a * Real.exp (-x / θ))⁻¹ *
            (c * x ^ a * Real.exp (a * u) * Real.exp (-(x * Real.exp u) / θ)) =
            Real.exp (a * u + (-(x * Real.exp u) / θ - (-x / θ))) := by
        rw [Real.exp_add, Real.exp_sub]
        field_simp [hc_ne, hxa_ne, hexp_ne]
      rw [hratio]
      congr 1
      field_simp [hθ.ne']
      ring
    have hK_int : IntegrableOn (K x) (Ioi 0) volume :=
      IntegrableOn.congr_fun ((hf_exp_int.const_mul x).const_mul (x * F₀.f x)⁻¹)
        hK_congr measurableSet_Ioi
    refine ⟨?_, hK_int⟩
    have hinv_eq : (x * F₀.hazardRate x)⁻¹ = (x * F₀.f x)⁻¹ * F₀.survivalFn x := by
      dsimp only [RegularValueDist.hazardRate]
      field_simp [hx.ne', (F₀.f_pos x (hmin ▸ hx) (hmax ▸ ENNReal.ofReal_lt_top)).ne',
        (F₀.survivalFn_pos (hmax ▸ ENNReal.ofReal_lt_top)).ne']
    rw [hinv_eq, hsurv, hsub1, hsub2, ← integral_const_mul x, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hK_congr
  intro x₁ hx₁ x₂ hx₂ hx
  have hx₁_pos : 0 < x₁ := by rwa [hS] at hx₁
  have hx₂_pos : 0 < x₂ := by rwa [hS] at hx₂
  have hpos₁ : 0 < x₁ * F₀.hazardRate x₁ := mul_pos hx₁_pos (F₀.hazardRate_pos hx₁)
  have hpos₂ : 0 < x₂ * F₀.hazardRate x₂ := mul_pos hx₂_pos (F₀.hazardRate_pos hx₂)
  refine (inv_le_inv₀ hpos₂ hpos₁).mp ?_
  rw [(hinv_rep x₂ hx₂_pos).1, (hinv_rep x₁ hx₁_pos).1]
  refine setIntegral_mono_on (hinv_rep x₂ hx₂_pos).2 (hinv_rep x₁ hx₁_pos).2 measurableSet_Ioi ?_
  intro u hu
  dsimp only [K]
  refine Real.exp_le_exp.mpr ?_
  have heu_sub : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp (le_of_lt hu))
  have hmul_le : x₁ * (Real.exp u - 1) ≤ x₂ * (Real.exp u - 1) :=
    mul_le_mul_of_nonneg_right hx heu_sub
  have hdiv_le : x₁ * (Real.exp u - 1) / θ ≤ x₂ * (Real.exp u - 1) / θ :=
    div_le_div_of_nonneg_right hmul_le hθ.le
  linarith

/-! ## 5. Pareto Family -/

/-- Existence of a `RegularValueDist` realizing `IsParetoDist F₀ α θMin`. -/
theorem exists_isParetoDist {α θMin : ℝ} (hα : 1 < α) (hθMin : 0 < θMin) :
    ∃ F₀ : RegularValueDist, IsParetoDist F₀ α θMin := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hS := interiorSet_top_eq_Ioi θMin
  let f := fun x : ℝ ↦ α * θMin ^ α * x ^ (-α - 1)
  have hf_cont : ContinuousOn f (Ioi θMin) :=
    continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (hθMin.trans hx).ne')
  have hf_int : IntegrableOn f (Ioi θMin) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hθMin).const_mul _
  have hf_prob : ∫ x in Ioi θMin, f x = 1 := by
    dsimp [f]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hθMin]
    have hsub : -α - 1 + 1 = -α := by ring
    rw [hsub]
    have hθ_pow : θMin ^ α * θMin ^ (-α) = 1 := by
      rw [← Real.rpow_add hθMin, add_neg_cancel, Real.rpow_zero]
    have hα_ne : α ≠ 0 := hα_pos.ne'
    calc α * θMin ^ α * (-θMin ^ (-α) / -α)
        = θMin ^ α * θMin ^ (-α) * (α / α) := by ring
      _ = 1 := by rw [hθ_pow, div_self hα_ne, mul_one]
  have hf_mean : IntegrableOn (fun x ↦ x * f x) (Ioi θMin) volume := by
    have hdom : IntegrableOn (fun x ↦ α * θMin ^ α * x ^ (-α)) (Ioi θMin) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hθMin).const_mul _
    refine hdom.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    have hx_pos : 0 < x := hθMin.trans hx
    have hexp : x * x ^ (-α - 1) = x ^ (-α) := by
      rw [mul_rpow_self hx_pos]
      ring_nf
    calc α * θMin ^ α * x ^ (-α)
        = α * θMin ^ α * (x * x ^ (-α - 1)) := by rw [hexp]
      _ = x * (α * θMin ^ α * x ^ (-α - 1)) := by ring
  let F₀ := mkRegularValueDistOfNormalized θMin hθMin.le ⊤ ENNReal.ofReal_lt_top f
    (by rwa [hS])
    (fun x hx _ ↦ mul_pos (mul_pos hα_pos (Real.rpow_pos_of_pos hθMin α))
      (Real.rpow_pos_of_pos (hθMin.trans hx) _))
    (by rwa [hS]) (by rwa [hS]) (by rwa [hS])
  exact ⟨F₀, hα, hθMin, rfl, rfl, fun _ _ ↦ rfl⟩

/-- Pareto distributions with tail index `α > 1` satisfy `HasConvexBaselineExposure` (in fact
`x * F₀.hazardRate x = α` is constant on `(θMin, ∞)`). -/
theorem IsParetoDist.hasConvexBaselineExposure {F₀ : RegularValueDist} {α θMin : ℝ}
    (hF : IsParetoDist F₀ α θMin) :
    HasConvexBaselineExposure F₀ := by
  rcases hF with ⟨hα, hθMin, hmin, hmax, hfp⟩
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hS : F₀.interiorInterval = Ioi θMin := by
    ext x; simp [RegularValueDist.interiorInterval, hmin, hmax]
  have hconst : EqOn (fun x ↦ x * F₀.hazardRate x) (fun _ ↦ α) F₀.interiorInterval := by
    intro x hx
    rw [hS] at hx
    have hx_pos : 0 < x := hθMin.trans hx
    have hsurv : F₀.survivalFn x = θMin ^ α * x ^ (-α) := by
      rw [F₀.survivalFn_eq_setIntegral_upper (hmin ▸ hx.le), hmax, interiorSet_top_eq_Ioi]
      have hcongr : EqOn F₀.f (fun t ↦ α * θMin ^ α * t ^ (-α - 1)) (Ioi x) :=
        fun t ht ↦ hfp t (hx.trans ht)
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx_pos]
      have hsub : -α - 1 + 1 = -α := by ring
      rw [hsub]
      field_simp [hα_pos.ne']
    dsimp only [RegularValueDist.hazardRate]
    rw [hfp x hx, hsurv]
    have hexp : x * x ^ (-α - 1) = x ^ (-α) := by
      rw [mul_rpow_self hx_pos]
      ring_nf
    have hθ_ne : θMin ^ α ≠ 0 := (Real.rpow_pos_of_pos hθMin α).ne'
    have hx_ne : x ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hx_pos (-α)).ne'
    calc x * (α * θMin ^ α * x ^ (-α - 1) / (θMin ^ α * x ^ (-α)))
        = α * θMin ^ α * (x * x ^ (-α - 1)) / (θMin ^ α * x ^ (-α)) := by ring
      _ = α * (θMin ^ α * x ^ (-α)) / (θMin ^ α * x ^ (-α)) := by rw [hexp]; ring
      _ = α := mul_div_cancel_right₀ α (mul_ne_zero hθ_ne hx_ne)
  exact (monotoneOn_const (c := α) (s := F₀.interiorInterval)).congr hconst.symm

/-! ## 6. Weibull Family -/

private theorem hasDerivAt_weibullNegSurvival {k s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (fun t ↦ -Real.exp (-((t / s) ^ k)))
      ((k / s) * (x / s) ^ (k - 1) * Real.exp (-((x / s) ^ k))) x := by
  have hd1 : HasDerivAt (fun t ↦ t / s) (1 / s) x := (hasDerivAt_id x).div_const s
  have hd3 := (hd1.rpow_const (p := k) (Or.inl (div_pos hx hs).ne')).neg.exp.neg
  exact hd3.congr_deriv (by dsimp only [Pi.neg_apply]; ring)

private theorem weibull_tail_integral {k s c : ℝ} (hk : 0 < k) (hs : 0 < s) (hc : 0 ≤ c) :
    IntegrableOn (fun x ↦ (k / s) * (x / s) ^ (k - 1) * Real.exp (-((x / s) ^ k))) (Ioi c) volume ∧
      ∫ x in Ioi c, (k / s) * (x / s) ^ (k - 1) * Real.exp (-((x / s) ^ k)) =
        Real.exp (-((c / s) ^ k)) := by
  let g := fun t : ℝ ↦ -Real.exp (-((t / s) ^ k))
  let g' := fun t : ℝ ↦ (k / s) * (t / s) ^ (k - 1) * Real.exp (-((t / s) ^ k))
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp
      (((Real.continuous_rpow_const hk.le).comp (continuous_id.div_const s)).neg)).neg
  have hderiv : ∀ x ∈ Ioi c, HasDerivAt g (g' x) x :=
    fun x hx ↦ hasDerivAt_weibullNegSurvival hs (hc.trans_lt hx)
  have hg'_nn : ∀ x ∈ Ioi c, 0 ≤ g' x := fun x hx ↦ by
    dsimp [g']
    exact mul_nonneg (mul_nonneg (div_pos hk hs).le
      (Real.rpow_nonneg (div_pos (hc.trans_lt hx) hs).le _)) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ (t / s) ^ k) atTop atTop :=
      (tendsto_rpow_atTop hk).comp (tendsto_id.atTop_div_const hs)
    have ht2 : Tendsto (fun t : ℝ ↦ Real.exp (-((t / s) ^ k))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht1)
    simpa using ht2.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hg_cont.continuousWithinAt hderiv hg'_nn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont.continuousWithinAt hderiv hg'_nn htend]
  dsimp [g]
  ring

/-- Existence of a `RegularValueDist` realizing `IsWeibullDist F₀ k s`. -/
theorem exists_isWeibullDist {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    ∃ F₀ : RegularValueDist, IsWeibullDist F₀ k s := by
  have hS := interiorSet_top_eq_Ioi 0
  let f := fun x : ℝ ↦ (k / s) * (x / s) ^ (k - 1) * Real.exp (-((x / s) ^ k))
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (continuousOn_const.mul
      ((continuousOn_id.div_const s).rpow_const fun _ hx ↦ Or.inl (div_pos hx hs).ne')).mul
      (Real.continuous_exp.comp
        (((Real.continuous_rpow_const hk.le).comp (continuous_id.div_const s)).neg)).continuousOn
  obtain ⟨hf_int, hf_prob0⟩ := weibull_tail_integral hk hs (le_rfl : (0 : ℝ) ≤ 0)
  have hf_prob : ∫ x in Ioi (0 : ℝ), f x = 1 := by
    rw [hf_prob0, zero_div, Real.zero_rpow hk.ne', neg_zero, Real.exp_zero]
  have hf_mean : IntegrableOn (fun x ↦ x * f x) (Ioi 0) volume := by
    have hγ := Real.GammaIntegral_convergent (s := 1 / k + 1) (by positivity)
    have hg_int : IntegrableOn (fun u : ℝ ↦ u ^ (1 / k) * Real.exp (-u)) (Ioi 0) volume := by
      refine hγ.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [add_sub_cancel_right, mul_comm]
    have hrpow := (integrableOn_Ioi_comp_rpow_iff'
      (fun u : ℝ ↦ u ^ (1 / k) * Real.exp (-u)) hk.ne').mpr hg_int
    have hy_int : IntegrableOn (fun y : ℝ ↦ y ^ k * Real.exp (-(y ^ k))) (Ioi 0) volume := by
      refine hrpow.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
      have hy_pos : 0 < y := hy
      dsimp only [smul_eq_mul]
      rw [← Real.rpow_mul hy_pos.le, mul_one_div_cancel hk.ne', Real.rpow_one, ← mul_assoc,
        mul_comm (y ^ (k - 1)) y, mul_rpow_self hy_pos]
      ring_nf
    have hscale : IntegrableOn (fun x : ℝ ↦ (s⁻¹ * x) ^ k * Real.exp (-((s⁻¹ * x) ^ k)))
        (Ioi 0) volume :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun y : ℝ ↦ y ^ k * Real.exp (-(y ^ k))) 0 (inv_pos.mpr hs)).mpr
        (by simpa [mul_zero] using hy_int)
    refine IntegrableOn.congr_fun (hscale.const_mul k) (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    have hx_pos : 0 < x := hx
    have hdiv : s⁻¹ * x = x / s := inv_mul_eq_div s x
    rw [hdiv]
    have hexp : (x / s) * (x / s) ^ (k - 1) = (x / s) ^ k := by
      rw [mul_rpow_self (div_pos hx_pos hs)]
      ring_nf
    calc k * ((x / s) ^ k * Real.exp (-((x / s) ^ k)))
        = k * ((x / s) * (x / s) ^ (k - 1)) * Real.exp (-((x / s) ^ k)) := by rw [hexp]; ring
      _ = x * (k / s * (x / s) ^ (k - 1) * Real.exp (-((x / s) ^ k))) := by ring
  let F₀ := mkRegularValueDistOfNormalized 0 le_rfl ⊤ (by simp) f
    (by rwa [hS])
    (fun x hx _ ↦ mul_pos (mul_pos (div_pos hk hs) (Real.rpow_pos_of_pos (div_pos hx hs) _))
      (Real.exp_pos _))
    (by rwa [hS]) (by rwa [hS]) (by rwa [hS])
  exact ⟨F₀, hk, hs, rfl, rfl, fun _ _ ↦ rfl⟩

/-- Weibull distributions satisfy `HasConvexBaselineExposure` (with
`x * F₀.hazardRate x = k * (x / s) ^ k` on `(0, ∞)`). -/
theorem IsWeibullDist.hasConvexBaselineExposure {F₀ : RegularValueDist} {k s : ℝ}
    (hF : IsWeibullDist F₀ k s) :
    HasConvexBaselineExposure F₀ := by
  rcases hF with ⟨hk, hs, hmin, hmax, hfw⟩
  have hS : F₀.interiorInterval = Ioi 0 := by
    ext x; simp [RegularValueDist.interiorInterval, hmin, hmax]
  have hform : EqOn (fun x ↦ x * F₀.hazardRate x) (fun x ↦ k * (x / s) ^ k)
      F₀.interiorInterval := by
    intro x hx
    rw [hS] at hx
    have hx_pos : 0 < x := hx
    have hsurv : F₀.survivalFn x = Real.exp (-((x / s) ^ k)) := by
      rw [F₀.survivalFn_eq_setIntegral_upper (hmin ▸ hx_pos.le), hmax, interiorSet_top_eq_Ioi]
      have hcongr : EqOn F₀.f
          (fun t ↦ (k / s) * (t / s) ^ (k - 1) * Real.exp (-((t / s) ^ k))) (Ioi x) :=
        fun t ht ↦ hfw t (hx_pos.trans ht)
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        (weibull_tail_integral hk hs hx_pos.le).2]
    dsimp only [RegularValueDist.hazardRate]
    rw [hfw x hx_pos, hsurv]
    have hexp_ne : Real.exp (-((x / s) ^ k)) ≠ 0 := (Real.exp_pos _).ne'
    have hrpow : (x / s) * (x / s) ^ (k - 1) = (x / s) ^ k := by
      rw [mul_rpow_self (div_pos hx_pos hs)]
      ring_nf
    calc x * ((k / s) * (x / s) ^ (k - 1) * Real.exp (-((x / s) ^ k)) /
            Real.exp (-((x / s) ^ k)))
        = k * ((x / s) * (x / s) ^ (k - 1)) *
            (Real.exp (-((x / s) ^ k)) / Real.exp (-((x / s) ^ k))) := by ring
      _ = k * (x / s) ^ k := by rw [hrpow, div_self hexp_ne, mul_one]
  refine MonotoneOn.congr ?_ hform.symm
  intro x₁ hx₁ x₂ _ hx
  rw [hS] at hx₁
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hx₁.le hs.le) (div_le_div_of_nonneg_right hx hs.le) hk.le)
    hk.le

/-! ## 7. Lognormal Family -/

private theorem lognormal_rpow_bound (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ p * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2))) ≤
      Real.exp (p * m + p ^ 2 * σ ^ 2 / 2) := by
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (Real.log x - m - p * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by positivity
  have hident : (p * m + p ^ 2 * σ ^ 2 / 2) -
      (Real.log x * p + -((Real.log x - m) ^ 2 / (2 * σ ^ 2))) =
      (Real.log x - m - p * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
    ring
  linarith

private theorem integrableOn_lognormal_rpow (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (q : ℝ) :
    IntegrableOn (fun x ↦ x ^ q * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2))))
      (Ioi 0) volume := by
  let g := fun x : ℝ ↦ x ^ q * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2)))
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).mul
      (Real.continuous_exp.comp_continuousOn
        ((((Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx).sub continuousOn_const).pow 2)
          |>.div_const (2 * σ ^ 2) |>.neg))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hdom : IntegrableOn (fun _ : ℝ ↦ Real.exp (q * m + q ^ 2 * σ ^ 2 / 2))
        (Ioc 0 1) volume := by
      rw [integrableOn_const_iff]; right; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    refine hdom.mono' ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hg_nn : 0 ≤ g x :=
      mul_nonneg (Real.rpow_nonneg hx.1.le q) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hg_nn]
    exact lognormal_rpow_bound m hσ q hx.1
  · let C := Real.exp ((q + 2) * m + (q + 2) ^ 2 * σ ^ 2 / 2)
    have hdom : IntegrableOn (fun x : ℝ ↦ C * x ^ (-2 : ℝ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
    refine hdom.mono'
      ((hg_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hg_nn : 0 ≤ g x :=
      mul_nonneg (Real.rpow_nonneg hx_pos.le q) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hg_nn]
    have hbnd := lognormal_rpow_bound m hσ (q + 2) hx_pos
    have hmul := mul_le_mul_of_nonneg_right hbnd (Real.rpow_nonneg hx_pos.le (-2 : ℝ))
    have hgx : x ^ (q + 2) * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2))) * x ^ (-2 : ℝ) =
        g x := by
      dsimp [g]
      have hrp : x ^ (q + 2) * x ^ (-2 : ℝ) = x ^ q := by
        rw [← Real.rpow_add hx_pos]
        ring_nf
      calc x ^ (q + 2) * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2))) * x ^ (-2 : ℝ)
          = (x ^ (q + 2) * x ^ (-2 : ℝ)) *
              Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2))) := by ring
        _ = x ^ q * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2))) := by rw [hrp]
    rwa [hgx] at hmul

/-- Existence of a `RegularValueDist` realizing `IsLognormalDist F₀ m σ`. -/
theorem exists_isLognormalDist (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ F₀ : RegularValueDist, IsLognormalDist F₀ m σ := by
  have hS := interiorSet_top_eq_Ioi 0
  let w := fun x : ℝ ↦ x⁻¹ * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2)))
  have hw_cont : ContinuousOn w (Ioi 0) :=
    (continuousOn_id.inv₀ fun _ hx ↦ ne_of_gt hx).mul
      (Real.continuous_exp.comp_continuousOn
        ((((Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx).sub continuousOn_const).pow 2)
          |>.div_const (2 * σ ^ 2) |>.neg))
  have hw_int : IntegrableOn w (Ioi 0) volume := by
    refine (integrableOn_lognormal_rpow m hσ (-1)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [w]
    rw [Real.rpow_neg_one]
  have hw_mean : IntegrableOn (fun x ↦ x * w x) (Ioi 0) volume := by
    refine (integrableOn_lognormal_rpow m hσ 0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only [w]
    have hx_ne : x ≠ 0 := ne_of_gt hx
    rw [Real.rpow_zero, one_mul, ← mul_assoc, mul_inv_cancel₀ hx_ne, one_mul]
  obtain ⟨F₀, c, hc, hmin, hmax, hf⟩ := exists_regularValueDist_of_unnormalized
    0 le_rfl ⊤ (by simp) w
    (by rwa [hS])
    (fun x hx _ ↦ mul_pos (inv_pos.mpr hx) (Real.exp_pos _))
    (by rwa [hS]) (by rwa [hS])
  refine ⟨F₀, hσ, hmin, hmax, c, hc, fun x hx ↦ ?_⟩
  have hfx := hf x hx ENNReal.ofReal_lt_top
  dsimp only [w] at hfx
  rw [hfx, div_eq_mul_inv]
  ring

/-- Lognormal distributions satisfy `HasConvexBaselineExposure`. -/
theorem IsLognormalDist.hasConvexBaselineExposure {F₀ : RegularValueDist} {m σ : ℝ}
    (hF : IsLognormalDist F₀ m σ) :
    HasConvexBaselineExposure F₀ := by
  rcases hF with ⟨hσ, hmin, hmax, c, hc, hfl⟩
  have hS : F₀.interiorInterval = Ioi 0 := by
    ext x; simp [RegularValueDist.interiorInterval, hmin, hmax]
  let K : ℝ → ℝ → ℝ := fun x u ↦
    Real.exp (-(u ^ 2 + 2 * u * (Real.log x - m)) / (2 * σ ^ 2))
  have hinv_rep : ∀ x > 0,
      (x * F₀.hazardRate x)⁻¹ = ∫ u in Ioi (0 : ℝ), K x u ∧
        IntegrableOn (K x) (Ioi 0) volume := by
    intro x hx
    have hsurv : F₀.survivalFn x = ∫ y in Ioi x, F₀.f y := by
      rw [F₀.survivalFn_eq_setIntegral_upper (hmin ▸ hx.le), hmax, interiorSet_top_eq_Ioi]
    have hf_Ioi_x : IntegrableOn F₀.f (Ioi x) volume := by
      refine F₀.integrableOn_f.mono_set (fun y hy ↦ ?_)
      rw [hS]; exact hx.trans hy
    have hf_mul_int : IntegrableOn (fun z ↦ F₀.f (x * z)) (Ioi 1) volume :=
      (integrableOn_Ioi_comp_mul_left_iff F₀.f 1 hx).mpr (by simpa using hf_Ioi_x)
    have hf_exp_int : IntegrableOn (fun u ↦ Real.exp u * F₀.f (x * Real.exp u))
        (Ioi 0) volume := by
      simpa [Real.exp_zero] using
        (integrableOn_comp_exp_Ioi (fun z ↦ F₀.f (x * z)) 0).mpr (by simpa using hf_mul_int)
    have hsub1 : ∫ y in Ioi x, F₀.f y = x * ∫ z in Ioi (1 : ℝ), F₀.f (x * z) := by
      have h := (integral_comp_mul_left_Ioi' F₀.f 1 hx).symm
      simpa [mul_one] using h
    have hsub2 : ∫ z in Ioi (1 : ℝ), F₀.f (x * z) =
        ∫ u in Ioi (0 : ℝ), Real.exp u * F₀.f (x * Real.exp u) := by
      simpa [Real.exp_zero] using (integral_comp_exp_Ioi (fun z ↦ F₀.f (x * z)) 0).symm
    have hxf : x * F₀.f x = c * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2))) := by
      rw [hfl x hx]
      field_simp [hx.ne']
    have hK_congr : EqOn (fun u ↦ (x * F₀.f x)⁻¹ * (x * (Real.exp u * F₀.f (x * Real.exp u))))
        (K x) (Ioi 0) := by
      intro u _
      have hxe_pos : 0 < x * Real.exp u := mul_pos hx (Real.exp_pos u)
      have hlog : Real.log (x * Real.exp u) = Real.log x + u := by
        rw [Real.log_mul hx.ne' (Real.exp_pos u).ne', Real.log_exp]
      dsimp only [K]
      rw [hfl (x * Real.exp u) hxe_pos, hlog, hxf]
      have hc_ne : c ≠ 0 := hc.ne'
      have hx_ne : x ≠ 0 := hx.ne'
      have heu_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      have hratio :
          (c * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2))))⁻¹ *
            (x * (Real.exp u * (c / (x * Real.exp u) *
              Real.exp (-((Real.log x + u - m) ^ 2 / (2 * σ ^ 2)))))) =
            Real.exp (-((Real.log x + u - m) ^ 2 / (2 * σ ^ 2)) -
              -((Real.log x - m) ^ 2 / (2 * σ ^ 2))) := by
        rw [Real.exp_sub]
        field_simp [hc_ne, hx_ne, heu_ne, (Real.exp_pos _).ne']
      rw [hratio]
      congr 1
      field_simp [hσ.ne']
      ring
    have hK_int : IntegrableOn (K x) (Ioi 0) volume :=
      IntegrableOn.congr_fun ((hf_exp_int.const_mul x).const_mul (x * F₀.f x)⁻¹)
        hK_congr measurableSet_Ioi
    refine ⟨?_, hK_int⟩
    have hinv_eq : (x * F₀.hazardRate x)⁻¹ = (x * F₀.f x)⁻¹ * F₀.survivalFn x := by
      dsimp only [RegularValueDist.hazardRate]
      field_simp [hx.ne', (F₀.f_pos x (hmin ▸ hx) (hmax ▸ ENNReal.ofReal_lt_top)).ne',
        (F₀.survivalFn_pos (hmax ▸ ENNReal.ofReal_lt_top)).ne']
    rw [hinv_eq, hsurv, hsub1, hsub2, ← integral_const_mul x, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hK_congr
  intro x₁ hx₁ x₂ hx₂ hx
  have hx₁_pos : 0 < x₁ := by rwa [hS] at hx₁
  have hx₂_pos : 0 < x₂ := by rwa [hS] at hx₂
  have hpos₁ : 0 < x₁ * F₀.hazardRate x₁ := mul_pos hx₁_pos (F₀.hazardRate_pos hx₁)
  have hpos₂ : 0 < x₂ * F₀.hazardRate x₂ := mul_pos hx₂_pos (F₀.hazardRate_pos hx₂)
  refine (inv_le_inv₀ hpos₂ hpos₁).mp ?_
  rw [(hinv_rep x₂ hx₂_pos).1, (hinv_rep x₁ hx₁_pos).1]
  refine setIntegral_mono_on (hinv_rep x₂ hx₂_pos).2 (hinv_rep x₁ hx₁_pos).2 measurableSet_Ioi ?_
  intro u hu
  dsimp only [K]
  refine Real.exp_le_exp.mpr ?_
  have hlog_le : Real.log x₁ ≤ Real.log x₂ := Real.log_le_log hx₁_pos hx
  have hu_pos : 0 < u := hu
  have hnum_le : -(u ^ 2 + 2 * u * (Real.log x₂ - m)) ≤ -(u ^ 2 + 2 * u * (Real.log x₁ - m)) := by
    nlinarith
  exact div_le_div_of_nonneg_right hnum_le (by positivity)

/-! ## 8. Beta Family -/

private theorem intervalIntegrable_betaKernel {a b θMax : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θMax) :
    IntervalIntegrable (fun x ↦ x ^ (a - 1) * (θMax - x) ^ (b - 1)) volume 0 θMax := by
  let m := θMax / 2
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hmθ : m ≤ θMax := by dsimp [m]; linarith
  have hleft : IntervalIntegrable (fun x ↦ x ^ (a - 1) * (θMax - x) ^ (b - 1)) volume 0 m := by
    have hr : IntervalIntegrable (fun x : ℝ ↦ x ^ (a - 1)) volume 0 m :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
    have hcont : ContinuousOn (fun x : ℝ ↦ (θMax - x) ^ (b - 1)) [[0, m]] := by
      rw [uIcc_of_le hm0]
      refine (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦ Or.inl ?_
      dsimp only [Pi.sub_apply, id_eq, m] at hx ⊢
      linarith [hx.2]
    exact hr.mul_continuousOn hcont
  have hright : IntervalIntegrable (fun x ↦ x ^ (a - 1) * (θMax - x) ^ (b - 1)) volume m θMax := by
    have hr0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (b - 1)) volume (θMax - m) 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b - 1)
    have hr : IntervalIntegrable (fun x : ℝ ↦ (θMax - x) ^ (b - 1)) volume m θMax := by
      simpa using hr0.comp_sub_left θMax
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (a - 1)) [[m, θMax]] := by
      rw [uIcc_of_le hmθ]
      refine continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_
      dsimp only [id_eq, m] at hx ⊢
      linarith [hx.1]
    exact hr.continuousOn_mul hcont
  exact hleft.trans hright

/-- Existence of a `RegularValueDist` realizing `IsBetaDist F₀ a b θMax`. -/
theorem exists_isBetaDist {a b θMax : ℝ} (ha : 0 < a) (hb : 0 < b) (hθMax : 0 < θMax) :
    ∃ F₀ : RegularValueDist, IsBetaDist F₀ a b θMax := by
  have hS : {x : ℝ | 0 < x ∧ ENNReal.ofReal x < ENNReal.ofReal θMax} = Ioo 0 θMax :=
    interiorSet_ofReal_eq_Ioo hθMax
  have hlt : ENNReal.ofReal 0 < ENNReal.ofReal θMax := by
    simpa using ENNReal.ofReal_pos.mpr hθMax
  let w := fun x : ℝ ↦ x ^ (a - 1) * (θMax - x) ^ (b - 1)
  have hw_cont : ContinuousOn w (Ioo 0 θMax) :=
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne').mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hx ↦ Or.inl (sub_pos.mpr hx.2).ne')
  have hw_int : IntegrableOn w (Ioo 0 θMax) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hθMax.le).mp
      (intervalIntegrable_betaKernel ha hb hθMax)
  have hw_mean : IntegrableOn (fun x ↦ x * w x) (Ioo 0 θMax) volume := by
    have hw_a1 : IntegrableOn (fun x ↦ x ^ (a + 1 - 1) * (θMax - x) ^ (b - 1))
        (Ioo 0 θMax) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hθMax.le).mp
        (intervalIntegrable_betaKernel (add_pos ha zero_lt_one) hb hθMax)
    refine hw_a1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only [w]
    rw [add_sub_cancel_right, ← mul_assoc, mul_rpow_self hx.1]
    ring_nf
  obtain ⟨F₀, c, hc, hmin, hmax, hf⟩ := exists_regularValueDist_of_unnormalized
    0 le_rfl (ENNReal.ofReal θMax) hlt w
    (by rwa [hS])
    (fun x hx1 hx2 ↦ by
      have hx : x ∈ Ioo 0 θMax := hS ▸ ⟨hx1, hx2⟩
      exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
    (by rwa [hS]) (by rwa [hS])
  refine ⟨F₀, ha, hb, hθMax, hmin, hmax, c, hc, fun x hx ↦ ?_⟩
  have hx' : x ∈ {y : ℝ | 0 < y ∧ ENNReal.ofReal y < ENNReal.ofReal θMax} := hS.symm ▸ hx
  simpa [w, mul_assoc] using hf x hx'.1 hx'.2

/-- Rescaled $\mathrm{Beta}(a, b)$ distributions on `[0, θMax]` satisfy
`HasConvexBaselineExposure` (`online.tex`, Online Appendix OC, Proposition OC.1). -/
theorem IsBetaDist.hasConvexBaselineExposure {F₀ : RegularValueDist} {a b θMax : ℝ}
    (hF : IsBetaDist F₀ a b θMax) :
    HasConvexBaselineExposure F₀ := by
  rcases hF with ⟨ha, hb, hθMax, hmin, hmax, c, hc, hfb⟩
  have hS : F₀.interiorInterval = Ioo 0 θMax := by
    simp [RegularValueDist.interiorInterval, hmin, hmax, interiorSet_ofReal_eq_Ioo hθMax]
  intro x₁ hx₁ x₂ hx₂ hx
  rcases hx.eq_or_lt with rfl | h₁₂
  · rfl
  have hx₁' : x₁ ∈ Ioo 0 θMax := by rwa [← hS]
  have hx₂' : x₂ ∈ Ioo 0 θMax := by rwa [← hS]
  rcases le_or_gt b 1 with hb1 | hb1
  · -- Case `b ≤ 1`: `x ↦ x * F₀.f x` is increasing and `F₀.survivalFn` is decreasing.
    have hnum : x₁ * F₀.f x₁ ≤ x₂ * F₀.f x₂ := by
      rw [hfb x₁ hx₁', hfb x₂ hx₂']
      have hxa : ∀ z ∈ Ioo 0 θMax, z * (c * z ^ (a - 1) * (θMax - z) ^ (b - 1)) =
          c * z ^ a * (θMax - z) ^ (b - 1) := by
        intro z hz
        have hrp : z * z ^ (a - 1) = z ^ a := by
          rw [mul_rpow_self hz.1]
          ring_nf
        calc z * (c * z ^ (a - 1) * (θMax - z) ^ (b - 1))
            = c * (z * z ^ (a - 1)) * (θMax - z) ^ (b - 1) := by ring
          _ = c * z ^ a * (θMax - z) ^ (b - 1) := by rw [hrp]
      rw [hxa x₁ hx₁', hxa x₂ hx₂']
      have h1 : c * x₁ ^ a ≤ c * x₂ ^ a :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₁'.1.le hx ha.le) hc.le
      have h2 : (θMax - x₁) ^ (b - 1) ≤ (θMax - x₂) ^ (b - 1) := by
        have hsub₁ : 0 < θMax - x₁ := sub_pos.mpr hx₁'.2
        have hsub₂ : 0 < θMax - x₂ := sub_pos.mpr hx₂'.2
        have hexp_eq : b - 1 = -(1 - b) := by ring
        rw [hexp_eq, Real.rpow_neg hsub₁.le, Real.rpow_neg hsub₂.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hsub₂ _)
          (Real.rpow_le_rpow hsub₂.le (by linarith) (sub_nonneg.mpr hb1))
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (sub_pos.mpr hx₁'.2).le _)
        (mul_nonneg hc.le (Real.rpow_nonneg hx₂'.1.le a))
    have hS_anti : F₀.survivalFn x₂ ≤ F₀.survivalFn x₁ :=
      sub_le_sub_left ((cdf F₀.μ).mono hx) 1
    have hSx₂_pos : 0 < F₀.survivalFn x₂ := F₀.survivalFn_pos hx₂.2
    have hnum₁_nn : 0 ≤ x₁ * F₀.f x₁ :=
      mul_nonneg hx₁'.1.le (F₀.f_pos x₁ hx₁.1 hx₁.2).le
    dsimp only [RegularValueDist.hazardRate]
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div₀ (hnum₁_nn.trans hnum) hnum hSx₂_pos hS_anti
  · -- Case `1 < b`: substitute `y = x * v` so `(x * F₀.hazardRate x)⁻¹` becomes an integral with
    -- decreasing upper endpoint `θMax / x` and pointwise decreasing integrand.
    let H : ℝ → ℝ → ℝ := fun x v ↦ v ^ (a - 1) * ((θMax - x * v) / (θMax - x)) ^ (b - 1)
    have hH_cont : ∀ x ∈ Ioo 0 θMax, ContinuousOn (H x) (Ici 1) := by
      intro x _
      refine (continuousOn_id.rpow_const fun v (hv : 1 ≤ v) ↦ Or.inl ?_).mul ?_
      · dsimp only [id_eq]; linarith
      · exact ((Real.continuous_rpow_const (sub_nonneg.mpr hb1.le)).comp
          ((continuous_const.sub (continuous_const.mul continuous_id)).div_const (θMax - x)))
          |>.continuousOn
    have hinv_rep : ∀ x ∈ Ioo 0 θMax,
        (x * F₀.hazardRate x)⁻¹ = ∫ v in (1 : ℝ)..(θMax / x), H x v := by
      intro x hx_mem
      have hx_int : x ∈ F₀.interiorInterval := by rwa [hS]
      have hsurv : F₀.survivalFn x =
          c * ∫ y in x..θMax, y ^ (a - 1) * (θMax - y) ^ (b - 1) := by
        rw [F₀.survivalFn_eq_setIntegral_upper hx_int.1.le, hmax,
          interiorSet_ofReal_eq_Ioo hθMax]
        have hcongr : EqOn F₀.f (fun y ↦ c * (y ^ (a - 1) * (θMax - y) ^ (b - 1)))
            (Ioo x θMax) := by
          intro y hy
          rw [hfb y ⟨hx_mem.1.trans hy.1, hy.2⟩, mul_assoc]
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
          intervalIntegral.integral_of_le hx_mem.2.le, integral_Ioc_eq_integral_Ioo]
      have hsub_y : ∫ y in x..θMax, y ^ (a - 1) * (θMax - y) ^ (b - 1) =
          x * ∫ v in (1 : ℝ)..(θMax / x), (x * v) ^ (a - 1) * (θMax - x * v) ^ (b - 1) := by
        have h := intervalIntegral.mul_integral_comp_mul_left (a := (1 : ℝ)) (b := θMax / x)
          (f := fun y ↦ y ^ (a - 1) * (θMax - y) ^ (b - 1)) x
        rw [mul_one, mul_div_cancel₀ θMax hx_mem.1.ne'] at h
        exact h.symm
      have h1_lt : 1 < θMax / x := (one_lt_div hx_mem.1).mpr hx_mem.2
      have hfactor : ∫ v in (1 : ℝ)..(θMax / x), (x * v) ^ (a - 1) * (θMax - x * v) ^ (b - 1) =
          x ^ (a - 1) * (θMax - x) ^ (b - 1) * ∫ v in (1 : ℝ)..(θMax / x), H x v := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le h1_lt.le] at hv
        have hv_pos : 0 < v := zero_lt_one.trans_le hv.1
        have hsub_x_pos : 0 < θMax - x := sub_pos.mpr hx_mem.2
        have hxv_le : x * v ≤ θMax := by
          calc x * v ≤ x * (θMax / x) := mul_le_mul_of_nonneg_left hv.2 hx_mem.1.le
            _ = θMax := mul_div_cancel₀ θMax hx_mem.1.ne'
        have hr1 : (x * v) ^ (a - 1) = x ^ (a - 1) * v ^ (a - 1) :=
          Real.mul_rpow hx_mem.1.le hv_pos.le
        have hr2 : (θMax - x * v) ^ (b - 1) =
            (θMax - x) ^ (b - 1) * ((θMax - x * v) / (θMax - x)) ^ (b - 1) := by
          rw [← Real.mul_rpow hsub_x_pos.le (div_nonneg (sub_nonneg.mpr hxv_le) hsub_x_pos.le),
            mul_div_cancel₀ _ hsub_x_pos.ne']
        dsimp only [H]
        rw [hr1, hr2]
        ring
      have hSx_eq : F₀.survivalFn x = (x * F₀.f x) * ∫ v in (1 : ℝ)..(θMax / x), H x v := by
        rw [hsurv, hsub_y, hfactor, hfb x hx_mem]
        ring
      have hxf_ne : x * F₀.f x ≠ 0 :=
        (mul_pos hx_mem.1 (F₀.f_pos x hx_int.1 hx_int.2)).ne'
      have hSx_ne : F₀.survivalFn x ≠ 0 := (F₀.survivalFn_pos hx_int.2).ne'
      calc (x * F₀.hazardRate x)⁻¹
          = F₀.survivalFn x / (x * F₀.f x) := by
              dsimp only [RegularValueDist.hazardRate]; field_simp [hx_mem.1.ne', hSx_ne]
        _ = ∫ v in (1 : ℝ)..(θMax / x), H x v := by
              rw [hSx_eq, mul_div_cancel_left₀ _ hxf_ne]
    have hpos₁ : 0 < x₁ * F₀.hazardRate x₁ := mul_pos hx₁'.1 (F₀.hazardRate_pos hx₁)
    have hpos₂ : 0 < x₂ * F₀.hazardRate x₂ := mul_pos hx₂'.1 (F₀.hazardRate_pos hx₂)
    refine (inv_le_inv₀ hpos₂ hpos₁).mp ?_
    rw [hinv_rep x₂ hx₂', hinv_rep x₁ hx₁']
    have h1_u₂ : 1 ≤ θMax / x₂ := ((one_lt_div hx₂'.1).mpr hx₂'.2).le
    have hu₂_u₁ : θMax / x₂ ≤ θMax / x₁ :=
      div_le_div_of_nonneg_left hθMax.le hx₁'.1 hx
    have hint_12 : IntervalIntegrable (H x₁) volume 1 (θMax / x₂) :=
      ((hH_cont x₁ hx₁').mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc h1_u₂
    have hint_21 : IntervalIntegrable (H x₁) volume (θMax / x₂) (θMax / x₁) :=
      ((hH_cont x₁ hx₁').mono (fun v hv ↦ h1_u₂.trans hv.1)).intervalIntegrable_of_Icc hu₂_u₁
    have hint_x₂ : IntervalIntegrable (H x₂) volume 1 (θMax / x₂) :=
      ((hH_cont x₂ hx₂').mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc h1_u₂
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_12 hint_21]
    have htail_nn : 0 ≤ ∫ v in (θMax / x₂)..(θMax / x₁), H x₁ v := by
      refine intervalIntegral.integral_nonneg hu₂_u₁ fun v hv ↦ ?_
      have hv1 : 1 ≤ v := h1_u₂.trans hv.1
      have hx₁v : x₁ * v ≤ θMax := by
        calc x₁ * v ≤ x₁ * (θMax / x₁) := mul_le_mul_of_nonneg_left hv.2 hx₁'.1.le
          _ = θMax := mul_div_cancel₀ θMax hx₁'.1.ne'
      dsimp only [H]
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hv1) _)
        (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hx₁v) (sub_pos.mpr hx₁'.2).le) _)
    have hmain_le : ∫ v in (1 : ℝ)..(θMax / x₂), H x₂ v ≤
        ∫ v in (1 : ℝ)..(θMax / x₂), H x₁ v := by
      refine intervalIntegral.integral_mono_on h1_u₂ hint_x₂ hint_12 fun v hv ↦ ?_
      dsimp only [H]
      have hx₂v : x₂ * v ≤ θMax := by
        calc x₂ * v ≤ x₂ * (θMax / x₂) := mul_le_mul_of_nonneg_left hv.2 hx₂'.1.le
          _ = θMax := mul_div_cancel₀ θMax hx₂'.1.ne'
      have hsub₁_pos : 0 < θMax - x₁ := sub_pos.mpr hx₁'.2
      have hsub₂_pos : 0 < θMax - x₂ := sub_pos.mpr hx₂'.2
      have hfrac_le : (θMax - x₂ * v) / (θMax - x₂) ≤ (θMax - x₁ * v) / (θMax - x₁) := by
        have hrew : ∀ z ∈ Ioo 0 θMax,
            (θMax - z * v) / (θMax - z) = v - θMax * (v - 1) / (θMax - z) := by
          intro z hz
          field_simp [(sub_pos.mpr hz.2).ne']
          ring
        rw [hrew x₂ hx₂', hrew x₁ hx₁']
        have hdiv_le : θMax * (v - 1) / (θMax - x₁) ≤ θMax * (v - 1) / (θMax - x₂) :=
          div_le_div_of_nonneg_left (mul_nonneg hθMax.le (sub_nonneg.mpr hv.1)) hsub₂_pos
            (by linarith)
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hx₂v) hsub₂_pos.le) hfrac_le
          (sub_nonneg.mpr hb1.le))
        (Real.rpow_nonneg (zero_le_one.trans hv.1) _)
    linarith

/-! ## 9. Main Theorem (`propSufficientShapeConditions`) -/

/-- **Proposition OC.1** (`\ref{prop:sufficient}`, Sufficient shape conditions; `online.tex`,
Online Appendix OC). -/
theorem propSufficientShapeConditions : propSufficientShapeConditionsSpec :=
  ⟨hasConvexBaselineExposure_iff_convexOn,
    fun _ hlc ↦ hlc.hasConvexBaselineExposure,
    fun _ _ _ ha hb hθMax ↦
      ⟨exists_isBetaDist ha hb hθMax, fun _ hF ↦ hF.hasConvexBaselineExposure⟩,
    fun _ _ hθMin hθ ↦
      ⟨exists_isUniformDist hθMin hθ, fun _ hF ↦ hF.hasConvexBaselineExposure⟩,
    fun _ hr ↦
      ⟨exists_isExponentialDist hr, fun _ hF ↦ hF.hasConvexBaselineExposure⟩,
    fun _ _ ha hθ ↦
      ⟨exists_isGammaDist ha hθ, fun _ hF ↦ hF.hasConvexBaselineExposure⟩,
    fun _ _ hk hs ↦
      ⟨exists_isWeibullDist hk hs, fun _ hF ↦ hF.hasConvexBaselineExposure⟩,
    fun m _ hσ ↦
      ⟨exists_isLognormalDist m hσ, fun _ hF ↦ hF.hasConvexBaselineExposure⟩,
    fun _ _ hα hθMin ↦
      ⟨exists_isParetoDist hα hθMin, fun _ hF ↦ hF.hasConvexBaselineExposure⟩⟩

end

end Escalation
