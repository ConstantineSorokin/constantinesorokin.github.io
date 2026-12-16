/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.NonVacuity
import Escalation.Proofs.SymmetricEquilibrium
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Higher Stakes: Peace and Welfare Comparisons

Proves Proposition 3 (`\ref{FOD}`, alias `\ref{fod-welfare}`; `main.tex`, Section 4.2, proved in
Appendix E):
* **Proposition 3(i)** (`propHigherStakesLowerPeace`, `\ref{FOD}`): first-order stochastic
  dominance lowers the probability of peace;
* **Proposition 3(ii)** (`propHigherStakesExample_core` and `propHigherStakesCanLowerWelfare`,
  `\ref{FOD}` / `\ref{fod-welfare}`): for $F^0(x) = x$ (`uniformZeroOne`) and $F^1(x) = x^2$
  (`quadraticZeroOne`) on $[0, 1]$, both the probability of peace and each party's utility are
  strictly lower under $F^1$.
-/

namespace Escalation

open MeasureTheory Set Filter
open scoped Topology

private lemma intervalIntegrable_quantileDiv (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ico 0 1) :
    IntervalIntegrable (fun v ↦ F.quantileFn v / (1 - v)) volume 0 u := by
  refine ((F.continuousOn_quantileFn.mono fun v hv ↦ ⟨hv.1, hv.2.trans_lt hu.2⟩).div
    (continuousOn_const.sub continuousOn_id) ?_).intervalIntegrable_of_Icc hu.1
  intro v hv
  change 1 - v ≠ 0
  linarith [hv.2, hu.2]

private lemma quantileExposure_nonneg_of_mem_Ico (F : RegularValueDist) {u : ℝ}
    (hu : u ∈ Ico 0 1) :
    0 ≤ quantileExposure F.quantileFn u := by
  refine intervalIntegral.integral_nonneg hu.1 fun v hv ↦ ?_
  have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt hu.2⟩
  have hq0 : F.θMin ≤ F.quantileFn v := by
    rw [← F.quantileFn_zero]
    exact F.strictMonoOn_quantileFn.monotoneOn ⟨le_rfl, zero_lt_one⟩ hv_Ico hv.1
  exact div_nonneg (F.θMin_nonneg.trans hq0) (by linarith [hv.2, hu.2])

private lemma continuousOn_quantileExposure_Ico (F : RegularValueDist) :
    ContinuousOn (quantileExposure F.quantileFn) (Ico 0 1) := by
  intro u hu
  let u₁ := (u + 1) / 2
  have hu_lt : u < u₁ := by dsimp [u₁]; linarith [hu.2]
  have hu₁ : u₁ ∈ Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> dsimp [u₁] <;> linarith [hu.1, hu.2]
  have hcont : ContinuousOn (quantileExposure F.quantileFn) (uIcc 0 u₁) :=
    intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_quantileDiv F hu₁) left_mem_uIcc
  rw [uIcc_of_le hu₁.1] at hcont
  refine (hcont u ⟨hu.1, hu_lt.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio u₁, isOpen_Iio, hu_lt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩

private lemma continuousOn_peaceIntegrand (F : RegularValueDist) :
    ContinuousOn (fun u ↦ (1 - u) * quantileSurvival F.quantileFn u) (Icc 0 1) := by
  have hIco : ContinuousOn (fun u ↦ (1 - u) * quantileSurvival F.quantileFn u) (Ico 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_quantileExposure_Ico F).neg)
  intro u hu
  rcases hu.2.eq_or_lt with rfl | hu_lt
  · have h1 : (1 - (1 : ℝ)) * quantileSurvival F.quantileFn 1 = 0 := by ring
    rw [ContinuousWithinAt, h1]
    have hlim : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[Icc 0 1] 1) (𝓝 0) := by
      have hlim' : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at hlim'
      exact hlim'.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_nonneg (sub_nonneg.mpr hy.2) (Real.exp_pos _).le
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rcases hy.2.eq_or_lt with rfl | hy_lt
      · simp
      · have hle1 : quantileSurvival F.quantileFn y ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (quantileExposure_nonneg_of_mem_Ico F ⟨hy.1, hy_lt⟩))
        nlinarith [hy.2, hle1]
  · refine (hIco u ⟨hu.1, hu_lt⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio 1, isOpen_Iio, hu_lt, fun y hy ↦ ⟨hy.2.1, hy.1⟩⟩

/-- **Proposition 3(i)** (`\ref{FOD}`, Higher stakes lower peace; `main.tex`, Section 4.2, proved
in Appendix E). -/
theorem propHigherStakesLowerPeace (F₀ F₁ : RegularValueDist) (G : EscalationTech)
    (hfosd : FOSD F₀.μ F₁.μ) :
    peaceProb G F₁ ≤ peaceProb G F₀ ∧
      (IsNontrivialComparison F₀.μ F₁.μ → peaceProb G F₁ < peaceProb G F₀) := by
  rw [peaceProb_eq_quantilePeaceProb G F₁, peaceProb_eq_quantilePeaceProb G F₀]
  unfold quantilePeaceProb quantilePeaceFunctional
  let g₀ : ℝ → ℝ := fun u ↦ (1 - u) * quantileSurvival F₀.quantileFn u
  let g₁ : ℝ → ℝ := fun u ↦ (1 - u) * quantileSurvival F₁.quantileFn u
  have hg₀_cont : ContinuousOn g₀ (Icc 0 1) := continuousOn_peaceIntegrand F₀
  have hg₁_cont : ContinuousOn g₁ (Icc 0 1) := continuousOn_peaceIntegrand F₁
  have hle_exp : ∀ u ∈ Ico (0 : ℝ) 1,
      quantileExposure F₀.quantileFn u ≤ quantileExposure F₁.quantileFn u := by
    intro u hu
    refine intervalIntegral.integral_mono_on_of_le_Ioo hu.1
      (intervalIntegrable_quantileDiv F₀ hu) (intervalIntegrable_quantileDiv F₁ hu) fun v hv ↦ ?_
    exact div_le_div_of_nonneg_right (hfosd v ⟨hv.1, hv.2.trans hu.2⟩) (by linarith [hv.2, hu.2])
  have hle_g : ∀ u ∈ Icc (0 : ℝ) 1, g₁ u ≤ g₀ u := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hu_lt
    · simp [g₀, g₁]
    · have hsurv : quantileSurvival F₁.quantileFn u ≤ quantileSurvival F₀.quantileFn u :=
        Real.exp_le_exp.mpr (neg_le_neg (hle_exp u ⟨hu.1, hu_lt⟩))
      exact mul_le_mul_of_nonneg_left hsurv (sub_nonneg.mpr hu.2)
  refine ⟨?_, fun hnt ↦ ?_⟩
  · change 2 * (∫ u in (0 : ℝ)..1, g₁ u) ≤ 2 * ∫ u in (0 : ℝ)..1, g₀ u
    have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hg₁_cont.intervalIntegrable_of_Icc zero_le_one)
      (hg₀_cont.intervalIntegrable_of_Icc zero_le_one) hle_g
    linarith
  · change 2 * (∫ u in (0 : ℝ)..1, g₁ u) < 2 * ∫ u in (0 : ℝ)..1, g₀ u
    obtain ⟨u₀, hu₀, hne⟩ := nonempty_of_measure_ne_zero hnt.ne'
    have hlt₀ : F₀.quantileFn u₀ < F₁.quantileFn u₀ := lt_of_le_of_ne (hfosd u₀ hu₀) hne
    let c := (u₀ + 1) / 2
    have hc0 : 0 < c := by dsimp [c]; linarith [hu₀.1]
    have hc1 : c < 1 := by dsimp [c]; linarith [hu₀.2]
    have hf₀_cont : ContinuousOn (fun v ↦ F₀.quantileFn v / (1 - v)) (Icc 0 c) :=
      (F₀.continuousOn_quantileFn.mono fun v hv ↦ ⟨hv.1, hv.2.trans_lt hc1⟩).div
        (continuousOn_const.sub continuousOn_id) fun v hv ↦
          show 1 - v ≠ 0 by linarith [hv.2, hc1]
    have hf₁_cont : ContinuousOn (fun v ↦ F₁.quantileFn v / (1 - v)) (Icc 0 c) :=
      (F₁.continuousOn_quantileFn.mono fun v hv ↦ ⟨hv.1, hv.2.trans_lt hc1⟩).div
        (continuousOn_const.sub continuousOn_id) fun v hv ↦
          show 1 - v ≠ 0 by linarith [hv.2, hc1]
    have hexp_lt : quantileExposure F₀.quantileFn c < quantileExposure F₁.quantileFn c := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hc0
        hf₀_cont hf₁_cont (fun v hv ↦ div_le_div_of_nonneg_right
          (hfosd v ⟨hv.1, hv.2.trans_lt hc1⟩) (by linarith [hv.2, hc1]))
        ⟨u₀, ⟨hu₀.1.le, by dsimp [c]; linarith [hu₀.2]⟩,
          div_lt_div_of_pos_right hlt₀ (sub_pos.mpr hu₀.2)⟩
    have hsurv_lt : quantileSurvival F₁.quantileFn c < quantileSurvival F₀.quantileFn c :=
      Real.exp_lt_exp.mpr (neg_lt_neg hexp_lt)
    have hgc_lt : g₁ c < g₀ c := mul_lt_mul_of_pos_left hsurv_lt (sub_pos.mpr hc1)
    have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hg₁_cont hg₀_cont (fun u hu ↦ hle_g u ⟨hu.1.le, hu.2⟩)
      ⟨c, ⟨hc0.le, hc1.le⟩, hgc_lt⟩
    linarith

private lemma uniformZeroOne_quantileFn {u : ℝ} (hu : u ∈ Icc 0 1) :
    uniformZeroOne.quantileFn u = u := by
  have hu_supp : u ∈ uniformZeroOne.supportInterval :=
    ⟨hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans_eq ENNReal.ofReal_one⟩
  have hcdf : uniformZeroOne.cdfFn u = u := by
    rw [uniformZeroOne.cdfFn_eq_integral hu_supp]
    simp [uniformZeroOne]
  conv_lhs => rw [← hcdf]
  exact uniformZeroOne.quantileFn_cdfFn hu_supp

private lemma quadraticZeroOne_quantileFn {u : ℝ} (hu : u ∈ Icc 0 1) :
    quadraticZeroOne.quantileFn u = Real.sqrt u := by
  have hs_mem : Real.sqrt u ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg u, Real.sqrt_le_one.mpr hu.2⟩
  have hs_supp : Real.sqrt u ∈ quadraticZeroOne.supportInterval :=
    ⟨hs_mem.1, (ENNReal.ofReal_le_ofReal hs_mem.2).trans_eq ENNReal.ofReal_one⟩
  have hcdf : quadraticZeroOne.cdfFn (Real.sqrt u) = u := by
    rw [quadraticZeroOne.cdfFn_eq_integral hs_supp]
    change ∫ t in (0 : ℝ)..Real.sqrt u, 2 * t = u
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (Real.sqrt u),
        HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      intro t _
      simpa [two_mul] using hasDerivAt_pow 2 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
    simp [Real.sq_sqrt hu.1]
  conv_lhs => rw [← hcdf]
  exact quadraticZeroOne.quantileFn_cdfFn hs_supp

private lemma quantileUtility_uniformZeroOne :
    quantileUtilityFunctional uniformZeroOne.quantileFn = 3 * Real.exp 1 - 7 := by
  have hcongr_integrand : ∀ u ∈ Ioo (0 : ℝ) 1,
      quantileSurvival uniformZeroOne.quantileFn u *
          (2 * (1 - u) + ∫ v in u..1, uniformZeroOne.quantileFn v) =
        Real.exp u * ((5 - 9 * u + 3 * u ^ 2 + u ^ 3) / 2) := by
    intro u hu
    have hexp : quantileExposure uniformZeroOne.quantileFn u = -u - Real.log (1 - u) := by
      rw [quantileExposure]
      have hq : ∫ v in (0 : ℝ)..u, uniformZeroOne.quantileFn v / (1 - v) =
          ∫ v in (0 : ℝ)..u, v / (1 - v) := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le hu.1.le] at hv
        rw [uniformZeroOne_quantileFn ⟨hv.1, hv.2.trans hu.2.le⟩]
      rw [hq]
      have hderiv : ∀ v ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun w ↦ -w - Real.log (1 - w)) (v / (1 - v)) v := by
        intro v hv
        rw [uIcc_of_le hu.1.le] at hv
        have hv_pos : 0 < 1 - v := by linarith [hv.2, hu.2]
        have hd1 : HasDerivAt (fun w : ℝ ↦ 1 - w) (0 - 1) v :=
          (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)
        have hd : HasDerivAt (fun w : ℝ ↦ -w - Real.log (1 - w))
            (-1 - (0 - 1) / (1 - v)) v :=
          (hasDerivAt_id v).fun_neg.fun_sub (hd1.log hv_pos.ne')
        refine hd.congr_deriv ?_
        field_simp [hv_pos.ne']
        ring
      have hint : IntervalIntegrable (fun v ↦ v / (1 - v)) volume 0 u := by
        refine (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
          ?_).intervalIntegrable_of_Icc hu.1.le
        intro v hv
        change 1 - v ≠ 0
        linarith [hv.2, hu.2]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    have hsurv : quantileSurvival uniformZeroOne.quantileFn u = Real.exp u * (1 - u) := by
      rw [quantileSurvival, hexp, show -(-u - Real.log (1 - u)) = u + Real.log (1 - u) by ring,
        Real.exp_add, Real.exp_log (sub_pos.mpr hu.2)]
    have htail : ∫ v in u..1, uniformZeroOne.quantileFn v = (1 - u ^ 2) / 2 := by
      have hq : ∫ v in u..1, uniformZeroOne.quantileFn v = ∫ v in u..1, v := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le hu.2.le] at hv
        exact uniformZeroOne_quantileFn ⟨hu.1.le.trans hv.1, hv.2⟩
      rw [hq]
      have hderiv : ∀ v ∈ uIcc u 1, HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) v v := by
        intro v _
        refine ((hasDerivAt_pow 2 v).div_const 2).congr_deriv ?_
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable u 1)]
      ring
    rw [hsurv, htail]
    ring
  rw [quantileUtilityFunctional, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hcongr_integrand,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let F₀ : ℝ → ℝ := fun u ↦ Real.exp u * (7 - 9 / 2 * u + 1 / 2 * u ^ 3)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F₀ (Real.exp u * ((5 - 9 * u + 3 * u ^ 2 + u ^ 3) / 2)) u := by
    intro u _
    have hpoly : HasDerivAt (fun w : ℝ ↦ 7 - 9 / 2 * w + 1 / 2 * w ^ 3)
        (0 - 9 / 2 * 1 + 1 / 2 * ((3 : ℕ) * u ^ (3 - 1))) u :=
      (((hasDerivAt_const u (7 : ℝ)).fun_sub
        ((hasDerivAt_id u).const_mul (9 / 2))).fun_add
        ((hasDerivAt_pow 3 u).const_mul (1 / 2)))
    refine ((Real.hasDerivAt_exp u).fun_mul hpoly).congr_deriv ?_
    norm_num
    ring
  have hcont : Continuous (fun u : ℝ ↦ Real.exp u * ((5 - 9 * u + 3 * u ^ 2 + u ^ 3) / 2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp [F₀]
  rw [Real.exp_zero]
  ring

private lemma quantileUtility_quadraticZeroOne_lt :
    quantileUtilityFunctional quadraticZeroOne.quantileFn < 3 * Real.exp 1 - 7 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (2 * Real.sqrt u) * (1 - Real.sqrt u) / (1 + Real.sqrt u) *
    (2 * (1 - u) + 2 / 3 * (1 - u * Real.sqrt u))
  have hcongr_integrand : ∀ u ∈ Ioo (0 : ℝ) 1,
      quantileSurvival quadraticZeroOne.quantileFn u *
          (2 * (1 - u) + ∫ v in u..1, quadraticZeroOne.quantileFn v) = g u := by
    intro u hu
    have hs_lt_one : Real.sqrt u < 1 := by
      have hsq := Real.sq_sqrt hu.1.le
      nlinarith [hu.2, Real.sqrt_nonneg u]
    have hexp : quantileExposure quadraticZeroOne.quantileFn u =
        -2 * Real.sqrt u + Real.log (1 + Real.sqrt u) - Real.log (1 - Real.sqrt u) := by
      rw [quantileExposure]
      have hq : ∫ v in (0 : ℝ)..u, quadraticZeroOne.quantileFn v / (1 - v) =
          ∫ v in (0 : ℝ)..u, Real.sqrt v / (1 - v) := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le hu.1.le] at hv
        rw [quadraticZeroOne_quantileFn ⟨hv.1, hv.2.trans hu.2.le⟩]
      rw [hq]
      let H : ℝ → ℝ := fun w ↦
        -2 * Real.sqrt w + Real.log (1 + Real.sqrt w) - Real.log (1 - Real.sqrt w)
      have hH_cont : ContinuousOn H (Icc 0 u) := by
        have h1 : ContinuousOn (fun w ↦ -2 * Real.sqrt w) (Icc 0 u) :=
          (continuous_const.mul Real.continuous_sqrt).continuousOn
        have h2 : ContinuousOn (fun w ↦ Real.log (1 + Real.sqrt w)) (Icc 0 u) :=
          (continuous_const.add Real.continuous_sqrt).continuousOn.log fun w _ ↦
            show 1 + Real.sqrt w ≠ 0 by linarith [Real.sqrt_nonneg w]
        have h3 : ContinuousOn (fun w ↦ Real.log (1 - Real.sqrt w)) (Icc 0 u) :=
          (continuous_const.sub Real.continuous_sqrt).continuousOn.log fun w hw ↦ by
            have hle : Real.sqrt w ≤ Real.sqrt u := Real.sqrt_le_sqrt hw.2
            change 1 - Real.sqrt w ≠ 0
            linarith
        exact (h1.add h2).sub h3
      have hH_deriv : ∀ v ∈ Ioo 0 u, HasDerivAt H (Real.sqrt v / (1 - v)) v := by
        intro v hv
        have hs_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv.1
        have hsv_lt : Real.sqrt v < 1 := lt_of_le_of_lt (Real.sqrt_le_sqrt hv.2.le) hs_lt_one
        have h1pv : 1 + Real.sqrt v ≠ 0 := by linarith
        have h1mv : 1 - Real.sqrt v ≠ 0 := by linarith
        have h1v : 1 - v ≠ 0 := by linarith [hv.2, hu.2]
        have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt v)) v :=
          Real.hasDerivAt_sqrt hv.1.ne'
        have hd1 : HasDerivAt (fun w ↦ -2 * Real.sqrt w) (-2 * (1 / (2 * Real.sqrt v))) v :=
          hd_sqrt.const_mul (-2)
        have hd2 : HasDerivAt (fun w ↦ Real.log (1 + Real.sqrt w))
            ((0 + 1 / (2 * Real.sqrt v)) / (1 + Real.sqrt v)) v :=
          ((hasDerivAt_const v (1 : ℝ)).fun_add hd_sqrt).log h1pv
        have hd3 : HasDerivAt (fun w ↦ Real.log (1 - Real.sqrt w))
            ((0 - 1 / (2 * Real.sqrt v)) / (1 - Real.sqrt v)) v :=
          ((hasDerivAt_const v (1 : ℝ)).fun_sub hd_sqrt).log h1mv
        refine ((hd1.fun_add hd2).fun_sub hd3).congr_deriv ?_
        field_simp [hs_pos.ne', h1pv, h1mv, h1v]
        calc
          ((-(2 * (1 + Real.sqrt v)) + (2 * Real.sqrt v * 0 + 1)) * (1 - Real.sqrt v) -
              (1 + Real.sqrt v) * (2 * Real.sqrt v * 0 - 1)) * (1 - v) =
              2 * Real.sqrt v ^ 2 * (1 - v) := by ring
          _ = 2 * Real.sqrt v ^ 2 * (1 - Real.sqrt v ^ 2) := by
              congr 2; exact (Real.sq_sqrt hv.1.le).symm
          _ = 2 * Real.sqrt v ^ 2 * (1 + Real.sqrt v) * (1 - Real.sqrt v) := by ring
      have hint : IntervalIntegrable (fun v ↦ Real.sqrt v / (1 - v)) volume 0 u :=
        (Real.continuous_sqrt.continuousOn.div (continuousOn_const.sub continuousOn_id)
          fun v hv ↦ show 1 - v ≠ 0 by linarith [hv.2, hu.2]).intervalIntegrable_of_Icc hu.1.le
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le hH_cont hH_deriv hint]
      simp [H]
    have hsurv : quantileSurvival quadraticZeroOne.quantileFn u =
        Real.exp (2 * Real.sqrt u) * (1 - Real.sqrt u) / (1 + Real.sqrt u) := by
      have h1p : 0 < 1 + Real.sqrt u := by linarith [Real.sqrt_nonneg u]
      have h1m : 0 < 1 - Real.sqrt u := by linarith
      rw [quantileSurvival, hexp,
        show -(-2 * Real.sqrt u + Real.log (1 + Real.sqrt u) - Real.log (1 - Real.sqrt u)) =
          2 * Real.sqrt u + Real.log (1 - Real.sqrt u) - Real.log (1 + Real.sqrt u) by ring,
        Real.exp_sub, Real.exp_add, Real.exp_log h1m, Real.exp_log h1p]
    have htail : ∫ v in u..1, quadraticZeroOne.quantileFn v = 2 / 3 * (1 - u * Real.sqrt u) := by
      have hq : ∫ v in u..1, quadraticZeroOne.quantileFn v = ∫ v in u..1, Real.sqrt v := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le hu.2.le] at hv
        exact quadraticZeroOne_quantileFn ⟨hu.1.le.trans hv.1, hv.2⟩
      rw [hq]
      have hderiv : ∀ v ∈ uIcc u 1,
          HasDerivAt (fun w : ℝ ↦ 2 / 3 * w * Real.sqrt w) (Real.sqrt v) v := by
        intro v hv
        rw [uIcc_of_le hu.2.le] at hv
        have hv_pos : 0 < v := lt_of_lt_of_le hu.1 hv.1
        have hs_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
        have hd := ((hasDerivAt_id v).const_mul (2 / 3)).fun_mul (Real.hasDerivAt_sqrt hv_pos.ne')
        refine hd.congr_deriv ?_
        field_simp [hs_pos.ne']
        rw [id_eq, Real.sq_sqrt hv_pos.le]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Real.continuous_sqrt.intervalIntegrable u 1)]
      simp
      ring
    dsimp [g]
    rw [hsurv, htail]
  rw [quantileUtilityFunctional, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hcongr_integrand,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hg_cont : Continuous g := by
    refine Continuous.mul (Continuous.div ?_ ?_ ?_) ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).mul
        (continuous_const.sub Real.continuous_sqrt)
    · exact continuous_const.add Real.continuous_sqrt
    · intro x; linarith [Real.sqrt_nonneg x]
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).add
        (continuous_const.mul (continuous_const.sub (continuous_id.mul Real.continuous_sqrt)))
  have hsub : ∫ u in (0 : ℝ)..1, g u = ∫ s in (0 : ℝ)..1, g (s ^ 2) * (2 * s) := by
    have hsq_deriv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      intro s _
      simpa [two_mul] using hasDerivAt_pow 2 s
    have h := intervalIntegral.integral_comp_mul_deriv hsq_deriv
      ((continuous_const.mul continuous_id).continuousOn) hg_cont
    simpa using h.symm
  rw [hsub]
  let P₂ : ℝ → ℝ := fun s ↦
    4 / 3 * s * (1 - s) ^ 2 * (4 + 4 * s + s ^ 2) * (1 - 8 / 9 * s + 4 / 9 * s ^ 2)
  have hP₂_cont : Continuous (fun s ↦ P₂ s * Real.exp (2 * s)) := by fun_prop
  have hle_int : ∫ s in (0 : ℝ)..1, g (s ^ 2) * (2 * s) ≤
      ∫ s in (0 : ℝ)..1, P₂ s * Real.exp (2 * s) := by
    refine intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (((hg_cont.comp (continuous_pow 2)).mul
        (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
      (hP₂_cont.intervalIntegrable 0 1) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1
    have hsqrt : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs0
    have h1ps : 0 < 1 + s := by linarith
    have hinv : 1 / (1 + s) ≤ 1 - 8 / 9 * s + 4 / 9 * s ^ 2 := by
      rw [div_le_iff₀ h1ps]
      have hnn : 0 ≤ 1 / 9 * s * (2 * s - 1) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith [show (1 - 8 / 9 * s + 4 / 9 * s ^ 2) * (1 + s) =
        1 + 1 / 9 * s * (2 * s - 1) ^ 2 by ring]
    have hfac_nn : 0 ≤ 4 / 3 * s * (1 - s) ^ 2 * (4 + 4 * s + s ^ 2) * Real.exp (2 * s) := by
      positivity
    have heq_lhs : g (s ^ 2) * (2 * s) =
        4 / 3 * s * (1 - s) ^ 2 * (4 + 4 * s + s ^ 2) * Real.exp (2 * s) * (1 / (1 + s)) := by
      dsimp [g]
      rw [hsqrt]
      field_simp [h1ps.ne']
      ring
    have heq_rhs : P₂ s * Real.exp (2 * s) =
        4 / 3 * s * (1 - s) ^ 2 * (4 + 4 * s + s ^ 2) * Real.exp (2 * s) *
          (1 - 8 / 9 * s + 4 / 9 * s ^ 2) := by
      dsimp [P₂]
      ring
    rw [heq_lhs, heq_rhs]
    exact mul_le_mul_of_nonneg_left hinv hfac_nn
  let Q₂ : ℝ → ℝ := fun s ↦
    (-230 + 460 * s - 388 * s ^ 2 + 168 * s ^ 3 - 63 * s ^ 4 + 46 * s ^ 5 -
      28 * s ^ 6 + 8 * s ^ 7) / 27
  have hQ₂_val : ∫ s in (0 : ℝ)..1, P₂ s * Real.exp (2 * s) = 230 / 27 - Real.exp 2 := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ Q₂ x * Real.exp (2 * x)) (P₂ s * Real.exp (2 * s)) s := by
      intro s _
      have hdQ : HasDerivAt Q₂
          ((0 + 460 * 1 - 388 * ((2 : ℕ) * s ^ (2 - 1)) + 168 * ((3 : ℕ) * s ^ (3 - 1)) -
            63 * ((4 : ℕ) * s ^ (4 - 1)) + 46 * ((5 : ℕ) * s ^ (5 - 1)) -
            28 * ((6 : ℕ) * s ^ (6 - 1)) + 8 * ((7 : ℕ) * s ^ (7 - 1))) / 27) s := by
        dsimp [Q₂]
        exact ((((((((hasDerivAt_const s (-230 : ℝ)).fun_add
          ((hasDerivAt_id s).const_mul 460)).fun_sub
          ((hasDerivAt_pow 2 s).const_mul 388)).fun_add
          ((hasDerivAt_pow 3 s).const_mul 168)).fun_sub
          ((hasDerivAt_pow 4 s).const_mul 63)).fun_add
          ((hasDerivAt_pow 5 s).const_mul 46)).fun_sub
          ((hasDerivAt_pow 6 s).const_mul 28)).fun_add
          ((hasDerivAt_pow 7 s).const_mul 8)).div_const 27
      have hdE : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (Real.exp (2 * s) * (2 * 1)) s :=
        (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
      refine (hdQ.fun_mul hdE).congr_deriv ?_
      change _ = 4 / 3 * s * (1 - s) ^ 2 * (4 + 4 * s + s ^ 2) *
        (1 - 8 / 9 * s + 4 / 9 * s ^ 2) * Real.exp (2 * s)
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hP₂_cont.intervalIntegrable 0 1)]
    dsimp [Q₂]
    norm_num [Real.exp_zero]
    ring
  have hexp1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [hle_int, hQ₂_val, hexp1, hexp2]

/-- **Proposition 3(ii)** (`\ref{FOD}`, alias `\ref{fod-welfare}`; `main.tex`, Section 4.2, proved
in Appendix E): named uniform and quadratic distributions on $[0, 1]$. -/
theorem propHigherStakesExample_core :
    FOSD uniformZeroOne.μ quadraticZeroOne.μ ∧
      IsNontrivialComparison uniformZeroOne.μ quadraticZeroOne.μ ∧
      ∀ G : EscalationTech,
        peaceProb G quadraticZeroOne < peaceProb G uniformZeroOne ∧
          exAnteUtility G quadraticZeroOne < exAnteUtility G uniformZeroOne := by
  have hlt_on : ∀ u ∈ Ioo (0 : ℝ) 1,
      uniformZeroOne.quantileFn u < quadraticZeroOne.quantileFn u := by
    intro u hu
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    rw [uniformZeroOne_quantileFn hu_Icc, quadraticZeroOne_quantileFn hu_Icc]
    have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.1.le
    have hs_lt_one : Real.sqrt u < 1 := by nlinarith [hu.2]
    nlinarith
  have hfosd : FOSD uniformZeroOne.μ quadraticZeroOne.μ :=
    fun u hu ↦ (hlt_on u hu).le
  have hnt : IsNontrivialComparison uniformZeroOne.μ quadraticZeroOne.μ := by
    unfold IsNontrivialComparison
    have hset : {u ∈ Ioo (0 : ℝ) 1 |
        quantile uniformZeroOne.μ u ≠ quantile quadraticZeroOne.μ u} = Ioo 0 1 := by
      ext u
      simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro hu
      exact (hlt_on u hu).ne
    rw [hset, Real.volume_Ioo]
    norm_num
  refine ⟨hfosd, hnt, fun G ↦ ⟨?_, ?_⟩⟩
  · exact (propHigherStakesLowerPeace uniformZeroOne quadraticZeroOne G hfosd).2 hnt
  · rw [exAnteUtility_eq_quantileUtility G quadraticZeroOne,
      exAnteUtility_eq_quantileUtility G uniformZeroOne, quantileUtility_uniformZeroOne]
    exact quantileUtility_quadraticZeroOne_lt

/-- **Proposition 3(ii) (existential consequence)** (`\ref{FOD}`, alias `\ref{fod-welfare}`;
`main.tex`, Section 4.2, proved in Appendix E). -/
theorem propHigherStakesCanLowerWelfare :
    ∃ (F₀ F₁ : RegularValueDist),
      FOSD F₀.μ F₁.μ ∧ IsNontrivialComparison F₀.μ F₁.μ ∧
        ∀ G : EscalationTech,
          exAnteUtility G F₁ < exAnteUtility G F₀ ∧ peaceProb G F₁ < peaceProb G F₀ :=
  ⟨uniformZeroOne, quadraticZeroOne, propHigherStakesExample_core.1,
    propHigherStakesExample_core.2.1,
    fun G ↦ (propHigherStakesExample_core.2.2 G).symm⟩

end Escalation
