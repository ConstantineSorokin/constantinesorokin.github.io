/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.MathEcon.SingleParameter.Payment
import Escalation.Proofs.QuantileFoundation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Asymmetric Wild-Type-Perturbed Equilibrium: Existence, Uniqueness, and Matching

Proves **Lemma OA.2 (`\ref{wild-type-uniqueness}`)** (`online.tex`) in full Borel
pure-strategy generality for arbitrary `F₁, F₂ : RegularValueDist`
($0 \le \underline\theta_i < \bar\theta_i \le \infty$), `G : EscalationTech`
($0 < \bar T \le \infty$), and $c \in (0, 1)$, exporting explicit canonical perturbed strategies
and rank-matching bijections for downstream limit proofs.
-/

namespace Escalation

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Lower limit $\Lambda_{Q,c}(0^+) \in [-\infty, 0]$ in `EReal` of the $c$-perturbed matching
index (`online.tex`, Lemma OA.2). -/
def lowerPerturbedMatchingLimit (Q : ℝ → ℝ) (c : ℝ) : EReal :=
  -((∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 / (Q s * (1 - c * s)))) : EReal)

/-- Party 1's lowest escalating rank $u_{0,c} \in [0, 1)$ in the $c$-perturbed game. -/
def perturbedLowestRank₁ (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) : ℝ :=
  sInf (insert (1 : ℝ)
    {u ∈ Ioo (0 : ℝ) 1 |
      lowerPerturbedMatchingLimit Q₂ c <
        ((perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c : ℝ) : EReal)})

/-- Party 2's lowest escalating rank $v_{0,c} \in [0, 1)$ in the $c$-perturbed game. -/
def perturbedLowestRank₂ (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) : ℝ :=
  perturbedLowestRank₁ Q₂ Q₁ c

/-- Explicit $c$-perturbed rank-matching bijection $v_c : [u_{0,c}, 1] \to [v_{0,c}, 1]$
(`online.tex`, Online Appendix OA, eq. `\eqref{wild-type-matching}`). -/
def perturbedRankMatch (Q₁ Q₂ : ℝ → ℝ) (c u : ℝ) : ℝ :=
  if u ≤ perturbedLowestRank₁ Q₁ Q₂ c then perturbedLowestRank₂ Q₁ Q₂ c
  else if 1 ≤ u then 1
  else sInf {v ∈ Ioo (0 : ℝ) 1 |
    perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c ≤
      perturbedMatchingIndex Q₂ c v}

/-- Party 1's $c$-perturbed planned exposure in rank coordinates:
$b_{1,c}(u) = \int_{u_{0,c}}^u \frac{c\,Q_2(v_c(s))}{1 - c s}\,ds$ for $u > u_{0,c}$, and $0$ for
$u \le u_{0,c}$ (`online.tex`, Lemma OA.2). -/
def asymPerturbedExposure₁ (Q₁ Q₂ : ℝ → ℝ) (c u : ℝ) : ℝ :=
  if u ≤ perturbedLowestRank₁ Q₁ Q₂ c then 0
  else ∫ s in perturbedLowestRank₁ Q₁ Q₂ c..u,
    c * Q₂ (perturbedRankMatch Q₁ Q₂ c s) / (1 - c * s)

/-- Party 2's $c$-perturbed planned exposure in rank coordinates (`online.tex`, Lemma OA.2). -/
def asymPerturbedExposure₂ (Q₁ Q₂ : ℝ → ℝ) (c v : ℝ) : ℝ :=
  asymPerturbedExposure₁ Q₂ Q₁ c v

/-- Party 1's canonical $c$-perturbed physical strategy
$\tau_{1,c}(x) = H_G^{-1}(b_{1,c}(F_1(x)))$. -/
def asymPerturbedPhysicalStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c x : ℝ) : ℝ :=
  G.invHazardClock (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c (F₁.cdfFn x))

/-- Party 2's canonical $c$-perturbed physical strategy
$\tau_{2,c}(y) = H_G^{-1}(b_{2,c}(F_2(y)))$. -/
def asymPerturbedPhysicalStrategy₂ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c y : ℝ) : ℝ :=
  asymPerturbedPhysicalStrategy₁ G F₂ F₁ c y

/-- Party 1's canonical extended $c$-perturbed strategy `ℝ → ℝ≥0∞`. -/
def asymPerturbedExtendedStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c θ : ℝ) : ℝ≥0∞ :=
  if θ < F₁.θMin then 0
  else ENNReal.ofReal (asymPerturbedPhysicalStrategy₁ G F₁ F₂ c θ)

/-- Party 2's canonical extended $c$-perturbed strategy `ℝ → ℝ≥0∞`. -/
def asymPerturbedExtendedStrategy₂ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c θ : ℝ) : ℝ≥0∞ :=
  asymPerturbedExtendedStrategy₁ G F₂ F₁ c θ

/-! ### 1. Mean-Value, Quantile, and Perturbed Matching-Index Helpers -/

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f a = f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hfc hfd
  have hsub : f b - f a = 0 :=
    (div_eq_zero_iff.mp hz.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
  linarith

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨z, hz_mem, hz⟩ := exists_hasDerivAt_eq_slope f f' hlt hfc hfd
  have hpos : 0 < b - a := sub_pos.mpr hlt
  have h0 : 0 ≤ (f b - f a) / (b - a) := hz ▸ hnn z hz_mem
  have hmul := mul_nonneg h0 hpos.le
  rw [div_mul_cancel₀ _ hpos.ne'] at hmul
  linarith

private lemma ge_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    f b ≤ f a := by
  have h := le_of_hasDerivAt_nonneg hab hfc.neg (fun x hx ↦ (hfd x hx).neg)
    (fun x hx ↦ neg_nonneg.mpr (hnp x hx))
  simp only [Pi.neg_apply] at h
  linarith

private lemma quantileFn_pos (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < F.quantileFn u :=
  F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hu).1

private lemma cdfFn_mem_Icc (F : RegularValueDist) (x : ℝ) : F.cdfFn x ∈ Icc (0 : ℝ) 1 :=
  ⟨ProbabilityTheory.cdf_nonneg F.μ x, ProbabilityTheory.cdf_le_one F.μ x⟩

private lemma cdfFn_mem_Ioc (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.posSupportInterval) :
    F.cdfFn x ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, ProbabilityTheory.cdf_le_one F.μ x⟩
  rw [← F.cdfFn_of_le_θMin le_rfl]
  exact F.strictMonoOn_cdfFn ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2⟩ hx.1

private lemma cdfFn_mem_Ioo (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.interiorInterval) :
    F.cdfFn x ∈ Ioo (0 : ℝ) 1 :=
  ⟨(cdfFn_mem_Ioc F ⟨hx.1, hx.2.le⟩).1, F.cdfFn_lt_one hx.2⟩

private def matchingIntegrand (Q : ℝ → ℝ) (c s : ℝ) : ℝ :=
  1 / (Q s * (1 - c * s))

private lemma one_sub_mul_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ≤ 1) :
    0 < 1 - c * s := by
  nlinarith [hc.1, hc.2]

private lemma matchingIntegrand_pos (F : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < matchingIntegrand F.quantileFn c s :=
  div_pos one_pos (mul_pos (quantileFn_pos F hs) (one_sub_mul_pos hc hs.2.le))

private lemma continuousOn_matchingIntegrand (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (matchingIntegrand F.quantileFn c) (Ioo (0 : ℝ) 1) :=
  continuousOn_const.div
    ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    fun _ hs ↦ (mul_pos (quantileFn_pos F hs) (one_sub_mul_pos hc hs.2.le)).ne'

private lemma integrableOn_matchingIntegrand_Ioo (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Ioc (0 : ℝ) 1) (hw₂ : w₂ ∈ Ioc (0 : ℝ) 1)
    (hlt : w₁ < w₂) :
    IntegrableOn (matchingIntegrand F.quantileFn c) (Ioo w₁ w₂) volume := by
  have hw₁_Ioo : w₁ ∈ Ioo (0 : ℝ) 1 := ⟨hw₁.1, hlt.trans_le hw₂.2⟩
  have hsub : Ioo w₁ w₂ ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦ ⟨hw₁.1.trans hs.1, hs.2.trans_le hw₂.2⟩
  have hmeas : AEStronglyMeasurable (matchingIntegrand F.quantileFn c)
      (volume.restrict (Ioo w₁ w₂)) :=
    ((continuousOn_matchingIntegrand F hc).mono hsub).aestronglyMeasurable measurableSet_Ioo
  let M := 1 / (F.quantileFn w₁ * (1 - c))
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioo w₁ w₂) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := hsub hs
  have hpos := matchingIntegrand_pos F hc hs_Ioo
  rw [Real.norm_of_nonneg hpos.le]
  have hq_le : F.quantileFn w₁ ≤ F.quantileFn s :=
    F.strictMonoOn_quantileFn.monotoneOn ⟨hw₁_Ioo.1.le, hw₁_Ioo.2⟩ ⟨hs_Ioo.1.le, hs_Ioo.2⟩
      hs.1.le
  have hc_le : 1 - c ≤ 1 - c * s := by nlinarith [hc.1, hs_Ioo.2]
  have hden_pos : 0 < F.quantileFn w₁ * (1 - c) :=
    mul_pos (quantileFn_pos F hw₁_Ioo) (sub_pos.mpr hc.2)
  exact one_div_le_one_div_of_le hden_pos
    (mul_le_mul hq_le hc_le (sub_pos.mpr hc.2).le (quantileFn_pos F hs_Ioo).le)

private lemma intervalIntegrable_matchingIntegrand (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (matchingIntegrand F.quantileFn c) volume a b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      (integrableOn_matchingIntegrand_Ioo F hc ha hb hlt)
  · exact IntervalIntegrable.refl
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hgt.le).mpr
      (integrableOn_matchingIntegrand_Ioo F hc hb ha hgt)).symm

private lemma continuousOn_perturbedMatchingIndex (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (perturbedMatchingIndex F.quantileFn c) (Ioc (0 : ℝ) 1) := by
  intro w hw
  let δ := min (w / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hw.1) (by norm_num)
  have hδ_lt_w : δ < w := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hw.1)
  have hδ_le_half : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  have hδ_le_one : δ ≤ 1 := le_trans hδ_le_half (by norm_num)
  have hint := intervalIntegrable_matchingIntegrand F hc ⟨hδ_pos, hδ_le_one⟩ ⟨zero_lt_one, le_rfl⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ uIcc δ 1 := by
    rw [uIcc_of_le hδ_le_one]
    exact ⟨hδ_le_half, by norm_num⟩
  have hcont_Icc : ContinuousOn (perturbedMatchingIndex F.quantileFn c) (Icc δ 1) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint hhalf_mem
    rwa [uIcc_of_le hδ_le_one] at hprim
  have hw_Icc : w ∈ Icc δ 1 := ⟨hδ_lt_w.le, hw.2⟩
  refine (hcont_Icc w hw_Icc).mono_of_mem_nhdsWithin ?_
  have hsub : Ioc (0 : ℝ) 1 ∩ Ici δ ⊆ Icc δ 1 := fun x hx ↦ ⟨hx.2, hx.1.2⟩
  exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ici_mem_nhds hδ_lt_w)) hsub

private lemma hasDerivAt_perturbedMatchingIndex (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (perturbedMatchingIndex F.quantileFn c)
      (1 / (F.quantileFn w * (1 - c * w))) w := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint := intervalIntegrable_matchingIntegrand F hc hhalf ⟨hw.1, hw.2.le⟩
  have hcont_oo := continuousOn_matchingIntegrand F hc
  have hmeas : StronglyMeasurableAtFilter (matchingIntegrand F.quantileFn c) (𝓝 w) volume :=
    hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo w hw
  have hcontAt := hcont_oo.continuousAt (Ioo_mem_nhds hw.1 hw.2)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

private lemma strictMonoOn_perturbedMatchingIndex (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (perturbedMatchingIndex F.quantileFn c) (Ioc (0 : ℝ) 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := intervalIntegrable_matchingIntegrand F hc hhalf hw₁
  have h2 := intervalIntegrable_matchingIntegrand F hc hw₁ hw₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hpos : 0 < ∫ s in w₁..w₂, matchingIntegrand F.quantileFn c s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ matchingIntegrand_pos F hc ⟨lt_trans hw₁.1 hs.1, lt_of_lt_of_le hs.2 hw₂.2⟩) hlt
  change (∫ s in (1 / 2 : ℝ)..w₁, matchingIntegrand F.quantileFn c s) <
    ∫ s in (1 / 2 : ℝ)..w₂, matchingIntegrand F.quantileFn c s
  linarith

private lemma perturbedMatchingIndex_half (Q : ℝ → ℝ) (c : ℝ) :
    perturbedMatchingIndex Q c (1 / 2) = 0 := by
  simp [perturbedMatchingIndex]

private lemma perturbedMatchingIndex_one_pos (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < perturbedMatchingIndex F.quantileFn c 1 := by
  rw [← perturbedMatchingIndex_half F.quantileFn c]
  exact strictMonoOn_perturbedMatchingIndex F hc ⟨by norm_num, by norm_num⟩ ⟨zero_lt_one, le_rfl⟩
    (by norm_num)

private lemma lowerPerturbedMatchingLimit_nonpos (Q : ℝ → ℝ) (c : ℝ) :
    lowerPerturbedMatchingLimit Q c ≤ 0 := by
  unfold lowerPerturbedMatchingLimit
  simpa using EReal.neg_strictAnti.antitone (EReal.coe_ennreal_nonneg _)

private lemma coe_perturbedMatchingIndex_eq_neg_lintegral (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) (1 / 2)) :
    ((perturbedMatchingIndex F.quantileFn c w : ℝ) : EReal) =
      -(((∫⁻ s in Ioo w (1 / 2),
          ENNReal.ofReal (matchingIntegrand F.quantileFn c s)) : ℝ≥0∞) : EReal) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw_Ioc : w ∈ Ioc (0 : ℝ) 1 := ⟨hw.1, le_trans hw.2 (by norm_num)⟩
  have hint_iv := intervalIntegrable_matchingIntegrand F hc hw_Ioc hhalf
  have hint_oo : IntegrableOn (matchingIntegrand F.quantileFn c) (Ioo w (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.2).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo w (1 / 2))] matchingIntegrand F.quantileFn c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (matchingIntegrand_pos F hc ⟨lt_trans hw.1 hs.1, lt_of_lt_of_le hs.2 (by norm_num)⟩).le
  have h_eq : perturbedMatchingIndex F.quantileFn c w =
      -∫ s in Ioo w (1 / 2), matchingIntegrand F.quantileFn c s := by
    unfold perturbedMatchingIndex
    change (∫ s in (1 / 2 : ℝ)..w, matchingIntegrand F.quantileFn c s) = _
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hw.2,
      integral_Ioc_eq_integral_Ioo]
  have h_int_nn : 0 ≤ ∫ s in Ioo w (1 / 2), matchingIntegrand F.quantileFn c s :=
    setIntegral_nonneg_of_ae_restrict hnn
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint_oo hnn
  rw [h_eq, EReal.coe_neg, ← h_ofReal, EReal.coe_ennreal_ofReal, max_eq_left h_int_nn]

private lemma lowerPerturbedMatchingLimit_lt_coe (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) :
    lowerPerturbedMatchingLimit F.quantileFn c <
      ((perturbedMatchingIndex F.quantileFn c w : ℝ) : EReal) := by
  let w' := min (w / 2) (1 / 4)
  have hw'_pos : 0 < w' := lt_min (half_pos hw.1) (by norm_num)
  have hw'_lt_w : w' < w := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hw.1)
  have hw'_half : w' ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  have hmono_lint :
      (∫⁻ s in Ioo w' (1 / 2), ENNReal.ofReal (matchingIntegrand F.quantileFn c s)) ≤
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (matchingIntegrand F.quantileFn c s) :=
    lintegral_mono_set (Ioo_subset_Ioo_left hw'_pos.le)
  have hle : lowerPerturbedMatchingLimit F.quantileFn c ≤
      ((perturbedMatchingIndex F.quantileFn c w' : ℝ) : EReal) := by
    rw [coe_perturbedMatchingIndex_eq_neg_lintegral F hc ⟨hw'_pos, hw'_half⟩]
    exact EReal.neg_strictAnti.antitone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmono_lint)
  have hlt : perturbedMatchingIndex F.quantileFn c w' < perturbedMatchingIndex F.quantileFn c w :=
    strictMonoOn_perturbedMatchingIndex F hc
      ⟨hw'_pos, le_trans hw'_half (by norm_num)⟩ hw hw'_lt_w
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hlt)

private lemma exists_perturbedMatchingIndex_lt_of_gt_limit (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {y : ℝ}
    (hy : lowerPerturbedMatchingLimit F.quantileFn c < (y : EReal)) :
    ∃ v ∈ Ioo (0 : ℝ) (1 / 2), perturbedMatchingIndex F.quantileFn c v < y := by
  rcases le_or_gt 0 y with hy_nn | hy_neg
  · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hlt : perturbedMatchingIndex F.quantileFn c (1 / 4) <
        perturbedMatchingIndex F.quantileFn c (1 / 2) :=
      strictMonoOn_perturbedMatchingIndex F hc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [perturbedMatchingIndex_half] at hlt
    linarith
  · let r := -y
    have hr_pos : 0 < r := neg_pos.mpr hy_neg
    have hy_coe : (y : EReal) = -((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le, ← EReal.coe_neg, neg_neg]
    rw [hy_coe, lowerPerturbedMatchingLimit] at hy
    have hr_lt : ENNReal.ofReal r <
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (matchingIntegrand F.quantileFn c s) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.mp (EReal.neg_strictAnti.lt_iff_gt.mp hy)
    let ν := volume.withDensity (fun s ↦ ENNReal.ofReal (matchingIntegrand F.quantileFn c s))
    let E : ℕ → Set ℝ := fun n ↦ Ioo (1 / ((n : ℝ) + 3)) (1 / 2)
    have hE_mono : Monotone E := by
      intro m n hmn s hs
      refine ⟨lt_of_le_of_lt ?_ hs.1, hs.2⟩
      have hmn_real : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      exact one_div_le_one_div_of_le (by positivity) hmn_real
    have hE_union : (⋃ n, E n) = Ioo (0 : ℝ) (1 / 2) := by
      ext s
      simp only [mem_iUnion, mem_Ioo, E]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨lt_trans (by positivity) hn.1, hn.2⟩, fun hs ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / s)
      refine ⟨n, ?_, hs.2⟩
      have hs_pos := hs.1
      have hgt : 1 / s < (n : ℝ) + 3 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr
        (by have := (div_lt_iff₀ hs_pos).mp hgt; nlinarith)
    have htend : Tendsto (ν ∘ E) atTop (𝓝 (ν (Ioo (0 : ℝ) (1 / 2)))) := by
      rw [← hE_union]
      exact tendsto_measure_iUnion_atTop hE_mono
    have hν_lim : ν (Ioo (0 : ℝ) (1 / 2)) =
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (matchingIntegrand F.quantileFn c s) :=
      withDensity_apply _ measurableSet_Ioo
    rw [← hν_lim] at hr_lt
    obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hr_lt)).exists
    let v := 1 / ((n : ℝ) + 3)
    have hv_mem : v ∈ Ioo (0 : ℝ) (1 / 2) :=
      ⟨by positivity, by dsimp [v]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
    refine ⟨v, hv_mem, ?_⟩
    have hν_En : ν (E n) =
        ∫⁻ s in Ioo v (1 / 2), ENNReal.ofReal (matchingIntegrand F.quantileFn c s) :=
      withDensity_apply _ measurableSet_Ioo
    have hlt_ereal : ((perturbedMatchingIndex F.quantileFn c v : ℝ) : EReal) < (y : EReal) := by
      rw [coe_perturbedMatchingIndex_eq_neg_lintegral F hc ⟨hv_mem.1, hv_mem.2.le⟩, hy_coe,
        ← hν_En]
      exact EReal.neg_strictAnti (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hn)
    exact EReal.coe_lt_coe_iff.mp hlt_ereal

/-! ### 2. Properties of `perturbedLowestRank₁/₂`, `perturbedRankMatch`, and Exposures -/

private def matchingActiveSet (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) : Set ℝ :=
  {u ∈ Ioo (0 : ℝ) 1 |
    lowerPerturbedMatchingLimit Q₂ c <
      ((perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c : ℝ) : EReal)}

private lemma perturbedLowestRank₁_mem_Ico (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c ∈ Ico (0 : ℝ) 1 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let S := insert (1 : ℝ) (matchingActiveSet Q₁ Q₂ c)
  have hbdd : BddBelow S := by
    refine ⟨0, fun u hu ↦ ?_⟩
    rcases hu with rfl | huA
    · exact zero_le_one
    · exact huA.1.1.le
  have h0_le : 0 ≤ perturbedLowestRank₁ Q₁ Q₂ c :=
    le_csInf (insert_nonempty _ _) fun u hu ↦ by
      rcases hu with rfl | huA
      · exact zero_le_one
      · exact huA.1.1.le
  have h1_pos : 0 < perturbedMatchingIndex Q₂ c 1 := perturbedMatchingIndex_one_pos F₂ hc
  have hcont1 : ContinuousWithinAt
      (fun w ↦ perturbedMatchingIndex Q₁ c w + perturbedMatchingShift Q₁ Q₂ c)
      (Ioc (0 : ℝ) 1) 1 :=
    (continuousOn_perturbedMatchingIndex F₁ hc 1 ⟨zero_lt_one, le_rfl⟩).add
      continuousWithinAt_const
  have hval1 : perturbedMatchingIndex Q₁ c 1 + perturbedMatchingShift Q₁ Q₂ c =
      perturbedMatchingIndex Q₂ c 1 := by
    unfold perturbedMatchingShift; ring
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont1
    (perturbedMatchingIndex Q₂ c 1 / 2) (half_pos h1_pos)
  let u_hi := max (1 / 2) (1 - δ / 2)
  have hu_hi_mem : u_hi ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hu_hi_dist : dist u_hi 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_hi_mem.2)]
    have : 1 - δ / 2 ≤ u_hi := le_max_right _ _
    linarith
  have hclose := hδ ⟨hu_hi_mem.1, hu_hi_mem.2.le⟩ hu_hi_dist
  rw [Real.dist_eq, hval1] at hclose
  have hu_hi_pos : 0 < perturbedMatchingIndex Q₁ c u_hi + perturbedMatchingShift Q₁ Q₂ c := by
    linarith [abs_lt.mp hclose]
  have hu_hi_A : u_hi ∈ matchingActiveSet Q₁ Q₂ c := by
    refine ⟨hu_hi_mem, lt_of_le_of_lt (lowerPerturbedMatchingLimit_nonpos Q₂ c) ?_⟩
    exact EReal.coe_pos.mpr hu_hi_pos
  have hlt1 : perturbedLowestRank₁ Q₁ Q₂ c < 1 :=
    lt_of_le_of_lt (csInf_le hbdd (Or.inr hu_hi_A)) hu_hi_mem.2
  exact ⟨h0_le, hlt1⟩

private lemma lowerPerturbedMatchingLimit_lt_iff_mem_Ioo (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerPerturbedMatchingLimit F₂.quantileFn c <
      ((perturbedMatchingIndex F₁.quantileFn c u +
          perturbedMatchingShift F₁.quantileFn F₂.quantileFn c : ℝ) : EReal) ↔
      u ∈ Ioo (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  let S := insert (1 : ℝ) (matchingActiveSet Q₁ Q₂ c)
  have hbdd : BddBelow S :=
    ⟨0, fun x hx ↦ by rcases hx with rfl | hxA; exacts [zero_le_one, hxA.1.1.le]⟩
  refine ⟨fun hlt ↦ ⟨?_, hu.2⟩, fun ⟨hu₀_lt, _⟩ ↦ ?_⟩
  · obtain ⟨y, hy_lo, hy_hi⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hy_real : y < perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c :=
      EReal.coe_lt_coe_iff.mp hy_hi
    have hcont : ContinuousAt
        (fun w ↦ perturbedMatchingIndex Q₁ c w + perturbedMatchingShift Q₁ Q₂ c) u :=
      ((continuousOn_perturbedMatchingIndex F₁ hc).continuousAt
        (Ioc_mem_nhds hu.1 hu.2)).add continuousAt_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont
      ((perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c - y) / 2) (by linarith)
    let u' := max (u / 2) (u - δ / 2)
    have hu'_Ioo : u' ∈ Ioo (0 : ℝ) u :=
      ⟨lt_of_lt_of_le (half_pos hu.1) (le_max_left _ _),
        max_lt (half_lt_self hu.1) (by linarith)⟩
    have hu'_dist : dist u' u < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu'_Ioo.2)]
      have : u - δ / 2 ≤ u' := le_max_right _ _
      linarith
    have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hδ hu'_dist)
    have hy_lt_u' : y < perturbedMatchingIndex Q₁ c u' + perturbedMatchingShift Q₁ Q₂ c := by
      linarith
    have hu'_A : u' ∈ matchingActiveSet Q₁ Q₂ c :=
      ⟨⟨hu'_Ioo.1, lt_trans hu'_Ioo.2 hu.2⟩, lt_trans hy_lo (EReal.coe_lt_coe_iff.mpr hy_lt_u')⟩
    exact lt_of_le_of_lt (csInf_le hbdd (Or.inr hu'_A)) hu'_Ioo.2
  · obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hu₀_lt
    rcases hxS with rfl | hxA
    · linarith [hu.2]
    · have hmono : perturbedMatchingIndex Q₁ c x < perturbedMatchingIndex Q₁ c u :=
        strictMonoOn_perturbedMatchingIndex F₁ hc ⟨hxA.1.1, hxA.1.2.le⟩ ⟨hu.1, hu.2.le⟩ hx_lt
      exact lt_trans hxA.2 (EReal.coe_lt_coe_iff.mpr (by linarith))

private lemma perturbedLowestRank_mul_eq_zero (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c *
      perturbedLowestRank₂ F₁.quantileFn F₂.quantileFn c = 0 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  let v₀ := perturbedLowestRank₂ Q₁ Q₂ c
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  rcases hu₀.1.eq_or_lt with hu0 | hu_pos
  · rw [← hu0, zero_mul]
  · suffices hv0 : perturbedLowestRank₂ F₁.quantileFn F₂.quantileFn c = 0 by
      rw [hv0, mul_zero]
    have hu₀_Ioo : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, hu₀.2⟩
    have hnot_lt : ¬ (lowerPerturbedMatchingLimit Q₂ c <
        ((perturbedMatchingIndex Q₁ c u₀ + perturbedMatchingShift Q₁ Q₂ c : ℝ) : EReal)) := by
      rw [lowerPerturbedMatchingLimit_lt_iff_mem_Ioo F₁ F₂ hc hu₀_Ioo]
      exact fun h ↦ lt_irrefl u₀ h.1
    have hle_lim :
        ((perturbedMatchingIndex Q₁ c u₀ + perturbedMatchingShift Q₁ Q₂ c : ℝ) : EReal) ≤
          lowerPerturbedMatchingLimit Q₂ c := not_lt.mp hnot_lt
    by_contra hv_ne
    have hv_pos : 0 < v₀ := lt_of_le_of_ne hv₀.1 (Ne.symm hv_ne)
    have hv₀_Ioo : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos, hv₀.2⟩
    have hlt_v₀ : lowerPerturbedMatchingLimit Q₂ c <
        ((perturbedMatchingIndex Q₂ c v₀ : ℝ) : EReal) :=
      lowerPerturbedMatchingLimit_lt_coe F₂ hc ⟨hv_pos, hv₀.2.le⟩
    have hineq_real : perturbedMatchingIndex Q₁ c u₀ + perturbedMatchingShift Q₁ Q₂ c <
        perturbedMatchingIndex Q₂ c v₀ :=
      EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle_lim hlt_v₀)
    have hshift : perturbedMatchingShift Q₂ Q₁ c = -perturbedMatchingShift Q₁ Q₂ c := by
      unfold perturbedMatchingShift; ring
    have hlt_Q₁ : lowerPerturbedMatchingLimit Q₁ c <
        ((perturbedMatchingIndex Q₂ c v₀ + perturbedMatchingShift Q₂ Q₁ c : ℝ) : EReal) := by
      refine lt_trans (lowerPerturbedMatchingLimit_lt_coe F₁ hc ⟨hu_pos, hu₀.2.le⟩) ?_
      rw [EReal.coe_lt_coe_iff, hshift]
      linarith
    have hv_in := (lowerPerturbedMatchingLimit_lt_iff_mem_Ioo F₂ F₁ hc hv₀_Ioo).mp hlt_Q₁
    exact lt_irrefl v₀ hv_in.1

private lemma perturbedRankMatch_mem_and_index_eq (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v := perturbedRankMatch Q₁ Q₂ c u
    v ∈ Ioo (perturbedLowestRank₂ Q₁ Q₂ c) 1 ∧
      perturbedMatchingIndex Q₂ c v =
        perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c := by
  intro Q₁ Q₂ v
  let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  let v₀ := perturbedLowestRank₂ Q₁ Q₂ c
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
  let y := perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c
  have hy_gt : lowerPerturbedMatchingLimit Q₂ c < (y : EReal) :=
    (lowerPerturbedMatchingLimit_lt_iff_mem_Ioo F₁ F₂ hc hu_Ioo).mpr hu
  have hy_lt1 : y < perturbedMatchingIndex Q₂ c 1 := by
    have hlt : perturbedMatchingIndex Q₁ c u < perturbedMatchingIndex Q₁ c 1 :=
      strictMonoOn_perturbedMatchingIndex F₁ hc ⟨hu_Ioo.1, hu.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hu.2
    dsimp [y, perturbedMatchingShift]
    linarith
  obtain ⟨v_lo, hv_lo_mem, hv_lo_lt⟩ := exists_perturbedMatchingIndex_lt_of_gt_limit F₂ hc hy_gt
  have hv_lo_le1 : v_lo ≤ 1 := le_trans hv_lo_mem.2.le (by norm_num)
  have hcont_Icc : ContinuousOn (perturbedMatchingIndex Q₂ c) (Icc v_lo 1) :=
    (continuousOn_perturbedMatchingIndex F₂ hc).mono
      (fun s hs ↦ ⟨lt_of_lt_of_le hv_lo_mem.1 hs.1, hs.2⟩)
  obtain ⟨v_star, hv_star_Icc, hv_star_eq⟩ :=
    intermediate_value_Icc hv_lo_le1 hcont_Icc ⟨hv_lo_lt.le, hy_lt1.le⟩
  have hv_star_gt : v_lo < v_star := by
    refine lt_of_le_of_ne hv_star_Icc.1 fun h_eq ↦ ?_
    rw [← h_eq] at hv_star_eq
    exact hv_lo_lt.ne hv_star_eq
  have hv_star_lt1 : v_star < 1 := by
    refine lt_of_le_of_ne hv_star_Icc.2 fun h_eq ↦ ?_
    rw [h_eq] at hv_star_eq
    exact hy_lt1.ne hv_star_eq.symm
  have hv_star_Ioo : v_star ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hv_lo_mem.1 hv_star_gt, hv_star_lt1⟩
  have hset : {w ∈ Ioo (0 : ℝ) 1 | y ≤ perturbedMatchingIndex Q₂ c w} = Ico v_star 1 := by
    ext w
    simp only [mem_Ioo, mem_Ico]
    refine ⟨fun ⟨hw, hyw⟩ ↦ ⟨?_, hw.2⟩,
      fun ⟨hvw, hw1⟩ ↦ ⟨⟨lt_of_lt_of_le hv_star_Ioo.1 hvw, hw1⟩, ?_⟩⟩
    · by_contra! hlt
      have hmono := strictMonoOn_perturbedMatchingIndex F₂ hc ⟨hw.1, hw.2.le⟩
        ⟨hv_star_Ioo.1, hv_star_Ioo.2.le⟩ hlt
      linarith [hv_star_eq]
    · rw [← hv_star_eq]
      exact (strictMonoOn_perturbedMatchingIndex F₂ hc).monotoneOn
        ⟨hv_star_Ioo.1, hv_star_Ioo.2.le⟩ ⟨lt_of_lt_of_le hv_star_Ioo.1 hvw, hw1.le⟩ hvw
  have hv_eq : v = v_star := by
    dsimp [v, perturbedRankMatch]
    rw [if_neg (not_le.mpr hu.1), if_neg (not_le.mpr hu.2), hset, csInf_Ico hv_star_lt1]
  rw [hv_eq]
  refine ⟨?_, hv_star_eq⟩
  have hshift : perturbedMatchingShift Q₂ Q₁ c = -perturbedMatchingShift Q₁ Q₂ c := by
    unfold perturbedMatchingShift; ring
  refine (lowerPerturbedMatchingLimit_lt_iff_mem_Ioo F₂ F₁ hc hv_star_Ioo).mp ?_
  have heq_u : perturbedMatchingIndex Q₂ c v_star + perturbedMatchingShift Q₂ Q₁ c =
      perturbedMatchingIndex Q₁ c u := by
    rw [hv_star_eq, hshift]; dsimp [y]; ring
  rw [heq_u]
  exact lowerPerturbedMatchingLimit_lt_coe F₁ hc ⟨hu_Ioo.1, hu.2.le⟩

private lemma perturbedRankMatch_u₀ (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) :
    perturbedRankMatch Q₁ Q₂ c (perturbedLowestRank₁ Q₁ Q₂ c) =
      perturbedLowestRank₂ Q₁ Q₂ c := by
  simp [perturbedRankMatch]

private lemma perturbedRankMatch_one (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    perturbedRankMatch F₁.quantileFn F₂.quantileFn c 1 = 1 := by
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  unfold perturbedRankMatch
  rw [if_neg (not_le.mpr hu₀.2), if_pos le_rfl]

private lemma mapsTo_perturbedRankMatch (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    MapsTo (perturbedRankMatch F₁.quantileFn F₂.quantileFn c)
      (Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1)
      (Icc (perturbedLowestRank₂ F₁.quantileFn F₂.quantileFn c) 1) := by
  intro u hu
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  rcases hu.1.eq_or_lt with rfl | hu_gt
  · rw [perturbedRankMatch_u₀]
    exact ⟨le_rfl, hv₀.2.le⟩
  · rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [perturbedRankMatch_one F₁ F₂ hc]
      exact ⟨hv₀.2.le, le_rfl⟩
    · have hm := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc ⟨hu_gt, hu_lt⟩).1
      exact ⟨hm.1.le, hm.2.le⟩

private lemma perturbedMatchingIndex_perturbedRankMatch (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :
    perturbedMatchingIndex F₂.quantileFn c (perturbedRankMatch F₁.quantileFn F₂.quantileFn c u) =
      perturbedMatchingIndex F₁.quantileFn c u +
        perturbedMatchingShift F₁.quantileFn F₂.quantileFn c := by
  rcases hu.2.eq_or_lt with rfl | hu_lt
  · rw [perturbedRankMatch_one F₁ F₂ hc]
    unfold perturbedMatchingShift; ring
  · exact (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc ⟨hu.1, hu_lt⟩).2

private lemma leftInvOn_perturbedRankMatch (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    LeftInvOn (perturbedRankMatch F₂.quantileFn F₁.quantileFn c)
      (perturbedRankMatch F₁.quantileFn F₂.quantileFn c)
      (Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) := by
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hu_gt
  · rw [perturbedRankMatch_u₀]
    exact perturbedRankMatch_u₀ F₂.quantileFn F₁.quantileFn c
  · rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [perturbedRankMatch_one F₁ F₂ hc, perturbedRankMatch_one F₂ F₁ hc]
    · obtain ⟨hv_mem, hv_eq⟩ := perturbedRankMatch_mem_and_index_eq F₁ F₂ hc ⟨hu_gt, hu_lt⟩
      obtain ⟨hu'_mem, hu'_eq⟩ := perturbedRankMatch_mem_and_index_eq F₂ F₁ hc hv_mem
      have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
      have hshift : perturbedMatchingShift F₂.quantileFn F₁.quantileFn c =
          -perturbedMatchingShift F₁.quantileFn F₂.quantileFn c := by
        unfold perturbedMatchingShift; ring
      rw [hv_eq, hshift] at hu'_eq
      have h_idx_eq : perturbedMatchingIndex F₁.quantileFn c
          (perturbedRankMatch F₂.quantileFn F₁.quantileFn c
            (perturbedRankMatch F₁.quantileFn F₂.quantileFn c u)) =
          perturbedMatchingIndex F₁.quantileFn c u := by linarith
      exact (strictMonoOn_perturbedMatchingIndex F₁ hc).injOn
        ⟨lt_of_le_of_lt hu₀.1 hu'_mem.1, hu'_mem.2.le⟩
        ⟨lt_of_le_of_lt hu₀.1 hu_gt, hu_lt.le⟩ h_idx_eq

private lemma strictMonoOn_perturbedRankMatch (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (perturbedRankMatch F₁.quantileFn F₂.quantileFn c)
      (Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  rcases hu₁.1.eq_or_lt with rfl | hu₁_gt
  · rw [perturbedRankMatch_u₀]
    rcases hu₂.2.eq_or_lt with rfl | hu₂_lt
    · rw [perturbedRankMatch_one F₁ F₂ hc]
      exact hv₀.2
    · exact (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc ⟨hlt, hu₂_lt⟩).1.1
  · have hu₂_gt : perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c < u₂ := lt_trans hu₁_gt hlt
    have hv₁_Ioc : perturbedRankMatch F₁.quantileFn F₂.quantileFn c u₁ ∈ Ioc (0 : ℝ) 1 := by
      rcases hu₁.2.eq_or_lt with rfl | hu₁_lt
      · linarith [hu₂.2]
      · have hm := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc ⟨hu₁_gt, hu₁_lt⟩).1
        exact ⟨lt_of_le_of_lt hv₀.1 hm.1, hm.2.le⟩
    have hv₂_Ioc : perturbedRankMatch F₁.quantileFn F₂.quantileFn c u₂ ∈ Ioc (0 : ℝ) 1 := by
      rcases hu₂.2.eq_or_lt with rfl | hu₂_lt
      · rw [perturbedRankMatch_one F₁ F₂ hc]
        exact ⟨zero_lt_one, le_rfl⟩
      · have hm := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc ⟨hu₂_gt, hu₂_lt⟩).1
        exact ⟨lt_of_le_of_lt hv₀.1 hm.1, hm.2.le⟩
    have hidx₁ := perturbedMatchingIndex_perturbedRankMatch F₁ F₂ hc ⟨hu₁_gt, hu₁.2⟩
    have hidx₂ := perturbedMatchingIndex_perturbedRankMatch F₁ F₂ hc ⟨hu₂_gt, hu₂.2⟩
    have hlt_idx : perturbedMatchingIndex F₁.quantileFn c u₁ <
        perturbedMatchingIndex F₁.quantileFn c u₂ :=
      strictMonoOn_perturbedMatchingIndex F₁ hc
        ⟨lt_of_le_of_lt hu₀.1 hu₁_gt, hu₁.2⟩ ⟨lt_of_le_of_lt hu₀.1 hu₂_gt, hu₂.2⟩ hlt
    have hlt_idx₂ : perturbedMatchingIndex F₂.quantileFn c
          (perturbedRankMatch F₁.quantileFn F₂.quantileFn c u₁) <
        perturbedMatchingIndex F₂.quantileFn c
          (perturbedRankMatch F₁.quantileFn F₂.quantileFn c u₂) := by linarith
    by_contra! hge
    have hle := (strictMonoOn_perturbedMatchingIndex F₂ hc).monotoneOn hv₂_Ioc hv₁_Ioc hge
    linarith

private lemma continuousOn_perturbedRankMatch (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (perturbedRankMatch F₁.quantileFn F₂.quantileFn c)
      (Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) := by
  let e : Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1 ≃o
      Icc (perturbedLowestRank₂ F₁.quantileFn F₂.quantileFn c) 1 :=
    { toFun := fun u ↦ ⟨perturbedRankMatch F₁.quantileFn F₂.quantileFn c u.1,
        mapsTo_perturbedRankMatch F₁ F₂ hc u.2⟩
      invFun := fun v ↦ ⟨perturbedRankMatch F₂.quantileFn F₁.quantileFn c v.1,
        mapsTo_perturbedRankMatch F₂ F₁ hc v.2⟩
      left_inv := fun u ↦ Subtype.ext (leftInvOn_perturbedRankMatch F₁ F₂ hc u.2)
      right_inv := fun v ↦ Subtype.ext (leftInvOn_perturbedRankMatch F₂ F₁ hc v.2)
      map_rel_iff' := fun {x y} ↦
        (strictMonoOn_perturbedRankMatch F₁ F₂ hc).le_iff_le x.2 y.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.continuous

private lemma hasDerivAt_perturbedRankMatch (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v_c := perturbedRankMatch Q₁ Q₂ c
    HasDerivAt v_c ((Q₂ (v_c u) * (1 - c * v_c u)) / (Q₁ u * (1 - c * u))) u := by
  intro Q₁ Q₂ v_c
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
  have hv_mem := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hu).1
  have hv_Ioo : v_c u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv_mem.1, hv_mem.2⟩
  have hcont : ContinuousAt v_c u :=
    (continuousOn_perturbedRankMatch F₁ F₂ hc).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hf := hasDerivAt_perturbedMatchingIndex F₂ hc hv_Ioo
  have hh := (hasDerivAt_perturbedMatchingIndex F₁ hc hu_Ioo).add_const
    (perturbedMatchingShift Q₁ Q₂ c)
  have hden₂ : Q₂ (v_c u) * (1 - c * v_c u) ≠ 0 :=
    (mul_pos (quantileFn_pos F₂ hv_Ioo) (one_sub_mul_pos hc hv_Ioo.2.le)).ne'
  have hden₁ : Q₁ u * (1 - c * u) ≠ 0 :=
    (mul_pos (quantileFn_pos F₁ hu_Ioo) (one_sub_mul_pos hc hu_Ioo.2.le)).ne'
  have hf_ne : 1 / (Q₂ (v_c u) * (1 - c * v_c u)) ≠ 0 := one_div_ne_zero hden₂
  have hcomp : perturbedMatchingIndex Q₂ c ∘ v_c =ᶠ[𝓝 u]
      fun w ↦ perturbedMatchingIndex Q₁ c w + perturbedMatchingShift Q₁ Q₂ c := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
    exact perturbedMatchingIndex_perturbedRankMatch F₁ F₂ hc ⟨hw.1, hw.2.le⟩
  refine (HasDerivAt.of_comp_left hcont hf hh hf_ne hcomp).congr_deriv ?_
  dsimp [Q₁, Q₂] at hden₁ hden₂ ⊢
  field_simp [hden₁, hden₂]

private def asymExposureIntegrand₁ (Q₁ Q₂ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  c * Q₂ (perturbedRankMatch Q₁ Q₂ c s) / (1 - c * s)

private lemma mapsTo_perturbedRankMatch_Ico (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    MapsTo (perturbedRankMatch F₁.quantileFn F₂.quantileFn c)
      (Ico (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) (Ico (0 : ℝ) 1) := by
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  intro s hs
  refine ⟨hv₀.1.trans (mapsTo_perturbedRankMatch F₁ F₂ hc ⟨hs.1, hs.2.le⟩).1, ?_⟩
  rw [← perturbedRankMatch_one F₁ F₂ hc]
  exact strictMonoOn_perturbedRankMatch F₁ F₂ hc ⟨hs.1, hs.2.le⟩ ⟨hu₀.2.le, le_rfl⟩ hs.2

private lemma continuousOn_asymExposureIntegrand₁ (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (asymExposureIntegrand₁ F₁.quantileFn F₂.quantileFn c)
      (Ico (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :=
  (continuousOn_const.mul
    (F₂.continuousOn_quantileFn.comp
      ((continuousOn_perturbedRankMatch F₁ F₂ hc).mono Ico_subset_Icc_self)
      (mapsTo_perturbedRankMatch_Ico F₁ F₂ hc))).div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun _ hs ↦
      (one_sub_mul_pos hc hs.2.le).ne'

private lemma asymExposureIntegrand₁_pos (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioo (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :
    0 < asymExposureIntegrand₁ F₁.quantileFn F₂.quantileFn c s := by
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  have hvs_mem := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hs).1
  have hvs_Ioo : perturbedRankMatch F₁.quantileFn F₂.quantileFn c s ∈ Ioo (0 : ℝ) 1 :=
    ⟨hv₀.1.trans_lt hvs_mem.1, hvs_mem.2⟩
  exact div_pos (mul_pos hc.1 (quantileFn_pos F₂ hvs_Ioo)) (one_sub_mul_pos hc hs.2.le)

private lemma integrableOn_asymExposureIntegrand₁ (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (asymExposureIntegrand₁ F₁.quantileFn F₂.quantileFn c)
      (Ioo (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) volume := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  let v₀ := perturbedLowestRank₂ Q₁ Q₂ c
  let v_c := perturbedRankMatch Q₁ Q₂ c
  let v_c' : ℝ → ℝ := fun s ↦ (Q₂ (v_c s) * (1 - c * v_c s)) / (Q₁ s * (1 - c * s))
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  have hvc_cont : ContinuousOn v_c (uIcc u₀ 1) := by
    rw [uIcc_of_le hu₀.2.le]
    exact continuousOn_perturbedRankMatch F₁ F₂ hc
  have hvc_deriv : ∀ s ∈ Ioo (min u₀ 1) (max u₀ 1), HasDerivAt v_c (v_c' s) s := by
    rw [min_eq_left hu₀.2.le, max_eq_right hu₀.2.le]
    exact fun s hs ↦ hasDerivAt_perturbedRankMatch F₁ F₂ hc hs
  have hvc'_nn : ∀ s ∈ Ioo (min u₀ 1) (max u₀ 1), 0 ≤ v_c' s := by
    rw [min_eq_left hu₀.2.le, max_eq_right hu₀.2.le]
    intro s hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans_lt hs.1, hs.2⟩
    have hvs_mem := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hs).1
    have hvs_Ioo : v_c s ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.1.trans_lt hvs_mem.1, hvs_mem.2⟩
    exact div_nonneg
      (mul_nonneg (quantileFn_pos F₂ hvs_Ioo).le (one_sub_mul_pos hc hvs_Ioo.2.le).le)
      (mul_nonneg (quantileFn_pos F₁ hs_Ioo).le (one_sub_mul_pos hc hs_Ioo.2.le).le)
  have hint_Q₂_iv : IntervalIntegrable Q₂ volume (v_c u₀) (v_c 1) := by
    dsimp [v_c, u₀]
    rw [perturbedRankMatch_u₀, perturbedRankMatch_one F₁ F₂ hc]
    exact F₂.intervalIntegrable_quantileFn ⟨hv₀.1, hv₀.2.le⟩ ⟨zero_le_one, le_rfl⟩
  have hint_comp_iv : IntervalIntegrable (fun s ↦ (Q₂ ∘ v_c) s * v_c' s) volume u₀ 1 :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hvc_cont hvc_deriv
      hvc'_nn).mpr hint_Q₂_iv
  have hint_Q₁_iv : IntervalIntegrable Q₁ volume u₀ 1 :=
    F₁.intervalIntegrable_quantileFn ⟨hu₀.1, hu₀.2.le⟩ ⟨zero_le_one, le_rfl⟩
  let dom : ℝ → ℝ := fun s ↦ (c / (2 * (1 - c))) * (Q₁ s + (Q₂ ∘ v_c) s * v_c' s)
  have hdom : IntegrableOn dom (Ioo u₀ 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀.2.le).mp
      ((hint_Q₁_iv.add hint_comp_iv).const_mul (c / (2 * (1 - c))))
  have hmeas : AEStronglyMeasurable (asymExposureIntegrand₁ Q₁ Q₂ c)
      (volume.restrict (Ioo u₀ 1)) :=
    ((continuousOn_asymExposureIntegrand₁ F₁ F₂ hc).mono
      Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans_lt hs.1, hs.2⟩
  have hvs_mem := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hs).1
  have hvs_Ioo : v_c s ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.1.trans_lt hvs_mem.1, hvs_mem.2⟩
  have hpos := asymExposureIntegrand₁_pos F₁ F₂ hc hs
  rw [Real.norm_of_nonneg hpos.le]
  let A := Q₁ s
  let B := (Q₂ ∘ v_c) s * v_c' s
  let X := Q₂ (v_c s) * (1 - c) / (1 - c * s)
  have hA_pos : 0 < A := quantileFn_pos F₁ hs_Ioo
  have hQ₂_pos : 0 < Q₂ (v_c s) := quantileFn_pos F₂ hvs_Ioo
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have h1cs_pos : 0 < 1 - c * s := one_sub_mul_pos hc hs_Ioo.2.le
  have h1cvs_pos : 0 < 1 - c * v_c s := one_sub_mul_pos hc hvs_Ioo.2.le
  have hX_pos : 0 < X := div_pos (mul_pos hQ₂_pos h1c_pos) h1cs_pos
  have hB_pos : 0 < B := mul_pos hQ₂_pos
    (div_pos (mul_pos hQ₂_pos h1cvs_pos) (mul_pos hA_pos h1cs_pos))
  have hAB : A * B = Q₂ (v_c s) ^ 2 * (1 - c * v_c s) / (1 - c * s) := by
    dsimp [A, B, v_c'] at hA_pos ⊢
    field_simp [hA_pos.ne', h1cs_pos.ne']
  have hc_prod : (1 - c) ^ 2 ≤ (1 - c * v_c s) * (1 - c * s) := by
    rw [sq]
    exact mul_le_mul (by nlinarith [hc.1, hvs_Ioo.2]) (by nlinarith [hc.1, hs_Ioo.2])
      h1c_pos.le h1cvs_pos.le
  have hX2_le : X ^ 2 ≤ A * B := by
    have hdiff : A * B - X ^ 2 =
        Q₂ (v_c s) ^ 2 / (1 - c * s) ^ 2 * ((1 - c * v_c s) * (1 - c * s) - (1 - c) ^ 2) := by
      rw [hAB]
      dsimp [X]
      field_simp [h1cs_pos.ne']
    have hnn : 0 ≤ A * B - X ^ 2 := by
      rw [hdiff]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr hc_prod)
    linarith
  have h2X_le : 2 * X ≤ A + B := by
    have hsq : 0 ≤ (A + B - 2 * X) * (A + B + 2 * X) := by nlinarith [sq_nonneg (A - B), hX2_le]
    nlinarith [hA_pos, hB_pos, hX_pos]
  have hf_eq : asymExposureIntegrand₁ Q₁ Q₂ c s = (c / (2 * (1 - c))) * (2 * X) := by
    dsimp [asymExposureIntegrand₁, X, Q₂, v_c]
    field_simp [h1c_pos.ne', h1cs_pos.ne']
  rw [hf_eq]
  exact mul_le_mul_of_nonneg_left h2X_le (div_pos hc.1 (by linarith)).le

private lemma intervalIntegrable_asymExposureIntegrand₁ (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {a b : ℝ}
    (ha : a ∈ Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1)
    (hb : b ∈ Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :
    IntervalIntegrable (asymExposureIntegrand₁ F₁.quantileFn F₂.quantileFn c) volume a b := by
  have hint := integrableOn_asymExposureIntegrand₁ F₁ F₂ hc
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hint.mono_set (Ioo_subset_Ioo ha.1 hb.2))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (hint.mono_set (Ioo_subset_Ioo hb.1 ha.2))).symm

private lemma asymPerturbedExposure₁_of_le (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) {u : ℝ}
    (hu : u ≤ perturbedLowestRank₁ Q₁ Q₂ c) :
    asymPerturbedExposure₁ Q₁ Q₂ c u = 0 :=
  if_pos hu

private lemma asymPerturbedExposure₁_eq_integral_on_Icc (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) {u : ℝ}
    (hu : perturbedLowestRank₁ Q₁ Q₂ c ≤ u) :
    asymPerturbedExposure₁ Q₁ Q₂ c u =
      ∫ s in perturbedLowestRank₁ Q₁ Q₂ c..u, asymExposureIntegrand₁ Q₁ Q₂ c s := by
  rcases hu.eq_or_lt with rfl | hgt
  · simp [asymPerturbedExposure₁]
  · unfold asymPerturbedExposure₁ asymExposureIntegrand₁
    rw [if_neg (not_le.mpr hgt)]

private lemma continuousOn_asymPerturbedExposure₁ (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c) (Icc (0 : ℝ) 1) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hint : IntervalIntegrable (asymExposureIntegrand₁ Q₁ Q₂ c) volume u₀ 1 :=
    intervalIntegrable_asymExposureIntegrand₁ F₁ F₂ hc ⟨le_rfl, hu₀.2.le⟩ ⟨hu₀.2.le, le_rfl⟩
  have hprim : ContinuousOn (fun w ↦ ∫ s in u₀..w, asymExposureIntegrand₁ Q₁ Q₂ c s)
      (Icc u₀ 1) := by
    have hcont_u := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hu₀.2.le] at hcont_u
  have hmax_maps : MapsTo (fun u ↦ max u u₀) (Icc (0 : ℝ) 1) (Icc u₀ 1) :=
    fun u hu ↦ ⟨le_max_right _ _, max_le hu.2 hu₀.2.le⟩
  have hcont_comp := hprim.comp (continuous_id.max continuous_const).continuousOn hmax_maps
  refine hcont_comp.congr fun u _ ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rcases le_or_gt u u₀ with hle | hgt
  · rw [asymPerturbedExposure₁_of_le Q₁ Q₂ c hle, max_eq_right hle,
      intervalIntegral.integral_same]
  · rw [max_eq_left hgt.le, asymPerturbedExposure₁_eq_integral_on_Icc Q₁ Q₂ c hgt.le]

private lemma strictMonoOn_asymPerturbedExposure₁ (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c)
      (Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [asymPerturbedExposure₁_eq_integral_on_Icc Q₁ Q₂ c hu₁.1,
    asymPerturbedExposure₁_eq_integral_on_Icc Q₁ Q₂ c hu₂.1]
  have h1 := intervalIntegrable_asymExposureIntegrand₁ F₁ F₂ hc ⟨le_rfl, hu₀.2.le⟩ hu₁
  have h2 := intervalIntegrable_asymExposureIntegrand₁ F₁ F₂ hc hu₁ hu₂
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hpos : 0 < ∫ s in u₁..u₂, asymExposureIntegrand₁ Q₁ Q₂ c s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ asymExposureIntegrand₁_pos F₁ F₂ hc
        ⟨lt_of_le_of_lt hu₁.1 hs.1, lt_of_lt_of_le hs.2 hu₂.2⟩)
      hlt
  linarith

private lemma asymPerturbedExposure₁_nonneg (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ≤ 1) :
    0 ≤ asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c u := by
  rcases le_or_gt u (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) with hle | hgt
  · rw [asymPerturbedExposure₁_of_le _ _ _ hle]
  · rw [← asymPerturbedExposure₁_of_le F₁.quantileFn F₂.quantileFn c le_rfl]
    exact (strictMonoOn_asymPerturbedExposure₁ F₁ F₂ hc).monotoneOn
      ⟨le_rfl, (perturbedLowestRank₁_mem_Ico F₁ F₂ hc).2.le⟩ ⟨hgt.le, hu⟩ hgt.le

private lemma asymPerturbedExposure₁_one_pos (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c 1 := by
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  rw [← asymPerturbedExposure₁_of_le F₁.quantileFn F₂.quantileFn c le_rfl]
  exact strictMonoOn_asymPerturbedExposure₁ F₁ F₂ hc ⟨le_rfl, hu₀.2.le⟩ ⟨hu₀.2.le, le_rfl⟩ hu₀.2

private lemma hasDerivAt_asymPerturbedExposure₁ (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :
    HasDerivAt (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c)
      (c * F₂.quantileFn (perturbedRankMatch F₁.quantileFn F₂.quantileFn c u) / (1 - c * u)) u := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hint := intervalIntegrable_asymExposureIntegrand₁ F₁ F₂ hc
    ⟨le_rfl, hu₀.2.le⟩ ⟨hu.1.le, hu.2.le⟩
  have hcont_oo : ContinuousOn (asymExposureIntegrand₁ Q₁ Q₂ c) (Ioo u₀ 1) :=
    (continuousOn_asymExposureIntegrand₁ F₁ F₂ hc).mono Ioo_subset_Ico_self
  have hmeas : StronglyMeasurableAtFilter (asymExposureIntegrand₁ Q₁ Q₂ c) (𝓝 u) volume :=
    hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo u hu
  have hcontAt := hcont_oo.continuousAt (Ioo_mem_nhds hu.1 hu.2)
  refine (intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
  exact asymPerturbedExposure₁_eq_integral_on_Icc Q₁ Q₂ c hw.1.le

private lemma asymPerturbedExposure₁_eq_comp_perturbedRankMatch (F₁ F₂ : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :
    asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c u =
      asymPerturbedExposure₂ F₁.quantileFn F₂.quantileFn c
        (perturbedRankMatch F₁.quantileFn F₂.quantileFn c u) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  let v₀ := perturbedLowestRank₂ Q₁ Q₂ c
  let v_c := perturbedRankMatch Q₁ Q₂ c
  let u_c := perturbedRankMatch Q₂ Q₁ c
  let B₁ := asymPerturbedExposure₁ Q₁ Q₂ c
  let B₂ := asymPerturbedExposure₂ Q₁ Q₂ c
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  let D : ℝ → ℝ := fun w ↦ B₁ w - B₂ (v_c w)
  have hB₁_cont : ContinuousOn B₁ (Icc u₀ 1) :=
    (continuousOn_asymPerturbedExposure₁ F₁ F₂ hc).mono (Icc_subset_Icc_left hu₀.1)
  have hB₂_cont : ContinuousOn B₂ (Icc v₀ 1) :=
    (continuousOn_asymPerturbedExposure₁ F₂ F₁ hc).mono (Icc_subset_Icc_left hv₀.1)
  have hD_cont : ContinuousOn D (Icc u₀ 1) :=
    hB₁_cont.sub (hB₂_cont.comp (continuousOn_perturbedRankMatch F₁ F₂ hc)
      (mapsTo_perturbedRankMatch F₁ F₂ hc))
  have hD_deriv : ∀ w ∈ Ioo u₀ u, HasDerivAt D 0 w := by
    intro w hw
    have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩
    have hvw_Ioo : v_c w ∈ Ioo v₀ 1 := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hw_Ioo).1
    have hd₁ := hasDerivAt_asymPerturbedExposure₁ F₁ F₂ hc hw_Ioo
    have hd₂ := hasDerivAt_asymPerturbedExposure₁ F₂ F₁ hc hvw_Ioo
    have hdv := hasDerivAt_perturbedRankMatch F₁ F₂ hc hw_Ioo
    have hd_comp : HasDerivAt (fun z ↦ B₂ (v_c z))
        ((c * Q₁ (u_c (v_c w)) / (1 - c * v_c w)) *
          ((Q₂ (v_c w) * (1 - c * v_c w)) / (Q₁ w * (1 - c * w)))) w :=
      hd₂.comp w hdv
    have hlinv : u_c (v_c w) = w :=
      leftInvOn_perturbedRankMatch F₁ F₂ hc ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩
    have hQw_ne : Q₁ w ≠ 0 := (quantileFn_pos F₁ ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩).ne'
    have h1cw_ne : 1 - c * w ≠ 0 := (one_sub_mul_pos hc hw_Ioo.2.le).ne'
    have h1cv_ne : 1 - c * v_c w ≠ 0 := (one_sub_mul_pos hc hvw_Ioo.2.le).ne'
    refine (hd₁.sub hd_comp).congr_deriv ?_
    rw [hlinv]
    field_simp [hQw_ne, h1cw_ne, h1cv_ne]
    ring
  have hD_u₀ : D u₀ = 0 := by
    dsimp [D, B₁, B₂, asymPerturbedExposure₂, u₀, v_c]
    rw [perturbedRankMatch_u₀, asymPerturbedExposure₁_of_le Q₁ Q₂ c le_rfl]
    change 0 - asymPerturbedExposure₁ Q₂ Q₁ c (perturbedLowestRank₁ Q₂ Q₁ c) = 0
    rw [asymPerturbedExposure₁_of_le Q₂ Q₁ c le_rfl, sub_self]
  have hD_eq := eq_of_hasDerivAt_zero hu.1 (hD_cont.mono (Icc_subset_Icc_right hu.2)) hD_deriv
  rw [hD_u₀] at hD_eq
  dsimp [D] at hD_eq
  linarith

private lemma asymPerturbedPhysicalStrategy₁_mem_halfOpenSupport (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    asymPerturbedPhysicalStrategy₁ G F₁ F₂ c x ∈ G.halfOpenSupport :=
  G.invHazardClock_mem_halfOpenSupport
    (asymPerturbedExposure₁_nonneg F₁ F₂ hc (cdfFn_mem_Icc F₁ x).2)

private lemma asymPerturbedPhysicalStrategy₁_nonneg (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    0 ≤ asymPerturbedPhysicalStrategy₁ G F₁ F₂ c x :=
  (asymPerturbedPhysicalStrategy₁_mem_halfOpenSupport G F₁ F₂ hc x).1

private lemma asymPerturbedExtendedStrategy₁_of_ge_θMin (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (c : ℝ) {x : ℝ} (hx : F₁.θMin ≤ x) :
    asymPerturbedExtendedStrategy₁ G F₁ F₂ c x =
      ENNReal.ofReal (asymPerturbedPhysicalStrategy₁ G F₁ F₂ c x) :=
  if_neg (not_lt.mpr hx)

private lemma asymPerturbedExtendedStrategy₁_lt_tMax (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    asymPerturbedExtendedStrategy₁ G F₁ F₂ c x < G.tMax := by
  unfold asymPerturbedExtendedStrategy₁
  split_ifs
  · exact G.tMax_pos
  · exact (asymPerturbedPhysicalStrategy₁_mem_halfOpenSupport G F₁ F₂ hc x).2

private lemma hazardClock_toReal_asymPerturbedExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) :
    G.hazardClock (asymPerturbedExtendedStrategy₁ G F₁ F₂ c (F₁.quantileFn u)).toReal =
      asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c u := by
  have hx := F₁.quantileFn_mem_halfOpenSupport hu
  rw [asymPerturbedExtendedStrategy₁_of_ge_θMin G F₁ F₂ c hx.1,
    ENNReal.toReal_ofReal (asymPerturbedPhysicalStrategy₁_nonneg G F₁ F₂ hc _)]
  unfold asymPerturbedPhysicalStrategy₁
  rw [F₁.cdfFn_quantileFn hu]
  exact G.hazardClock_invHazardClock (asymPerturbedExposure₁_nonneg F₁ F₂ hc hu.2.le)

private lemma monotone_asymPerturbedExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Monotone (asymPerturbedExtendedStrategy₁ G F₁ F₂ c) := by
  have hB_mono : MonotoneOn (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c) (Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hle
    rcases le_or_gt u₁ (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) with h1 | h1
    · rw [asymPerturbedExposure₁_of_le _ _ _ h1]
      exact asymPerturbedExposure₁_nonneg F₁ F₂ hc hu₂.2
    · exact (strictMonoOn_asymPerturbedExposure₁ F₁ F₂ hc).monotoneOn
        ⟨h1.le, hu₁.2⟩ ⟨le_trans h1.le hle, hu₂.2⟩ hle
  have hτ_mono : Monotone (asymPerturbedPhysicalStrategy₁ G F₁ F₂ c) := by
    intro x y hxy
    have hcdf : F₁.cdfFn x ≤ F₁.cdfFn y := (ProbabilityTheory.cdf F₁.μ).mono hxy
    exact G.strictMonoOn_invHazardClock.monotoneOn
      (asymPerturbedExposure₁_nonneg F₁ F₂ hc (cdfFn_mem_Icc F₁ x).2)
      (asymPerturbedExposure₁_nonneg F₁ F₂ hc (cdfFn_mem_Icc F₁ y).2)
      (hB_mono (cdfFn_mem_Icc F₁ x) (cdfFn_mem_Icc F₁ y) hcdf)
  intro x y hxy
  unfold asymPerturbedExtendedStrategy₁
  by_cases hx1 : x < F₁.θMin
  · rw [if_pos hx1]; exact bot_le
  · rw [if_neg hx1, if_neg (fun hy1 ↦ hx1 (lt_of_le_of_lt hxy hy1))]
    exact ENNReal.ofReal_le_ofReal (hτ_mono hxy)

private lemma measurable_asymPerturbedExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Measurable (asymPerturbedExtendedStrategy₁ G F₁ F₂ c) :=
  (monotone_asymPerturbedExtendedStrategy₁ G F₁ F₂ hc).measurable

private lemma fromHazardAction_asymPerturbedExtendedStrategy₁_expTech (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    G.fromHazardAction (asymPerturbedExtendedStrategy₁ expTech F₁ F₂ c θ) =
      asymPerturbedExtendedStrategy₁ G F₁ F₂ c θ := by
  unfold asymPerturbedExtendedStrategy₁
  split_ifs with hθ
  · simp [EscalationTech.fromHazardAction, G.invHazardClock_zero]
  · have hb := asymPerturbedExposure₁_nonneg F₁ F₂ hc (cdfFn_mem_Icc F₁ θ).2
    simp [asymPerturbedPhysicalStrategy₁, expTech_invHazardClock_of_nonneg hb,
      EscalationTech.fromHazardAction, ENNReal.toReal_ofReal hb]

private lemma toHazardAction_asymPerturbedExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    G.toHazardAction (asymPerturbedExtendedStrategy₁ G F₁ F₂ c θ) =
      asymPerturbedExtendedStrategy₁ expTech F₁ F₂ c θ := by
  rw [← fromHazardAction_asymPerturbedExtendedStrategy₁_expTech G F₁ F₂ hc θ,
    G.toHazardAction_fromHazardAction]

private lemma symmetric_clause_props (F₁ F₂ : RegularValueDist) (G : EscalationTech) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hQ : EqOn F₁.quantileFn F₂.quantileFn (Ioo (0 : ℝ) 1)) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    perturbedMatchingShift Q₁ Q₂ c = 0 ∧
      perturbedLowestRank₁ Q₁ Q₂ c = 0 ∧
      perturbedLowestRank₂ Q₁ Q₂ c = 0 ∧
      EqOn (perturbedRankMatch Q₁ Q₂ c) id (Icc (0 : ℝ) 1) ∧
      EqOn (asymPerturbedExtendedStrategy₁ G F₁ F₂ c)
        (asymPerturbedExtendedStrategy₂ G F₁ F₂ c) F₁.supportInterval := by
  intro Q₁ Q₂
  have hidx_eq : ∀ w ∈ Ioc (0 : ℝ) 1,
      perturbedMatchingIndex Q₁ c w = perturbedMatchingIndex Q₂ c w := by
    intro w hw
    unfold perturbedMatchingIndex
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs_ne1 hs
    rw [uIoc] at hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (lt_min (by norm_num) hw.1) hs.1.le,
        lt_of_le_of_ne (hs.2.trans (max_le (by norm_num) hw.2)) hs_ne1⟩
    dsimp only [Q₁, Q₂]
    rw [hQ hs_Ioo]
  have hshift : perturbedMatchingShift Q₁ Q₂ c = 0 := by
    unfold perturbedMatchingShift
    rw [hidx_eq 1 ⟨zero_lt_one, le_rfl⟩, sub_self]
  have hu₀_zero : perturbedLowestRank₁ Q₁ Q₂ c = 0 := by
    have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
    by_contra hne
    have hu₀_pos : 0 < perturbedLowestRank₁ Q₁ Q₂ c := lt_of_le_of_ne hu₀.1 (Ne.symm hne)
    have hu₀_Ioo : perturbedLowestRank₁ Q₁ Q₂ c ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_pos, hu₀.2⟩
    have hlt : lowerPerturbedMatchingLimit Q₂ c <
        ((perturbedMatchingIndex Q₁ c (perturbedLowestRank₁ Q₁ Q₂ c) +
            perturbedMatchingShift Q₁ Q₂ c : ℝ) : EReal) := by
      rw [hshift, add_zero, hidx_eq _ ⟨hu₀_pos, hu₀.2.le⟩]
      exact lowerPerturbedMatchingLimit_lt_coe F₂ hc ⟨hu₀_pos, hu₀.2.le⟩
    have hin := (lowerPerturbedMatchingLimit_lt_iff_mem_Ioo F₁ F₂ hc hu₀_Ioo).mp hlt
    exact lt_irrefl _ hin.1
  have hv₀_zero : perturbedLowestRank₂ Q₁ Q₂ c = 0 := by
    have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
    have hshift₂ : perturbedMatchingShift Q₂ Q₁ c = 0 := by
      unfold perturbedMatchingShift; rw [hidx_eq 1 ⟨zero_lt_one, le_rfl⟩, sub_self]
    by_contra hne
    have hv₀_pos : 0 < perturbedLowestRank₂ Q₁ Q₂ c := lt_of_le_of_ne hv₀.1 (Ne.symm hne)
    have hv₀_Ioo : perturbedLowestRank₂ Q₁ Q₂ c ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_pos, hv₀.2⟩
    have hlt : lowerPerturbedMatchingLimit Q₁ c <
        ((perturbedMatchingIndex Q₂ c (perturbedLowestRank₂ Q₁ Q₂ c) +
            perturbedMatchingShift Q₂ Q₁ c : ℝ) : EReal) := by
      rw [hshift₂, add_zero, ← hidx_eq _ ⟨hv₀_pos, hv₀.2.le⟩]
      exact lowerPerturbedMatchingLimit_lt_coe F₁ hc ⟨hv₀_pos, hv₀.2.le⟩
    have hin := (lowerPerturbedMatchingLimit_lt_iff_mem_Ioo F₂ F₁ hc hv₀_Ioo).mp hlt
    exact lt_irrefl _ hin.1
  have hvc_id : EqOn (perturbedRankMatch Q₁ Q₂ c) id (Icc (0 : ℝ) 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with h0 | hu_gt
    · rw [← h0, ← hu₀_zero, perturbedRankMatch_u₀, hv₀_zero, hu₀_zero]; rfl
    · rcases hu.2.eq_or_lt with rfl | hu_lt
      · exact perturbedRankMatch_one F₁ F₂ hc
      · have hu_in : u ∈ Ioo (perturbedLowestRank₁ Q₁ Q₂ c) 1 := by
          rw [hu₀_zero]; exact ⟨hu_gt, hu_lt⟩
        obtain ⟨hv_mem, hv_eq⟩ := perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hu_in
        rw [hv₀_zero] at hv_mem
        rw [hshift, add_zero, hidx_eq u ⟨hu_gt, hu_lt.le⟩] at hv_eq
        exact (strictMonoOn_perturbedMatchingIndex F₂ hc).injOn
          ⟨hv_mem.1, hv_mem.2.le⟩ ⟨hu_gt, hu_lt.le⟩ hv_eq
  have hσ_eq : EqOn (asymPerturbedExtendedStrategy₁ G F₁ F₂ c)
      (asymPerturbedExtendedStrategy₂ G F₁ F₂ c) F₁.supportInterval := by
    have hQ_ae : quantile F₁.μ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quantile F₂.μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hQ hu
    have hμ : F₁.μ = F₂.μ := by
      rw [← map_quantile_eq F₁.measure_compl_Ici_θMin,
        ← map_quantile_eq F₂.measure_compl_Ici_θMin]
      exact Measure.map_congr hQ_ae
    have hsupp_eq : F₁.supportInterval = F₂.supportInterval := by
      rw [← F₁.support_eq, ← F₂.support_eq, hμ]
    intro x hx
    have hx₂ : x ∈ F₂.supportInterval := hsupp_eq ▸ hx
    have hcdf_eq : F₁.cdfFn x = F₂.cdfFn x := by unfold RegularValueDist.cdfFn; rw [hμ]
    have hu : F₁.cdfFn x ∈ Icc (0 : ℝ) 1 := cdfFn_mem_Icc F₁ x
    have hu_u₀ : F₁.cdfFn x ∈ Icc (perturbedLowestRank₁ Q₁ Q₂ c) 1 := by rwa [hu₀_zero]
    have hB_eq : asymPerturbedExposure₁ Q₁ Q₂ c (F₁.cdfFn x) =
        asymPerturbedExposure₁ Q₂ Q₁ c (F₂.cdfFn x) := by
      have h1 := asymPerturbedExposure₁_eq_comp_perturbedRankMatch F₁ F₂ hc hu_u₀
      dsimp [Q₁, Q₂, asymPerturbedExposure₂] at h1 ⊢
      rw [h1, hvc_id hu, id_eq, hcdf_eq]
    rw [asymPerturbedExtendedStrategy₁_of_ge_θMin G F₁ F₂ c hx.1, asymPerturbedExtendedStrategy₂,
      asymPerturbedExtendedStrategy₁_of_ge_θMin G F₂ F₁ c hx₂.1]
    dsimp [asymPerturbedPhysicalStrategy₁, Q₁, Q₂] at hB_eq ⊢
    rw [hB_eq]
  exact ⟨hshift, hu₀_zero, hv₀_zero, hvc_id, hσ_eq⟩

/-! ### 3. Quasilinear Payoff Decomposition & Canonical Equilibrium Existence for `expTech` -/

private lemma strictAnti_expTech_extSurvivalFn : StrictAnti expTech.extSurvivalFn :=
  fun _ _ hab ↦ expTech.strictAntiOn_extSurvivalFn (mem_Iic.mpr le_top) (mem_Iic.mpr le_top) hab

private lemma expTech_extSurvivalFn_top : expTech.extSurvivalFn ⊤ = 0 :=
  if_pos rfl

private lemma expTech_extSurvivalFn_zero : expTech.extSurvivalFn 0 = 1 := by
  simp [expTech_extSurvivalFn]

private lemma expTech_extSurvivalFn_pos_of_lt_top {a : ℝ≥0∞} (ha : a < ⊤) :
    0 < expTech.extSurvivalFn a :=
  expTech.extSurvivalFn_pos_iff.mpr ha

private lemma expTech_survivalFn_pos (b : ℝ) : 0 < expTech.survivalFn b :=
  expTech.survivalFn_pos ENNReal.ofReal_lt_top

private lemma actionPayoff_top_right (G : EscalationTech) (θ : ℝ) (a : ℝ≥0∞) :
    actionPayoff G θ a ⊤ = G.extSurvivalFn a := by
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha
  · rw [actionPayoff_self, G.extSurvivalFn_eq_zero_iff.mpr le_top, mul_zero]
  · exact actionPayoff_of_lt G θ ha

private def baseActionPayoff (G : EscalationTech) (a b : ℝ≥0∞) : ℝ :=
  G.extSurvivalFn (min a b)

private def winActionWeight (G : EscalationTech) (a b : ℝ≥0∞) : ℝ :=
  if b < a then G.extSurvivalFn b
  else if a = b then (1 / 2) * G.extSurvivalFn a
  else 0

private lemma actionPayoff_eq_quasilinear (G : EscalationTech) (θ : ℝ) (a b : ℝ≥0∞) :
    actionPayoff G θ a b = baseActionPayoff G a b + θ * winActionWeight G a b := by
  unfold baseActionPayoff winActionWeight
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [actionPayoff_of_lt G θ hab, min_eq_left hab.le, if_neg (not_lt.mpr hab.le),
      if_neg hab.ne]
    ring
  · rw [actionPayoff_self G θ a, min_self, if_neg (lt_irrefl a), if_pos rfl]
    ring
  · rw [actionPayoff_of_gt G θ hba, min_eq_right hba.le, if_pos hba]
    ring

private lemma baseActionPayoff_mem_Icc (G : EscalationTech) (a b : ℝ≥0∞) :
    baseActionPayoff G a b ∈ Icc 0 1 :=
  ⟨G.extSurvivalFn_nonneg _, G.extSurvivalFn_le_one _⟩

private lemma winActionWeight_mem_Icc (G : EscalationTech) (a b : ℝ≥0∞) :
    winActionWeight G a b ∈ Icc 0 1 := by
  unfold winActionWeight
  split_ifs
  · exact ⟨G.extSurvivalFn_nonneg b, G.extSurvivalFn_le_one b⟩
  · constructor <;> linarith [G.extSurvivalFn_nonneg a, G.extSurvivalFn_le_one a]
  · exact ⟨le_rfl, zero_le_one⟩

private lemma monotone_winActionWeight (G : EscalationTech) (b : ℝ≥0∞) :
    Monotone (fun a ↦ winActionWeight G a b) := by
  intro a₁ a₂ ha
  rcases ha.eq_or_lt with rfl | hlt
  · exact le_rfl
  · dsimp only
    by_cases hb1 : b < a₁
    · have hb2 : b < a₂ := lt_trans hb1 hlt
      simp [winActionWeight, hb1, hb2]
    · by_cases heq1 : a₁ = b
      · subst heq1
        have h0 := G.extSurvivalFn_nonneg a₁
        rw [winActionWeight, if_neg (lt_irrefl a₁), if_pos rfl, winActionWeight, if_pos hlt]
        linarith
      · have h0 : winActionWeight G a₁ b = 0 := by
          rw [winActionWeight, if_neg hb1, if_neg heq1]
        rw [h0]
        exact (winActionWeight_mem_Icc G a₂ b).1

private lemma antitone_baseActionPayoff (G : EscalationTech) (b : ℝ≥0∞) :
    Antitone (fun a ↦ baseActionPayoff G a b) :=
  fun _ _ ha ↦ G.antitone_extSurvivalFn (min_le_min_right b ha)

private lemma measurable_baseActionPayoff_comp (G : EscalationTech) {σ : ℝ → ℝ≥0∞}
    (hσ : Measurable σ) (a : ℝ≥0∞) :
    Measurable (fun y ↦ baseActionPayoff G a (σ y)) :=
  G.continuous_extSurvivalFn.measurable.comp (measurable_const.min hσ)

private lemma measurable_winActionWeight_comp (G : EscalationTech) {σ : ℝ → ℝ≥0∞}
    (hσ : Measurable σ) (a : ℝ≥0∞) :
    Measurable (fun y ↦ winActionWeight G a (σ y)) := by
  unfold winActionWeight
  refine Measurable.piecewise (measurableSet_lt hσ measurable_const)
    (G.continuous_extSurvivalFn.measurable.comp hσ) ?_
  exact Measurable.piecewise (measurableSet_eq_fun measurable_const hσ)
    measurable_const measurable_const

private lemma integrable_baseActionPayoff (G : EscalationTech) (F : RegularValueDist)
    {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) (a : ℝ≥0∞) :
    Integrable (fun y ↦ baseActionPayoff G a (σ y)) F.μ := by
  refine Integrable.of_bound (measurable_baseActionPayoff_comp G hσ a).aestronglyMeasurable 1 ?_
  filter_upwards with y
  have hb := baseActionPayoff_mem_Icc G a (σ y)
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private lemma integrable_winActionWeight (G : EscalationTech) (F : RegularValueDist)
    {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) (a : ℝ≥0∞) :
    Integrable (fun y ↦ winActionWeight G a (σ y)) F.μ := by
  refine Integrable.of_bound (measurable_winActionWeight_comp G hσ a).aestronglyMeasurable 1 ?_
  filter_upwards with y
  have hw := winActionWeight_mem_Icc G a (σ y)
  rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
  exact hw.2

private def winPayoff (G : EscalationTech) (F : RegularValueDist) (c : ℝ)
    (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) : ℝ :=
  c * ∫ y, winActionWeight G a (σ y) ∂F.μ

private def basePayoff (G : EscalationTech) (F : RegularValueDist) (c : ℝ)
    (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) : ℝ :=
  c * (∫ y, baseActionPayoff G a (σ y) ∂F.μ) + (1 - c) * G.extSurvivalFn a

private lemma perturbedInterimPayoff_eq_quasilinear (G : EscalationTech) (F : RegularValueDist)
    (c θ : ℝ) (a : ℝ≥0∞) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    perturbedInterimPayoff G F c θ a σ = basePayoff G F c σ a + θ * winPayoff G F c σ a := by
  unfold perturbedInterimPayoff basePayoff winPayoff
  have hcongr : (fun y ↦ actionPayoff G θ a (σ y)) =
      fun y ↦ baseActionPayoff G a (σ y) + θ * winActionWeight G a (σ y) := by
    ext y; exact actionPayoff_eq_quasilinear G θ a (σ y)
  rw [hcongr, integral_add (integrable_baseActionPayoff G F hσ a)
    ((integrable_winActionWeight G F hσ a).const_mul θ), integral_const_mul,
    actionPayoff_top_right]
  ring

private lemma integrable_actionPayoff (G : EscalationTech) (F : RegularValueDist)
    (θ : ℝ) (a : ℝ≥0∞) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    Integrable (fun y ↦ actionPayoff G θ a (σ y)) F.μ := by
  have hcongr : (fun y ↦ actionPayoff G θ a (σ y)) =
      fun y ↦ baseActionPayoff G a (σ y) + θ * winActionWeight G a (σ y) := by
    ext y; exact actionPayoff_eq_quasilinear G θ a (σ y)
  rw [hcongr]
  exact (integrable_baseActionPayoff G F hσ a).add
    ((integrable_winActionWeight G F hσ a).const_mul θ)

private def asymRankAction₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist) (c u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (G.invHazardClock (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c u))

private lemma asymPerturbedExtendedStrategy₁_quantileFn (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (c : ℝ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    asymPerturbedExtendedStrategy₁ G F₁ F₂ c (F₁.quantileFn u) =
      asymRankAction₁ G F₁ F₂ c u := by
  rw [asymPerturbedExtendedStrategy₁_of_ge_θMin G F₁ F₂ c
    (F₁.quantileFn_mem_halfOpenSupport hu).1]
  unfold asymPerturbedPhysicalStrategy₁ asymRankAction₁
  rw [F₁.cdfFn_quantileFn hu]

private lemma asymRankAction₁_of_le (G : EscalationTech) (F₁ F₂ : RegularValueDist) (c : ℝ)
    {u : ℝ} (hu : u ≤ perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) :
    asymRankAction₁ G F₁ F₂ c u = 0 := by
  unfold asymRankAction₁
  rw [asymPerturbedExposure₁_of_le _ _ _ hu, G.invHazardClock_zero, ENNReal.ofReal_zero]

private lemma strictMonoOn_asymRankAction₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (asymRankAction₁ G F₁ F₂ c)
      (Icc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold asymRankAction₁
  have hb₁ := asymPerturbedExposure₁_nonneg F₁ F₂ hc hu₁.2
  have hb₂ := asymPerturbedExposure₁_nonneg F₁ F₂ hc hu₂.2
  have hinv_lt := G.strictMonoOn_invHazardClock hb₁ hb₂
    (strictMonoOn_asymPerturbedExposure₁ F₁ F₂ hc hu₁ hu₂ hlt)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (G.invHazardClock_nonneg hb₁)).mpr hinv_lt

private lemma extSurvivalFn_asymRankAction₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ≤ 1) :
    G.extSurvivalFn (asymRankAction₁ G F₁ F₂ c u) =
      Real.exp (-asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c u) := by
  have hb := asymPerturbedExposure₁_nonneg F₁ F₂ hc hu
  unfold asymRankAction₁ EscalationTech.extSurvivalFn
  rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (G.invHazardClock_nonneg hb),
    G.survivalFn_invHazardClock hb]

private lemma asymCanonicalPayoff_zero (F₁ F₂ : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    perturbedInterimPayoff expTech F₂ c θ 0 (asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c) =
      1 + c * perturbedLowestRank₂ F₁.quantileFn F₂.quantileFn c * (θ / 2) := by
  set σ₂ := asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c
  set v₀ := perturbedLowestRank₂ F₁.quantileFn F₂.quantileFn c
  have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  have hmeas₂ : Measurable σ₂ := measurable_asymPerturbedExtendedStrategy₁ expTech F₂ F₁ hc
  unfold perturbedInterimPayoff
  rw [actionPayoff_top_right, expTech_extSurvivalFn_zero,
    integral_eq_integral_quantile F₂.measure_compl_Ici_θMin
      (integrable_actionPayoff expTech F₂ θ 0 hmeas₂)]
  change c * (∫ w in (0 : ℝ)..1, actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w))) +
      (1 - c) * 1 = 1 + c * v₀ * (θ / 2)
  have h_ae1 : EqOn (fun w ↦ actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)))
      (fun _ ↦ 1 + θ / 2) (Ioo 0 v₀) := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1.le, lt_trans hw.2 hv₀.2⟩
    dsimp only [σ₂, asymPerturbedExtendedStrategy₂]
    rw [asymPerturbedExtendedStrategy₁_quantileFn expTech F₂ F₁ c hw_Ico,
      asymRankAction₁_of_le expTech F₂ F₁ c hw.2.le, actionPayoff_self,
      expTech_extSurvivalFn_zero]
    ring
  have h_ae2 : EqOn (fun w ↦ actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)))
      (fun _ ↦ (1 : ℝ)) (Ioo v₀ 1) := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨le_trans hv₀.1 hw.1.le, hw.2⟩
    have hpos : 0 < asymRankAction₁ expTech F₂ F₁ c w := by
      rw [← asymRankAction₁_of_le expTech F₂ F₁ c le_rfl]
      exact strictMonoOn_asymRankAction₁ expTech F₂ F₁ hc ⟨le_rfl, hv₀.2.le⟩
        ⟨hw.1.le, hw.2.le⟩ hw.1
    dsimp only [σ₂, asymPerturbedExtendedStrategy₂]
    rw [asymPerturbedExtendedStrategy₁_quantileFn expTech F₂ F₁ c hw_Ico,
      actionPayoff_of_lt expTech θ hpos, expTech_extSurvivalFn_zero]
  have hc1_iv : IntervalIntegrable (fun _ : ℝ ↦ 1 + θ / 2) volume 0 v₀ :=
    intervalIntegrable_const
  have hc2_iv : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume v₀ 1 :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun w ↦ actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)))
      volume 0 v₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀.1]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀.1).mp hc1_iv).congr_fun
      (fun w hw ↦ (h_ae1 hw).symm) measurableSet_Ioo
  have hi2 : IntervalIntegrable (fun w ↦ actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)))
      volume v₀ 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀.2.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀.2.le).mp hc2_iv).congr_fun
      (fun w hw ↦ (h_ae2 hw).symm) measurableSet_Ioo
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have heq1 : ∫ w in (0 : ℝ)..v₀, actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)) =
      v₀ * (1 + θ / 2) := by
    have hcongr : ∫ w in (0 : ℝ)..v₀, actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)) =
        ∫ _ in (0 : ℝ)..v₀, (1 + θ / 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hv₀.1]
      have hae : (Ioo 0 v₀ : Set ℝ) =ᵐ[volume] Ioc 0 v₀ := Ioo_ae_eq_Ioc
      filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
      exact h_ae1 (hw.mp hw_mem)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have heq2 : ∫ w in v₀..(1 : ℝ), actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)) = 1 - v₀ := by
    have hcongr : ∫ w in v₀..(1 : ℝ), actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)) =
        ∫ _ in v₀..(1 : ℝ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hv₀.2.le]
      have hae : (Ioo v₀ 1 : Set ℝ) =ᵐ[volume] Ioc v₀ 1 := Ioo_ae_eq_Ioc
      filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
      exact h_ae2 (hw.mp hw_mem)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [heq1, heq2]
  ring

private lemma asymCanonicalPayoff_pos (F₁ F₂ : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (θ : ℝ) {u : ℝ}
    (hu : u ∈ Ioc (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v_c := perturbedRankMatch Q₁ Q₂ c
    perturbedInterimPayoff expTech F₂ c θ (asymRankAction₁ expTech F₁ F₂ c u)
        (asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c) =
      Real.exp (-asymPerturbedExposure₁ Q₁ Q₂ c u) * (1 - c * v_c u) +
        (1 + θ) * c * ∫ w in (0 : ℝ)..(v_c u),
          Real.exp (-asymPerturbedExposure₂ Q₁ Q₂ c w) := by
  intro Q₁ Q₂ v_c
  set σ₂ := asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c
  set B₁ := asymPerturbedExposure₁ Q₁ Q₂ c
  set B₂ := asymPerturbedExposure₂ Q₁ Q₂ c
  set v := v_c u
  have hu₀ := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  have hv_gt : perturbedLowestRank₂ Q₁ Q₂ c < v := by
    rw [← perturbedRankMatch_u₀ Q₁ Q₂ c]
    exact strictMonoOn_perturbedRankMatch F₁ F₂ hc ⟨le_rfl, hu₀.2.le⟩ ⟨hu.1.le, hu.2⟩ hu.1
  have hv_Icc_v₀ : v ∈ Icc (perturbedLowestRank₂ Q₁ Q₂ c) 1 :=
    mapsTo_perturbedRankMatch F₁ F₂ hc ⟨hu.1.le, hu.2⟩
  have hv_Icc : v ∈ Icc (0 : ℝ) 1 := ⟨le_trans hv₀.1 hv_Icc_v₀.1, hv_Icc_v₀.2⟩
  have hB_match : B₁ u = B₂ v :=
    asymPerturbedExposure₁_eq_comp_perturbedRankMatch F₁ F₂ hc ⟨hu.1.le, hu.2⟩
  have ha_match : asymRankAction₁ expTech F₁ F₂ c u = asymRankAction₁ expTech F₂ F₁ c v := by
    unfold asymRankAction₁
    change ENNReal.ofReal (expTech.invHazardClock (B₁ u)) =
      ENNReal.ofReal (expTech.invHazardClock (B₂ v))
    rw [hB_match]
  have hmeas₂ : Measurable σ₂ := measurable_asymPerturbedExtendedStrategy₁ expTech F₂ F₁ hc
  unfold perturbedInterimPayoff
  rw [actionPayoff_top_right, extSurvivalFn_asymRankAction₁ expTech F₁ F₂ hc hu.2,
    integral_eq_integral_quantile F₂.measure_compl_Ici_θMin
      (integrable_actionPayoff expTech F₂ θ _ hmeas₂)]
  change c * (∫ w in (0 : ℝ)..1,
      actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c u) (σ₂ (Q₂ w))) +
      (1 - c) * Real.exp (-B₁ u) =
    Real.exp (-B₁ u) * (1 - c * v) + (1 + θ) * c * ∫ w in (0 : ℝ)..v, Real.exp (-B₂ w)
  have hexp_cont : ContinuousOn (fun w ↦ Real.exp (-B₂ w)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_asymPerturbedExposure₁ F₂ F₁ hc).neg
  have h_ae1 : EqOn
      (fun w ↦ actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c u) (σ₂ (Q₂ w)))
      (fun w ↦ (1 + θ) * Real.exp (-B₂ w)) (Ioo 0 v) := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1.le, lt_of_lt_of_le hw.2 hv_Icc.2⟩
    have hlt : asymRankAction₁ expTech F₂ F₁ c w < asymRankAction₁ expTech F₂ F₁ c v := by
      rcases le_or_gt w (perturbedLowestRank₂ Q₁ Q₂ c) with hle | hgt
      · rw [asymRankAction₁_of_le expTech F₂ F₁ c hle,
          ← asymRankAction₁_of_le expTech F₂ F₁ c le_rfl]
        exact strictMonoOn_asymRankAction₁ expTech F₂ F₁ hc ⟨le_rfl, hv₀.2.le⟩ hv_Icc_v₀ hv_gt
      · exact strictMonoOn_asymRankAction₁ expTech F₂ F₁ hc ⟨hgt.le, hw_Ico.2.le⟩ hv_Icc_v₀ hw.2
    dsimp only [σ₂, asymPerturbedExtendedStrategy₂, Q₂]
    rw [asymPerturbedExtendedStrategy₁_quantileFn expTech F₂ F₁ c hw_Ico, ha_match,
      actionPayoff_of_gt expTech θ hlt, extSurvivalFn_asymRankAction₁ expTech F₂ F₁ hc hw_Ico.2.le]
    rfl
  have h_ae2 : EqOn
      (fun w ↦ actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c u) (σ₂ (Q₂ w)))
      (fun _ ↦ Real.exp (-B₁ u)) (Ioo v 1) := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨le_trans hv_Icc.1 hw.1.le, hw.2⟩
    have hlt : asymRankAction₁ expTech F₂ F₁ c v < asymRankAction₁ expTech F₂ F₁ c w :=
      strictMonoOn_asymRankAction₁ expTech F₂ F₁ hc hv_Icc_v₀
        ⟨le_trans hv_Icc_v₀.1 hw.1.le, hw.2.le⟩ hw.1
    dsimp only [σ₂, asymPerturbedExtendedStrategy₂, Q₂]
    rw [asymPerturbedExtendedStrategy₁_quantileFn expTech F₂ F₁ c hw_Ico, ha_match,
      actionPayoff_of_lt expTech θ hlt, ← ha_match,
      extSurvivalFn_asymRankAction₁ expTech F₁ F₂ hc hu.2]
  have hexp_iv : IntervalIntegrable (fun w ↦ (1 + θ) * Real.exp (-B₂ w)) volume 0 v :=
    ((hexp_cont.mono (Icc_subset_Icc_right hv_Icc.2)).intervalIntegrable_of_Icc hv_Icc.1).const_mul
      (1 + θ)
  have hc_iv : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-B₁ u)) volume v 1 :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable
      (fun w ↦ actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c u) (σ₂ (Q₂ w)))
      volume 0 v := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv_Icc.1]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_Icc.1).mp hexp_iv).congr_fun
      (fun w hw ↦ (h_ae1 hw).symm) measurableSet_Ioo
  have hi2 : IntervalIntegrable
      (fun w ↦ actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c u) (σ₂ (Q₂ w)))
      volume v 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv_Icc.2]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_Icc.2).mp hc_iv).congr_fun
      (fun w hw ↦ (h_ae2 hw).symm) measurableSet_Ioo
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have heq1 :
      ∫ w in (0 : ℝ)..v, actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c u) (σ₂ (Q₂ w)) =
        (1 + θ) * ∫ w in (0 : ℝ)..v, Real.exp (-B₂ w) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hv_Icc.1]
    have hae : (Ioo 0 v : Set ℝ) =ᵐ[volume] Ioc 0 v := Ioo_ae_eq_Ioc
    filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
    exact h_ae1 (hw.mp hw_mem)
  have heq2 :
      ∫ w in v..(1 : ℝ), actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c u) (σ₂ (Q₂ w)) =
        (1 - v) * Real.exp (-B₁ u) := by
    have hcongr :
        ∫ w in v..(1 : ℝ),
          actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c u) (σ₂ (Q₂ w)) =
        ∫ _ in v..(1 : ℝ), Real.exp (-B₁ u) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hv_Icc.2]
      have hae : (Ioo v 1 : Set ℝ) =ᵐ[volume] Ioc v 1 := Ioo_ae_eq_Ioc
      filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
      exact h_ae2 (hw.mp hw_mem)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [heq1, heq2]
  ring

private lemma asymPlayer1_bestResponse_expTech (F₁ F₂ : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ F₁.posSupportInterval) (a : ℝ≥0∞) :
    perturbedInterimPayoff expTech F₂ c θ a
        (asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c) ≤
      perturbedInterimPayoff expTech F₂ c θ
        (asymPerturbedExtendedStrategy₁ expTech F₁ F₂ c θ)
        (asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c) := by
  set Q₁ := F₁.quantileFn
  set Q₂ := F₂.quantileFn
  set σ₁ := asymPerturbedExtendedStrategy₁ expTech F₁ F₂ c
  set σ₂ := asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c
  set u₀ := perturbedLowestRank₁ Q₁ Q₂ c
  set v₀ := perturbedLowestRank₂ Q₁ Q₂ c
  set v_c := perturbedRankMatch Q₁ Q₂ c
  set B₁ := asymPerturbedExposure₁ Q₁ Q₂ c
  set B₂ := asymPerturbedExposure₂ Q₁ Q₂ c
  have hu₀ : u₀ ∈ Ico (0 : ℝ) 1 := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  have hθ_pos : 0 < θ := lt_of_le_of_lt F₁.θMin_nonneg hθ.1
  have hθ_supp : θ ∈ F₁.supportInterval := ⟨hθ.1.le, hθ.2⟩
  let u_star := F₁.cdfFn θ
  have hu_star_Ioc : u_star ∈ Ioc (0 : ℝ) 1 := cdfFn_mem_Ioc F₁ hθ
  have hQ₁_star : Q₁ u_star = θ := F₁.quantileFn_cdfFn hθ_supp
  have hσ₁_θ : σ₁ θ = asymRankAction₁ expTech F₁ F₂ c u_star := by
    dsimp [σ₁, u_star]
    rw [asymPerturbedExtendedStrategy₁_of_ge_θMin expTech F₁ F₂ c hθ_supp.1]
    rfl
  let U : ℝ → ℝ := fun u ↦
    Real.exp (-B₁ u) * (1 - c * v_c u) +
      (1 + θ) * c * ∫ w in (0 : ℝ)..(v_c u), Real.exp (-B₂ w)
  let U' : ℝ → ℝ := fun u ↦
    c * Real.exp (-B₁ u) *
      ((Q₂ (v_c u) * (1 - c * v_c u)) / (Q₁ u * (1 - c * u))) * (θ - Q₁ u)
  have hexp_B₂_cont : ContinuousOn (fun w ↦ Real.exp (-B₂ w)) (Icc (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_asymPerturbedExposure₁ F₂ F₁ hc).neg
  have hprim_B₂ : ContinuousOn (fun z ↦ ∫ w in (0 : ℝ)..z, Real.exp (-B₂ w)) (Icc (0 : ℝ) 1) := by
    have hint : IntervalIntegrable (fun w ↦ Real.exp (-B₂ w)) volume 0 1 :=
      hexp_B₂_cont.intervalIntegrable_of_Icc zero_le_one
    have hcont_u := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at hcont_u
  have hv_c_maps_01 : MapsTo v_c (Icc u₀ 1) (Icc (0 : ℝ) 1) :=
    (mapsTo_perturbedRankMatch F₁ F₂ hc).mono_right (Icc_subset_Icc_left hv₀.1)
  have hU_cont : ContinuousOn U (Icc u₀ 1) := by
    refine ((Real.continuous_exp.comp_continuousOn
      ((continuousOn_asymPerturbedExposure₁ F₁ F₂ hc).neg.mono (Icc_subset_Icc_left hu₀.1))).mul
      (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_perturbedRankMatch F₁ F₂ hc)))).add ?_
    exact continuousOn_const.mul (hprim_B₂.comp (continuousOn_perturbedRankMatch F₁ F₂ hc)
      hv_c_maps_01)
  have hU_u₀ : U u₀ = 1 + c * v₀ * θ := by
    have hint_v₀ : ∫ w in (0 : ℝ)..v₀, Real.exp (-B₂ w) = v₀ := by
      have hcongr : ∫ w in (0 : ℝ)..v₀, Real.exp (-B₂ w) = ∫ _ in (0 : ℝ)..v₀, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le hv₀.1] at hw
        dsimp [B₂, asymPerturbedExposure₂]
        rw [asymPerturbedExposure₁_of_le Q₂ Q₁ c hw.2, neg_zero, Real.exp_zero]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    dsimp [U, v_c, u₀, v₀, B₁]
    rw [perturbedRankMatch_u₀, asymPerturbedExposure₁_of_le Q₁ Q₂ c le_rfl, neg_zero,
      Real.exp_zero, hint_v₀]
    ring
  have hU_deriv : ∀ u ∈ Ioo u₀ 1, HasDerivAt U (U' u) u := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
    have hv_Ioo_v₀ : v_c u ∈ Ioo v₀ 1 := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hu).1
    have hv_Ioo : v_c u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv_Ioo_v₀.1, hv_Ioo_v₀.2⟩
    have hd_B₁ := hasDerivAt_asymPerturbedExposure₁ F₁ F₂ hc hu
    have hd_exp : HasDerivAt (fun w ↦ Real.exp (-B₁ w))
        (Real.exp (-B₁ u) * (-(c * Q₂ (v_c u) / (1 - c * u)))) u := by
      simpa [mul_comm] using hd_B₁.neg.exp
    have hd_vc := hasDerivAt_perturbedRankMatch F₁ F₂ hc hu
    have hd_sub : HasDerivAt (fun w ↦ 1 - c * v_c w)
        (-c * ((Q₂ (v_c u) * (1 - c * v_c u)) / (Q₁ u * (1 - c * u)))) u := by
      simpa [neg_mul] using (hd_vc.const_mul c).const_sub 1
    have hd_int_v : HasDerivAt (fun z ↦ ∫ w in (0 : ℝ)..z, Real.exp (-B₂ w))
        (Real.exp (-B₂ (v_c u))) (v_c u) := by
      have hint : IntervalIntegrable (fun w ↦ Real.exp (-B₂ w)) volume 0 (v_c u) :=
        (hexp_B₂_cont.mono (Icc_subset_Icc_right hv_Ioo.2.le)).intervalIntegrable_of_Icc
          hv_Ioo.1.le
      have hcont_oo := hexp_B₂_cont.mono Ioo_subset_Icc_self
      have hmeas : StronglyMeasurableAtFilter (fun w ↦ Real.exp (-B₂ w)) (𝓝 (v_c u)) volume :=
        hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo (v_c u) hv_Ioo
      have hcontAt := hcont_oo.continuousAt (Ioo_mem_nhds hv_Ioo.1 hv_Ioo.2)
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
    have hd_int_comp := hd_int_v.comp u hd_vc
    have hB_eq := asymPerturbedExposure₁_eq_comp_perturbedRankMatch F₁ F₂ hc ⟨hu.1.le, hu.2.le⟩
    have hd_tot := (hd_exp.mul hd_sub).add (hd_int_comp.const_mul ((1 + θ) * c))
    refine hd_tot.congr_deriv ?_
    have hQ₁_ne : Q₁ u ≠ 0 := (quantileFn_pos F₁ hu_Ioo).ne'
    have h1cu_ne : 1 - c * u ≠ 0 := (one_sub_mul_pos hc hu_Ioo.2.le).ne'
    dsimp [U', B₁, B₂, v_c, Q₁, Q₂, asymPerturbedExposure₂] at hB_eq hQ₁_ne ⊢
    rw [← hB_eq]
    field_simp [hQ₁_ne, h1cu_ne]
    ring
  have hU_le_opt : ∀ u ∈ Icc u₀ 1,
      U u ≤ perturbedInterimPayoff expTech F₂ c θ (σ₁ θ) σ₂ := by
    intro u hu
    rcases le_or_gt u_star u₀ with h_low | h_high
    · have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hu_star_Ioc.1 h_low
      have hv₀_zero : v₀ = 0 := by
        have hmul := perturbedLowestRank_mul_eq_zero F₁ F₂ hc
        exact (mul_eq_zero.mp hmul).resolve_left hu₀_pos.ne'
      have hσ₁_zero : σ₁ θ = 0 := by
        rw [hσ₁_θ, asymRankAction₁_of_le expTech F₁ F₂ c h_low]
      have hopt_val : perturbedInterimPayoff expTech F₂ c θ (σ₁ θ) σ₂ = U u₀ := by
        rw [hσ₁_zero, asymCanonicalPayoff_zero F₁ F₂ hc θ, hU_u₀]
        dsimp [v₀] at hv₀_zero ⊢
        rw [hv₀_zero]
        ring
      rw [hopt_val]
      refine ge_of_hasDerivAt_nonpos hu.1 (hU_cont.mono (Icc_subset_Icc_right hu.2))
        (fun w hw ↦ hU_deriv w ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩) fun w hw ↦ ?_
      have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩
      have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩
      have hvw_Ioo : v_c w ∈ Ioo v₀ 1 := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hw_Ioo).1
      have hvw_01 : v_c w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hvw_Ioo.1, hvw_Ioo.2⟩
      have hQw_gt : θ < Q₁ w := by
        rw [← hQ₁_star]
        exact F₁.strictMonoOn_quantileFn ⟨hu_star_Ioc.1.le, lt_of_le_of_lt h_low hu₀.2⟩
          ⟨hw_01.1.le, hw_01.2⟩ (lt_of_le_of_lt h_low hw.1)
      have hpos_fac : 0 < c * Real.exp (-B₁ w) *
          ((Q₂ (v_c w) * (1 - c * v_c w)) / (Q₁ w * (1 - c * w))) := by
        refine mul_pos (mul_pos hc.1 (Real.exp_pos _)) (div_pos ?_ ?_)
        · exact mul_pos (quantileFn_pos F₂ hvw_01) (one_sub_mul_pos hc hvw_01.2.le)
        · exact mul_pos (quantileFn_pos F₁ hw_01) (one_sub_mul_pos hc hw_01.2.le)
      dsimp [U']
      exact mul_nonpos_of_nonneg_of_nonpos hpos_fac.le (sub_nonpos.mpr hQw_gt.le)
    · have hopt_val : perturbedInterimPayoff expTech F₂ c θ (σ₁ θ) σ₂ = U u_star := by
        rw [hσ₁_θ, asymCanonicalPayoff_pos F₁ F₂ hc θ ⟨h_high, hu_star_Ioc.2⟩]
      rw [hopt_val]
      rcases le_total u u_star with hle | hge
      · refine le_of_hasDerivAt_nonneg hle
          (hU_cont.mono (Icc_subset_Icc hu.1 hu_star_Ioc.2))
          (fun w hw ↦ hU_deriv w ⟨lt_of_le_of_lt hu.1 hw.1, lt_of_lt_of_le hw.2 hu_star_Ioc.2⟩)
          fun w hw ↦ ?_
        have hw_Ioo : w ∈ Ioo u₀ 1 :=
          ⟨lt_of_le_of_lt hu.1 hw.1, lt_of_lt_of_le hw.2 hu_star_Ioc.2⟩
        have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩
        have hvw_Ioo : v_c w ∈ Ioo v₀ 1 := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hw_Ioo).1
        have hvw_01 : v_c w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hvw_Ioo.1, hvw_Ioo.2⟩
        have hQw_lt : Q₁ w < θ := by
          have hQw_supp : Q₁ w ∈ F₁.supportInterval := by
            have hm := F₁.quantileFn_mem_halfOpenSupport ⟨hw_01.1.le, hw_01.2⟩
            exact ⟨hm.1, hm.2.le⟩
          by_contra! hge_q
          have hcdf_le := F₁.strictMonoOn_cdfFn.monotoneOn hθ_supp hQw_supp hge_q
          rw [F₁.cdfFn_quantileFn ⟨hw_01.1.le, hw_01.2⟩] at hcdf_le
          exact not_lt_of_ge hcdf_le hw.2
        have hpos_fac : 0 < c * Real.exp (-B₁ w) *
            ((Q₂ (v_c w) * (1 - c * v_c w)) / (Q₁ w * (1 - c * w))) := by
          refine mul_pos (mul_pos hc.1 (Real.exp_pos _)) (div_pos ?_ ?_)
          · exact mul_pos (quantileFn_pos F₂ hvw_01) (one_sub_mul_pos hc hvw_01.2.le)
          · exact mul_pos (quantileFn_pos F₁ hw_01) (one_sub_mul_pos hc hw_01.2.le)
        dsimp [U']
        exact mul_nonneg hpos_fac.le (sub_nonneg.mpr hQw_lt.le)
      · refine ge_of_hasDerivAt_nonpos hge
          (hU_cont.mono (Icc_subset_Icc h_high.le hu.2))
          (fun w hw ↦ hU_deriv w ⟨lt_trans h_high hw.1, lt_of_lt_of_le hw.2 hu.2⟩)
          fun w hw ↦ ?_
        have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨lt_trans h_high hw.1, lt_of_lt_of_le hw.2 hu.2⟩
        have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩
        have hvw_Ioo : v_c w ∈ Ioo v₀ 1 := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hw_Ioo).1
        have hvw_01 : v_c w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hvw_Ioo.1, hvw_Ioo.2⟩
        have hQw_gt : θ < Q₁ w := by
          rw [← hQ₁_star]
          exact F₁.strictMonoOn_quantileFn ⟨hu_star_Ioc.1.le, lt_trans hw.1 hw_01.2⟩
            ⟨hw_01.1.le, hw_01.2⟩ hw.1
        have hpos_fac : 0 < c * Real.exp (-B₁ w) *
            ((Q₂ (v_c w) * (1 - c * v_c w)) / (Q₁ w * (1 - c * w))) := by
          refine mul_pos (mul_pos hc.1 (Real.exp_pos _)) (div_pos ?_ ?_)
          · exact mul_pos (quantileFn_pos F₂ hvw_01) (one_sub_mul_pos hc hvw_01.2.le)
          · exact mul_pos (quantileFn_pos F₁ hw_01) (one_sub_mul_pos hc hw_01.2.le)
        dsimp [U']
        exact mul_nonpos_of_nonneg_of_nonpos hpos_fac.le (sub_nonpos.mpr hQw_gt.le)
  rcases (zero_le : (0 : ℝ≥0∞) ≤ a).eq_or_lt with h0 | ha_pos
  · rw [← h0, asymCanonicalPayoff_zero F₁ F₂ hc θ]
    have h0_le_u₀ : 1 + c * v₀ * (θ / 2) ≤ U u₀ := by
      rw [hU_u₀]
      have : 0 ≤ c * v₀ * (θ / 2) := mul_nonneg (mul_nonneg hc.1.le hv₀.1) (by linarith)
      linarith
    exact le_trans h0_le_u₀ (hU_le_opt u₀ ⟨le_rfl, hu₀.2.le⟩)
  · rcases le_or_gt a (asymRankAction₁ expTech F₁ F₂ c 1) with ha_le | ha_gt
    · have ha_ne_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha_le
      have htop_nn : 0 ≤ expTech.invHazardClock (B₁ 1) :=
        expTech.invHazardClock_nonneg (asymPerturbedExposure₁_nonneg F₁ F₂ hc le_rfl)
      have ha_toReal_le : a.toReal ≤ expTech.invHazardClock (B₁ 1) :=
        (ENNReal.le_ofReal_iff_toReal_le ha_ne_top htop_nn).mp ha_le
      have hτ_cont : ContinuousOn (fun u ↦ expTech.invHazardClock (B₁ u)) (Icc u₀ 1) :=
        expTech.continuousOn_invHazardClock.comp
          ((continuousOn_asymPerturbedExposure₁ F₁ F₂ hc).mono (Icc_subset_Icc_left hu₀.1))
          fun u hu ↦ asymPerturbedExposure₁_nonneg F₁ F₂ hc hu.2
      have ha_iv :
          a.toReal ∈ Icc (expTech.invHazardClock (B₁ u₀)) (expTech.invHazardClock (B₁ 1)) := by
        dsimp [B₁]
        rw [asymPerturbedExposure₁_of_le Q₁ Q₂ c le_rfl, expTech.invHazardClock_zero]
        exact ⟨ENNReal.toReal_nonneg, ha_toReal_le⟩
      obtain ⟨u, hu_Icc, hτu⟩ := intermediate_value_Icc hu₀.2.le hτ_cont ha_iv
      dsimp only at hτu
      have hau : asymRankAction₁ expTech F₁ F₂ c u = a := by
        unfold asymRankAction₁
        change ENNReal.ofReal (expTech.invHazardClock (B₁ u)) = a
        rw [hτu, ENNReal.ofReal_toReal ha_ne_top]
      have hu_gt : u₀ < u := by
        refine lt_of_le_of_ne hu_Icc.1 fun h_eq ↦ ?_
        rw [← h_eq, asymRankAction₁_of_le expTech F₁ F₂ c le_rfl] at hau
        exact ha_pos.ne hau
      rw [← hau, asymCanonicalPayoff_pos F₁ F₂ hc θ ⟨hu_gt, hu_Icc.2⟩]
      exact hU_le_opt u hu_Icc
    · have ha₁_eq_a₂ :
          asymRankAction₁ expTech F₁ F₂ c 1 = asymRankAction₁ expTech F₂ F₁ c 1 := by
        have hB1 := asymPerturbedExposure₁_eq_comp_perturbedRankMatch F₁ F₂ hc ⟨hu₀.2.le, le_rfl⟩
        rw [perturbedRankMatch_one F₁ F₂ hc] at hB1
        unfold asymRankAction₁
        dsimp [asymPerturbedExposure₂] at hB1
        rw [hB1]
      have hdom : perturbedInterimPayoff expTech F₂ c θ a σ₂ ≤
          perturbedInterimPayoff expTech F₂ c θ (asymRankAction₁ expTech F₁ F₂ c 1) σ₂ := by
        unfold perturbedInterimPayoff
        rw [actionPayoff_top_right, actionPayoff_top_right]
        have h_ae : (fun y ↦ actionPayoff expTech θ a (σ₂ y)) =ᵐ[F₂.μ]
            fun y ↦ actionPayoff expTech θ (asymRankAction₁ expTech F₁ F₂ c 1) (σ₂ y) := by
          filter_upwards [ae_iff.mpr F₂.measure_compl_interiorInterval] with y hy
          have hw_Ioo : F₂.cdfFn y ∈ Ioo (0 : ℝ) 1 := cdfFn_mem_Ioo F₂ hy
          have hσ₂y : σ₂ y = asymRankAction₁ expTech F₂ F₁ c (F₂.cdfFn y) := by
            dsimp [σ₂, asymPerturbedExtendedStrategy₂]
            rw [asymPerturbedExtendedStrategy₁_of_ge_θMin expTech F₂ F₁ c hy.1.le]
            rfl
          have hlt1 : σ₂ y < asymRankAction₁ expTech F₁ F₂ c 1 := by
            rw [hσ₂y, ha₁_eq_a₂]
            rcases le_or_gt (F₂.cdfFn y) v₀ with hle | hgt
            · rw [asymRankAction₁_of_le expTech F₂ F₁ c hle,
                ← asymRankAction₁_of_le expTech F₂ F₁ c le_rfl]
              exact strictMonoOn_asymRankAction₁ expTech F₂ F₁ hc ⟨le_rfl, hv₀.2.le⟩
                ⟨hv₀.2.le, le_rfl⟩ hv₀.2
            · exact strictMonoOn_asymRankAction₁ expTech F₂ F₁ hc ⟨hgt.le, hw_Ioo.2.le⟩
                ⟨hv₀.2.le, le_rfl⟩ hw_Ioo.2
          have hlt2 : σ₂ y < a := lt_trans hlt1 ha_gt
          rw [actionPayoff_of_gt expTech θ hlt2, actionPayoff_of_gt expTech θ hlt1]
        rw [integral_congr_ae h_ae]
        have hsurv := strictAnti_expTech_extSurvivalFn ha_gt
        nlinarith [hc.2]
      rw [asymCanonicalPayoff_pos F₁ F₂ hc θ ⟨hu₀.2, le_rfl⟩] at hdom
      exact le_trans hdom (hU_le_opt 1 ⟨hu₀.2.le, le_rfl⟩)

private lemma isAsymPerturbedEquilibrium_canonical (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    IsAsymPerturbedEquilibrium G F₁ F₂ c
      (asymPerturbedExtendedStrategy₁ G F₁ F₂ c)
      (asymPerturbedExtendedStrategy₂ G F₁ F₂ c) := by
  have hcomp₁ : G.toHazardAction ∘ asymPerturbedExtendedStrategy₁ G F₁ F₂ c =
      asymPerturbedExtendedStrategy₁ expTech F₁ F₂ c := by
    ext x; exact toHazardAction_asymPerturbedExtendedStrategy₁ G F₁ F₂ hc x
  have hcomp₂ : G.toHazardAction ∘ asymPerturbedExtendedStrategy₂ G F₁ F₂ c =
      asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c := by
    ext y; exact toHazardAction_asymPerturbedExtendedStrategy₁ G F₂ F₁ hc y
  refine ⟨measurable_asymPerturbedExtendedStrategy₁ G F₁ F₂ hc,
    measurable_asymPerturbedExtendedStrategy₁ G F₂ F₁ hc,
    fun θ hθ a ↦ ?_, fun θ hθ a ↦ ?_⟩
  · rw [perturbedInterimPayoff_eq_expTech G F₂ c θ a,
      perturbedInterimPayoff_eq_expTech G F₂ c θ _ _, hcomp₂,
      toHazardAction_asymPerturbedExtendedStrategy₁ G F₁ F₂ hc θ]
    exact asymPlayer1_bestResponse_expTech F₁ F₂ hc hθ (G.toHazardAction a)
  · rw [perturbedInterimPayoff_eq_expTech G F₁ c θ a,
      perturbedInterimPayoff_eq_expTech G F₁ c θ _ _, hcomp₁]
    change perturbedInterimPayoff expTech F₁ c θ (G.toHazardAction a)
        (asymPerturbedExtendedStrategy₁ expTech F₁ F₂ c) ≤
      perturbedInterimPayoff expTech F₁ c θ
        (G.toHazardAction (asymPerturbedExtendedStrategy₁ G F₂ F₁ c θ))
        (asymPerturbedExtendedStrategy₁ expTech F₁ F₂ c)
    rw [toHazardAction_asymPerturbedExtendedStrategy₁ G F₂ F₁ hc θ]
    exact asymPlayer1_bestResponse_expTech F₂ F₁ hc hθ (G.toHazardAction a)

/-! ### 4. Equilibrium Uniqueness in Full Borel Pure-Strategy Generality -/

private lemma isAsymPerturbedEquilibrium_symm {G : EscalationTech} {F₁ F₂ : RegularValueDist}
    {c : ℝ} {σ₁ σ₂ : ℝ → ℝ≥0∞} (heq : IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁ σ₂) :
    IsAsymPerturbedEquilibrium G F₂ F₁ c σ₂ σ₁ :=
  ⟨heq.2.1, heq.1, heq.2.2.2, heq.2.2.1⟩

private lemma monotone_winPayoff {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    Monotone (winPayoff expTech F c σ) := by
  intro a₁ a₂ ha
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_winActionWeight expTech F hσ a₁)
      (integrable_winActionWeight expTech F hσ a₂)
      fun y ↦ monotone_winActionWeight expTech (σ y) ha)
    hc.1.le

private lemma basePayoff_sub_ge {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) {a₁ a₂ : ℝ≥0∞}
    (ha : a₁ ≤ a₂) :
    (1 - c) * (expTech.extSurvivalFn a₁ - expTech.extSurvivalFn a₂) ≤
      basePayoff expTech F c σ a₁ - basePayoff expTech F c σ a₂ := by
  unfold basePayoff
  have hint :
      ∫ y, baseActionPayoff expTech a₂ (σ y) ∂F.μ ≤ ∫ y, baseActionPayoff expTech a₁ (σ y) ∂F.μ :=
    integral_mono (integrable_baseActionPayoff expTech F hσ a₂)
      (integrable_baseActionPayoff expTech F hσ a₁)
      fun y ↦ antitone_baseActionPayoff expTech (σ y) ha
  nlinarith [hc.1]

private lemma strictAnti_basePayoff {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    StrictAnti (basePayoff expTech F c σ) := by
  intro a₁ a₂ ha
  have hge := basePayoff_sub_ge (F := F) hc hσ ha.le
  have hsurv := strictAnti_expTech_extSurvivalFn ha
  nlinarith [hc.2]

private lemma basePayoff_zero (F : RegularValueDist) (c : ℝ)
    (σ : ℝ → ℝ≥0∞) : basePayoff expTech F c σ 0 = 1 := by
  unfold basePayoff
  have hcongr : (fun y ↦ baseActionPayoff expTech 0 (σ y)) = fun _ ↦ (1 : ℝ) := by
    ext y; simp [baseActionPayoff, expTech_extSurvivalFn_zero]
  rw [hcongr, integral_const, probReal_univ, smul_eq_mul, mul_one, expTech_extSurvivalFn_zero]
  ring

private lemma winPayoff_mem_Icc (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) :
    winPayoff expTech F c σ a ∈ Icc 0 1 := by
  unfold winPayoff
  have hnonneg : 0 ≤ ∫ y, winActionWeight expTech a (σ y) ∂F.μ :=
    integral_nonneg fun y ↦ (winActionWeight_mem_Icc expTech a (σ y)).1
  refine ⟨mul_nonneg hc.1.le hnonneg, ?_⟩
  by_cases hint : Integrable (fun y ↦ winActionWeight expTech a (σ y)) F.μ
  · have hle : ∫ y, winActionWeight expTech a (σ y) ∂F.μ ≤ 1 := by
      calc ∫ y, winActionWeight expTech a (σ y) ∂F.μ
        _ ≤ ∫ _, (1 : ℝ) ∂F.μ :=
          integral_mono hint (integrable_const 1)
            fun y ↦ (winActionWeight_mem_Icc expTech a (σ y)).2
        _ = 1 := by simp [probReal_univ]
    nlinarith [hc.1, hc.2]
  · rw [integral_undef hint, mul_zero]
    exact zero_le_one

private lemma basePayoff_sub_ge_extSurvivalFn {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) {a₁ a₂ : ℝ≥0∞}
    (ha : a₁ ≤ a₂) :
    expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁ ≤
      basePayoff expTech F c σ a₂ - basePayoff expTech F c σ a₁ := by
  have hpt : ∀ d : ℝ≥0∞,
      expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁ ≤
        baseActionPayoff expTech a₂ d - baseActionPayoff expTech a₁ d := by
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
      ∫ y, (baseActionPayoff expTech a₂ (σ y) - baseActionPayoff expTech a₁ (σ y)) ∂F.μ := by
    calc expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁
      _ = ∫ _, (expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁) ∂F.μ := by
        simp [probReal_univ]
      _ ≤ ∫ y, (baseActionPayoff expTech a₂ (σ y) - baseActionPayoff expTech a₁ (σ y)) ∂F.μ :=
        integral_mono (integrable_const _)
          ((integrable_baseActionPayoff expTech F hσ a₂).sub
            (integrable_baseActionPayoff expTech F hσ a₁))
          fun y ↦ hpt (σ y)
  unfold basePayoff
  rw [integral_sub (integrable_baseActionPayoff expTech F hσ a₂)
    (integrable_baseActionPayoff expTech F hσ a₁)] at hint
  nlinarith [hc.1]

private lemma monotoneOn_asymEq_strategy {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    MonotoneOn σ₁ F₁.posSupportInterval := by
  intro θ₁ hθ₁ θ₂ hθ₂ hθ
  by_contra! hlt
  have hθ_lt : θ₁ < θ₂ := lt_of_le_of_ne hθ fun h_eq ↦ hlt.ne (h_eq ▸ rfl)
  have hbr₁ := heq.2.2.1 θ₁ hθ₁ (σ₁ θ₂)
  have hbr₂ := heq.2.2.1 θ₂ hθ₂ (σ₁ θ₁)
  rw [perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ₁ (σ₁ θ₂) heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ₁ (σ₁ θ₁) heq.2.1] at hbr₁
  rw [perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ₂ (σ₁ θ₁) heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ₂ (σ₁ θ₂) heq.2.1] at hbr₂
  have hW_diff_nonpos :
      (θ₂ - θ₁) * (winPayoff expTech F₂ c σ₂ (σ₁ θ₁) - winPayoff expTech F₂ c σ₂ (σ₁ θ₂)) ≤ 0 := by
    nlinarith
  have hW₁ : winPayoff expTech F₂ c σ₂ (σ₁ θ₁) ≤ winPayoff expTech F₂ c σ₂ (σ₁ θ₂) := by
    have hpos : 0 < θ₂ - θ₁ := sub_pos.mpr hθ_lt
    nlinarith
  have hW₂ : winPayoff expTech F₂ c σ₂ (σ₁ θ₂) ≤ winPayoff expTech F₂ c σ₂ (σ₁ θ₁) :=
    monotone_winPayoff hc heq.2.1 hlt.le
  have hW : winPayoff expTech F₂ c σ₂ (σ₁ θ₁) = winPayoff expTech F₂ c σ₂ (σ₁ θ₂) :=
    le_antisymm hW₁ hW₂
  have hB : basePayoff expTech F₂ c σ₂ (σ₁ θ₁) < basePayoff expTech F₂ c σ₂ (σ₁ θ₂) :=
    strictAnti_basePayoff hc heq.2.1 hlt
  rw [hW] at hbr₁
  linarith

private lemma asymEq_strategy_lt_top {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {θ : ℝ}
    (hθ : θ ∈ F₁.posSupportInterval) :
    σ₁ θ < ⊤ := by
  have hθ_nonneg : 0 ≤ θ := le_trans F₁.θMin_nonneg hθ.1.le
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
  have htend_meas : Filter.Tendsto (fun n ↦ F₂.μ (E n)) Filter.atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top F₂.μ (E 0)⟩
    rwa [hE_inter, measure_empty] at ht
  have htend_real : Filter.Tendsto (fun n ↦ F₂.μ.real (E n)) Filter.atTop (nhds 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
  have htend_prod : Filter.Tendsto (fun n ↦ θ * c * F₂.μ.real (E n)) Filter.atTop (nhds 0) := by
    simpa using htend_real.const_mul (θ * c)
  obtain ⟨n, hn⟩ := (htend_prod.eventually (gt_mem_nhds (sub_pos.mpr hc.2))).exists
  have hB : basePayoff expTech F₂ c σ₂ ⊤ - basePayoff expTech F₂ c σ₂ (a n) ≤
      -(1 - c) * expTech.extSurvivalFn (a n) := by
    have hge := basePayoff_sub_ge (F := F₂) hc heq.2.1 (le_top : a n ≤ ⊤)
    rw [expTech_extSurvivalFn_top, sub_zero] at hge
    linarith
  have hW_pt : ∀ y, winActionWeight expTech ⊤ (σ₂ y) - winActionWeight expTech (a n) (σ₂ y) ≤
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
        have hw_top : winActionWeight expTech ⊤ (σ₂ y) = expTech.extSurvivalFn (σ₂ y) := by
          simp [winActionWeight, hy_lt_top]
        have hw_nonneg := (winActionWeight_mem_Icc expTech (a n) (σ₂ y)).1
        have hanti := expTech.antitone_extSurvivalFn hy_ge
        linarith
      · have hy_not : y ∉ E n := fun h ↦ hy_ge h.1
        have hy_lt : σ₂ y < a n := not_le.mp hy_ge
        rw [indicator_of_notMem hy_not]
        simp [winActionWeight, hy_lt_top, hy_lt]
  have hW_int :
      ∫ y, (winActionWeight expTech ⊤ (σ₂ y) - winActionWeight expTech (a n) (σ₂ y)) ∂F₂.μ ≤
        F₂.μ.real (E n) * expTech.extSurvivalFn (a n) := by
    calc ∫ y, (winActionWeight expTech ⊤ (σ₂ y) - winActionWeight expTech (a n) (σ₂ y)) ∂F₂.μ
      _ ≤ ∫ y, (E n).indicator (fun _ ↦ expTech.extSurvivalFn (a n)) y ∂F₂.μ :=
        integral_mono ((integrable_winActionWeight expTech F₂ heq.2.1 ⊤).sub
          (integrable_winActionWeight expTech F₂ heq.2.1 (a n)))
          ((integrable_const _).indicator (hE_meas n)) hW_pt
      _ = F₂.μ.real (E n) * expTech.extSurvivalFn (a n) := by
        rw [integral_indicator_const _ (hE_meas n), smul_eq_mul]
  have hW : winPayoff expTech F₂ c σ₂ ⊤ - winPayoff expTech F₂ c σ₂ (a n) ≤
      c * (F₂.μ.real (E n) * expTech.extSurvivalFn (a n)) := by
    unfold winPayoff
    rw [← mul_sub, ← integral_sub (integrable_winActionWeight expTech F₂ heq.2.1 ⊤)
      (integrable_winActionWeight expTech F₂ heq.2.1 (a n))]
    exact mul_le_mul_of_nonneg_left hW_int hc.1.le
  have hbr := heq.2.2.1 θ hθ (a n)
  rw [htop, perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ ⊤ heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ (a n) heq.2.1] at hbr
  have hsurv_pos : 0 < expTech.extSurvivalFn (a n) :=
    expTech_extSurvivalFn_pos_of_lt_top ENNReal.ofReal_lt_top
  have hdiff_le : (basePayoff expTech F₂ c σ₂ ⊤ + θ * winPayoff expTech F₂ c σ₂ ⊤) -
      (basePayoff expTech F₂ c σ₂ (a n) + θ * winPayoff expTech F₂ c σ₂ (a n)) ≤
      expTech.extSurvivalFn (a n) * (θ * c * F₂.μ.real (E n) - (1 - c)) := by
    have hθW := mul_le_mul_of_nonneg_left hW hθ_nonneg
    nlinarith
  have hdiff_neg : expTech.extSurvivalFn (a n) * (θ * c * F₂.μ.real (E n) - (1 - c)) < 0 :=
    mul_neg_of_pos_of_neg hsurv_pos (by linarith)
  linarith

private def realStrat (σ : ℝ → ℝ≥0∞) (θ : ℝ) : ℝ :=
  (σ θ).toReal

private lemma ofReal_realStrat {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {θ : ℝ}
    (hθ : θ ∈ F₁.posSupportInterval) :
    ENNReal.ofReal (realStrat σ₁ θ) = σ₁ θ :=
  ENNReal.ofReal_toReal (asymEq_strategy_lt_top hc heq hθ).ne

private lemma realStrat_nonneg (σ : ℝ → ℝ≥0∞) (θ : ℝ) : 0 ≤ realStrat σ θ :=
  ENNReal.toReal_nonneg

private lemma monotoneOn_realStrat {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    MonotoneOn (realStrat σ₁) F₁.posSupportInterval := by
  intro x hx y hy hxy
  exact ENNReal.toReal_mono (asymEq_strategy_lt_top hc heq hy).ne
    (monotoneOn_asymEq_strategy hc heq hx hy hxy)

private lemma no_bestResponse_of_opponent_atom {F₁ F₂ : RegularValueDist}
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {b : ℝ} (hb : 0 ≤ b) {θ : ℝ}
    (hθ : θ ∈ F₁.posSupportInterval) (hσθ : σ₁ θ = ENNReal.ofReal b) :
    F₂.μ {y | σ₂ y = ENNReal.ofReal b} = 0 := by
  have hθ_pos : 0 < θ := lt_of_le_of_lt F₁.θMin_nonneg hθ.1
  by_contra hne
  let a := ENNReal.ofReal b
  let A := {y : ℝ | σ₂ y = a}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun heq.2.1 measurable_const
  have hp_pos : 0 < F₂.μ.real A := ENNReal.toReal_pos hne (measure_ne_top F₂.μ A)
  let δ_tol := θ * c * ((1 / 2) * expTech.survivalFn b) * F₂.μ.real A
  have hδ_pos : 0 < δ_tol :=
    mul_pos (mul_pos (mul_pos hθ_pos hc.1) (mul_pos (by norm_num) (expTech_survivalFn_pos b)))
      hp_pos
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
      winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y) := by
    intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have hy_eq : σ₂ y = a := hy
      rw [hy_eq]
      unfold winActionWeight
      rw [if_pos ha_lt, if_neg (lt_irrefl a), if_pos rfl, hsurv_a]
      linarith
    · rw [indicator_of_notMem hy]
      linarith [monotone_winActionWeight expTech (σ₂ y) ha_lt.le]
  have hW_int : F₂.μ.real A * ((1 / 2) * expTech.survivalFn b) ≤
      ∫ y, (winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y)) ∂F₂.μ := by
    calc F₂.μ.real A * ((1 / 2) * expTech.survivalFn b)
      _ = ∫ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ∂F₂.μ := by
        rw [integral_indicator_const _ hA_meas, smul_eq_mul]
      _ ≤ ∫ y, (winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y)) ∂F₂.μ :=
        integral_mono ((integrable_const _).indicator hA_meas)
          ((integrable_winActionWeight expTech F₂ heq.2.1 a_ε).sub
            (integrable_winActionWeight expTech F₂ heq.2.1 a)) hW_pt
  have hW : δ_tol ≤ θ * (winPayoff expTech F₂ c σ₂ a_ε - winPayoff expTech F₂ c σ₂ a) := by
    unfold winPayoff δ_tol
    rw [← mul_sub, ← integral_sub (integrable_winActionWeight expTech F₂ heq.2.1 a_ε)
      (integrable_winActionWeight expTech F₂ heq.2.1 a)]
    have hcW := mul_le_mul_of_nonneg_left hW_int hc.1.le
    have hθcW := mul_le_mul_of_nonneg_left hcW hθ_pos.le
    linarith
  have hdist : dist (b + ε) b < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    dsimp only [ε]
    linarith
  have hsurv_close : -δ_tol < expTech.survivalFn (b + ε) - expTech.survivalFn b := by
    have habs := hr hdist
    rw [Real.dist_eq] at habs
    linarith [abs_lt.mp habs]
  have hB : -δ_tol < basePayoff expTech F₂ c σ₂ a_ε - basePayoff expTech F₂ c σ₂ a := by
    have hge := basePayoff_sub_ge_extSurvivalFn (F := F₂) hc heq.2.1 ha_lt.le
    rw [hsurv_aε, hsurv_a] at hge
    linarith
  have hbr := heq.2.2.1 θ hθ a_ε
  rw [hσθ, perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ a_ε heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ a heq.2.1] at hbr
  linarith

private lemma no_bestResponse_of_measure_Ioc_eq_zero
    {F₁ F₂ : RegularValueDist} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁)
    (hb : b₁ < b₂)
    (hnull : F₂.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b₂} = 0)
    {θ : ℝ} (hθ : θ ∈ F₁.posSupportInterval) :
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
  have hsub_null : F₂.μ {y | a' ≤ σ₂ y ∧ σ₂ y ≤ a₂} = 0 :=
    measure_mono_null
      (fun y (hy : a' ≤ σ₂ y ∧ σ₂ y ≤ a₂) ↦
        (⟨lt_of_lt_of_le ha₁_lt hy.1, hy.2⟩ : ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ a₂))
      hnull
  have hW_ae : (fun y ↦ winActionWeight expTech a₂ (σ₂ y)) =ᵐ[F₂.μ]
      fun y ↦ winActionWeight expTech a' (σ₂ y) := by
    filter_upwards [compl_mem_ae_iff.mpr hsub_null] with y hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with hlt | hgt
    · have hlt₂ : σ₂ y < a₂ := lt_trans hlt ha'_lt
      simp [winActionWeight, hlt, hlt₂]
    · have hgt' : a' < σ₂ y := lt_trans ha'_lt hgt
      unfold winActionWeight
      rw [if_neg (not_lt.mpr hgt.le), if_neg hgt.ne, if_neg (not_lt.mpr hgt'.le),
        if_neg hgt'.ne]
  have hW : winPayoff expTech F₂ c σ₂ a₂ = winPayoff expTech F₂ c σ₂ a' := by
    unfold winPayoff
    rw [integral_congr_ae hW_ae]
  have hB : basePayoff expTech F₂ c σ₂ a₂ < basePayoff expTech F₂ c σ₂ a' :=
    strictAnti_basePayoff hc heq.2.1 ha'_lt
  have hbr := heq.2.2.1 θ hθ a'
  rw [h_eq, perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ a' heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ a₂ heq.2.1, hW] at hbr
  linarith

private lemma exists_gt_no_bestResponse_of_measure_Ioc_eq_zero
    {F₁ F₂ : RegularValueDist} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {M : ℝ} (hM : 0 < M)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂)
    (hnull : F₂.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b₂} = 0) :
    ∃ ε > 0, ∀ θ ∈ F₁.posSupportInterval, θ ≤ M →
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
    mul_pos (sub_pos.mpr hc.2) (sub_pos.mpr (strictAnti_expTech_extSurvivalFn ha'_lt))
  let ε_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let E : ℕ → Set ℝ := fun n ↦ {y : ℝ | a' ≤ σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal (b₂ + ε_seq n)}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le measurable_const heq.2.1).inter (measurableSet_le heq.2.1 measurable_const)
  have hE_anti : Antitone E := by
    intro m n hmn y hy
    refine ⟨hy.1, le_trans hy.2 (ENNReal.ofReal_le_ofReal ?_)⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn_real : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hdiv := one_div_le_one_div_of_le hm_pos hmn_real
    dsimp only [ε_seq]
    linarith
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
  have hE_null : F₂.μ (⋂ n, E n) = 0 := measure_mono_null hE_sub hnull
  have htend_meas : Filter.Tendsto (fun n ↦ F₂.μ (E n)) Filter.atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top F₂.μ (E 0)⟩
    rwa [hE_null] at ht
  have htend_real : Filter.Tendsto (fun n ↦ F₂.μ.real (E n)) Filter.atTop (nhds 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
  have htend_prod : Filter.Tendsto (fun n ↦ M * c * F₂.μ.real (E n))
      Filter.atTop (nhds 0) := by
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
    have hB₁ : basePayoff expTech F₂ c σ₂ ab ≤ basePayoff expTech F₂ c σ₂ a₂ :=
      (strictAnti_basePayoff hc heq.2.1).antitone ha₂_le
    have hB₂ : δ₀ ≤ basePayoff expTech F₂ c σ₂ a' - basePayoff expTech F₂ c σ₂ a₂ :=
      basePayoff_sub_ge (F := F₂) hc heq.2.1 ha'_lt.le
    have hW_pt : ∀ y, winActionWeight expTech a_hi (σ₂ y) - winActionWeight expTech a' (σ₂ y) ≤
        (E n).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ E n
      · rw [indicator_of_mem hy]
        linarith [(winActionWeight_mem_Icc expTech a_hi (σ₂ y)).2,
          (winActionWeight_mem_Icc expTech a' (σ₂ y)).1]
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
    have hW_int :
        ∫ y, (winActionWeight expTech a_hi (σ₂ y) - winActionWeight expTech a' (σ₂ y)) ∂F₂.μ ≤
          F₂.μ.real (E n) := by
      calc ∫ y, (winActionWeight expTech a_hi (σ₂ y) - winActionWeight expTech a' (σ₂ y)) ∂F₂.μ
        _ ≤ ∫ y, (E n).indicator (fun _ ↦ (1 : ℝ)) y ∂F₂.μ :=
          integral_mono ((integrable_winActionWeight expTech F₂ heq.2.1 a_hi).sub
            (integrable_winActionWeight expTech F₂ heq.2.1 a'))
            ((integrable_const _).indicator (hE_meas n)) hW_pt
        _ = F₂.μ.real (E n) := by
          rw [integral_indicator_const _ (hE_meas n), smul_eq_mul, mul_one]
    have hW_hi :
        winPayoff expTech F₂ c σ₂ a_hi - winPayoff expTech F₂ c σ₂ a' ≤ c * F₂.μ.real (E n) := by
      unfold winPayoff
      rw [← mul_sub, ← integral_sub (integrable_winActionWeight expTech F₂ heq.2.1 a_hi)
        (integrable_winActionWeight expTech F₂ heq.2.1 a')]
      exact mul_le_mul_of_nonneg_left hW_int hc.1.le
    have hW_ab : winPayoff expTech F₂ c σ₂ ab ≤ winPayoff expTech F₂ c σ₂ a_hi :=
      monotone_winPayoff hc heq.2.1 hab_le
    have hW_nonneg : 0 ≤ winPayoff expTech F₂ c σ₂ ab - winPayoff expTech F₂ c σ₂ a' := by
      linarith [monotone_winPayoff (F := F₂) hc heq.2.1 (le_trans ha'_lt.le ha₂_le)]
    have hθW : θ * (winPayoff expTech F₂ c σ₂ ab - winPayoff expTech F₂ c σ₂ a') ≤
        M * c * F₂.μ.real (E n) := by
      calc θ * (winPayoff expTech F₂ c σ₂ ab - winPayoff expTech F₂ c σ₂ a')
        _ ≤ M * (winPayoff expTech F₂ c σ₂ ab - winPayoff expTech F₂ c σ₂ a') :=
          mul_le_mul_of_nonneg_right hθM hW_nonneg
        _ ≤ M * (c * F₂.μ.real (E n)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM.le
        _ = M * c * F₂.μ.real (E n) := by ring
    have hbr := heq.2.2.1 θ hθ a'
    rw [h_eq, perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ a' heq.2.1,
      perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ ab heq.2.1] at hbr
    linarith

private lemma no_pos_atom_of_asymEq {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {b : ℝ} (hb : 0 < b) :
    F₂.μ {y | σ₂ y = ENNReal.ofReal b} = 0 := by
  by_contra hne
  let ab := ENNReal.ofReal b
  let A := {y : ℝ | σ₂ y = ab}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun heq.2.1 measurable_const
  have hp_pos : 0 < F₂.μ.real A := ENNReal.toReal_pos hne (measure_ne_top F₂.μ A)
  have hsurv_half_lt : expTech.survivalFn (b / 2) < 1 := by
    rw [← expTech.survivalFn_of_nonpos le_rfl]
    exact expTech.strictAntiOn_survivalFn ⟨le_rfl, le_top⟩ ⟨(half_pos hb).le, le_top⟩ (half_pos hb)
  let θ_star := (1 - c) * (1 - expTech.survivalFn (b / 2)) / c
  have hθ_star_pos : 0 < θ_star :=
    div_pos (mul_pos (sub_pos.mpr hc.2) (sub_pos.mpr hsurv_half_lt)) hc.1
  have hθ_lb : ∀ θ ∈ F₁.posSupportInterval, b / 2 ≤ realStrat σ₁ θ → θ_star ≤ θ := by
    intro θ hθ h_half
    have hθ_nonneg : 0 ≤ θ := le_trans F₁.θMin_nonneg hθ.1.le
    have ha_ge : ENNReal.ofReal (b / 2) ≤ σ₁ θ := by
      rw [← ofReal_realStrat hc heq hθ]
      exact ENNReal.ofReal_le_ofReal h_half
    have hB_le :
        basePayoff expTech F₂ c σ₂ (σ₁ θ) ≤ c + (1 - c) * expTech.survivalFn (b / 2) := by
      have h1 : basePayoff expTech F₂ c σ₂ (σ₁ θ) ≤
          basePayoff expTech F₂ c σ₂ (ENNReal.ofReal (b / 2)) :=
        (strictAnti_basePayoff hc heq.2.1).antitone ha_ge
      have h2 : basePayoff expTech F₂ c σ₂ (ENNReal.ofReal (b / 2)) ≤
          c + (1 - c) * expTech.survivalFn (b / 2) := by
        unfold basePayoff
        have hint :
            ∫ y, baseActionPayoff expTech (ENNReal.ofReal (b / 2)) (σ₂ y) ∂F₂.μ ≤ 1 := by
          calc ∫ y, baseActionPayoff expTech (ENNReal.ofReal (b / 2)) (σ₂ y) ∂F₂.μ
            _ ≤ ∫ _, (1 : ℝ) ∂F₂.μ := integral_mono
              (integrable_baseActionPayoff expTech F₂ heq.2.1 _) (integrable_const 1)
              fun y ↦ (baseActionPayoff_mem_Icc expTech _ _).2
            _ = 1 := by simp [probReal_univ]
        have hsurv_half :
            expTech.extSurvivalFn (ENNReal.ofReal (b / 2)) = expTech.survivalFn (b / 2) := by
          simp [EscalationTech.extSurvivalFn, le_of_lt (half_pos hb)]
        rw [hsurv_half]
        nlinarith [hc.1]
      linarith
    have hW_le : winPayoff expTech F₂ c σ₂ (σ₁ θ) ≤ c := by
      unfold winPayoff
      have hint : ∫ y, winActionWeight expTech (σ₁ θ) (σ₂ y) ∂F₂.μ ≤ 1 := by
        calc ∫ y, winActionWeight expTech (σ₁ θ) (σ₂ y) ∂F₂.μ
          _ ≤ ∫ _, (1 : ℝ) ∂F₂.μ := integral_mono
            (integrable_winActionWeight expTech F₂ heq.2.1 _) (integrable_const 1)
            fun y ↦ (winActionWeight_mem_Icc expTech _ _).2
          _ = 1 := by simp [probReal_univ]
      nlinarith [hc.1]
    have hbr0 := heq.2.2.1 θ hθ 0
    rw [perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ 0 heq.2.1,
      perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ (σ₁ θ) heq.2.1,
      basePayoff_zero] at hbr0
    have hW0_nonneg : 0 ≤ θ * winPayoff expTech F₂ c σ₂ 0 :=
      mul_nonneg hθ_nonneg (winPayoff_mem_Icc F₂ hc σ₂ 0).1
    have hθW_le : θ * winPayoff expTech F₂ c σ₂ (σ₁ θ) ≤ θ * c :=
      mul_le_mul_of_nonneg_left hW_le hθ_nonneg
    have hmul : (1 - c) * (1 - expTech.survivalFn (b / 2)) ≤ θ * c := by linarith
    exact (div_le_iff₀ hc.1).mpr hmul
  let δ_tol := θ_star * c * ((1 / 2) * expTech.survivalFn b) * F₂.μ.real A
  have hδ_pos : 0 < δ_tol :=
    mul_pos
      (mul_pos (mul_pos hθ_star_pos hc.1) (mul_pos (by norm_num) (expTech_survivalFn_pos b)))
      hp_pos
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (expTech.continuous_survivalFn.continuousAt (x := b)) (δ_tol / 2) (half_pos hδ_pos)
  let δ := min (b / 2) (r / 2)
  have hδ_gt : 0 < δ := lt_min (half_pos hb) (half_pos hr_pos)
  let ε := r / 2
  have hε_gt : 0 < ε := half_pos hr_pos
  have hno_mem : ∀ θ ∈ F₁.posSupportInterval, realStrat σ₁ θ ∉ Ioc (b - δ) b := by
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
        winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y) := by
      intro y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        have hy_eq : σ₂ y = ab := hy
        rw [hy_eq]
        have hw_hi : winActionWeight expTech a_ε ab = expTech.survivalFn b := by
          simp [winActionWeight, hab_lt_aε, hsurv_ab]
        have hw_lo : winActionWeight expTech a ab ≤ (1 / 2) * expTech.survivalFn b := by
          unfold winActionWeight
          rw [if_neg (not_lt.mpr ha_le_ab)]
          split_ifs with heq_a
          · rw [heq_a, hsurv_ab]
          · linarith [expTech_survivalFn_pos b]
        linarith
      · rw [indicator_of_notMem hy]
        linarith [monotone_winActionWeight expTech (σ₂ y) ha_lt_aε.le]
    have hW_int : F₂.μ.real A * ((1 / 2) * expTech.survivalFn b) ≤
        ∫ y, (winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y)) ∂F₂.μ := by
      calc F₂.μ.real A * ((1 / 2) * expTech.survivalFn b)
        _ = ∫ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ∂F₂.μ := by
          rw [integral_indicator_const _ hA_meas, smul_eq_mul]
        _ ≤ ∫ y, (winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y)) ∂F₂.μ :=
          integral_mono ((integrable_const _).indicator hA_meas)
            ((integrable_winActionWeight expTech F₂ heq.2.1 a_ε).sub
              (integrable_winActionWeight expTech F₂ heq.2.1 a)) hW_pt
    have hW_diff_nonneg : 0 ≤ winPayoff expTech F₂ c σ₂ a_ε - winPayoff expTech F₂ c σ₂ a :=
      sub_nonneg.mpr (monotone_winPayoff hc heq.2.1 ha_lt_aε.le)
    have hW : δ_tol ≤ θ * (winPayoff expTech F₂ c σ₂ a_ε - winPayoff expTech F₂ c σ₂ a) := by
      have hcW : c * (F₂.μ.real A * ((1 / 2) * expTech.survivalFn b)) ≤
          winPayoff expTech F₂ c σ₂ a_ε - winPayoff expTech F₂ c σ₂ a := by
        unfold winPayoff
        rw [← mul_sub, ← integral_sub (integrable_winActionWeight expTech F₂ heq.2.1 a_ε)
          (integrable_winActionWeight expTech F₂ heq.2.1 a)]
        exact mul_le_mul_of_nonneg_left hW_int hc.1.le
      calc δ_tol
        _ ≤ θ_star * (winPayoff expTech F₂ c σ₂ a_ε - winPayoff expTech F₂ c σ₂ a) := by
          have := mul_le_mul_of_nonneg_left hcW hθ_star_pos.le
          unfold δ_tol; linarith
        _ ≤ θ * (winPayoff expTech F₂ c σ₂ a_ε - winPayoff expTech F₂ c σ₂ a) :=
          mul_le_mul_of_nonneg_right hθ_ge hW_diff_nonneg
    have hd_lo : dist (b - δ) b < r := by
      have hδ_le_r : δ ≤ r / 2 := min_le_right _ _
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_gt]
      linarith
    have hd_hi : dist (b + ε) b < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_gt]
      dsimp only [ε]
      linarith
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
    have hB : -δ_tol < basePayoff expTech F₂ c σ₂ a_ε - basePayoff expTech F₂ c σ₂ a := by
      have hge := basePayoff_sub_ge_extSurvivalFn (F := F₂) hc heq.2.1 ha_lt_aε.le
      rw [hsurv_aε] at hge
      linarith
    have hbr := heq.2.2.1 θ hθ a_ε
    rw [perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ a_ε heq.2.1,
      perturbedInterimPayoff_eq_quasilinear expTech F₂ c θ a heq.2.1] at hbr
    linarith
  have hbδ_nonneg : 0 ≤ b - δ := by
    have : δ ≤ b / 2 := min_le_left _ _
    linarith
  have hσ₁_null : F₁.μ {x | ENNReal.ofReal (b - δ) < σ₁ x ∧ σ₁ x ≤ ab} = 0 := by
    refine measure_mono_null (fun x hx ↦ show x ∈ F₁.posSupportIntervalᶜ from ?_)
      F₁.measure_compl_posSupportInterval
    intro hx_mem
    simp only [mem_ofPred_eq] at hx
    rw [← ofReal_realStrat hc heq hx_mem] at hx
    have hlt : b - δ < realStrat σ₁ x :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hbδ_nonneg).mp hx.1
    have hle : realStrat σ₁ x ≤ b :=
      (ENNReal.ofReal_le_ofReal_iff hb.le).mp hx.2
    exact hno_mem x hx_mem ⟨hlt, hle⟩
  have hA_sub : A ⊆ F₂.posSupportIntervalᶜ := by
    intro y hy hy_mem
    exact no_bestResponse_of_measure_Ioc_eq_zero hc (isAsymPerturbedEquilibrium_symm heq)
      hbδ_nonneg (by linarith) hσ₁_null hy_mem hy
  exact hne (measure_mono_null hA_sub F₂.measure_compl_posSupportInterval)

private lemma measure_Ioo_ne_zero (F : RegularValueDist) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ F.supportInterval) (hx₂ : x₂ ∈ F.supportInterval) (hlt : x₁ < x₂) :
    F.μ (Ioo x₁ x₂) ≠ 0 := by
  let m := (x₁ + x₂) / 2
  have hm_in : m ∈ Ioo x₁ x₂ := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hm_supp : m ∈ Measure.support F.μ := by
    rw [F.support_eq]
    exact ⟨le_trans hx₁.1 hm_in.1.le, (ENNReal.ofReal_le_ofReal hm_in.2.le).trans hx₂.2⟩
  exact ((Measure.mem_support_iff_forall m).mp hm_supp (Ioo x₁ x₂)
    (Ioo_mem_nhds hm_in.1 hm_in.2)).ne'

private lemma strictMono_of_pos_realStrat {F₁ F₂ : RegularValueDist}
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ F₁.posSupportInterval) (hx₂ : x₂ ∈ F₁.posSupportInterval)
    (hpos : 0 < realStrat σ₁ x₁) (hlt : x₁ < x₂) :
    realStrat σ₁ x₁ < realStrat σ₁ x₂ := by
  have hle := monotoneOn_realStrat hc heq hx₁ hx₂ hlt.le
  rcases hle.lt_or_eq with h | heq_b
  · exact h
  · exfalso
    let b := realStrat σ₁ x₁
    have hsub : Ioo x₁ x₂ ⊆ {y | σ₁ y = ENNReal.ofReal b} := by
      intro y hy
      have hy_mem : y ∈ F₁.posSupportInterval :=
        ⟨lt_trans hx₁.1 hy.1, (ENNReal.ofReal_le_ofReal hy.2.le).trans hx₂.2⟩
      have h1 := monotoneOn_realStrat hc heq hx₁ hy_mem hy.1.le
      have h2 := monotoneOn_realStrat hc heq hy_mem hx₂ hy.2.le
      have hy_eq : realStrat σ₁ y = b := by dsimp only [b]; linarith
      simp only [mem_ofPred_eq]
      rw [← ofReal_realStrat hc heq hy_mem, hy_eq]
    exact measure_Ioo_ne_zero F₁ ⟨hx₁.1.le, hx₁.2⟩ ⟨hx₂.1.le, hx₂.2⟩ hlt
      (measure_mono_null hsub (no_pos_atom_of_asymEq hc (isAsymPerturbedEquilibrium_symm heq) hpos))

private def eqSupAction (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x ∈ F.posSupportInterval, σ x

private lemma eqSupAction_eq {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    eqSupAction F₁ σ₁ = eqSupAction F₂ σ₂ := by
  have hle : ∀ {D₁ D₂ : RegularValueDist} {s₁ s₂ : ℝ → ℝ≥0∞},
      IsAsymPerturbedEquilibrium expTech D₁ D₂ c s₁ s₂ →
      eqSupAction D₁ s₁ ≤ eqSupAction D₂ s₂ := by
    intro D₁ D₂ s₁ s₂ hs
    refine iSup₂_le fun x hx ↦ ?_
    by_contra! hgt
    let S₂ := eqSupAction D₂ s₂
    have hx_lt_top : s₁ x < ⊤ := asymEq_strategy_lt_top hc hs hx
    have hS₂_ne_top : S₂ ≠ ⊤ := (lt_trans hgt hx_lt_top).ne
    let b₁ := S₂.toReal
    let b₂ := realStrat s₁ x
    have hb₁_nn : 0 ≤ b₁ := ENNReal.toReal_nonneg
    have hS₂_eq : ENNReal.ofReal b₁ = S₂ := ENNReal.ofReal_toReal hS₂_ne_top
    have hs₁_eq : ENNReal.ofReal b₂ = s₁ x := ofReal_realStrat hc hs hx
    have hb_lt : b₁ < b₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁_nn).mp
      (by rwa [hS₂_eq, hs₁_eq])
    have hnull : D₂.μ {y | ENNReal.ofReal b₁ < s₂ y ∧ s₂ y ≤ ENNReal.ofReal b₂} = 0 := by
      refine measure_mono_null (fun y hy ↦ show y ∈ D₂.posSupportIntervalᶜ from ?_)
        D₂.measure_compl_posSupportInterval
      intro hy_mem
      have hle_sup : s₂ y ≤ ENNReal.ofReal b₁ :=
        hS₂_eq.symm ▸ le_iSup₂ (f := fun z _ ↦ s₂ z) y hy_mem
      exact not_le_of_gt hy.1 hle_sup
    exact no_bestResponse_of_measure_Ioc_eq_zero hc hs hb₁_nn hb_lt hnull hx hs₁_eq.symm
  exact le_antisymm (hle heq) (hle (isAsymPerturbedEquilibrium_symm heq))

private lemma eqSupAction_pos {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    0 < eqSupAction F₁ σ₁ := by
  rcases (zero_le : (0 : ℝ≥0∞) ≤ eqSupAction F₁ σ₁).eq_or_lt with h0 | hpos
  · exfalso
    have h0₁ : eqSupAction F₁ σ₁ = 0 := h0.symm
    have h0₂ : eqSupAction F₂ σ₂ = 0 := by rw [← eqSupAction_eq hc heq, h0₁]
    let x₀ := F₁.quantileFn (1 / 2)
    have hx₀_int := F₁.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hx₀_pos : x₀ ∈ F₁.posSupportInterval := ⟨hx₀_int.1, hx₀_int.2.le⟩
    have hσ₁_x₀ : σ₁ x₀ = ENNReal.ofReal 0 := by
      have hle : σ₁ x₀ ≤ 0 := h0₁ ▸ le_iSup₂ (f := fun z _ ↦ σ₁ z) x₀ hx₀_pos
      simp [nonpos_iff_eq_zero.mp hle]
    have hsub : F₂.posSupportInterval ⊆ {y | σ₂ y = ENNReal.ofReal 0} := by
      intro y hy
      have hle : σ₂ y ≤ 0 := h0₂ ▸ le_iSup₂ (f := fun z _ ↦ σ₂ z) y hy
      simp [nonpos_iff_eq_zero.mp hle]
    have h_atom := no_bestResponse_of_opponent_atom hc heq le_rfl hx₀_pos hσ₁_x₀
    have huniv : F₂.μ univ = 0 := by
      rw [← union_compl_self F₂.posSupportInterval]
      exact measure_union_null (measure_mono_null hsub h_atom) F₂.measure_compl_posSupportInterval
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  · exact hpos

private lemma image_realStrat_inter_Ioc_nonempty_of_le
    {F₁ F₂ : RegularValueDist} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {θ_hi : ℝ}
    (hθ_hi : θ_hi ∈ F₁.posSupportInterval) {b₁ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂) (hb₂ : b₂ ≤ realStrat σ₁ θ_hi) :
    ((realStrat σ₁ '' Ioc F₁.θMin θ_hi) ∩ Ioc b₁ b₂).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hhi_mem : θ_hi ∈ Ioc F₁.θMin θ_hi := ⟨hθ_hi.1, le_rfl⟩
  let B := {b : ℝ | b₁ < b ∧ b ∈ realStrat σ₁ '' Ioc F₁.θMin θ_hi}
  have hB_nonempty : B.Nonempty :=
    ⟨realStrat σ₁ θ_hi, lt_of_lt_of_le hb hb₂, ⟨θ_hi, hhi_mem, rfl⟩⟩
  have hB_lb : ∀ b ∈ B, b₂ ≤ b := by
    intro b hbB
    by_contra! hlt
    have hmem : b ∈ (realStrat σ₁ '' Ioc F₁.θMin θ_hi) ∩ Ioc b₁ b₂ :=
      ⟨hbB.2, hbB.1, hlt.le⟩
    rw [hemp] at hmem
    exact hmem
  have hB_bdd : BddBelow B := ⟨b₂, hB_lb⟩
  let b_star := sInf B
  have hb₂_le_star : b₂ ≤ b_star := le_csInf hB_nonempty hB_lb
  have hb₁_lt_star : b₁ < b_star := lt_of_lt_of_le hb hb₂_le_star
  have hb_star_pos : 0 < b_star := lt_of_le_of_lt hb₁ hb₁_lt_star
  have hstar_le_hi : b_star ≤ realStrat σ₁ θ_hi :=
    csInf_le hB_bdd ⟨lt_of_lt_of_le hb hb₂, ⟨θ_hi, hhi_mem, rfl⟩⟩
  have hσ₁_null : F₁.μ {x | ENNReal.ofReal b₁ < σ₁ x ∧ σ₁ x ≤ ENNReal.ofReal b_star} = 0 := by
    have hsub : {x | ENNReal.ofReal b₁ < σ₁ x ∧ σ₁ x ≤ ENNReal.ofReal b_star} ⊆
        F₁.posSupportIntervalᶜ ∪ {x | σ₁ x = ENNReal.ofReal b_star} := by
      intro x hx
      by_cases hx_mem : x ∈ F₁.posSupportInterval
      · right
        simp only [mem_ofPred_eq] at hx ⊢
        rw [← ofReal_realStrat hc heq hx_mem] at hx ⊢
        have hlt : b₁ < realStrat σ₁ x :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mp hx.1
        have hle : realStrat σ₁ x ≤ b_star :=
          (ENNReal.ofReal_le_ofReal_iff hb_star_pos.le).mp hx.2
        have hge : b_star ≤ realStrat σ₁ x := by
          rcases le_or_gt x θ_hi with hx_le | hx_gt
          · exact csInf_le hB_bdd ⟨hlt, ⟨x, ⟨hx_mem.1, hx_le⟩, rfl⟩⟩
          · exact hstar_le_hi.trans (monotoneOn_realStrat hc heq hθ_hi hx_mem hx_gt.le)
        rw [le_antisymm hle hge]
      · exact Or.inl hx_mem
    exact measure_mono_null hsub (measure_union_null F₁.measure_compl_posSupportInterval
      (no_pos_atom_of_asymEq hc (isAsymPerturbedEquilibrium_symm heq) hb_star_pos))
  have hσ₂_null : F₂.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b_star} = 0 := by
    refine measure_mono_null (fun y hy ↦ show y ∈ F₂.posSupportIntervalᶜ from ?_)
      F₂.measure_compl_posSupportInterval
    intro hy_mem
    simp only [mem_ofPred_eq] at hy
    rw [← ofReal_realStrat hc (isAsymPerturbedEquilibrium_symm heq) hy_mem] at hy
    have hlt : b₁ < realStrat σ₂ y :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mp hy.1
    have hle : realStrat σ₂ y ≤ b_star :=
      (ENNReal.ofReal_le_ofReal_iff hb_star_pos.le).mp hy.2
    have hnull_sub : F₁.μ {z | ENNReal.ofReal b₁ < σ₁ z ∧
        σ₁ z ≤ ENNReal.ofReal (realStrat σ₂ y)} = 0 :=
      measure_mono_null
        (fun z (hz : ENNReal.ofReal b₁ < σ₁ z ∧ σ₁ z ≤ ENNReal.ofReal (realStrat σ₂ y)) ↦
          (⟨hz.1, le_trans hz.2 (ENNReal.ofReal_le_ofReal hle)⟩ :
            ENNReal.ofReal b₁ < σ₁ z ∧ σ₁ z ≤ ENNReal.ofReal b_star))
        hσ₁_null
    exact no_bestResponse_of_measure_Ioc_eq_zero hc (isAsymPerturbedEquilibrium_symm heq)
      hb₁ hlt hnull_sub hy_mem
      (ofReal_realStrat hc (isAsymPerturbedEquilibrium_symm heq) hy_mem).symm
  have hθ_hi_pos : 0 < θ_hi := F₁.θMin_nonneg.trans_lt hθ_hi.1
  obtain ⟨ε, hε_pos, hno⟩ := exists_gt_no_bestResponse_of_measure_Ioc_eq_zero hc heq
    hθ_hi_pos hb₁ hb₁_lt_star hσ₂_null
  obtain ⟨b, hbB, hb_lt⟩ := exists_lt_of_csInf_lt hB_nonempty
    (show b_star < b_star + ε by linarith)
  obtain ⟨θ, hθ_Ioc, rfl⟩ := hbB.2
  have hθ_pos_supp : θ ∈ F₁.posSupportInterval :=
    ⟨hθ_Ioc.1, (ENNReal.ofReal_le_ofReal hθ_Ioc.2).trans hθ_hi.2⟩
  exact hno θ hθ_pos_supp hθ_Ioc.2 (realStrat σ₁ θ) ⟨hbB.1, hb_lt.le⟩
    (ofReal_realStrat hc heq hθ_pos_supp).symm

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
      have hyle : y ≤ x_hi := by linarith
      linarith [hmono hy hx_hi hyle, hmem.2]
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
      have hyle : x_lo ≤ y := by linarith
      linarith [hmono hx_lo hy hyle, hmem.1]
  obtain ⟨δ₁, hδ₁, h₁⟩ := h_hi
  obtain ⟨δ₂, hδ₂, h₂⟩ := h_lo
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hd := abs_lt.mp hdist
  have hd₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hd₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  exact abs_lt.mpr ⟨by linarith [h₂ y hy (by linarith)], by linarith [h₁ y hy (by linarith)]⟩

private def extRealStrat (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  if x = F.θMin then 0 else realStrat σ x

private lemma extRealStrat_θMin (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) :
    extRealStrat F σ F.θMin = 0 :=
  if_pos rfl

private lemma extRealStrat_of_gt_θMin {F : RegularValueDist} {σ : ℝ → ℝ≥0∞} {x : ℝ}
    (hx : F.θMin < x) :
    extRealStrat F σ x = realStrat σ x :=
  if_neg hx.ne'

private lemma extRealStrat_nonneg (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) (x : ℝ) :
    0 ≤ extRealStrat F σ x := by
  unfold extRealStrat
  split_ifs
  · exact le_rfl
  · exact realStrat_nonneg σ x

private lemma monotoneOn_extRealStrat {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    MonotoneOn (extRealStrat F₁ σ₁) F₁.supportInterval := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with hmin | hx_gt
  · rw [← hmin, extRealStrat_θMin]
    exact extRealStrat_nonneg F₁ σ₁ y
  · have hy_gt : F₁.θMin < y := lt_of_lt_of_le hx_gt hxy
    rw [extRealStrat_of_gt_θMin hx_gt, extRealStrat_of_gt_θMin hy_gt]
    exact monotoneOn_realStrat hc heq ⟨hx_gt, hx.2⟩ ⟨hy_gt, hy.2⟩ hxy

private lemma continuousOn_extRealStrat_Icc {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {β : ℝ}
    (hβ : β ∈ F₁.posSupportInterval) :
    ContinuousOn (extRealStrat F₁ σ₁) (Icc F₁.θMin β) := by
  have hsub : Icc F₁.θMin β ⊆ F₁.supportInterval :=
    fun x hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans hβ.2⟩
  refine continuousOn_of_monotoneOn_of_dense_Ioc hβ.1.le
    ((monotoneOn_extRealStrat hc heq).mono hsub) fun b₁ b₂ hb₁ hb hb₂ ↦ ?_
  rw [extRealStrat_θMin] at hb₁
  rw [extRealStrat_of_gt_θMin hβ.1] at hb₂
  obtain ⟨_, ⟨⟨θ, hθ, rfl⟩, hb_mem⟩⟩ :=
    image_realStrat_inter_Ioc_nonempty_of_le hc heq hβ hb₁ hb hb₂
  exact ⟨realStrat σ₁ θ, ⟨θ, ⟨hθ.1.le, hθ.2⟩, extRealStrat_of_gt_θMin hθ.1⟩, hb_mem⟩

private lemma continuousOn_extRealStrat {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    ContinuousOn (extRealStrat F₁ σ₁) F₁.supportInterval := by
  by_cases htop : F₁.θMax = ⊤
  · have hsupp : F₁.supportInterval = Ici F₁.θMin := by
      ext z; simp [RegularValueDist.supportInterval, htop]
    rw [hsupp]
    intro x hx
    let β := x + 1
    have hβ : β ∈ F₁.posSupportInterval := ⟨by linarith [mem_Ici.mp hx], htop ▸ le_top⟩
    have hcont := continuousOn_extRealStrat_Icc hc heq hβ x ⟨hx, by dsimp [β]; linarith⟩
    refine hcont.mono_of_mem_nhdsWithin ?_
    have hsub : Ici F₁.θMin ∩ Iio β ⊆ Icc F₁.θMin β := fun z hz ↦ ⟨hz.1, hz.2.le⟩
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one x))) hsub
  · have hlt_max : F₁.θMin < F₁.θMax.toReal := by
      by_contra hge
      exact not_le_of_gt F₁.θMin_lt_θMax
        ((ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hge)))
    have hsupp : F₁.supportInterval = Icc F₁.θMin F₁.θMax.toReal := by
      ext z
      simp only [RegularValueDist.supportInterval, mem_ofPred_eq, mem_Icc, and_congr_right_iff]
      intro hz
      refine ⟨fun h ↦ ?_,
        fun h ↦ (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal htop)⟩
      simpa [ENNReal.toReal_ofReal (F₁.θMin_nonneg.trans hz)] using ENNReal.toReal_mono htop h
    rw [hsupp]
    exact continuousOn_extRealStrat_Icc hc heq ⟨hlt_max, (ENNReal.ofReal_toReal htop).le⟩

private def eqRankExposure (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) (u : ℝ) : ℝ :=
  extRealStrat F σ (F.quantileFn u)

private lemma eqRankExposure_zero (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) :
    eqRankExposure F σ 0 = 0 := by
  simp [eqRankExposure, F.quantileFn_zero, extRealStrat_θMin]

private lemma eqRankExposure_nonneg (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) (u : ℝ) :
    0 ≤ eqRankExposure F σ u :=
  extRealStrat_nonneg F σ _

private lemma ofReal_eqRankExposure_of_mem_Ioo {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (eqRankExposure F₁ σ₁ u) = σ₁ (F₁.quantileFn u) := by
  have hq := F₁.quantileFn_mem_interiorInterval hu
  rw [eqRankExposure, extRealStrat_of_gt_θMin hq.1]
  exact ofReal_realStrat hc heq ⟨hq.1, hq.2.le⟩

private lemma continuousOn_eqRankExposure {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    ContinuousOn (eqRankExposure F₁ σ₁) (Ico (0 : ℝ) 1) :=
  (continuousOn_extRealStrat hc heq).comp F₁.continuousOn_quantileFn fun _ hu ↦
    ⟨(F₁.quantileFn_mem_halfOpenSupport hu).1, (F₁.quantileFn_mem_halfOpenSupport hu).2.le⟩

private lemma monotoneOn_eqRankExposure {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    MonotoneOn (eqRankExposure F₁ σ₁) (Ico (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  have hq₁ := F₁.quantileFn_mem_halfOpenSupport hu₁
  have hq₂ := F₁.quantileFn_mem_halfOpenSupport hu₂
  exact monotoneOn_extRealStrat hc heq ⟨hq₁.1, hq₁.2.le⟩ ⟨hq₂.1, hq₂.2.le⟩
    (F₁.strictMonoOn_quantileFn.monotoneOn hu₁ hu₂ hle)

private lemma tendsto_ofReal_eqRankExposure {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    Tendsto (fun u ↦ ENNReal.ofReal (eqRankExposure F₁ σ₁ u)) (𝓝[<] 1)
      (𝓝 (eqSupAction F₁ σ₁)) := by
  by_cases htop : F₁.θMax = ⊤
  · refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨x, ha'⟩ := lt_iSup_iff.mp ha
      obtain ⟨hx, hax⟩ := lt_iSup_iff.mp ha'
      have hx_lt : ENNReal.ofReal x < F₁.θMax := htop ▸ ENNReal.ofReal_lt_top
      have hcx : F₁.cdfFn x ∈ Ico (0 : ℝ) 1 :=
        ⟨ProbabilityTheory.cdf_nonneg F₁.μ x, F₁.cdfFn_lt_one hx_lt⟩
      filter_upwards [Ioo_mem_nhdsLT hcx.2] with u hu
      have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hcx.1.trans_lt hu.1, hu.2⟩
      have hx_le : x ≤ F₁.quantileFn u := by
        rw [← F₁.quantileFn_cdfFn ⟨hx.1.le, hx.2⟩]
        exact F₁.strictMonoOn_quantileFn.monotoneOn hcx ⟨hu_Ioo.1.le, hu_Ioo.2⟩ hu.1.le
      have hq_pos : F₁.quantileFn u ∈ F₁.posSupportInterval := by
        have hm := F₁.quantileFn_mem_interiorInterval hu_Ioo
        exact ⟨hm.1, hm.2.le⟩
      rw [ofReal_eqRankExposure_of_mem_Ioo hc heq hu_Ioo]
      exact hax.trans_le (monotoneOn_asymEq_strategy hc heq hx hq_pos hx_le)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      have hq := F₁.quantileFn_mem_interiorInterval hu
      rw [ofReal_eqRankExposure_of_mem_Ioo hc heq hu]
      exact (le_iSup₂ (f := fun z _ ↦ σ₁ z) (F₁.quantileFn u) ⟨hq.1, hq.2.le⟩).trans_lt ha
  · have hlt_max : F₁.θMin < F₁.θMax.toReal := by
      by_contra hge
      exact not_le_of_gt F₁.θMin_lt_θMax
        ((ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hge)))
    have hmax_pos : F₁.θMax.toReal ∈ F₁.posSupportInterval :=
      ⟨hlt_max, (ENNReal.ofReal_toReal htop).le⟩
    have hsup_eq : eqSupAction F₁ σ₁ =
        ENNReal.ofReal (extRealStrat F₁ σ₁ F₁.θMax.toReal) := by
      rw [extRealStrat_of_gt_θMin hlt_max, ofReal_realStrat hc heq hmax_pos]
      refine le_antisymm (iSup₂_le fun x hx ↦ ?_)
        (le_iSup₂ (f := fun z _ ↦ σ₁ z) F₁.θMax.toReal hmax_pos)
      have hx_le : x ≤ F₁.θMax.toReal := by
        simpa [ENNReal.toReal_ofReal (F₁.θMin_nonneg.trans hx.1.le)] using
          ENNReal.toReal_mono htop hx.2
      exact monotoneOn_asymEq_strategy hc heq hx hmax_pos hx_le
    have hcont_Icc : ContinuousOn (eqRankExposure F₁ σ₁) (Icc (0 : ℝ) 1) := by
      refine (continuousOn_extRealStrat hc heq).comp (F₁.continuousOn_quantileFn_Icc htop)
        fun u hu ↦ ?_
      rcases hu.2.eq_or_lt with rfl | hlt1
      · rw [F₁.quantileFn_one_of_ne_top htop]
        exact ⟨hlt_max.le, (ENNReal.ofReal_toReal htop).le⟩
      · have hm := F₁.quantileFn_mem_halfOpenSupport ⟨hu.1, hlt1⟩
        exact ⟨hm.1, hm.2.le⟩
    have h1_eq : eqRankExposure F₁ σ₁ 1 = extRealStrat F₁ σ₁ F₁.θMax.toReal := by
      simp [eqRankExposure, F₁.quantileFn_one_of_ne_top htop]
    have htend_real : Tendsto (eqRankExposure F₁ σ₁) (𝓝[<] 1)
        (𝓝 (extRealStrat F₁ σ₁ F₁.θMax.toReal)) := by
      rw [← h1_eq]
      exact (hcont_Icc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    rw [hsup_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real

private lemma ofReal_eqRankExposure_lt_sup {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ENNReal.ofReal (eqRankExposure F₁ σ₁ u) < eqSupAction F₁ σ₁ := by
  rcases (eqRankExposure_nonneg F₁ σ₁ u).eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero]
    exact eqSupAction_pos hc heq
  · have hu_pos : 0 < u := by
      by_contra hle
      have hu0 : u = 0 := le_antisymm (not_lt.mp hle) hu.1
      rw [hu0, eqRankExposure_zero] at hpos
      exact lt_irrefl 0 hpos
    let u_mid := (u + 1) / 2
    have hmid_Ioo : u_mid ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [u_mid]; linarith, by dsimp [u_mid]; linarith [hu.2]⟩
    have hu_lt_mid : u < u_mid := by dsimp [u_mid]; linarith [hu.2]
    have hqu := F₁.quantileFn_mem_interiorInterval ⟨hu_pos, hu.2⟩
    have hqm := F₁.quantileFn_mem_interiorInterval hmid_Ioo
    have hq_lt := F₁.strictMonoOn_quantileFn hu ⟨hmid_Ioo.1.le, hmid_Ioo.2⟩ hu_lt_mid
    have hpos_r : 0 < realStrat σ₁ (F₁.quantileFn u) := by
      rwa [eqRankExposure, extRealStrat_of_gt_θMin hqu.1] at hpos
    have hlt_b : eqRankExposure F₁ σ₁ u < eqRankExposure F₁ σ₁ u_mid := by
      rw [eqRankExposure, eqRankExposure, extRealStrat_of_gt_θMin hqu.1,
        extRealStrat_of_gt_θMin hqm.1]
      exact strictMono_of_pos_realStrat hc heq ⟨hqu.1, hqu.2.le⟩ ⟨hqm.1, hqm.2.le⟩ hpos_r hq_lt
    calc ENNReal.ofReal (eqRankExposure F₁ σ₁ u)
      _ < ENNReal.ofReal (eqRankExposure F₁ σ₁ u_mid) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (eqRankExposure_nonneg F₁ σ₁ u)).mpr hlt_b
      _ = σ₁ (F₁.quantileFn u_mid) := ofReal_eqRankExposure_of_mem_Ioo hc heq hmid_Ioo
      _ ≤ eqSupAction F₁ σ₁ := le_iSup₂ (f := fun z _ ↦ σ₁ z) _ ⟨hqm.1, hqm.2.le⟩

private lemma surjOn_eqRankExposure {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    SurjOn (eqRankExposure F₁ σ₁) (Ico (0 : ℝ) 1)
      {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < eqSupAction F₁ σ₁} := by
  intro b hb
  have htend := tendsto_ofReal_eqRankExposure hc heq
  obtain ⟨u_hi, hlt, hu_hi_Ioo⟩ :=
    ((htend.eventually (Ioi_mem_nhds hb.2)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hb_lt : b < eqRankExposure F₁ σ₁ u_hi :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.1).mp hlt
  have hcont : ContinuousOn (eqRankExposure F₁ σ₁) (Icc 0 u_hi) :=
    (continuousOn_eqRankExposure hc heq).mono (fun w hw ↦ ⟨hw.1, lt_of_le_of_lt hw.2 hu_hi_Ioo.2⟩)
  have hmem : b ∈ Icc (eqRankExposure F₁ σ₁ 0) (eqRankExposure F₁ σ₁ u_hi) := by
    rw [eqRankExposure_zero]
    exact ⟨hb.1, hb_lt.le⟩
  obtain ⟨u, hu_Icc, hbu⟩ := intermediate_value_Icc hu_hi_Ioo.1.le hcont hmem
  exact ⟨u, ⟨hu_Icc.1, lt_of_le_of_lt hu_Icc.2 hu_hi_Ioo.2⟩, hbu⟩

private def eqRankZeroTop (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) : ℝ :=
  sSup {u ∈ Ico (0 : ℝ) 1 | eqRankExposure F σ u = 0}

private lemma eqRankZeroTop_mem_and_eq_zero {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    eqRankZeroTop F₁ σ₁ ∈ Ico (0 : ℝ) 1 ∧
      eqRankExposure F₁ σ₁ (eqRankZeroTop F₁ σ₁) = 0 := by
  let S := {u ∈ Ico (0 : ℝ) 1 | eqRankExposure F₁ σ₁ u = 0}
  have h0_S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_lt_one⟩, eqRankExposure_zero F₁ σ₁⟩
  have hS_ne : S.Nonempty := ⟨0, h0_S⟩
  have hS_bdd : BddAbove S := ⟨1, fun u hu ↦ hu.1.2.le⟩
  let u₀' := eqRankZeroTop F₁ σ₁
  have hu₀'_le1 : u₀' ≤ 1 := csSup_le hS_ne fun u hu ↦ hu.1.2.le
  have hu₀'_nn : 0 ≤ u₀' := le_csSup hS_bdd h0_S
  have hu₀'_lt1 : u₀' < 1 := by
    refine lt_of_le_of_ne hu₀'_le1 fun heq1 ↦ ?_
    have hall0 : ∀ u ∈ Ico (0 : ℝ) 1, eqRankExposure F₁ σ₁ u = 0 := by
      intro u hu
      have hu_lt : u < u₀' := heq1 ▸ hu.2
      obtain ⟨w, hwS, huw⟩ := exists_lt_of_lt_csSup hS_ne hu_lt
      have hle := monotoneOn_eqRankExposure hc heq hu hwS.1 huw.le
      exact le_antisymm (hwS.2 ▸ hle) (eqRankExposure_nonneg F₁ σ₁ u)
    have htend := tendsto_ofReal_eqRankExposure hc heq
    have htend0 : Tendsto (fun u ↦ ENNReal.ofReal (eqRankExposure F₁ σ₁ u)) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      simp [hall0 u ⟨hu.1.le, hu.2⟩]
    have hsup0 : eqSupAction F₁ σ₁ = 0 := tendsto_nhds_unique htend htend0
    exact (eqSupAction_pos hc heq).ne' hsup0
  let r := (u₀' + 1) / 2
  have hr_Ioo : r ∈ Ioo u₀' 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hS_eq : S = {u ∈ Icc 0 r | eqRankExposure F₁ σ₁ u = 0} := by
    ext u
    refine ⟨fun huS ↦ ⟨⟨huS.1.1, (le_csSup hS_bdd huS).trans hr_Ioo.1.le⟩, huS.2⟩,
      fun huR ↦ ⟨⟨huR.1.1, lt_of_le_of_lt huR.1.2 hr_Ioo.2⟩, huR.2⟩⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact ((continuousOn_eqRankExposure hc heq).mono
      (fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hr_Ioo.2⟩)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hmem : u₀' ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  exact ⟨⟨hu₀'_nn, hu₀'_lt1⟩, hmem.2⟩

private lemma eqRankExposure_eq_zero_of_le {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {u : ℝ}
    (hu : u ∈ Icc 0 (eqRankZeroTop F₁ σ₁)) :
    eqRankExposure F₁ σ₁ u = 0 := by
  have hz := eqRankZeroTop_mem_and_eq_zero hc heq
  have hle := monotoneOn_eqRankExposure hc heq ⟨hu.1, lt_of_le_of_lt hu.2 hz.1.2⟩ hz.1 hu.2
  exact le_antisymm (hz.2 ▸ hle) (eqRankExposure_nonneg F₁ σ₁ u)

private lemma eqRankExposure_pos_of_gt {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {u : ℝ}
    (hu : u ∈ Ioo (eqRankZeroTop F₁ σ₁) 1) :
    0 < eqRankExposure F₁ σ₁ u := by
  have hz := eqRankZeroTop_mem_and_eq_zero hc heq
  rcases (eqRankExposure_nonneg F₁ σ₁ u).eq_or_lt with h0 | hpos
  · exfalso
    have hS_bdd : BddAbove {w ∈ Ico (0 : ℝ) 1 | eqRankExposure F₁ σ₁ w = 0} :=
      ⟨1, fun _ hw ↦ hw.1.2.le⟩
    have hle : u ≤ eqRankZeroTop F₁ σ₁ :=
      le_csSup hS_bdd ⟨⟨hz.1.1.trans hu.1.le, hu.2⟩, h0.symm⟩
    exact not_lt_of_ge hle hu.1
  · exact hpos

private lemma strictMonoOn_eqRankExposure_Ico {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    StrictMonoOn (eqRankExposure F₁ σ₁) (Ico (eqRankZeroTop F₁ σ₁) 1) := by
  have hz := eqRankZeroTop_mem_and_eq_zero hc heq
  intro u₁ hu₁ u₂ hu₂ hlt
  rcases hu₁.1.eq_or_lt with rfl | hgt
  · rw [hz.2]
    exact eqRankExposure_pos_of_gt hc heq ⟨hlt, hu₂.2⟩
  · have hu₁_01 : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hz.1.1.trans_lt hgt, hu₁.2⟩
    have hu₂_01 : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁_01.1.trans hlt, hu₂.2⟩
    have hq₁ := F₁.quantileFn_mem_interiorInterval hu₁_01
    have hq₂ := F₁.quantileFn_mem_interiorInterval hu₂_01
    have hpos_b : 0 < eqRankExposure F₁ σ₁ u₁ := eqRankExposure_pos_of_gt hc heq ⟨hgt, hu₁.2⟩
    have hpos_r : 0 < realStrat σ₁ (F₁.quantileFn u₁) := by
      rwa [eqRankExposure, extRealStrat_of_gt_θMin hq₁.1] at hpos_b
    rw [eqRankExposure, eqRankExposure, extRealStrat_of_gt_θMin hq₁.1,
      extRealStrat_of_gt_θMin hq₂.1]
    exact strictMono_of_pos_realStrat hc heq ⟨hq₁.1, hq₁.2.le⟩ ⟨hq₂.1, hq₂.2.le⟩ hpos_r
      (F₁.strictMonoOn_quantileFn ⟨hu₁_01.1.le, hu₁_01.2⟩ ⟨hu₂_01.1.le, hu₂_01.2⟩ hlt)

private lemma eqRankZeroTop_eq_zero_or {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    eqRankZeroTop F₁ σ₁ = 0 ∨ eqRankZeroTop F₂ σ₂ = 0 := by
  have heq_symm := isAsymPerturbedEquilibrium_symm heq
  have hz₁ := eqRankZeroTop_mem_and_eq_zero hc heq
  have hz₂ := eqRankZeroTop_mem_and_eq_zero hc heq_symm
  rcases hz₁.1.1.eq_or_lt with h1 | h1
  · exact Or.inl h1.symm
  · rcases hz₂.1.1.eq_or_lt with h2 | h2
    · exact Or.inr h2.symm
    · exfalso
      let u := eqRankZeroTop F₁ σ₁ / 2
      have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 :=
        ⟨half_pos h1, lt_trans (half_lt_self h1) hz₁.1.2⟩
      have hqu := F₁.quantileFn_mem_interiorInterval hu_Ioo
      have hbu0 : eqRankExposure F₁ σ₁ u = 0 :=
        eqRankExposure_eq_zero_of_le hc heq ⟨hu_Ioo.1.le, (half_lt_self h1).le⟩
      have hσ₁u : σ₁ (F₁.quantileFn u) = ENNReal.ofReal 0 := by
        rw [← ofReal_eqRankExposure_of_mem_Ioo hc heq hu_Ioo, hbu0]
      let y_hi := F₂.quantileFn (eqRankZeroTop F₂ σ₂)
      have hy_hi_int := F₂.quantileFn_mem_interiorInterval ⟨h2, hz₂.1.2⟩
      have hsub : Ioo F₂.θMin y_hi ⊆ {y | σ₂ y = ENNReal.ofReal 0} := by
        intro y hy
        have hy_supp : y ∈ F₂.supportInterval := ⟨hy.1.le,
          (ENNReal.ofReal_le_ofReal hy.2.le).trans hy_hi_int.2.le⟩
        have hcy_lt : F₂.cdfFn y < eqRankZeroTop F₂ σ₂ := by
          rw [← F₂.cdfFn_quantileFn ⟨h2.le, hz₂.1.2⟩]
          exact F₂.strictMonoOn_cdfFn hy_supp ⟨hy_hi_int.1.le, hy_hi_int.2.le⟩ hy.2
        have hcy_Ioo : F₂.cdfFn y ∈ Ioo (0 : ℝ) 1 :=
          ⟨(cdfFn_mem_Ioc F₂ ⟨hy.1, hy_supp.2⟩).1, lt_trans hcy_lt hz₂.1.2⟩
        have hb0 : eqRankExposure F₂ σ₂ (F₂.cdfFn y) = 0 :=
          eqRankExposure_eq_zero_of_le hc heq_symm ⟨hcy_Ioo.1.le, hcy_lt.le⟩
        have hqy : F₂.quantileFn (F₂.cdfFn y) = y := F₂.quantileFn_cdfFn hy_supp
        have hσ₂y := ofReal_eqRankExposure_of_mem_Ioo hc heq_symm hcy_Ioo
        rw [hqy, hb0] at hσ₂y
        exact hσ₂y.symm
      exact measure_Ioo_ne_zero F₂ ⟨le_rfl, F₂.θMin_lt_θMax.le⟩ ⟨hy_hi_int.1.le, hy_hi_int.2.le⟩
        hy_hi_int.1 (measure_mono_null hsub
          (no_bestResponse_of_opponent_atom hc heq le_rfl ⟨hqu.1, hqu.2.le⟩ hσ₁u))

private def eqRankMatch (F₁ F₂ : RegularValueDist) (σ₁ σ₂ : ℝ → ℝ≥0∞) (u : ℝ) : ℝ :=
  if u ≤ eqRankZeroTop F₁ σ₁ then eqRankZeroTop F₂ σ₂
  else if 1 ≤ u then 1
  else Function.invFunOn (eqRankExposure F₂ σ₂) (Ioo (eqRankZeroTop F₂ σ₂) 1)
    (eqRankExposure F₁ σ₁ u)

private lemma eqRankMatch_props {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) :
    let u₀' := eqRankZeroTop F₁ σ₁
    let v₀' := eqRankZeroTop F₂ σ₂
    let b₁' := eqRankExposure F₁ σ₁
    let b₂' := eqRankExposure F₂ σ₂
    let v' := eqRankMatch F₁ F₂ σ₁ σ₂
    let u' := eqRankMatch F₂ F₁ σ₂ σ₁
    (∀ u ∈ Ioo u₀' 1, v' u ∈ Ioo v₀' 1 ∧ b₂' (v' u) = b₁' u) ∧
      v' u₀' = v₀' ∧ v' 1 = 1 ∧
      MapsTo v' (Icc u₀' 1) (Icc v₀' 1) ∧
      LeftInvOn u' v' (Icc u₀' 1) ∧
      StrictMonoOn v' (Icc u₀' 1) ∧
      ContinuousOn v' (Icc u₀' 1) := by
  intro u₀' v₀' b₁' b₂' v' u'
  have heq_symm := isAsymPerturbedEquilibrium_symm heq
  have hz₁ := eqRankZeroTop_mem_and_eq_zero hc heq
  have hz₂ := eqRankZeroTop_mem_and_eq_zero hc heq_symm
  have hsup_eq := eqSupAction_eq hc heq
  have h_open : ∀ {D₁ D₂ : RegularValueDist} {s₁ s₂ : ℝ → ℝ≥0∞}
      (hs : IsAsymPerturbedEquilibrium expTech D₁ D₂ c s₁ s₂)
      {u : ℝ} (hu : u ∈ Ioo (eqRankZeroTop D₁ s₁) 1),
      eqRankMatch D₁ D₂ s₁ s₂ u ∈ Ioo (eqRankZeroTop D₂ s₂) 1 ∧
        eqRankExposure D₂ s₂ (eqRankMatch D₁ D₂ s₁ s₂ u) = eqRankExposure D₁ s₁ u := by
    intro D₁ D₂ s₁ s₂ hs u hu
    have hs_symm := isAsymPerturbedEquilibrium_symm hs
    have hbu_pos := eqRankExposure_pos_of_gt hc hs hu
    have hbu_sup : ENNReal.ofReal (eqRankExposure D₁ s₁ u) < eqSupAction D₂ s₂ := by
      rw [← eqSupAction_eq hc hs]
      exact ofReal_eqRankExposure_lt_sup hc hs
        ⟨(eqRankZeroTop_mem_and_eq_zero hc hs).1.1.trans hu.1.le, hu.2⟩
    obtain ⟨v_w, hv_w_Ico, hv_w_eq⟩ := surjOn_eqRankExposure hc hs_symm ⟨hbu_pos.le, hbu_sup⟩
    have hv_w_gt : eqRankZeroTop D₂ s₂ < v_w := by
      by_contra! hle
      have h0 := eqRankExposure_eq_zero_of_le hc hs_symm ⟨hv_w_Ico.1, hle⟩
      linarith
    have hex : eqRankExposure D₁ s₁ u ∈ eqRankExposure D₂ s₂ '' Ioo (eqRankZeroTop D₂ s₂) 1 :=
      ⟨v_w, ⟨hv_w_gt, hv_w_Ico.2⟩, hv_w_eq⟩
    have hm_def : eqRankMatch D₁ D₂ s₁ s₂ u =
        Function.invFunOn (eqRankExposure D₂ s₂) (Ioo (eqRankZeroTop D₂ s₂) 1)
          (eqRankExposure D₁ s₁ u) := by
      unfold eqRankMatch
      rw [if_neg (not_le.mpr hu.1), if_neg (not_le.mpr hu.2)]
    rw [hm_def]
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have h1 : ∀ u ∈ Ioo u₀' 1, v' u ∈ Ioo v₀' 1 ∧ b₂' (v' u) = b₁' u :=
    fun u hu ↦ h_open heq hu
  have hv_u₀' : v' u₀' = v₀' := by simp [v', u₀', v₀', eqRankMatch]
  have hv_one : v' 1 = 1 := by
    dsimp [v', eqRankMatch]
    rw [if_neg (not_le.mpr hz₁.1.2), if_pos le_rfl]
  have hu_v₀' : u' v₀' = u₀' := by simp [u', u₀', v₀', eqRankMatch]
  have hu_one : u' 1 = 1 := by
    dsimp [u', eqRankMatch]
    rw [if_neg (not_le.mpr hz₂.1.2), if_pos le_rfl]
  have hmaps_v : MapsTo v' (Icc u₀' 1) (Icc v₀' 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hgt
    · rw [hv_u₀']; exact ⟨le_rfl, hz₂.1.2.le⟩
    · rcases hu.2.eq_or_lt with rfl | hlt
      · rw [hv_one]; exact ⟨hz₂.1.2.le, le_rfl⟩
      · have hm := (h1 u ⟨hgt, hlt⟩).1
        exact ⟨hm.1.le, hm.2.le⟩
  have hmaps_u : MapsTo u' (Icc v₀' 1) (Icc u₀' 1) := by
    intro v hv
    rcases hv.1.eq_or_lt with rfl | hgt
    · rw [hu_v₀']; exact ⟨le_rfl, hz₁.1.2.le⟩
    · rcases hv.2.eq_or_lt with rfl | hlt
      · rw [hu_one]; exact ⟨hz₁.1.2.le, le_rfl⟩
      · have hm := (h_open heq_symm ⟨hgt, hlt⟩).1
        exact ⟨hm.1.le, hm.2.le⟩
  have hlinv : LeftInvOn u' v' (Icc u₀' 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hgt
    · rw [hv_u₀', hu_v₀']
    · rcases hu.2.eq_or_lt with rfl | hlt
      · rw [hv_one, hu_one]
      · obtain ⟨hvu_mem, hvu_eq⟩ := h1 u ⟨hgt, hlt⟩
        obtain ⟨huv_mem, huv_eq⟩ := h_open heq_symm hvu_mem
        exact (strictMonoOn_eqRankExposure_Ico hc heq).injOn
          ⟨huv_mem.1.le, huv_mem.2⟩ ⟨hgt.le, hlt⟩ (huv_eq.trans hvu_eq)
  have hrinv : RightInvOn u' v' (Icc v₀' 1) := by
    intro v hv
    rcases hv.1.eq_or_lt with rfl | hgt
    · rw [hu_v₀', hv_u₀']
    · rcases hv.2.eq_or_lt with rfl | hlt
      · rw [hu_one, hv_one]
      · obtain ⟨huv_mem, huv_eq⟩ := h_open heq_symm ⟨hgt, hlt⟩
        obtain ⟨hvu_mem, hvu_eq⟩ := h1 (u' v) huv_mem
        exact (strictMonoOn_eqRankExposure_Ico hc heq_symm).injOn
          ⟨hvu_mem.1.le, hvu_mem.2⟩ ⟨hgt.le, hlt⟩ (hvu_eq.trans huv_eq)
  have hstrict : StrictMonoOn v' (Icc u₀' 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    rcases hu₁.1.eq_or_lt with rfl | hgt₁
    · rw [hv_u₀']
      rcases hu₂.2.eq_or_lt with rfl | hlt₂
      · rw [hv_one]; exact hz₂.1.2
      · exact (h1 u₂ ⟨hlt, hlt₂⟩).1.1
    · rcases hu₂.2.eq_or_lt with rfl | hlt₂
      · rw [hv_one]
        exact (h1 u₁ ⟨hgt₁, hlt⟩).1.2
      · obtain ⟨hm₁, heq₁⟩ := h1 u₁ ⟨hgt₁, lt_trans hlt hlt₂⟩
        obtain ⟨hm₂, heq₂⟩ := h1 u₂ ⟨lt_trans hgt₁ hlt, hlt₂⟩
        have hb_lt := strictMonoOn_eqRankExposure_Ico hc heq ⟨hgt₁.le, lt_trans hlt hlt₂⟩
          ⟨(lt_trans hgt₁ hlt).le, hlt₂⟩ hlt
        dsimp only [b₁', b₂'] at heq₁ heq₂
        rw [← heq₁, ← heq₂] at hb_lt
        by_contra! hge
        have hle := (strictMonoOn_eqRankExposure_Ico hc heq_symm).monotoneOn
          ⟨hm₂.1.le, hm₂.2⟩ ⟨hm₁.1.le, hm₁.2⟩ hge
        linarith
  have hcont : ContinuousOn v' (Icc u₀' 1) := by
    let e : Icc u₀' 1 ≃o Icc v₀' 1 :=
      { toFun := fun u ↦ ⟨v' u.1, hmaps_v u.2⟩
        invFun := fun v ↦ ⟨u' v.1, hmaps_u v.2⟩
        left_inv := fun u ↦ Subtype.ext (hlinv u.2)
        right_inv := fun v ↦ Subtype.ext (hrinv v.2)
        map_rel_iff' := fun {x y} ↦ hstrict.le_iff_le x.2 y.2 }
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.continuous
  exact ⟨h1, hv_u₀', hv_one, hmaps_v, hlinv, hstrict, hcont⟩

private lemma eqRank_interimPayoff {F₁ F₂ : RegularValueDist}
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) (θ : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (eqRankZeroTop F₂ σ₂) 1) :
    let b₂' := eqRankExposure F₂ σ₂
    perturbedInterimPayoff expTech F₂ c θ (ENNReal.ofReal (b₂' v)) σ₂ =
      Real.exp (-b₂' v) * (1 - c * v) +
        (1 + θ) * c * ∫ w in (0 : ℝ)..v, Real.exp (-b₂' w) := by
  intro b₂'
  have heq_symm := isAsymPerturbedEquilibrium_symm heq
  have hz₂ := eqRankZeroTop_mem_and_eq_zero hc heq_symm
  have hv_01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hz₂.1.1.trans_lt hv.1, hv.2⟩
  have hbv_nn : 0 ≤ b₂' v := eqRankExposure_nonneg F₂ σ₂ v
  have hbv_pos : 0 < b₂' v := eqRankExposure_pos_of_gt hc heq_symm hv
  have hsurv_v : expTech.extSurvivalFn (ENNReal.ofReal (b₂' v)) = Real.exp (-b₂' v) := by
    rw [expTech_extSurvivalFn, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hbv_nn]
  unfold perturbedInterimPayoff
  rw [actionPayoff_top_right, hsurv_v,
    integral_eq_integral_quantile F₂.measure_compl_Ici_θMin
      (integrable_actionPayoff expTech F₂ θ _ heq.2.1)]
  change c * (∫ w in (0 : ℝ)..1,
      actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w))) +
      (1 - c) * Real.exp (-b₂' v) =
    Real.exp (-b₂' v) * (1 - c * v) + (1 + θ) * c * ∫ w in (0 : ℝ)..v, Real.exp (-b₂' w)
  have hexp_cont : ContinuousOn (fun w ↦ Real.exp (-b₂' w)) (Icc 0 v) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_eqRankExposure hc heq_symm).neg.mono
        (fun w hw ↦ ⟨hw.1, lt_of_le_of_lt hw.2 hv_01.2⟩))
  have h_ae1 : EqOn
      (fun w ↦ actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)))
      (fun w ↦ (1 + θ) * Real.exp (-b₂' w)) (Ioo 0 v) := by
    intro w hw
    have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, lt_trans hw.2 hv_01.2⟩
    have hbw_lt : b₂' w < b₂' v := by
      rcases le_or_gt w (eqRankZeroTop F₂ σ₂) with hle | hgt
      · dsimp only [b₂']
        rw [eqRankExposure_eq_zero_of_le hc heq_symm ⟨hw.1.le, hle⟩]
        exact hbv_pos
      · exact strictMonoOn_eqRankExposure_Ico hc heq_symm ⟨hgt.le, hw_01.2⟩
          ⟨hv.1.le, hv.2⟩ hw.2
    have hlt_act : σ₂ (F₂.quantileFn w) < ENNReal.ofReal (b₂' v) := by
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc heq_symm hw_01]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (eqRankExposure_nonneg F₂ σ₂ w)).mpr hbw_lt
    have hsurv_w : expTech.extSurvivalFn (σ₂ (F₂.quantileFn w)) = Real.exp (-b₂' w) := by
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc heq_symm hw_01, expTech_extSurvivalFn,
        if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (eqRankExposure_nonneg F₂ σ₂ w)]
    dsimp only
    rw [actionPayoff_of_gt expTech θ hlt_act, hsurv_w]
  have h_ae2 : EqOn
      (fun w ↦ actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)))
      (fun _ ↦ Real.exp (-b₂' v)) (Ioo v 1) := by
    intro w hw
    have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hv_01.1 hw.1, hw.2⟩
    have hbw_gt : b₂' v < b₂' w :=
      strictMonoOn_eqRankExposure_Ico hc heq_symm ⟨hv.1.le, hv.2⟩
        ⟨le_trans hv.1.le hw.1.le, hw.2⟩ hw.1
    have hlt_act : ENNReal.ofReal (b₂' v) < σ₂ (F₂.quantileFn w) := by
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc heq_symm hw_01]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hbv_nn).mpr hbw_gt
    dsimp only
    rw [actionPayoff_of_lt expTech θ hlt_act, hsurv_v]
  have hexp_iv : IntervalIntegrable (fun w ↦ (1 + θ) * Real.exp (-b₂' w)) volume 0 v :=
    (hexp_cont.intervalIntegrable_of_Icc hv_01.1.le).const_mul (1 + θ)
  have hc_iv : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-b₂' v)) volume v 1 :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable
      (fun w ↦ actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)))
      volume 0 v := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv_01.1.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_01.1.le).mp hexp_iv).congr_fun
      (fun w hw ↦ (h_ae1 hw).symm) measurableSet_Ioo
  have hi2 : IntervalIntegrable
      (fun w ↦ actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)))
      volume v 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv_01.2.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_01.2.le).mp hc_iv).congr_fun
      (fun w hw ↦ (h_ae2 hw).symm) measurableSet_Ioo
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have heq1 :
      ∫ w in (0 : ℝ)..v, actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)) =
        (1 + θ) * ∫ w in (0 : ℝ)..v, Real.exp (-b₂' w) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hv_01.1.le]
    have hae : (Ioo 0 v : Set ℝ) =ᵐ[volume] Ioc 0 v := Ioo_ae_eq_Ioc
    filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
    exact h_ae1 (hw.mp hw_mem)
  have heq2 :
      ∫ w in v..(1 : ℝ), actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)) =
        (1 - v) * Real.exp (-b₂' v) := by
    have hcongr :
        ∫ w in v..(1 : ℝ), actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)) =
          ∫ _ in v..(1 : ℝ), Real.exp (-b₂' v) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hv_01.2.le]
      have hae : (Ioo v 1 : Set ℝ) =ᵐ[volume] Ioc v 1 := Ioo_ae_eq_Ioc
      filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
      exact h_ae2 (hw.mp hw_mem)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [heq1, heq2]
  ring

private lemma hasDerivAt_eqRankExposure {F₁ F₂ : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁ σ₂) {v : ℝ}
    (hv : v ∈ Ioo (eqRankZeroTop F₂ σ₂) 1) :
    HasDerivAt (eqRankExposure F₂ σ₂)
      (c * F₁.quantileFn (eqRankMatch F₂ F₁ σ₂ σ₁ v) / (1 - c * v)) v := by
  have heq_symm := isAsymPerturbedEquilibrium_symm heq
  have hz₁ := eqRankZeroTop_mem_and_eq_zero hc heq
  have hz₂ := eqRankZeroTop_mem_and_eq_zero hc heq_symm
  obtain ⟨hu_open, _, _, _, _, _, hu'_cont⟩ := eqRankMatch_props hc heq_symm
  have hv_01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hz₂.1.1.trans_lt hv.1, hv.2⟩
  let b₂' := eqRankExposure F₂ σ₂
  let u' := eqRankMatch F₂ F₁ σ₂ σ₁
  let s₂ : ℝ → ℝ := fun w ↦ Real.exp (-b₂' w)
  let ψ₂ : ℝ → ℝ := fun w ↦ s₂ w * (1 - c * w)
  let H₂ : ℝ → ℝ := fun w ↦ c * ∫ r in (0 : ℝ)..w, s₂ r
  let θ := F₁.quantileFn (u' v)
  have hs₂_cont : ContinuousOn s₂ (Ico (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_eqRankExposure hc heq_symm).neg
  have hd_H₂ : HasDerivAt H₂ (c * s₂ v) v := by
    have hint : IntervalIntegrable s₂ volume 0 v :=
      (hs₂_cont.mono (fun w hw ↦ ⟨hw.1, lt_of_le_of_lt hw.2 hv.2⟩)).intervalIntegrable_of_Icc
        hv_01.1.le
    have hcont_oo := hs₂_cont.mono Ioo_subset_Ico_self
    have hmeas : StronglyMeasurableAtFilter s₂ (𝓝 v) volume :=
      hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo v hv_01
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hcont_oo.continuousAt (Ioo_mem_nhds hv_01.1 hv_01.2))).const_mul c
  let g : ℝ → ℝ := fun w ↦ ψ₂ w + (1 + θ) * H₂ w
  have hd_g : HasDerivAt g 0 v := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let L := c * s₂ v
    have hmaps : Filter.Tendsto (fun h : ℝ ↦ v + h) (nhds 0) (nhds v) := by
      have hc_add : Continuous (fun h : ℝ ↦ v + h) := continuous_const.add continuous_id
      simpa using hc_add.continuousAt (x := 0) |>.tendsto
    have h_in_Ioo : ∀ᶠ h in nhds 0, v + h ∈ Ioo (eqRankZeroTop F₂ σ₂) 1 :=
      hmaps (Ioo_mem_nhds hv.1 hv.2)
    have hH₂_lip : ∀ᶠ h in nhds 0, |H₂ (v + h) - H₂ v| ≤ (|L| + 1) * |h| := by
      have ho := Asymptotics.isLittleO_iff.mp
        (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_H₂) one_pos
      filter_upwards [ho] with h hh
      simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hh
      have htri : |H₂ (v + h) - H₂ v| - |h * L| ≤ |H₂ (v + h) - H₂ v - h * L| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, mul_comm |h| |L|] at htri
      linarith
    have huv_Ioo : u' v ∈ Ioo (0 : ℝ) 1 :=
      ⟨hz₁.1.1.trans_lt (hu_open v hv).1.1, (hu_open v hv).1.2⟩
    have hQ₁_contAt : ContinuousAt F₁.quantileFn (u' v) :=
      F₁.continuousOn_quantileFn.continuousAt (Ico_mem_nhds huv_Ioo.1 huv_Ioo.2)
    have hu'_contAt : ContinuousAt u' v :=
      hu'_cont.continuousAt (Icc_mem_nhds hv.1 hv.2)
    have hθ_contAt : ContinuousAt (fun w ↦ F₁.quantileFn (u' w)) v :=
      hQ₁_contAt.comp hu'_contAt
    have hθ_tend :
        Filter.Tendsto (fun h ↦ F₁.quantileFn (u' (v + h)) - θ) (nhds 0) (nhds 0) := by
      simpa [θ] using (hθ_contAt.tendsto.comp hmaps).sub_const θ
    have hθ_small : ∀ᶠ h in nhds 0, |F₁.quantileFn (u' (v + h)) - θ| < ε / (|L| + 1) := by
      have htol : 0 < ε / (|L| + 1) := div_pos hε (by positivity)
      filter_upwards [hθ_tend (Metric.ball_mem_nhds 0 htol)] with h hh
      simpa [Real.dist_eq] using hh
    filter_upwards [h_in_Ioo, hH₂_lip, hθ_small] with h hvh hlip hms
    let w := v + h
    obtain ⟨huw_mem, huw_eq⟩ := hu_open w hvh
    obtain ⟨huv_mem, huv_eq⟩ := hu_open v hv
    have huw_01 : u' w ∈ Ioo (0 : ℝ) 1 := ⟨hz₁.1.1.trans_lt huw_mem.1, huw_mem.2⟩
    have hθ_pos : θ ∈ F₁.posSupportInterval := by
      have hm := F₁.quantileFn_mem_interiorInterval huv_Ioo
      exact ⟨hm.1, hm.2.le⟩
    have hθw_pos : F₁.quantileFn (u' w) ∈ F₁.posSupportInterval := by
      have hm := F₁.quantileFn_mem_interiorInterval huw_01
      exact ⟨hm.1, hm.2.le⟩
    have hσ₁_θ : σ₁ θ = ENNReal.ofReal (b₂' v) := by
      dsimp [θ, b₂']
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc heq huv_Ioo, huv_eq]
    have hσ₁_θw : σ₁ (F₁.quantileFn (u' w)) = ENNReal.ofReal (b₂' w) := by
      dsimp [b₂']
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc heq huw_01, huw_eq]
    have hbr_v := heq.2.2.1 θ hθ_pos (ENNReal.ofReal (b₂' w))
    rw [hσ₁_θ, eqRank_interimPayoff hc heq θ hvh, eqRank_interimPayoff hc heq θ hv] at hbr_v
    have hbr_w := heq.2.2.1 (F₁.quantileFn (u' w)) hθw_pos (ENNReal.ofReal (b₂' v))
    rw [hσ₁_θw, eqRank_interimPayoff hc heq (F₁.quantileFn (u' w)) hv,
      eqRank_interimPayoff hc heq (F₁.quantileFn (u' w)) hvh] at hbr_w
    have hg_upper : g w - g v ≤ 0 := by dsimp only [g, ψ₂, H₂, s₂, b₂', θ]; linarith
    have hg_lower : (θ - F₁.quantileFn (u' w)) * (H₂ w - H₂ v) ≤ g w - g v := by
      dsimp only [g, ψ₂, H₂, s₂, b₂', θ]; linarith
    have hg_abs : |g w - g v| ≤ |F₁.quantileFn (u' w) - θ| * |H₂ w - H₂ v| := by
      have hneg : 0 ≤ -(g w - g v) := by linarith
      rw [← abs_neg (g w - g v), abs_of_nonneg hneg]
      calc -(g w - g v)
        _ ≤ (F₁.quantileFn (u' w) - θ) * (H₂ w - H₂ v) := by linarith
        _ ≤ |(F₁.quantileFn (u' w) - θ) * (H₂ w - H₂ v)| := le_abs_self _
        _ = |F₁.quantileFn (u' w) - θ| * |H₂ w - H₂ v| := abs_mul _ _
    simp only [Real.norm_eq_abs, smul_eq_mul, mul_zero, sub_zero]
    calc |g (v + h) - g v|
      _ ≤ |F₁.quantileFn (u' (v + h)) - θ| * |H₂ (v + h) - H₂ v| := hg_abs
      _ ≤ (ε / (|L| + 1)) * ((|L| + 1) * |h|) :=
        mul_le_mul hms.le hlip (abs_nonneg _) (by positivity)
      _ = ε * |h| := by field_simp [show |L| + 1 ≠ 0 by positivity]
  have hd_ψ₂ : HasDerivAt ψ₂ (-(1 + θ) * (c * s₂ v)) v := by
    have h_eq : ψ₂ = fun w ↦ g w - (1 + θ) * H₂ w := by ext w; simp [g]
    rw [h_eq]
    exact (hd_g.sub (hd_H₂.const_mul (1 + θ))).congr_deriv (by ring)
  have hd_lin : HasDerivAt (fun w ↦ 1 - c * w) (-c) v := by
    simpa using ((hasDerivAt_id v).const_mul c).const_sub 1
  have hden_ne : 1 - c * v ≠ 0 := (one_sub_mul_pos hc hv_01.2.le).ne'
  have hd_s₂ : HasDerivAt s₂ (-(c * θ / (1 - c * v)) * s₂ v) v := by
    have hs₂_eq : s₂ =ᶠ[𝓝 v] fun w ↦ ψ₂ w / (1 - c * w) := by
      filter_upwards [Ioo_mem_nhds hv_01.1 hv_01.2] with w hw
      dsimp only [ψ₂]
      exact (mul_div_cancel_right₀ _ (one_sub_mul_pos hc hw.2.le).ne').symm
    refine ((hd_ψ₂.div hd_lin hden_ne).congr_of_eventuallyEq hs₂_eq).congr_deriv ?_
    dsimp only [ψ₂]
    field_simp [hden_ne]
    ring
  have hs₂_ne : s₂ v ≠ 0 := (Real.exp_pos _).ne'
  have hb₂'_eq : eqRankExposure F₂ σ₂ = fun w ↦ -Real.log (s₂ w) := by
    ext w; simp [s₂, b₂']
  rw [hb₂'_eq]
  refine ((hd_s₂.log hs₂_ne).neg).congr_deriv ?_
  dsimp only [θ, u']
  field_simp [hs₂_ne, hden_ne]

private lemma eqOn_asymPerturbedExtendedStrategy_expTech
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {σ₁' σ₂' : ℝ → ℝ≥0∞} (heq : IsAsymPerturbedEquilibrium expTech F₁ F₂ c σ₁' σ₂') :
    EqOn σ₁' (asymPerturbedExtendedStrategy₁ expTech F₁ F₂ c) F₁.posSupportInterval ∧
      EqOn σ₂' (asymPerturbedExtendedStrategy₂ expTech F₁ F₂ c) F₂.posSupportInterval := by
  have h_one : ∀ {D₁ D₂ : RegularValueDist} {s₁ s₂ : ℝ → ℝ≥0∞},
      IsAsymPerturbedEquilibrium expTech D₁ D₂ c s₁ s₂ →
      EqOn s₁ (asymPerturbedExtendedStrategy₁ expTech D₁ D₂ c) D₁.posSupportInterval := by
    intro D₁ D₂ s₁ s₂ hs
    have hs_symm := isAsymPerturbedEquilibrium_symm hs
    have hu₀'_Ico := (eqRankZeroTop_mem_and_eq_zero hc hs).1
    have hv₀'_Ico := (eqRankZeroTop_mem_and_eq_zero hc hs_symm).1
    have hb₁'_cont := continuousOn_eqRankExposure hc hs
    have hb₁'_zero : ∀ u ∈ Icc 0 (eqRankZeroTop D₁ s₁), eqRankExposure D₁ s₁ u = 0 :=
      fun u hu ↦ eqRankExposure_eq_zero_of_le hc hs hu
    obtain ⟨hv'_open, hv'_u₀', hv'_one, hv'_maps, hleft_inv, hv'_strict, hv'_cont⟩ :=
      eqRankMatch_props hc hs
    set Q₁ := D₁.quantileFn
    set Q₂ := D₂.quantileFn
    set u₀ := perturbedLowestRank₁ Q₁ Q₂ c
    set v₀ := perturbedLowestRank₂ Q₁ Q₂ c
    set v_c := perturbedRankMatch Q₁ Q₂ c
    set B₁ := asymPerturbedExposure₁ Q₁ Q₂ c
    set u₀' := eqRankZeroTop D₁ s₁
    set v₀' := eqRankZeroTop D₂ s₂
    set b₁' := eqRankExposure D₁ s₁
    set b₂' := eqRankExposure D₂ s₂
    set v' := eqRankMatch D₁ D₂ s₁ s₂
    set u' := eqRankMatch D₂ D₁ s₂ s₁
    have hu₀_Ico : u₀ ∈ Ico (0 : ℝ) 1 := perturbedLowestRank₁_mem_Ico D₁ D₂ hc
    have hfoc₁ : ∀ u ∈ Ioo u₀' 1,
        HasDerivAt b₁' (c * Q₂ (v' u) / (1 - c * u)) u :=
      fun u hu ↦ hasDerivAt_eqRankExposure hc hs_symm hu
    have hfoc₂ : ∀ v ∈ Ioo v₀' 1,
        HasDerivAt b₂' (c * Q₁ (u' v) / (1 - c * v)) v :=
      fun v hv ↦ hasDerivAt_eqRankExposure hc hs hv
    have hv'_deriv : ∀ u ∈ Ioo u₀' 1,
        HasDerivAt v' ((Q₂ (v' u) * (1 - c * v' u)) / (Q₁ u * (1 - c * u))) u := by
      intro u hu
      obtain ⟨hv'u_Ioo, _⟩ := hv'_open u hu
      have hd₁ := hfoc₁ u hu
      have hd₂ := hfoc₂ (v' u) hv'u_Ioo
      have hcontAt : ContinuousAt v' u := hv'_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
      have hlinv : u' (v' u) = u := hleft_inv ⟨hu.1.le, hu.2.le⟩
      have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀'_Ico.1 hu.1, hu.2⟩
      have hv_01 : v' u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀'_Ico.1 hv'u_Ioo.1, hv'u_Ioo.2⟩
      have hQ₁_ne : Q₁ u ≠ 0 := (quantileFn_pos D₁ hu_01).ne'
      have hQ₂_ne : Q₂ (v' u) ≠ 0 := (quantileFn_pos D₂ hv_01).ne'
      have h1cu_ne : 1 - c * u ≠ 0 := (one_sub_mul_pos hc hu_01.2.le).ne'
      have h1cv_ne : 1 - c * v' u ≠ 0 := (one_sub_mul_pos hc hv_01.2.le).ne'
      have hd₂_ne : c * Q₁ (u' (v' u)) / (1 - c * v' u) ≠ 0 := by
        rw [hlinv]
        exact div_ne_zero (mul_ne_zero hc.1.ne' hQ₁_ne) h1cv_ne
      have hcomp : b₂' ∘ v' =ᶠ[𝓝 u] b₁' := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
        exact (hv'_open w hw).2
      refine (HasDerivAt.of_comp_left hcontAt hd₂ hd₁ hd₂_ne hcomp).congr_deriv ?_
      rw [hlinv]
      field_simp [hc.1.ne', hQ₁_ne, hQ₂_ne, h1cu_ne, h1cv_ne]
    have hidx_v' : ∀ u ∈ Ioc u₀' 1,
        perturbedMatchingIndex Q₂ c (v' u) =
          perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c := by
      intro u hu
      let Φ : ℝ → ℝ := fun w ↦ perturbedMatchingIndex Q₂ c (v' w) - perturbedMatchingIndex Q₁ c w
      have hΦ_cont : ContinuousOn Φ (Icc u 1) := by
        have hv'_Ioc : MapsTo v' (Icc u 1) (Ioc (0 : ℝ) 1) := by
          intro w hw
          have hgt : v₀' < v' w := by
            rw [← hv'_u₀']
            exact hv'_strict ⟨le_rfl, hu₀'_Ico.2.le⟩ ⟨le_trans hu.1.le hw.1, hw.2⟩
              (lt_of_lt_of_le hu.1 hw.1)
          exact ⟨lt_of_le_of_lt hv₀'_Ico.1 hgt, (hv'_maps ⟨le_trans hu.1.le hw.1, hw.2⟩).2⟩
        have hw_Ioc : Icc u 1 ⊆ Ioc (0 : ℝ) 1 :=
          fun w hw ↦ ⟨lt_of_le_of_lt hu₀'_Ico.1 (lt_of_lt_of_le hu.1 hw.1), hw.2⟩
        exact ((continuousOn_perturbedMatchingIndex D₂ hc).comp
          (hv'_cont.mono (Icc_subset_Icc_left hu.1.le)) hv'_Ioc).sub
          ((continuousOn_perturbedMatchingIndex D₁ hc).mono hw_Ioc)
      have hΦ_deriv : ∀ w ∈ Ioo u 1, HasDerivAt Φ 0 w := by
        intro w hw
        have hw_u₀' : w ∈ Ioo u₀' 1 := ⟨lt_trans hu.1 hw.1, hw.2⟩
        have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀'_Ico.1 hw_u₀'.1, hw.2⟩
        have hvw_u₀' := (hv'_open w hw_u₀').1
        have hvw_01 : v' w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀'_Ico.1 hvw_u₀'.1, hvw_u₀'.2⟩
        have hd_idx₂ := hasDerivAt_perturbedMatchingIndex D₂ hc hvw_01
        have hd_idx₁ := hasDerivAt_perturbedMatchingIndex D₁ hc hw_01
        have hd_comp := hd_idx₂.comp w (hv'_deriv w hw_u₀')
        have hQ₂_ne : D₂.quantileFn (v' w) ≠ 0 := (quantileFn_pos D₂ hvw_01).ne'
        have h1cv_ne : 1 - c * v' w ≠ 0 := (one_sub_mul_pos hc hvw_01.2.le).ne'
        have hQ₁_ne : D₁.quantileFn w ≠ 0 := (quantileFn_pos D₁ hw_01).ne'
        have h1cw_ne : 1 - c * w ≠ 0 := (one_sub_mul_pos hc hw_01.2.le).ne'
        refine (hd_comp.sub hd_idx₁).congr_deriv ?_
        dsimp [Q₁, Q₂]
        field_simp [hQ₁_ne, hQ₂_ne, h1cw_ne, h1cv_ne]
        ring
      have hΦ_eq := eq_of_hasDerivAt_zero hu.2 hΦ_cont hΦ_deriv
      dsimp [Φ] at hΦ_eq
      rw [hv'_one] at hΦ_eq
      unfold perturbedMatchingShift
      linarith
    have hu₀_le_u₀' : u₀ ≤ u₀' := by
      by_contra! hlt
      have hu₀_in : u₀ ∈ Ioo u₀' 1 := ⟨hlt, hu₀_Ico.2⟩
      have hu₀_01 : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀'_Ico.1 hlt, hu₀_Ico.2⟩
      have hv'u₀_01 : v' u₀ ∈ Ioc (0 : ℝ) 1 := by
        have hm := (hv'_open u₀ hu₀_in).1
        exact ⟨lt_of_le_of_lt hv₀'_Ico.1 hm.1, hm.2.le⟩
      have hidx := hidx_v' u₀ ⟨hlt, hu₀_Ico.2.le⟩
      have hgt_lim : lowerPerturbedMatchingLimit Q₂ c <
          ((perturbedMatchingIndex Q₁ c u₀ + perturbedMatchingShift Q₁ Q₂ c : ℝ) : EReal) := by
        rw [← hidx]
        exact lowerPerturbedMatchingLimit_lt_coe D₂ hc hv'u₀_01
      have hin := (lowerPerturbedMatchingLimit_lt_iff_mem_Ioo D₁ D₂ hc hu₀_01).mp hgt_lim
      exact lt_irrefl u₀ hin.1
    have hu₀'_eq_u₀ : u₀' = u₀ := by
      refine le_antisymm ?_ hu₀_le_u₀'
      by_contra! hlt
      have hu₀'_pos : 0 < u₀' := lt_of_le_of_lt hu₀_Ico.1 hlt
      have hv₀'_zero : v₀' = 0 :=
        (eqRankZeroTop_eq_zero_or hc hs).resolve_left hu₀'_pos.ne'
      have hu₀'_in_u₀ : u₀' ∈ Ioo u₀ 1 := ⟨hlt, hu₀'_Ico.2⟩
      obtain ⟨hvc_mem, _⟩ := perturbedRankMatch_mem_and_index_eq D₁ D₂ hc hu₀'_in_u₀
      have hv₀_Ico := perturbedLowestRank₁_mem_Ico D₂ D₁ hc
      have hvc_pos : 0 < v_c u₀' := lt_of_le_of_lt hv₀_Ico.1 hvc_mem.1
      have hv'_cont_u₀' := hv'_cont u₀' ⟨le_rfl, hu₀'_Ico.2.le⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hv'_cont_u₀' (v_c u₀') hvc_pos
      let w := min ((u₀' + 1) / 2) (u₀' + δ / 2)
      have hw_Ioo : w ∈ Ioo u₀' 1 :=
        ⟨lt_min (by linarith [hu₀'_Ico.2]) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by linarith [hu₀'_Ico.2])⟩
      have hw_dist : dist w u₀' < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_Ioo.1)]
        have : w ≤ u₀' + δ / 2 := min_le_right _ _
        linarith
      have hvw_lt : v' w < v_c u₀' := by
        have hclose := hδ ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩ hw_dist
        rw [Real.dist_eq, hv'_u₀', hv₀'_zero] at hclose
        linarith [abs_lt.mp hclose]
      have hvw_Ioc : v' w ∈ Ioc (0 : ℝ) 1 := by
        have hm := (hv'_open w hw_Ioo).1
        exact ⟨lt_of_le_of_lt hv₀'_Ico.1 hm.1, hm.2.le⟩
      have hidx_lt : perturbedMatchingIndex Q₂ c (v' w) <
          perturbedMatchingIndex Q₂ c (v_c u₀') :=
        strictMonoOn_perturbedMatchingIndex D₂ hc hvw_Ioc ⟨hvc_pos, hvc_mem.2.le⟩ hvw_lt
      have hidx_gt : perturbedMatchingIndex Q₁ c u₀' < perturbedMatchingIndex Q₁ c w :=
        strictMonoOn_perturbedMatchingIndex D₁ hc ⟨hu₀'_pos, hu₀'_Ico.2.le⟩
          ⟨lt_trans hu₀'_pos hw_Ioo.1, hw_Ioo.2.le⟩ hw_Ioo.1
      have hvc_idx := (perturbedRankMatch_mem_and_index_eq D₁ D₂ hc hu₀'_in_u₀).2
      have hidx_w := hidx_v' w ⟨hw_Ioo.1, hw_Ioo.2.le⟩
      linarith
    have hv'_eq_vc : ∀ u ∈ Ioo u₀ 1, v' u = v_c u := by
      intro u hu
      have hu' : u ∈ Ioo u₀' 1 := by rwa [hu₀'_eq_u₀]
      have hidx₁ := hidx_v' u ⟨hu'.1, hu'.2.le⟩
      have hidx₂ := (perturbedRankMatch_mem_and_index_eq D₁ D₂ hc hu).2
      have hvw_Ioc : v' u ∈ Ioc (0 : ℝ) 1 := by
        have hm := (hv'_open u hu').1
        exact ⟨lt_of_le_of_lt hv₀'_Ico.1 hm.1, hm.2.le⟩
      have hvcu_Ioc : v_c u ∈ Ioc (0 : ℝ) 1 := by
        have hm := (perturbedRankMatch_mem_and_index_eq D₁ D₂ hc hu).1
        exact ⟨lt_of_le_of_lt (perturbedLowestRank₁_mem_Ico D₂ D₁ hc).1 hm.1, hm.2.le⟩
      exact (strictMonoOn_perturbedMatchingIndex D₂ hc).injOn hvw_Ioc hvcu_Ioc
        (hidx₁.trans hidx₂.symm)
    have hb₁'_eq_B₁ : ∀ u ∈ Ico (0 : ℝ) 1, b₁' u = B₁ u := by
      intro u hu
      rcases le_or_gt u u₀ with hle | hgt
      · dsimp only [B₁]
        rw [hb₁'_zero u ⟨hu.1, by rwa [hu₀'_eq_u₀]⟩, asymPerturbedExposure₁_of_le _ _ _ hle]
      · let Δ : ℝ → ℝ := fun w ↦ b₁' w - B₁ w
        have hΔ_cont : ContinuousOn Δ (Icc u₀ u) :=
          (hb₁'_cont.mono (fun w hw ↦ ⟨hu₀_Ico.1.trans hw.1, lt_of_le_of_lt hw.2 hu.2⟩)).sub
            ((continuousOn_asymPerturbedExposure₁ D₁ D₂ hc).mono (Icc_subset_Icc hu₀_Ico.1 hu.2.le))
        have hΔ_deriv : ∀ w ∈ Ioo u₀ u, HasDerivAt Δ 0 w := by
          intro w hw
          have hw_u₀ : w ∈ Ioo u₀ 1 := ⟨hw.1, lt_trans hw.2 hu.2⟩
          have hw_u₀' : w ∈ Ioo u₀' 1 := by rwa [hu₀'_eq_u₀]
          have hd₁ := hfoc₁ w hw_u₀'
          rw [hv'_eq_vc w hw_u₀] at hd₁
          have hd₂ := hasDerivAt_asymPerturbedExposure₁ D₁ D₂ hc hw_u₀
          refine (hd₁.sub hd₂).congr_deriv ?_
          dsimp [Q₂, v_c, Q₁]
          ring
        have hΔ_u₀ : Δ u₀ = 0 := by
          dsimp [Δ, B₁, u₀]
          rw [hb₁'_zero (perturbedLowestRank₁ Q₁ Q₂ c) ⟨hu₀_Ico.1, hu₀'_eq_u₀.symm.le⟩,
            asymPerturbedExposure₁_of_le _ _ _ le_rfl, sub_self]
        have hΔ_eq := eq_of_hasDerivAt_zero hgt.le hΔ_cont hΔ_deriv
        rw [hΔ_u₀] at hΔ_eq
        dsimp [Δ] at hΔ_eq
        linarith
    intro x hx
    rcases hx.2.lt_or_eq with hlt_max | heq_max
    · have hu_Ioo : D₁.cdfFn x ∈ Ioo (0 : ℝ) 1 := cdfFn_mem_Ioo D₁ ⟨hx.1, hlt_max⟩
      have hqx : D₁.quantileFn (D₁.cdfFn x) = x := D₁.quantileFn_cdfFn ⟨hx.1.le, hx.2⟩
      have hs₁x := ofReal_eqRankExposure_of_mem_Ioo hc hs hu_Ioo
      rw [hqx] at hs₁x
      have hb_nn := asymPerturbedExposure₁_nonneg D₁ D₂ hc hu_Ioo.2.le
      have hb_eq_x : eqRankExposure D₁ s₁ (D₁.cdfFn x) = B₁ (D₁.cdfFn x) :=
        hb₁'_eq_B₁ _ ⟨hu_Ioo.1.le, hu_Ioo.2⟩
      rw [← hs₁x, hb_eq_x,
        asymPerturbedExtendedStrategy₁_of_ge_θMin expTech D₁ D₂ c hx.1.le,
        asymPerturbedPhysicalStrategy₁, expTech_invHazardClock_of_nonneg hb_nn]
    · have hx_pos : 0 < x := D₁.θMin_nonneg.trans_lt hx.1
      have hsup_eq_x : eqSupAction D₁ s₁ = s₁ x := by
        refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (le_iSup₂ (f := fun z _ ↦ s₁ z) x hx)
        have hzx : z ≤ x := (ENNReal.ofReal_le_ofReal_iff hx_pos.le).mp (hz.2.trans_eq heq_max.symm)
        exact monotoneOn_asymEq_strategy hc hs hz hx hzx
      have htend₁ := tendsto_ofReal_eqRankExposure hc hs
      have hB₁_tend : Tendsto B₁ (𝓝[<] 1) (𝓝 (B₁ 1)) := by
        have h1 := continuousOn_asymPerturbedExposure₁ D₁ D₂ hc 1 ⟨zero_le_one, le_rfl⟩
        exact h1.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
      have htend₂ : Tendsto (fun u ↦ ENNReal.ofReal (b₁' u)) (𝓝[<] 1)
          (𝓝 (ENNReal.ofReal (B₁ 1))) := by
        refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB₁_tend).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
        dsimp only [Function.comp_apply]
        rw [hb₁'_eq_B₁ u ⟨hu.1.le, hu.2⟩]
      have hs₁_val : s₁ x = ENNReal.ofReal (B₁ 1) :=
        hsup_eq_x ▸ tendsto_nhds_unique htend₁ htend₂
      have hcdf_x : D₁.cdfFn x = 1 := D₁.cdfFn_of_θMax_le heq_max.ge
      have hb1_nn := asymPerturbedExposure₁_nonneg D₁ D₂ hc le_rfl
      rw [hs₁_val, asymPerturbedExtendedStrategy₁_of_ge_θMin expTech D₁ D₂ c hx.1.le,
        asymPerturbedPhysicalStrategy₁, hcdf_x, expTech_invHazardClock_of_nonneg hb1_nn]
  exact ⟨h_one heq, h_one (isAsymPerturbedEquilibrium_symm heq)⟩

private lemma eqOn_asymPerturbedExtendedStrategy_of_isAsymPerturbedEquilibrium
    (G : EscalationTech) (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {σ₁' σ₂' : ℝ → ℝ≥0∞} (heq : IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁' σ₂') :
    EqOn σ₁' (asymPerturbedExtendedStrategy₁ G F₁ F₂ c) F₁.posSupportInterval ∧
      EqOn σ₂' (asymPerturbedExtendedStrategy₂ G F₁ F₂ c) F₂.posSupportInterval := by
  have heq_exp : IsAsymPerturbedEquilibrium expTech F₁ F₂ c
      (G.toHazardAction ∘ σ₁') (G.toHazardAction ∘ σ₂') := by
    refine ⟨G.measurable_toHazardAction.comp heq.1, G.measurable_toHazardAction.comp heq.2.1,
      fun θ hθ b ↦ ?_, fun θ hθ b ↦ ?_⟩
    · have hbr := heq.2.2.1 θ hθ (G.fromHazardAction b)
      rwa [perturbedInterimPayoff_eq_expTech G F₂ c θ (G.fromHazardAction b),
        G.toHazardAction_fromHazardAction, perturbedInterimPayoff_eq_expTech G F₂ c θ (σ₁' θ)]
        at hbr
    · have hbr := heq.2.2.2 θ hθ (G.fromHazardAction b)
      rwa [perturbedInterimPayoff_eq_expTech G F₁ c θ (G.fromHazardAction b),
        G.toHazardAction_fromHazardAction, perturbedInterimPayoff_eq_expTech G F₁ c θ (σ₂' θ)]
        at hbr
  obtain ⟨h₁, h₂⟩ := eqOn_asymPerturbedExtendedStrategy_expTech F₁ F₂ hc heq_exp
  have recover : ∀ {D₁ D₂ : RegularValueDist} {s : ℝ → ℝ≥0∞},
      EqOn (G.toHazardAction ∘ s) (asymPerturbedExtendedStrategy₁ expTech D₁ D₂ c)
        D₁.posSupportInterval →
      EqOn s (asymPerturbedExtendedStrategy₁ G D₁ D₂ c) D₁.posSupportInterval := by
    intro D₁ D₂ s hs x hx
    have htx : G.toHazardAction (s x) = asymPerturbedExtendedStrategy₁ expTech D₁ D₂ c x := hs hx
    have hne_top : G.toHazardAction (s x) ≠ ⊤ := by
      rw [htx, asymPerturbedExtendedStrategy₁_of_ge_θMin expTech D₁ D₂ c hx.1.le]
      exact ENNReal.ofReal_ne_top
    have hlt_tMax : s x < G.tMax := by
      by_contra hge
      simp [EscalationTech.toHazardAction, hge] at hne_top
    rw [← G.fromHazardAction_toHazardAction hlt_tMax.le, htx,
      fromHazardAction_asymPerturbedExtendedStrategy₁_expTech G D₁ D₂ hc x]
  exact ⟨recover h₁, recover h₂⟩

/-- Explicit canonical characterization of the $c$-perturbed equilibrium and rank matching,
exported for direct use in `AsymLimitMatching`. -/
theorem asymPerturbedEquilibrium_canonical_props
    (F₁ F₂ : RegularValueDist) (G : EscalationTech) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let σ₁ := asymPerturbedExtendedStrategy₁ G F₁ F₂ c
    let σ₂ := asymPerturbedExtendedStrategy₂ G F₁ F₂ c
    let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
    let v₀ := perturbedLowestRank₂ Q₁ Q₂ c
    let bTop := asymPerturbedExposure₁ Q₁ Q₂ c 1
    let v_c := perturbedRankMatch Q₁ Q₂ c
    let u_c := perturbedRankMatch Q₂ Q₁ c
    let b₁ := fun u ↦ G.hazardClock (σ₁ (Q₁ u)).toReal
    let b₂ := fun v ↦ G.hazardClock (σ₂ (Q₂ v)).toReal
    IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁ σ₂ ∧
      (∀ σ₁' σ₂' : ℝ → ℝ≥0∞, IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁' σ₂' →
        EqOn σ₁' σ₁ F₁.posSupportInterval ∧ EqOn σ₂' σ₂ F₂.posSupportInterval) ∧
      (∀ x ∈ F₁.supportInterval, σ₁ x < G.tMax) ∧
      (∀ y ∈ F₂.supportInterval, σ₂ y < G.tMax) ∧
      (∀ u ∈ Ico (0 : ℝ) 1, b₁ u = asymPerturbedExposure₁ Q₁ Q₂ c u) ∧
      (∀ v ∈ Ico (0 : ℝ) 1, b₂ v = asymPerturbedExposure₂ Q₁ Q₂ c v) ∧
      u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧
      (∀ u ∈ Ioo (0 : ℝ) 1,
        (lowerPerturbedMatchingLimit Q₂ c <
          ((perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c : ℝ) : EReal) ↔
            u ∈ Ioo u₀ 1)) ∧
      ContinuousOn b₁ (Ico 0 1) ∧ ContinuousOn b₂ (Ico 0 1) ∧
      0 < bTop ∧ bTop = asymPerturbedExposure₂ Q₁ Q₂ c 1 ∧
      Tendsto b₁ (𝓝[<] 1) (𝓝 bTop) ∧ Tendsto b₂ (𝓝[<] 1) (𝓝 bTop) ∧
      (∀ u ∈ Icc 0 u₀, b₁ u = 0) ∧ (∀ v ∈ Icc 0 v₀, b₂ v = 0) ∧
      StrictMonoOn b₁ (Ico u₀ 1) ∧ StrictMonoOn b₂ (Ico v₀ 1) ∧
      ContinuousOn v_c (Icc u₀ 1) ∧ StrictMonoOn v_c (Icc u₀ 1) ∧
      MapsTo v_c (Icc u₀ 1) (Icc v₀ 1) ∧ MapsTo u_c (Icc v₀ 1) (Icc u₀ 1) ∧
      LeftInvOn u_c v_c (Icc u₀ 1) ∧ RightInvOn u_c v_c (Icc v₀ 1) ∧
      v_c u₀ = v₀ ∧ v_c 1 = 1 ∧
      (∀ u ∈ Ioo u₀ 1, ∀ v ∈ Ioo v₀ 1,
        b₁ u = b₂ v ↔
          perturbedMatchingIndex Q₂ c v =
            perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c) ∧
      (∀ u ∈ Ioo u₀ 1,
        b₁ u = b₂ (v_c u) ∧ DifferentiableAt ℝ b₁ u ∧
          deriv b₁ u = c * Q₂ (v_c u) / (1 - c * u)) ∧
      (∀ v ∈ Ioo v₀ 1,
        b₂ v = b₁ (u_c v) ∧ DifferentiableAt ℝ b₂ v ∧
          deriv b₂ v = c * Q₁ (u_c v) / (1 - c * v)) ∧
      (EqOn Q₁ Q₂ (Ioo 0 1) →
        perturbedMatchingShift Q₁ Q₂ c = 0 ∧ u₀ = 0 ∧ v₀ = 0 ∧
          EqOn v_c id (Icc 0 1) ∧ EqOn σ₁ σ₂ F₁.supportInterval) := by
  intro Q₁ Q₂ σ₁ σ₂ u₀ v₀ bTop v_c u_c b₁ b₂
  have hu₀ : u₀ ∈ Ico (0 : ℝ) 1 := perturbedLowestRank₁_mem_Ico F₁ F₂ hc
  have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := perturbedLowestRank₁_mem_Ico F₂ F₁ hc
  have hb₁_eq : ∀ u ∈ Ico (0 : ℝ) 1, b₁ u = asymPerturbedExposure₁ Q₁ Q₂ c u :=
    fun u hu ↦ hazardClock_toReal_asymPerturbedExtendedStrategy₁ G F₁ F₂ hc hu
  have hb₂_eq : ∀ v ∈ Ico (0 : ℝ) 1, b₂ v = asymPerturbedExposure₂ Q₁ Q₂ c v :=
    fun v hv ↦ hazardClock_toReal_asymPerturbedExtendedStrategy₁ G F₂ F₁ hc hv
  have hB₁_cont := continuousOn_asymPerturbedExposure₁ F₁ F₂ hc
  have hB₂_cont := continuousOn_asymPerturbedExposure₁ F₂ F₁ hc
  have hb₁_cont : ContinuousOn b₁ (Ico 0 1) :=
    (hB₁_cont.mono Ico_subset_Icc_self).congr fun u hu ↦ hb₁_eq u hu
  have hb₂_cont : ContinuousOn b₂ (Ico 0 1) :=
    (hB₂_cont.mono Ico_subset_Icc_self).congr fun v hv ↦ hb₂_eq v hv
  have hbTop_pos : 0 < bTop := asymPerturbedExposure₁_one_pos F₁ F₂ hc
  have hbTop_eq : bTop = asymPerturbedExposure₂ Q₁ Q₂ c 1 := by
    dsimp [bTop]
    rw [asymPerturbedExposure₁_eq_comp_perturbedRankMatch F₁ F₂ hc ⟨hu₀.2.le, le_rfl⟩]
    dsimp only [Q₁, Q₂]
    rw [perturbedRankMatch_one F₁ F₂ hc]
  have hb₁_tend : Tendsto b₁ (𝓝[<] 1) (𝓝 bTop) := by
    have hB_tend : Tendsto (asymPerturbedExposure₁ Q₁ Q₂ c) (𝓝[<] 1) (𝓝 bTop) :=
      (hB₁_cont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    refine hB_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (hb₁_eq u ⟨hu.1.le, hu.2⟩).symm
  have hb₂_tend : Tendsto b₂ (𝓝[<] 1) (𝓝 bTop) := by
    rw [hbTop_eq]
    have hB_tend : Tendsto (asymPerturbedExposure₂ Q₁ Q₂ c) (𝓝[<] 1)
        (𝓝 (asymPerturbedExposure₂ Q₁ Q₂ c 1)) :=
      (hB₂_cont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    refine hB_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
    exact (hb₂_eq v ⟨hv.1.le, hv.2⟩).symm
  have hb₁_zero : ∀ u ∈ Icc 0 u₀, b₁ u = 0 := fun u hu ↦ by
    rw [hb₁_eq u ⟨hu.1, lt_of_le_of_lt hu.2 hu₀.2⟩, asymPerturbedExposure₁_of_le _ _ _ hu.2]
  have hb₂_zero : ∀ v ∈ Icc 0 v₀, b₂ v = 0 := fun v hv ↦ by
    rw [hb₂_eq v ⟨hv.1, lt_of_le_of_lt hv.2 hv₀.2⟩]
    exact asymPerturbedExposure₁_of_le Q₂ Q₁ c hv.2
  have hb₁_strict : StrictMonoOn b₁ (Ico u₀ 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    rw [hb₁_eq u₁ ⟨hu₀.1.trans hu₁.1, hu₁.2⟩, hb₁_eq u₂ ⟨hu₀.1.trans hu₂.1, hu₂.2⟩]
    exact strictMonoOn_asymPerturbedExposure₁ F₁ F₂ hc
      ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩ hlt
  have hb₂_strict : StrictMonoOn b₂ (Ico v₀ 1) := by
    intro v₁ hv₁ v₂ hv₂ hlt
    rw [hb₂_eq v₁ ⟨hv₀.1.trans hv₁.1, hv₁.2⟩, hb₂_eq v₂ ⟨hv₀.1.trans hv₂.1, hv₂.2⟩]
    exact strictMonoOn_asymPerturbedExposure₁ F₂ F₁ hc
      ⟨hv₁.1, hv₁.2.le⟩ ⟨hv₂.1, hv₂.2.le⟩ hlt
  have hmatch_iff : ∀ u ∈ Ioo u₀ 1, ∀ v ∈ Ioo v₀ 1,
      b₁ u = b₂ v ↔
        perturbedMatchingIndex Q₂ c v =
          perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c := by
    intro u hu v hv
    obtain ⟨hvcu_Ioo, hidx_vc⟩ := perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hu
    have hb_match : b₁ u = b₂ (v_c u) := by
      rw [hb₁_eq u ⟨hu₀.1.trans hu.1.le, hu.2⟩,
        hb₂_eq (v_c u) ⟨hv₀.1.trans hvcu_Ioo.1.le, hvcu_Ioo.2⟩]
      exact asymPerturbedExposure₁_eq_comp_perturbedRankMatch F₁ F₂ hc ⟨hu.1.le, hu.2.le⟩
    rw [hb_match, ← hidx_vc]
    have hvcu_01 : v_c u ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hvcu_Ioo.1, hvcu_Ioo.2.le⟩
    have hv_01 : v ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv.1, hv.2.le⟩
    exact ⟨fun heq_b ↦ congrArg (perturbedMatchingIndex Q₂ c)
        (hb₂_strict.injOn ⟨hvcu_Ioo.1.le, hvcu_Ioo.2⟩ ⟨hv.1.le, hv.2⟩ heq_b).symm,
      fun heq_idx ↦ congrArg b₂
        ((strictMonoOn_perturbedMatchingIndex F₂ hc).injOn hv_01 hvcu_01 heq_idx).symm⟩
  have hfoc_b₁ : ∀ u ∈ Ioo u₀ 1,
      b₁ u = b₂ (v_c u) ∧ DifferentiableAt ℝ b₁ u ∧
        deriv b₁ u = c * Q₂ (v_c u) / (1 - c * u) := by
    intro u hu
    have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
    have hvcu_Ioo := (perturbedRankMatch_mem_and_index_eq F₁ F₂ hc hu).1
    have hb_eq_vc : b₁ u = b₂ (v_c u) := by
      rw [hb₁_eq u ⟨hu_01.1.le, hu_01.2⟩,
        hb₂_eq (v_c u) ⟨hv₀.1.trans hvcu_Ioo.1.le, hvcu_Ioo.2⟩]
      exact asymPerturbedExposure₁_eq_comp_perturbedRankMatch F₁ F₂ hc ⟨hu.1.le, hu.2.le⟩
    have hd_B₁ := hasDerivAt_asymPerturbedExposure₁ F₁ F₂ hc hu
    have hd_b₁ : HasDerivAt b₁ (c * Q₂ (v_c u) / (1 - c * u)) u := by
      refine hd_B₁.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu_01.1 hu_01.2] with w hw
      exact hb₁_eq w ⟨hw.1.le, hw.2⟩
    exact ⟨hb_eq_vc, hd_b₁.differentiableAt, hd_b₁.deriv⟩
  have hfoc_b₂ : ∀ v ∈ Ioo v₀ 1,
      b₂ v = b₁ (u_c v) ∧ DifferentiableAt ℝ b₂ v ∧
        deriv b₂ v = c * Q₁ (u_c v) / (1 - c * v) := by
    intro v hv
    have hv_01 : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv.1, hv.2⟩
    have hucv_Ioo := (perturbedRankMatch_mem_and_index_eq F₂ F₁ hc hv).1
    have hb_eq_uc : b₂ v = b₁ (u_c v) := by
      rw [hb₂_eq v ⟨hv_01.1.le, hv_01.2⟩,
        hb₁_eq (u_c v) ⟨hu₀.1.trans hucv_Ioo.1.le, hucv_Ioo.2⟩]
      exact asymPerturbedExposure₁_eq_comp_perturbedRankMatch F₂ F₁ hc ⟨hv.1.le, hv.2.le⟩
    have hd_B₂ := hasDerivAt_asymPerturbedExposure₁ F₂ F₁ hc hv
    have hd_b₂ : HasDerivAt b₂ (c * Q₁ (u_c v) / (1 - c * v)) v := by
      refine hd_B₂.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hv_01.1 hv_01.2] with w hw
      exact hb₂_eq w ⟨hw.1.le, hw.2⟩
    exact ⟨hb_eq_uc, hd_b₂.differentiableAt, hd_b₂.deriv⟩
  exact ⟨isAsymPerturbedEquilibrium_canonical G F₁ F₂ hc,
    fun σ₁' σ₂' h ↦ eqOn_asymPerturbedExtendedStrategy_of_isAsymPerturbedEquilibrium G F₁ F₂ hc h,
    fun x _ ↦ asymPerturbedExtendedStrategy₁_lt_tMax G F₁ F₂ hc x,
    fun y _ ↦ asymPerturbedExtendedStrategy₁_lt_tMax G F₂ F₁ hc y,
    hb₁_eq, hb₂_eq, hu₀, hv₀, perturbedLowestRank_mul_eq_zero F₁ F₂ hc,
    fun u hu ↦ lowerPerturbedMatchingLimit_lt_iff_mem_Ioo F₁ F₂ hc hu,
    hb₁_cont, hb₂_cont, hbTop_pos, hbTop_eq, hb₁_tend, hb₂_tend, hb₁_zero, hb₂_zero,
    hb₁_strict, hb₂_strict,
    continuousOn_perturbedRankMatch F₁ F₂ hc, strictMonoOn_perturbedRankMatch F₁ F₂ hc,
    mapsTo_perturbedRankMatch F₁ F₂ hc, mapsTo_perturbedRankMatch F₂ F₁ hc,
    leftInvOn_perturbedRankMatch F₁ F₂ hc, leftInvOn_perturbedRankMatch F₂ F₁ hc,
    perturbedRankMatch_u₀ Q₁ Q₂ c, perturbedRankMatch_one F₁ F₂ hc,
    hmatch_iff, hfoc_b₁, hfoc_b₂,
    symmetric_clause_props F₁ F₂ G hc⟩

/-- **Lemma OA.2** (`\ref{wild-type-uniqueness}`, Characterization of the perturbed equilibrium,
`online.tex`, Online Appendix OA). -/
theorem lemmaWildTypeUniqueness (F₁ F₂ : RegularValueDist) (G : EscalationTech) (c : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    ∃ (σ₁ σ₂ : ℝ → ℝ≥0∞) (u₀ v₀ bTop : ℝ) (v_c u_c : ℝ → ℝ),
      IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁ σ₂ ∧
        (∀ σ₁' σ₂' : ℝ → ℝ≥0∞, IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁' σ₂' →
          EqOn σ₁' σ₁ F₁.posSupportInterval ∧ EqOn σ₂' σ₂ F₂.posSupportInterval) ∧
        (∀ x ∈ F₁.supportInterval, σ₁ x < G.tMax) ∧
        (∀ y ∈ F₂.supportInterval, σ₂ y < G.tMax) ∧
        u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧ 0 < bTop ∧
        (let b₁ := fun u ↦ G.hazardClock (σ₁ (Q₁ u)).toReal
         let b₂ := fun v ↦ G.hazardClock (σ₂ (Q₂ v)).toReal
         ContinuousOn b₁ (Ico 0 1) ∧ ContinuousOn b₂ (Ico 0 1) ∧
           Tendsto b₁ (𝓝[<] 1) (𝓝 bTop) ∧ Tendsto b₂ (𝓝[<] 1) (𝓝 bTop) ∧
           (∀ u ∈ Icc 0 u₀, b₁ u = 0) ∧ (∀ v ∈ Icc 0 v₀, b₂ v = 0) ∧
           StrictMonoOn b₁ (Ico u₀ 1) ∧ StrictMonoOn b₂ (Ico v₀ 1) ∧
           ContinuousOn v_c (Icc u₀ 1) ∧ StrictMonoOn v_c (Icc u₀ 1) ∧
           MapsTo v_c (Icc u₀ 1) (Icc v₀ 1) ∧ MapsTo u_c (Icc v₀ 1) (Icc u₀ 1) ∧
           LeftInvOn u_c v_c (Icc u₀ 1) ∧ RightInvOn u_c v_c (Icc v₀ 1) ∧
           v_c u₀ = v₀ ∧ v_c 1 = 1 ∧
           (∀ u ∈ Ioo u₀ 1, ∀ v ∈ Ioo v₀ 1,
             b₁ u = b₂ v ↔
               perturbedMatchingIndex Q₂ c v =
                 perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c) ∧
           (∀ u ∈ Ioo u₀ 1,
             b₁ u = b₂ (v_c u) ∧ DifferentiableAt ℝ b₁ u ∧
               deriv b₁ u = c * Q₂ (v_c u) / (1 - c * u)) ∧
           (∀ v ∈ Ioo v₀ 1,
             b₂ v = b₁ (u_c v) ∧ DifferentiableAt ℝ b₂ v ∧
               deriv b₂ v = c * Q₁ (u_c v) / (1 - c * v))) ∧
        (EqOn Q₁ Q₂ (Ioo 0 1) →
          perturbedMatchingShift Q₁ Q₂ c = 0 ∧ u₀ = 0 ∧ v₀ = 0 ∧
            EqOn v_c id (Icc 0 1) ∧ EqOn σ₁ σ₂ F₁.supportInterval) := by
  obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, _, h11, h12, h13, _, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ :=
    asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
  exact ⟨asymPerturbedExtendedStrategy₁ G F₁ F₂ c, asymPerturbedExtendedStrategy₂ G F₁ F₂ c,
    perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c,
    perturbedLowestRank₂ F₁.quantileFn F₂.quantileFn c,
    asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c 1,
    perturbedRankMatch F₁.quantileFn F₂.quantileFn c,
    perturbedRankMatch F₂.quantileFn F₁.quantileFn c,
    h1, h2, h3, h4, h7, h8, h9, h13,
    ⟨h11, h12, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
      h29, h30, h31⟩,
    h32⟩

end

end Escalation
