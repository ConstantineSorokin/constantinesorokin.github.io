/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.AsymPerturbedUniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Selected Rank Matching and Strategies in the Wild-Type Limit

Proves Appendix A **Lemma 3 (`\ref{limit-matching}`)** (`main.tex`) and Online Appendix OA
**Lemma OA.2 (`\ref{lem:tail-criterion}`)** (`online.tex`) for general supports
($0 \le \underline\theta_i < \bar\theta_i \le \infty$ and $0 < \bar T \le \infty$) and exports clean
properties of the admissible unperturbed family $E_k$ (`admissibleShift_props`) for downstream
disaster-probability and global-peace arguments (`AsymPeaceFormula`, `GlobalPeace`).
-/

namespace Escalation

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### 1. Quantile, Matching-Index, and Admissible-Shift Foundations -/

private lemma quantileFn_pos_of_mem_Ioo (F : RegularValueDist) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    0 < F.quantileFn w :=
  F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hw).1

private lemma quantileFn_nonneg_of_mem_Ico (F : RegularValueDist) {w : ℝ}
    (hw : w ∈ Ico (0 : ℝ) 1) :
    0 ≤ F.quantileFn w :=
  F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport hw).1

private lemma continuousOn_matchingIntegrand (F : RegularValueDist) :
    ContinuousOn (fun s ↦ 1 / (F.quantileFn s * (1 - s))) (Ioo (0 : ℝ) 1) := by
  refine continuousOn_const.div
    ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
      (continuousOn_const.sub continuousOn_id)) ?_
  intro s hs
  exact (mul_pos (quantileFn_pos_of_mem_Ioo F hs) (sub_pos.mpr hs.2)).ne'

private lemma intervalIntegrable_matchingIntegrand (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ 1 / (F.quantileFn s * (1 - s))) volume a b :=
  ((continuousOn_matchingIntegrand F).mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable

private lemma hasDerivAt_matchingIndex (F : RegularValueDist) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (matchingIndex F.quantileFn) (1 / (F.quantileFn w * (1 - w))) w := by
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint := intervalIntegrable_matchingIntegrand F h12 hw
  have hcont := continuousOn_matchingIntegrand F
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo w hw)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hw))

private lemma continuousOn_matchingIndex (F : RegularValueDist) :
    ContinuousOn (matchingIndex F.quantileFn) (Ioo (0 : ℝ) 1) :=
  fun _ hw ↦ (hasDerivAt_matchingIndex F hw).continuousAt.continuousWithinAt

private lemma strictMonoOn_matchingIndex (F : RegularValueDist) :
    StrictMonoOn (matchingIndex F.quantileFn) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := intervalIntegrable_matchingIntegrand F h12 hu
  have h2 := intervalIntegrable_matchingIntegrand F hu hv
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hpos : 0 < ∫ s in u..v, 1 / (F.quantileFn s * (1 - s)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ one_div_pos.mpr
        (mul_pos (quantileFn_pos_of_mem_Ioo F ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩)
          (sub_pos.mpr (hs.2.trans hv.2))))
      huv
  change matchingIndex F.quantileFn u < matchingIndex F.quantileFn v
  unfold matchingIndex
  linarith

private lemma lowerMatchingLimit_nonpos (Q : ℝ → ℝ) : lowerMatchingLimit Q ≤ 0 := by
  unfold lowerMatchingLimit
  rw [← show -(0 : EReal) = 0 from by simp, EReal.neg_le_neg_iff]
  exact EReal.coe_ennreal_nonneg _

private lemma upperMatchingLimit_nonneg (Q : ℝ → ℝ) : 0 ≤ upperMatchingLimit Q :=
  EReal.coe_ennreal_nonneg _

private lemma upperMatchingLimit_pos (F : RegularValueDist) :
    0 < upperMatchingLimit F.quantileFn := by
  let Q := F.quantileFn
  let f : ℝ → ℝ := fun s ↦ 1 / (Q s * (1 - s))
  have hq34_pos : 0 < Q (3 / 4) := quantileFn_pos_of_mem_Ioo F ⟨by norm_num, by norm_num⟩
  have hpos_sub : 0 < ∫⁻ s in Ioo (1 / 2 : ℝ) (3 / 4), ENNReal.ofReal (f s) := by
    have hge : ∀ s ∈ Ioo (1 / 2 : ℝ) (3 / 4),
        ENNReal.ofReal (2 / Q (3 / 4)) ≤ ENNReal.ofReal (f s) := by
      intro s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hqs_pos : 0 < Q s := quantileFn_pos_of_mem_Ioo F hs_Ioo
      have hqs_le : Q s ≤ Q (3 / 4) :=
        F.strictMonoOn_quantileFn.monotoneOn ⟨hs_Ioo.1.le, hs_Ioo.2⟩ ⟨by norm_num, by norm_num⟩
          hs.2.le
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
      have h1s_le : 1 - s ≤ 1 / 2 := by linarith [hs.1]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 2 / Q (3 / 4) = 1 / (Q (3 / 4) * (1 / 2)) := by ring
        _ ≤ 1 / (Q s * (1 - s)) :=
          one_div_le_one_div_of_le (mul_pos hqs_pos h1s_pos)
            (mul_le_mul hqs_le h1s_le h1s_pos.le hq34_pos.le)
    calc (0 : ℝ≥0∞)
      _ < ENNReal.ofReal (2 / Q (3 / 4)) * volume (Ioo (1 / 2 : ℝ) (3 / 4)) := by
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos zero_lt_two hq34_pos)).ne' ?_
        rw [Real.volume_Ioo]
        norm_num
      _ = ∫⁻ _ in Ioo (1 / 2 : ℝ) (3 / 4), ENNReal.ofReal (2 / Q (3 / 4)) := by simp
      _ ≤ ∫⁻ s in Ioo (1 / 2 : ℝ) (3 / 4), ENNReal.ofReal (f s) :=
        setLIntegral_mono' measurableSet_Ioo hge
  have hpos : 0 < ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (f s) :=
    lt_of_lt_of_le hpos_sub (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num)))
  exact EReal.coe_ennreal_pos.mpr hpos

private lemma tendsto_matchingIndex_nhdsGT_zero (F : RegularValueDist) :
    Tendsto (fun w ↦ (matchingIndex F.quantileFn w : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (lowerMatchingLimit F.quantileFn)) := by
  let f : ℝ → ℝ := fun s ↦ 1 / (F.quantileFn s * (1 - s))
  have ha : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) :=
    tendsto_const_nhds
  have hcov : AECover (volume.restrict (Ioo (0 : ℝ) (1 / 2))) (𝓝[>] (0 : ℝ))
      (fun w ↦ Ioo w (1 / 2)) :=
    aecover_Ioo_of_Ioo ha hb
  have hfm : AEMeasurable (fun s ↦ ENNReal.ofReal (f s))
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((continuousOn_matchingIntegrand F).mono
        (Ioo_subset_Ioo_right (by norm_num))).aemeasurable measurableSet_Ioo)
  have hlin := hcov.lintegral_tendsto_of_countably_generated hfm
  have hlim : Tendsto
      (fun w ↦ -((∫⁻ s in Ioo w (1 / 2), ENNReal.ofReal (f s)
        ∂volume.restrict (Ioo (0 : ℝ) (1 / 2))) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (lowerMatchingLimit F.quantileFn)) :=
    ((continuous_neg (G := EReal)).comp continuous_coe_ennreal_ereal).continuousAt.tendsto.comp
      hlin
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
  have hsub : Ioo w (1 / 2) ⊆ Ioo (0 : ℝ) (1 / 2) := Ioo_subset_Ioo_left hw.1.le
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
  have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (by norm_num)⟩
  have h12_Ioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint_iv := intervalIntegrable_matchingIntegrand F hw_Ioo h12_Ioo
  have hint : IntegrableOn f (Ioo w (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.2.le).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo w (1 / 2))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (one_div_pos.mpr
      (mul_pos (quantileFn_pos_of_mem_Ioo F ⟨hw.1.trans hs.1, hs.2.trans (by norm_num)⟩)
        (sub_pos.mpr (hs.2.trans (by norm_num : (1 / 2 : ℝ) < 1))))).le
  have hint_nonneg : 0 ≤ ∫ s in Ioo w (1 / 2), f s := setIntegral_nonneg_of_ae_restrict hnn
  have heq_int : ∫ s in Ioo w (1 / 2), f s = -matchingIndex F.quantileFn w := by
    rw [matchingIndex, intervalIntegral.integral_symm, neg_neg,
      intervalIntegral.integral_of_le hw.2.le, integral_Ioc_eq_integral_Ioo]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, EReal.coe_ennreal_ofReal,
    max_eq_left hint_nonneg, heq_int, EReal.coe_neg, neg_neg]

private lemma tendsto_matchingIndex_nhdsLT_one (F : RegularValueDist) :
    Tendsto (fun w ↦ (matchingIndex F.quantileFn w : EReal)) (𝓝[<] (1 : ℝ))
      (𝓝 (upperMatchingLimit F.quantileFn)) := by
  let f : ℝ → ℝ := fun s ↦ 1 / (F.quantileFn s * (1 - s))
  have ha : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2)) :=
    tendsto_const_nhds
  have hb : Tendsto (id : ℝ → ℝ) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcov : AECover (volume.restrict (Ioo (1 / 2 : ℝ) 1)) (𝓝[<] (1 : ℝ))
      (fun w ↦ Ioo (1 / 2) w) :=
    aecover_Ioo_of_Ioo ha hb
  have hfm : AEMeasurable (fun s ↦ ENNReal.ofReal (f s))
      (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((continuousOn_matchingIntegrand F).mono
        (Ioo_subset_Ioo_left (by norm_num))).aemeasurable measurableSet_Ioo)
  have hlin := hcov.lintegral_tendsto_of_countably_generated hfm
  have hlim : Tendsto
      (fun w ↦ ((∫⁻ s in Ioo (1 / 2) w, ENNReal.ofReal (f s)
        ∂volume.restrict (Ioo (1 / 2 : ℝ) 1)) : EReal))
      (𝓝[<] (1 : ℝ)) (𝓝 (upperMatchingLimit F.quantileFn)) :=
    continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hlin
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with w hw
  have hsub : Ioo (1 / 2) w ⊆ Ioo (1 / 2 : ℝ) 1 := Ioo_subset_Ioo_right hw.2.le
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
  have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw.1], hw.2⟩
  have h12_Ioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint_iv := intervalIntegrable_matchingIntegrand F h12_Ioo hw_Ioo
  have hint : IntegrableOn f (Ioo (1 / 2) w) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1.le).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2) w)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (one_div_pos.mpr
      (mul_pos (quantileFn_pos_of_mem_Ioo F ⟨by linarith [hs.1], hs.2.trans hw.2⟩)
        (sub_pos.mpr (hs.2.trans hw.2)))).le
  have hint_nonneg : 0 ≤ ∫ s in Ioo (1 / 2) w, f s := setIntegral_nonneg_of_ae_restrict hnn
  have heq_int : ∫ s in Ioo (1 / 2) w, f s = matchingIndex F.quantileFn w := by
    rw [matchingIndex, intervalIntegral.integral_of_le hw.1.le, integral_Ioc_eq_integral_Ioo]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, EReal.coe_ennreal_ofReal,
    max_eq_left hint_nonneg, heq_int]

private lemma lowerMatchingLimit_lt_matchingIndex (F : RegularValueDist) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    lowerMatchingLimit F.quantileFn < (matchingIndex F.quantileFn w : EReal) := by
  let w' := w / 2
  have hw' : w' ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [w']; linarith [hw.1], by dsimp [w']; linarith [hw.2]⟩
  have hw'_lt : w' < w := by dsimp [w']; linarith [hw.1]
  have hle : lowerMatchingLimit F.quantileFn ≤ (matchingIndex F.quantileFn w' : EReal) := by
    refine le_of_tendsto (tendsto_matchingIndex_nhdsGT_zero F) ?_
    filter_upwards [Ioo_mem_nhdsGT hw'.1] with z hz
    have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.trans hw'.2⟩
    exact EReal.coe_le_coe_iff.mpr (strictMonoOn_matchingIndex F hz_Ioo hw' hz.2).le
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (strictMonoOn_matchingIndex F hw' hw hw'_lt))

private lemma matchingIndex_lt_upperMatchingLimit (F : RegularValueDist) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    (matchingIndex F.quantileFn w : EReal) < upperMatchingLimit F.quantileFn := by
  let w' := (max (1 / 2 : ℝ) w + 1) / 2
  have hw' : w' ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [w']; linarith [le_max_left (1 / 2) w],
     by dsimp [w']; linarith [hw.2, max_lt (by norm_num : (1 / 2 : ℝ) < 1) hw.2]⟩
  have hw_lt : w < w' := by
    dsimp [w']; linarith [hw.2, le_max_right (1 / 2) w]
  have hle : (matchingIndex F.quantileFn w' : EReal) ≤ upperMatchingLimit F.quantileFn := by
    refine ge_of_tendsto (tendsto_matchingIndex_nhdsLT_one F) ?_
    filter_upwards [Ioo_mem_nhdsLT hw'.2] with z hz
    have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨hw'.1.trans hz.1, hz.2⟩
    exact EReal.coe_le_coe_iff.mpr (strictMonoOn_matchingIndex F hw' hz_Ioo hz.1).le
  exact (EReal.coe_lt_coe_iff.mpr (strictMonoOn_matchingIndex F hw hw' hw_lt)).trans_le hle

private lemma exists_real_between_ereal_and_coe {a : EReal} {r : ℝ} (hlt : a < (r : EReal)) :
    ∃ r' : ℝ, r' < r ∧ a < (r' : EReal) := by
  by_cases ha_bot : a = ⊥
  · subst ha_bot
    exact ⟨r - 1, sub_one_lt r, EReal.bot_lt_coe _⟩
  · have ha_top : a ≠ ⊤ := (hlt.trans (EReal.coe_lt_top r)).ne
    lift a to ℝ using ⟨ha_top, ha_bot⟩
    have har : a < r := EReal.coe_lt_coe_iff.mp hlt
    exact ⟨(a + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma exists_real_between_coe_and_ereal {r : ℝ} {b : EReal} (hlt : (r : EReal) < b) :
    ∃ r' : ℝ, r < r' ∧ (r' : EReal) < b := by
  by_cases hb_top : b = ⊤
  · subst hb_top
    exact ⟨r + 1, lt_add_one r, EReal.coe_lt_top _⟩
  · have hb_bot : b ≠ ⊥ := ((EReal.bot_lt_coe r).trans hlt).ne'
    lift b to ℝ using ⟨hb_top, hb_bot⟩
    have hrb : r < b := EReal.coe_lt_coe_iff.mp hlt
    exact ⟨(r + b) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma tendsto_of_tendsto_ereal_coe {α : Type*} {l : Filter α} {f : α → ℝ} {y : ℝ}
    (h : Tendsto (fun x ↦ (f x : EReal)) l (𝓝 (y : EReal))) :
    Tendsto f l (𝓝 y) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [h (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr ha))] with x hx
    exact EReal.coe_lt_coe_iff.mp hx
  · filter_upwards [h (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hb))] with x hx
    exact EReal.coe_lt_coe_iff.mp hx

/-- Admissibility of a finite shift $k$ is symmetric under swapping parties and negating $k$. -/
theorem IsAdmissibleShift.symm {Q₁ Q₂ : ℝ → ℝ} {k : ℝ} (hk : IsAdmissibleShift Q₁ Q₂ k) :
    IsAdmissibleShift Q₂ Q₁ (-k) := by
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2, heq⟩
  · exact Or.inl ⟨h2, h1⟩
  · refine Or.inr ⟨h2, h1, ?_⟩
    have h1_bot : upperMatchingLimit Q₁ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (upperMatchingLimit_nonneg Q₁)).ne'
    have h2_bot : upperMatchingLimit Q₂ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (upperMatchingLimit_nonneg Q₂)).ne'
    lift upperMatchingLimit Q₁ to ℝ using ⟨h1.ne, h1_bot⟩ with L₁
    lift upperMatchingLimit Q₂ to ℝ using ⟨h2.ne, h2_bot⟩ with L₂
    rw [← EReal.coe_add] at heq
    have hL : L₂ = L₁ + k := EReal.coe_eq_coe_iff.mp heq
    rw [← EReal.coe_add]
    exact EReal.coe_eq_coe_iff.mpr (by linarith)

/-- Shift $0$ is admissible whenever $Q_1 = Q_2$ on $(0, 1)$. -/
theorem isAdmissibleShift_zero_of_eqOn {Q₁ Q₂ : ℝ → ℝ} (hEq : EqOn Q₁ Q₂ (Ioo (0 : ℝ) 1)) :
    IsAdmissibleShift Q₁ Q₂ 0 := by
  have hlim_eq : upperMatchingLimit Q₁ = upperMatchingLimit Q₂ := by
    unfold upperMatchingLimit
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hEq ⟨by linarith [hs.1], hs.2⟩]
  by_cases htop : upperMatchingLimit Q₁ = ⊤
  · exact Or.inl ⟨htop, hlim_eq ▸ htop⟩
  · have hlt : upperMatchingLimit Q₁ < ⊤ := lt_top_iff_ne_top.mpr htop
    refine Or.inr ⟨hlt, hlim_eq ▸ hlt, ?_⟩
    rw [hlim_eq, EReal.coe_zero, add_zero]

private lemma matchingIndex_add_lt_upperMatchingLimit (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ((matchingIndex F₁.quantileFn u + k : ℝ) : EReal) < upperMatchingLimit F₂.quantileFn := by
  rcases hk with ⟨_, h2⟩ | ⟨h1, _, heq⟩
  · rw [h2]; exact EReal.coe_lt_top _
  · have h1_bot : upperMatchingLimit F₁.quantileFn ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (upperMatchingLimit_nonneg _)).ne'
    have hlt1 := matchingIndex_lt_upperMatchingLimit F₁ hu
    lift upperMatchingLimit F₁.quantileFn to ℝ using ⟨h1.ne, h1_bot⟩ with L₁
    have hlt_real : matchingIndex F₁.quantileFn u < L₁ := EReal.coe_lt_coe_iff.mp hlt1
    rw [heq, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma tendsto_matchingIndex_add_nhdsLT_one (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    Tendsto (fun u ↦ ((matchingIndex F₁.quantileFn u + k : ℝ) : EReal)) (𝓝[<] (1 : ℝ))
      (𝓝 (upperMatchingLimit F₂.quantileFn)) := by
  have hlim1 := tendsto_matchingIndex_nhdsLT_one F₁
  rcases hk with ⟨h1, h2⟩ | ⟨h1, _, heq⟩
  · rw [h1] at hlim1
    rw [h2, EReal.tendsto_nhds_top_iff_real]
    intro x
    have hev := (EReal.tendsto_nhds_top_iff_real.mp hlim1) (x - k)
    filter_upwards [hev] with u hu
    have hu' : x - k < matchingIndex F₁.quantileFn u := EReal.coe_lt_coe_iff.mp hu
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · have h1_bot : upperMatchingLimit F₁.quantileFn ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (upperMatchingLimit_nonneg _)).ne'
    lift upperMatchingLimit F₁.quantileFn to ℝ using ⟨h1.ne, h1_bot⟩ with L₁
    have hreal : Tendsto (matchingIndex F₁.quantileFn) (𝓝[<] (1 : ℝ)) (𝓝 L₁) :=
      tendsto_of_tendsto_ereal_coe hlim1
    rw [heq, ← EReal.coe_add]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp (hreal.add tendsto_const_nhds)

private lemma shiftedLowestRank₁_mem_and_iff (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    u₀ ∈ Ico (0 : ℝ) 1 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1,
        (lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + k : ℝ) : EReal) ↔ u ∈ Ioo u₀ 1) := by
  intro Q₁ Q₂ u₀
  let E := {u ∈ Ioo (0 : ℝ) 1 | lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + k : ℝ) : EReal)}
  let S := insert (1 : ℝ) E
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun x hx ↦ ?_⟩
    rcases hx with rfl | hxE
    · exact zero_le_one
    · exact hxE.1.1.le
  have hE_ne : E.Nonempty := by
    have hpos2 : (0 : EReal) < upperMatchingLimit Q₂ := upperMatchingLimit_pos F₂
    have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ),
        (0 : EReal) < ((matchingIndex Q₁ u + k : ℝ) : EReal) :=
      (tendsto_matchingIndex_add_nhdsLT_one F₁ F₂ hk) (Ioi_mem_nhds hpos2)
    obtain ⟨u₁, hu₁_gt, hu₁_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    exact ⟨u₁, hu₁_Ioo, (lowerMatchingLimit_nonpos Q₂).trans_lt hu₁_gt⟩
  obtain ⟨u_wit, hu_wit⟩ := hE_ne
  have hu₀_ge0 : 0 ≤ u₀ := by
    refine le_csInf (insert_nonempty 1 E) fun x hx ↦ ?_
    rcases hx with rfl | hxE
    · exact zero_le_one
    · exact hxE.1.1.le
  have hu₀_lt1 : u₀ < 1 :=
    (csInf_le hS_bdd (Or.inr hu_wit)).trans_lt hu_wit.1.2
  refine ⟨⟨hu₀_ge0, hu₀_lt1⟩, fun u hu ↦ ⟨fun huE ↦ ⟨?_, hu.2⟩, fun ⟨hu_gt, _⟩ ↦ ?_⟩⟩
  · have hle : u₀ ≤ u := csInf_le hS_bdd (Or.inr ⟨hu, huE⟩)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨r', hr'_lt, hr'_gt⟩ := exists_real_between_ereal_and_coe huE
    have hcont : ContinuousAt (fun z ↦ matchingIndex Q₁ z + k) u :=
      ((continuousOn_matchingIndex F₁).continuousAt (isOpen_Ioo.mem_nhds hu)).add continuousAt_const
    have hev : {z : ℝ | r' < matchingIndex Q₁ z + k} ∈ 𝓝 u := hcont (Ioi_mem_nhds hr'_lt)
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
    let u' := (max 0 a + u) / 2
    have hu'_Ioo : u' ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [u']; linarith [hu.1, le_max_left 0 a],
       by dsimp [u']; linarith [hu.2, hab.1, max_lt hu.1 hab.1]⟩
    have hu'_ab : u' ∈ Ioo a b :=
      ⟨by dsimp [u']; linarith [hab.1, le_max_right 0 a],
       by dsimp [u']; linarith [hab.1, hab.2, max_lt hu.1 hab.1]⟩
    have hu'_lt_u : u' < u := by dsimp [u']; linarith [hab.1, max_lt hu.1 hab.1]
    have hu'_E : u' ∈ E := ⟨hu'_Ioo, hr'_gt.trans (EReal.coe_lt_coe_iff.mpr (hsub hu'_ab))⟩
    have hu₀_le_u' : u₀ ≤ u' := csInf_le hS_bdd (Or.inr hu'_E)
    linarith
  · obtain ⟨x, hxS, hxu⟩ := exists_lt_of_csInf_lt (insert_nonempty 1 E) hu_gt
    rcases hxS with rfl | hxE
    · linarith [hu.2]
    · refine hxE.2.trans (EReal.coe_lt_coe_iff.mpr ?_)
      dsimp only [Q₁]
      linarith [strictMonoOn_matchingIndex F₁ hxE.1 hu hxu]

private lemma lowerMatchingLimit_eq_of_shiftedLowestRank₁_pos (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    (hpos : 0 < shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) :
    lowerMatchingLimit F₂.quantileFn =
      ((matchingIndex F₁.quantileFn (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) + k : ℝ) :
        EReal) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  obtain ⟨hu₀_Ico, hiff⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  have hu₀_Ioo : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hpos, hu₀_Ico.2⟩
  have hnlt : ¬ lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u₀ + k : ℝ) : EReal) := by
    rw [hiff u₀ hu₀_Ioo]
    exact fun h ↦ lt_irrefl u₀ h.1
  have hge : ((matchingIndex Q₁ u₀ + k : ℝ) : EReal) ≤ lowerMatchingLimit Q₂ := not_lt.mp hnlt
  have hle : lowerMatchingLimit Q₂ ≤ ((matchingIndex Q₁ u₀ + k : ℝ) : EReal) := by
    have hcont : ContinuousAt (fun u ↦ ((matchingIndex Q₁ u + k : ℝ) : EReal)) u₀ :=
      continuous_coe_real_ereal.continuousAt.comp
        (((continuousOn_matchingIndex F₁).continuousAt (isOpen_Ioo.mem_nhds hu₀_Ioo)).add
          continuousAt_const)
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi u₀))) ?_
    filter_upwards [Ioo_mem_nhdsGT hu₀_Ico.2] with u hu
    exact ((hiff u ⟨hpos.trans hu.1, hu.2⟩).mpr hu).le
  exact le_antisymm hle hge

private lemma shiftedLowestRank_mul_eq_zero (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k *
      shiftedLowestRank₂ F₁.quantileFn F₂.quantileFn k = 0 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
  obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  change u₀ * v₀ = 0
  by_contra hne
  rcases mul_ne_zero_iff.mp hne with ⟨hu₀_ne, hv₀_ne⟩
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_Ico.1 (Ne.symm hu₀_ne)
  have hv₀_pos : 0 < v₀ := lt_of_le_of_ne hv₀_Ico.1 (Ne.symm hv₀_ne)
  have h1 := lowerMatchingLimit_eq_of_shiftedLowestRank₁_pos F₁ F₂ hk hu₀_pos
  have h2 := lowerMatchingLimit_eq_of_shiftedLowestRank₁_pos F₂ F₁ hk.symm hv₀_pos
  have hlt1 : lowerMatchingLimit Q₂ < (matchingIndex Q₂ v₀ : EReal) :=
    lowerMatchingLimit_lt_matchingIndex F₂ ⟨hv₀_pos, hv₀_Ico.2⟩
  have hlt2 : lowerMatchingLimit Q₁ < (matchingIndex Q₁ u₀ : EReal) :=
    lowerMatchingLimit_lt_matchingIndex F₁ ⟨hu₀_pos, hu₀_Ico.2⟩
  rw [h1, EReal.coe_lt_coe_iff] at hlt1
  change lowerMatchingLimit Q₁ = ((matchingIndex Q₂ v₀ + -k : ℝ) : EReal) at h2
  rw [h2, EReal.coe_lt_coe_iff] at hlt2
  linarith

private def invMatchingIndex (Q : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {w ∈ Ioo (0 : ℝ) 1 | y ≤ matchingIndex Q w}

private lemma invMatchingIndex_spec (F : RegularValueDist) {y : ℝ}
    (hy_lo : lowerMatchingLimit F.quantileFn < (y : EReal))
    (hy_hi : (y : EReal) < upperMatchingLimit F.quantileFn) :
    invMatchingIndex F.quantileFn y ∈ Ioo (0 : ℝ) 1 ∧
      matchingIndex F.quantileFn (invMatchingIndex F.quantileFn y) = y ∧
      ∀ w ∈ Ioo (0 : ℝ) 1, matchingIndex F.quantileFn w = y →
        w = invMatchingIndex F.quantileFn y := by
  let Q := F.quantileFn
  have hev_lo : ∀ᶠ w in 𝓝[>] (0 : ℝ), (matchingIndex Q w : EReal) < (y : EReal) :=
    (tendsto_matchingIndex_nhdsGT_zero F) (Iio_mem_nhds hy_lo)
  obtain ⟨w₁, hw₁_lt, hw₁_Ioo⟩ := (hev_lo.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hw₁_y : matchingIndex Q w₁ < y := EReal.coe_lt_coe_iff.mp hw₁_lt
  have hev_hi : ∀ᶠ w in 𝓝[<] (1 : ℝ), (y : EReal) < (matchingIndex Q w : EReal) :=
    (tendsto_matchingIndex_nhdsLT_one F) (Ioi_mem_nhds hy_hi)
  obtain ⟨w₂, hw₂_gt_e, hw₂_Ioo⟩ := (hev_hi.and (Ioo_mem_nhdsLT hw₁_Ioo.2)).exists
  have hw₂_gt : y < matchingIndex Q w₂ := EReal.coe_lt_coe_iff.mp hw₂_gt_e
  have hcont : ContinuousOn (matchingIndex Q) (Icc w₁ w₂) :=
    (continuousOn_matchingIndex F).mono
      (fun s hs ↦ ⟨hw₁_Ioo.1.trans_le hs.1, hs.2.trans_lt hw₂_Ioo.2⟩)
  obtain ⟨w_star, hw_Icc, hw_eq⟩ :=
    intermediate_value_Icc hw₂_Ioo.1.le hcont ⟨hw₁_y.le, hw₂_gt.le⟩
  have hw_star_Ioo : w_star ∈ Ioo (0 : ℝ) 1 :=
    ⟨hw₁_Ioo.1.trans_le hw_Icc.1, hw_Icc.2.trans_lt hw₂_Ioo.2⟩
  have hset : {w ∈ Ioo (0 : ℝ) 1 | y ≤ matchingIndex Q w} = Ico w_star 1 := by
    ext w
    simp only [mem_Ioo, mem_Ico]
    refine ⟨fun ⟨hw, hle⟩ ↦ ⟨?_, hw.2⟩, fun ⟨hle, hw2⟩ ↦ ?_⟩
    · rw [← hw_eq] at hle
      exact ((strictMonoOn_matchingIndex F).le_iff_le hw_star_Ioo hw).mp hle
    · have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨hw_star_Ioo.1.trans_le hle, hw2⟩
      refine ⟨hw_Ioo, ?_⟩
      rw [← hw_eq]
      exact (strictMonoOn_matchingIndex F).monotoneOn hw_star_Ioo hw_Ioo hle
  have hsInf : invMatchingIndex Q y = w_star := by
    rw [invMatchingIndex, hset, csInf_Ico hw_star_Ioo.2]
  rw [hsInf]
  refine ⟨hw_star_Ioo, hw_eq, fun w hw hweq ↦ ?_⟩
  exact (strictMonoOn_matchingIndex F).injOn hw hw_star_Ioo (hweq.trans hw_eq.symm)

private lemma continuousAt_invMatchingIndex (F : RegularValueDist) {y₀ : ℝ}
    (hy_lo : lowerMatchingLimit F.quantileFn < (y₀ : EReal))
    (hy_hi : (y₀ : EReal) < upperMatchingLimit F.quantileFn) :
    ContinuousAt (invMatchingIndex F.quantileFn) y₀ := by
  let Q := F.quantileFn
  obtain ⟨hw₀, h_eq₀, _⟩ := invMatchingIndex_spec F hy_lo hy_hi
  obtain ⟨r₁, hr₁_lt, hr₁_gt⟩ := exists_real_between_ereal_and_coe hy_lo
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_real_between_coe_and_ereal hy_hi
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let w₁ := (max 0 a + invMatchingIndex Q y₀) / 2
    have hw₁_Ioo : w₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₁]; linarith [hw₀.1, le_max_left 0 a],
       by dsimp [w₁]; linarith [hw₀.2, ha, max_lt hw₀.1 ha]⟩
    have hw₁_lt : w₁ < invMatchingIndex Q y₀ := by dsimp [w₁]; linarith [ha, max_lt hw₀.1 ha]
    have haw₁ : a < w₁ := by dsimp [w₁]; linarith [ha, le_max_right 0 a]
    have hy₁ : matchingIndex Q w₁ < y₀ := by
      rw [← h_eq₀]
      exact strictMonoOn_matchingIndex F hw₁_Ioo hw₀ hw₁_lt
    filter_upwards [Ioo_mem_nhds (max_lt hr₁_lt hy₁) hr₂_gt] with y hy
    have hy_gt_lo : lowerMatchingLimit Q < (y : EReal) :=
      hr₁_gt.trans (EReal.coe_lt_coe_iff.mpr ((le_max_left _ _).trans_lt hy.1))
    have hy_lt_hi : (y : EReal) < upperMatchingLimit Q :=
      (EReal.coe_lt_coe_iff.mpr hy.2).trans hr₂_lt
    obtain ⟨hwy, heqy, _⟩ := invMatchingIndex_spec F hy_gt_lo hy_lt_hi
    have hy_gt_w₁ : matchingIndex Q w₁ < y := (le_max_right _ _).trans_lt hy.1
    have hw₁_lt_wy : w₁ < invMatchingIndex Q y :=
      ((strictMonoOn_matchingIndex F).lt_iff_lt hw₁_Ioo hwy).mp (by rwa [heqy])
    exact haw₁.trans hw₁_lt_wy
  · let w₂ := (invMatchingIndex Q y₀ + min 1 b) / 2
    have hw₂_Ioo : w₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₂]; linarith [hw₀.1, hb, lt_min hw₀.2 hb],
       by dsimp [w₂]; linarith [hw₀.2, min_le_left 1 b]⟩
    have hw₂_gt : invMatchingIndex Q y₀ < w₂ := by dsimp [w₂]; linarith [hb, lt_min hw₀.2 hb]
    have hw₂b : w₂ < b := by dsimp [w₂]; linarith [hb, min_le_right 1 b]
    have hy₂ : y₀ < matchingIndex Q w₂ := by
      rw [← h_eq₀]
      exact strictMonoOn_matchingIndex F hw₀ hw₂_Ioo hw₂_gt
    filter_upwards [Ioo_mem_nhds hr₁_lt (lt_min hy₂ hr₂_gt)] with y hy
    have hy_gt_lo : lowerMatchingLimit Q < (y : EReal) :=
      hr₁_gt.trans (EReal.coe_lt_coe_iff.mpr hy.1)
    have hy_lt_hi : (y : EReal) < upperMatchingLimit Q :=
      (EReal.coe_lt_coe_iff.mpr (hy.2.trans_le (min_le_right _ _))).trans hr₂_lt
    obtain ⟨hwy, heqy, _⟩ := invMatchingIndex_spec F hy_gt_lo hy_lt_hi
    have hy_lt_w₂ : y < matchingIndex Q w₂ := hy.2.trans_le (min_le_left _ _)
    have hwy_lt_w₂ : invMatchingIndex Q y < w₂ :=
      ((strictMonoOn_matchingIndex F).lt_iff_lt hwy hw₂_Ioo).mp (by rwa [heqy])
    exact hwy_lt_w₂.trans hw₂b

private lemma hasDerivAt_invMatchingIndex (F : RegularValueDist) {y₀ : ℝ}
    (hy_lo : lowerMatchingLimit F.quantileFn < (y₀ : EReal))
    (hy_hi : (y₀ : EReal) < upperMatchingLimit F.quantileFn) :
    let w₀ := invMatchingIndex F.quantileFn y₀
    HasDerivAt (invMatchingIndex F.quantileFn) (F.quantileFn w₀ * (1 - w₀)) y₀ := by
  intro w₀
  obtain ⟨hw₀, _, _⟩ := invMatchingIndex_spec F hy_lo hy_hi
  have hcont := continuousAt_invMatchingIndex F hy_lo hy_hi
  have hf := hasDerivAt_matchingIndex F hw₀
  have hpos : 0 < F.quantileFn w₀ * (1 - w₀) :=
    mul_pos (quantileFn_pos_of_mem_Ioo F hw₀) (sub_pos.mpr hw₀.2)
  have hf_ne : 1 / (F.quantileFn w₀ * (1 - w₀)) ≠ 0 := (one_div_pos.mpr hpos).ne'
  obtain ⟨r₁, hr₁_lt, hr₁_gt⟩ := exists_real_between_ereal_and_coe hy_lo
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_real_between_coe_and_ereal hy_hi
  have hfg : ∀ᶠ y in 𝓝 y₀, matchingIndex F.quantileFn (invMatchingIndex F.quantileFn y) = y := by
    filter_upwards [Ioo_mem_nhds hr₁_lt hr₂_gt] with y hy
    exact (invMatchingIndex_spec F
      (hr₁_gt.trans (EReal.coe_lt_coe_iff.mpr hy.1))
      ((EReal.coe_lt_coe_iff.mpr hy.2).trans hr₂_lt)).2.1
  have hd := HasDerivAt.of_local_left_inverse hcont hf hf_ne hfg
  simp only [one_div, inv_inv] at hd
  exact hd

private lemma shiftedRankMatch_eq_invMatchingIndex (Q₁ Q₂ : ℝ → ℝ) (k u : ℝ) :
    shiftedRankMatch Q₁ Q₂ k u = invMatchingIndex Q₂ (matchingIndex Q₁ u + k) :=
  rfl

private lemma shiftedRankMatch_core_props (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    let u_inv := shiftedRankMatch Q₂ Q₁ (-k)
    (∀ u ∈ Ioo u₀ 1,
      v u ∈ Ioo v₀ 1 ∧
        matchingIndex Q₂ (v u) = matchingIndex Q₁ u + k ∧
        ∀ w ∈ Ioo (0 : ℝ) 1, matchingIndex Q₂ w = matchingIndex Q₁ u + k → w = v u) ∧
      LeftInvOn u_inv v (Ioo u₀ 1) ∧
      StrictMonoOn v (Ioo u₀ 1) ∧
      ContinuousOn v (Ioo u₀ 1) ∧
      (∀ u ∈ Ioo u₀ 1, HasDerivAt v ((Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u))) u) := by
  intro Q₁ Q₂ u₀ v₀ v u_inv
  obtain ⟨hu₀_Ico, hiff₁⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, hiff₂⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  have hspec : ∀ u ∈ Ioo u₀ 1,
      v u ∈ Ioo v₀ 1 ∧
        matchingIndex Q₂ (v u) = matchingIndex Q₁ u + k ∧
        ∀ w ∈ Ioo (0 : ℝ) 1, matchingIndex Q₂ w = matchingIndex Q₁ u + k → w = v u := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu.1, hu.2⟩
    have hy_lo : lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + k : ℝ) : EReal) :=
      (hiff₁ u hu_Ioo).mpr hu
    have hy_hi : ((matchingIndex Q₁ u + k : ℝ) : EReal) < upperMatchingLimit Q₂ :=
      matchingIndex_add_lt_upperMatchingLimit F₁ F₂ hk hu_Ioo
    obtain ⟨hvu_Ioo, hvu_eq, hvu_uniq⟩ := invMatchingIndex_spec F₂ hy_lo hy_hi
    have hvu_v₀ : v u ∈ Ioo v₀ 1 := by
      refine (hiff₂ (v u) hvu_Ioo).mp ?_
      have heq2 : matchingIndex Q₂ (v u) + -k = matchingIndex Q₁ u := by
        dsimp only [v] at hvu_eq ⊢
        rw [shiftedRankMatch_eq_invMatchingIndex, hvu_eq]
        ring
      rw [heq2]
      exact lowerMatchingLimit_lt_matchingIndex F₁ hu_Ioo
    exact ⟨hvu_v₀, hvu_eq, hvu_uniq⟩
  have hleft : LeftInvOn u_inv v (Ioo u₀ 1) := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu.1, hu.2⟩
    obtain ⟨hvu_v₀, hvu_eq, _⟩ := hspec u hu
    have hvu_Ioo : v u ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hvu_v₀.1, hvu_v₀.2⟩
    have hy₂_lo : lowerMatchingLimit Q₁ < ((matchingIndex Q₂ (v u) + -k : ℝ) : EReal) :=
      (hiff₂ (v u) hvu_Ioo).mpr hvu_v₀
    have hy₂_hi : ((matchingIndex Q₂ (v u) + -k : ℝ) : EReal) < upperMatchingLimit Q₁ :=
      matchingIndex_add_lt_upperMatchingLimit F₂ F₁ hk.symm hvu_Ioo
    obtain ⟨_, _, huniq₂⟩ := invMatchingIndex_spec F₁ hy₂_lo hy₂_hi
    refine (huniq₂ u hu_Ioo ?_).symm
    rw [hvu_eq]
    ring
  have hmono : StrictMonoOn v (Ioo u₀ 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁_Ioo : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu₁.1, hu₁.2⟩
    have hu₂_Ioo : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu₂.1, hu₂.2⟩
    obtain ⟨hv₁, heq₁, _⟩ := hspec u₁ hu₁
    obtain ⟨hv₂, heq₂, _⟩ := hspec u₂ hu₂
    have hv₁_Ioo : v u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hv₁.1, hv₁.2⟩
    have hv₂_Ioo : v u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hv₂.1, hv₂.2⟩
    refine ((strictMonoOn_matchingIndex F₂).lt_iff_lt hv₁_Ioo hv₂_Ioo).mp ?_
    rw [heq₁, heq₂]
    linarith [strictMonoOn_matchingIndex F₁ hu₁_Ioo hu₂_Ioo hlt]
  have hderiv : ∀ u ∈ Ioo u₀ 1,
      HasDerivAt v ((Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u))) u := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu.1, hu.2⟩
    have hy_lo : lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + k : ℝ) : EReal) :=
      (hiff₁ u hu_Ioo).mpr hu
    have hy_hi : ((matchingIndex Q₁ u + k : ℝ) : EReal) < upperMatchingLimit Q₂ :=
      matchingIndex_add_lt_upperMatchingLimit F₁ F₂ hk hu_Ioo
    have hd_out := hasDerivAt_invMatchingIndex F₂ hy_lo hy_hi
    have hd_in : HasDerivAt (fun z ↦ matchingIndex Q₁ z + k) (1 / (Q₁ u * (1 - u))) u :=
      (hasDerivAt_matchingIndex F₁ hu_Ioo).add_const _
    have hd_comp := hd_out.comp u hd_in
    have heq_d : (Q₂ (v u) * (1 - v u)) * (1 / (Q₁ u * (1 - u))) =
        (Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u)) := by ring
    rw [← heq_d]
    exact hd_comp
  have hcont : ContinuousOn v (Ioo u₀ 1) :=
    fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
  exact ⟨hspec, hleft, hmono, hcont, hderiv⟩

private lemma tendsto_shiftedRankMatch_endpoints (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    Tendsto v (𝓝[>] u₀) (𝓝 v₀) ∧ Tendsto v (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  intro Q₁ Q₂ u₀ v₀ v
  let u_inv := shiftedRankMatch Q₂ Q₁ (-k)
  obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  obtain ⟨hspec₁, _, hmono₁, _, _⟩ := shiftedRankMatch_core_props F₁ F₂ hk
  obtain ⟨hspec₂, hleft₂, _, _, _⟩ := shiftedRankMatch_core_props F₂ F₁ hk.symm
  have hinv_inv : -(-k) = k := neg_neg k
  refine ⟨?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hu₀_Ico.2] with u hu
      exact ha.trans (hspec₁ u hu).1.1
    · have hv₀_lt1 : v₀ < 1 := hv₀_Ico.2
      let w := (v₀ + min 1 b) / 2
      have hw : w ∈ Ioo v₀ 1 :=
        ⟨by dsimp [w]; linarith [hv₀_lt1, hb, lt_min hv₀_lt1 hb],
         by dsimp [w]; linarith [hv₀_lt1, min_le_left 1 b]⟩
      have hwb : w < b := by dsimp [w]; linarith [hb, min_le_right 1 b]
      have huw : u_inv w ∈ Ioo u₀ 1 := by
        have h := (hspec₂ w hw).1
        rwa [show shiftedLowestRank₂ Q₂ Q₁ (-k) = u₀ by simp [shiftedLowestRank₂, u₀]] at h
      filter_upwards [Ioo_mem_nhdsGT huw.1] with u hu
      have hu_Ioo : u ∈ Ioo u₀ 1 := ⟨hu.1, hu.2.trans huw.2⟩
      have hvw : v (u_inv w) = w := by
        have h := hleft₂ hw
        simpa [v, hinv_inv] using h
      dsimp only [v, Q₁, Q₂] at hvw
      exact (hmono₁ hu_Ioo huw hu.2).trans_le (by rw [hvw]; exact hwb.le)
  · rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hv₀_lt1 : v₀ < 1 := hv₀_Ico.2
      let w := (max v₀ a + 1) / 2
      have hw : w ∈ Ioo v₀ 1 :=
        ⟨by dsimp [w]; linarith [hv₀_lt1, le_max_left v₀ a],
         by dsimp [w]; linarith [hv₀_lt1, ha, max_lt hv₀_lt1 ha]⟩
      have haw : a < w := by dsimp [w]; linarith [ha, le_max_right v₀ a]
      have huw : u_inv w ∈ Ioo u₀ 1 := by
        have h := (hspec₂ w hw).1
        rwa [show shiftedLowestRank₂ Q₂ Q₁ (-k) = u₀ by simp [shiftedLowestRank₂, u₀]] at h
      filter_upwards [Ioo_mem_nhdsLT huw.2] with u hu
      have hu_Ioo : u ∈ Ioo u₀ 1 := ⟨huw.1.trans hu.1, hu.2⟩
      have hvw : v (u_inv w) = w := by
        have h := hleft₂ hw
        simpa [v, hinv_inv] using h
      dsimp only [v, Q₁, Q₂] at hvw
      exact haw.trans (by rw [← hvw]; exact hmono₁ huw hu_Ioo hu.1)
    · filter_upwards [Ioo_mem_nhdsLT hu₀_Ico.2] with u hu
      exact (hspec₁ u hu).1.2.trans hb

private lemma continuousOn_shiftedExposureIntegrand (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    ContinuousOn (fun s ↦ Q₂ (v s) / (1 - s)) (Ioo u₀ 1) := by
  intro Q₁ Q₂ u₀ v
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  obtain ⟨hspec, _, _, hcont_v, _⟩ := shiftedRankMatch_core_props F₁ F₂ hk
  refine (F₂.continuousOn_quantileFn.comp hcont_v fun s hs ↦ ?_).div
    (continuousOn_const.sub continuousOn_id) (fun s hs ↦ (sub_pos.mpr hs.2).ne')
  have hvs := (hspec s hs).1
  exact ⟨hv₀_Ico.1.trans hvs.1.le, hvs.2⟩

private lemma integrableOn_shiftedExposureIntegrand (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {r : ℝ}
    (hr : r ∈ Ico (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    IntegrableOn (fun s ↦ Q₂ (v s) / (1 - s)) (Ioo u₀ r) volume := by
  intro Q₁ Q₂ u₀ v
  rcases hr.1.eq_or_lt with heq | hlt
  · rw [← heq, Ioo_self]; exact integrableOn_empty
  · obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
    obtain ⟨hspec, _, hmono_v, _, _⟩ := shiftedRankMatch_core_props F₁ F₂ hk
    have hr_Ioo : r ∈ Ioo u₀ 1 := ⟨hlt, hr.2⟩
    have hvr := (hspec r hr_Ioo).1
    have hvr_Ico : v r ∈ Ico (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans hvr.1.le, hvr.2⟩
    have hc : IntegrableOn (fun _ : ℝ ↦ Q₂ (v r) / (1 - r)) (Ioo u₀ r) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    refine hc.mono'
      (((continuousOn_shiftedExposureIntegrand F₁ F₂ hk).mono
        (Ioo_subset_Ioo_right hr.2.le)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Ioo : s ∈ Ioo u₀ 1 := ⟨hs.1, hs.2.trans hr.2⟩
    have hvs := (hspec s hs_Ioo).1
    have hvs_Ico : v s ∈ Ico (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans hvs.1.le, hvs.2⟩
    have hq_nonneg : 0 ≤ Q₂ (v s) := quantileFn_nonneg_of_mem_Ico F₂ hvs_Ico
    have hq_le : Q₂ (v s) ≤ Q₂ (v r) :=
      F₂.strictMonoOn_quantileFn.monotoneOn hvs_Ico hvr_Ico
        (hmono_v.monotoneOn hs_Ioo hr_Ioo hs.2.le)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have h1s_ge : 1 - r ≤ 1 - s := by linarith [hs.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hq_nonneg (h1r_pos.le.trans h1s_ge))]
    exact (div_le_div_of_nonneg_left hq_nonneg h1r_pos h1s_ge).trans
      (div_le_div_of_nonneg_right hq_le h1r_pos.le)

private lemma intervalIntegrable_shiftedExposureIntegrand (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {a b : ℝ}
    (ha : a ∈ Ico (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1)
    (hb : b ∈ Ico (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v := shiftedRankMatch Q₁ Q₂ k
    IntervalIntegrable (fun s ↦ Q₂ (v s) / (1 - s)) volume a b := by
  intro Q₁ Q₂ v
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let r := max a b
  have hr : r ∈ Ico u₀ 1 := ⟨ha.1.trans (le_max_left a b), max_lt ha.2 hb.2⟩
  have hfull : IntervalIntegrable (fun s ↦ Q₂ (v s) / (1 - s)) volume u₀ r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
      (integrableOn_shiftedExposureIntegrand F₁ F₂ hk hr)
  exact hfull.mono_set
    ((uIcc_subset_Icc ⟨ha.1, le_max_left a b⟩ ⟨hb.1, le_max_right a b⟩).trans
      (uIcc_of_le hr.1).symm.subset)

private lemma shiftedExposure₁_eq_integral_of_ge (Q₁ Q₂ : ℝ → ℝ) (k : ℝ) {u : ℝ}
    (hu : shiftedLowestRank₁ Q₁ Q₂ k ≤ u) :
    shiftedExposure₁ Q₁ Q₂ k u =
      ∫ s in shiftedLowestRank₁ Q₁ Q₂ k..u, Q₂ (shiftedRankMatch Q₁ Q₂ k s) / (1 - s) := by
  unfold shiftedExposure₁
  rcases hu.eq_or_lt with rfl | hlt
  · simp
  · rw [if_neg (not_le.mpr hlt)]

private lemma shiftedExposure₁_props (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    let b₁ := shiftedExposure₁ Q₁ Q₂ k
    (∀ u ≤ u₀, b₁ u = 0) ∧
      (∀ u < 1, 0 ≤ b₁ u) ∧
      StrictMonoOn b₁ (Ico u₀ 1) ∧
      ContinuousOn b₁ (Ico (0 : ℝ) 1) ∧
      (∀ u ∈ Ioo u₀ 1, HasDerivAt b₁ (Q₂ (v u) / (1 - u)) u) ∧
      Tendsto b₁ (𝓝[<] (1 : ℝ)) atTop := by
  intro Q₁ Q₂ u₀ v b₁
  obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  obtain ⟨hspec, _, hmono_v, _, _⟩ := shiftedRankMatch_core_props F₁ F₂ hk
  let g : ℝ → ℝ := fun s ↦ Q₂ (v s) / (1 - s)
  have hzero : ∀ u ≤ u₀, b₁ u = 0 := fun u hu ↦ by unfold b₁ shiftedExposure₁; exact if_pos hu
  have hmono : StrictMonoOn b₁ (Ico u₀ 1) := by
    intro x hx y hy hxy
    dsimp only [b₁]
    rw [shiftedExposure₁_eq_integral_of_ge Q₁ Q₂ k hx.1,
      shiftedExposure₁_eq_integral_of_ge Q₁ Q₂ k hy.1]
    have hx_int := intervalIntegrable_shiftedExposureIntegrand F₁ F₂ hk ⟨le_rfl, hu₀_Ico.2⟩ hx
    have hxy_int := intervalIntegrable_shiftedExposureIntegrand F₁ F₂ hk hx hy
    have hadd := intervalIntegral.integral_add_adjacent_intervals hx_int hxy_int
    have hpos : 0 < ∫ s in x..y, g s := by
      rw [intervalIntegral.integral_of_le hxy.le]
      have h_int_on : IntegrableOn g (Ioc x y) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mp hxy_int
      have hae_ne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ y := ae_iff.mpr (by simp)
      have h_ae : 0 ≤ᵐ[volume.restrict (Ioc x y)] g := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae hae_ne] with s hs hsy
        have hs' : s ∈ Ioo u₀ 1 :=
          ⟨lt_of_le_of_lt hx.1 hs.1, (lt_of_le_of_ne hs.2 hsy).trans hy.2⟩
        have hvs := (hspec s hs').1
        exact div_nonneg
          (quantileFn_pos_of_mem_Ioo F₂ ⟨hv₀_Ico.1.trans_lt hvs.1, hvs.2⟩).le
          (sub_pos.mpr hs'.2).le
      rw [setIntegral_pos_iff_support_of_nonneg_ae h_ae h_int_on]
      have hsub : Ioo x y ⊆ Function.support g ∩ Ioc x y := by
        intro s hs
        have hs' : s ∈ Ioo u₀ 1 := ⟨lt_of_le_of_lt hx.1 hs.1, hs.2.trans hy.2⟩
        have hvs := (hspec s hs').1
        have hgp : 0 < g s :=
          div_pos (quantileFn_pos_of_mem_Ioo F₂ ⟨hv₀_Ico.1.trans_lt hvs.1, hvs.2⟩)
            (sub_pos.mpr hs'.2)
        exact ⟨hgp.ne', ⟨hs.1, hs.2.le⟩⟩
      have hvol : 0 < volume (Ioo x y) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
      exact lt_of_lt_of_le hvol (measure_mono hsub)
    linarith
  have hnonneg : ∀ u < 1, 0 ≤ b₁ u := by
    intro u hu
    rcases le_or_gt u u₀ with hle | hgt
    · rw [hzero u hle]
    · rw [← hzero u₀ le_rfl]
      exact (hmono ⟨le_rfl, hu₀_Ico.2⟩ ⟨hgt.le, hu⟩ hgt).le
  have hcont_Ico_u₀ : ContinuousOn b₁ (Ico u₀ 1) := by
    intro x hx
    let r := (x + 1) / 2
    have hxr : x < r := by dsimp [r]; linarith [hx.2]
    have hr : r ∈ Ico u₀ 1 := ⟨by dsimp [r]; linarith [hx.1, hx.2], by dsimp [r]; linarith [hx.2]⟩
    have hprim : ContinuousOn (fun z ↦ ∫ s in u₀..z, g s) (uIcc u₀ r) :=
      intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_shiftedExposureIntegrand F₁ F₂ hk ⟨le_rfl, hu₀_Ico.2⟩ hr) left_mem_uIcc
    rw [uIcc_of_le hr.1] at hprim
    have hprim_b₁ : ContinuousOn b₁ (Icc u₀ r) :=
      hprim.congr fun z hz ↦ shiftedExposure₁_eq_integral_of_ge Q₁ Q₂ k hz.1
    refine (hprim_b₁ x ⟨hx.1, hxr.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio r, isOpen_Iio, hxr, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2.1, hy1.le⟩⟩
  have hcont : ContinuousOn b₁ (Ico (0 : ℝ) 1) := by
    intro x hx
    rcases lt_trichotomy x u₀ with hlt | heq | hgt
    · refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq ?_ (hzero x hlt.le)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy
      exact hzero y hy.le
    · rcases hu₀_Ico.1.eq_or_lt with heq0 | _
      · have h_eq : Ico (0 : ℝ) 1 = Ico u₀ 1 := by rw [heq0]
        rw [h_eq]
        exact hcont_Ico_u₀ x ⟨heq.ge, hx.2⟩
      · refine ContinuousAt.continuousWithinAt ?_
        rw [continuousAt_iff_continuous_left_right]
        refine ⟨?_, ?_⟩
        · exact continuousWithinAt_const.congr
            (fun y hy ↦ hzero y ((mem_Iic.mp hy).trans heq.le)) (hzero x heq.le)
        · exact (hcont_Ico_u₀ x ⟨heq.ge, hx.2⟩).mono_of_mem_nhdsWithin
            (by rw [mem_nhdsWithin]
                exact ⟨Iio 1, isOpen_Iio, hx.2, fun y hy ↦ ⟨heq.ge.trans hy.2, hy.1⟩⟩)
    · refine ((hcont_Ico_u₀ x ⟨hgt.le, hx.2⟩).continuousAt ?_).continuousWithinAt
      exact Ico_mem_nhds hgt hx.2
  have hderiv : ∀ u ∈ Ioo u₀ 1, HasDerivAt b₁ (Q₂ (v u) / (1 - u)) u := by
    intro u hu
    have hint := intervalIntegrable_shiftedExposureIntegrand F₁ F₂ hk
      ⟨le_rfl, hu₀_Ico.2⟩ ⟨hu.1.le, hu.2⟩
    have hcg := continuousOn_shiftedExposureIntegrand F₁ F₂ hk
    have hd_prim := intervalIntegral.integral_hasDerivAt_right hint
      (hcg.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hcg.continuousAt (isOpen_Ioo.mem_nhds hu))
    refine hd_prim.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with z hz
    exact shiftedExposure₁_eq_integral_of_ge Q₁ Q₂ k hz.1.le
  have hatTop : Tendsto b₁ (𝓝[<] (1 : ℝ)) atTop := by
    let u₁ := (u₀ + 1) / 2
    have hu₁ : u₁ ∈ Ioo u₀ 1 :=
      ⟨by dsimp [u₁]; linarith [hu₀_Ico.2], by dsimp [u₁]; linarith [hu₀_Ico.2]⟩
    have hvu₁ := (hspec u₁ hu₁).1
    let q₀ := Q₂ (v u₁)
    have hq₀_pos : 0 < q₀ := quantileFn_pos_of_mem_Ioo F₂ ⟨hv₀_Ico.1.trans_lt hvu₁.1, hvu₁.2⟩
    have hsub_lim : Tendsto (fun w : ℝ ↦ 1 - w) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun w : ℝ ↦ 1 - w) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using sub_pos.mpr (mem_Iio.mp hw)
    have hlog_atTop : Tendsto (fun w : ℝ ↦ -Real.log (1 - w)) (𝓝[<] (1 : ℝ)) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_lim)
    have hrhs_atTop : Tendsto
        (fun w : ℝ ↦ q₀ * (-Real.log (1 - w) - (-Real.log (1 - u₁))))
        (𝓝[<] (1 : ℝ)) atTop :=
      (hlog_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hq₀_pos
    refine tendsto_atTop_mono' (𝓝[<] (1 : ℝ)) ?_ hrhs_atTop
    filter_upwards [Ioo_mem_nhdsLT hu₁.2] with u hu
    have hu_Ico : u ∈ Ico u₀ 1 := ⟨hu₁.1.le.trans hu.1.le, hu.2⟩
    have hint_0 := intervalIntegrable_shiftedExposureIntegrand F₁ F₂ hk
      ⟨le_rfl, hu₀_Ico.2⟩ ⟨hu₁.1.le, hu₁.2⟩
    have hint_1 := intervalIntegrable_shiftedExposureIntegrand F₁ F₂ hk ⟨hu₁.1.le, hu₁.2⟩ hu_Ico
    have hsplit : b₁ u = b₁ u₁ + ∫ s in u₁..u, g s := by
      dsimp only [b₁]
      rw [shiftedExposure₁_eq_integral_of_ge Q₁ Q₂ k hu_Ico.1,
        shiftedExposure₁_eq_integral_of_ge Q₁ Q₂ k hu₁.1.le,
        ← intervalIntegral.integral_add_adjacent_intervals hint_0 hint_1]
    have hint_inv : IntervalIntegrable (fun s : ℝ ↦ 1 / (1 - s)) volume u₁ u := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu.1.le]
      exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun s hs ↦ (sub_pos.mpr (hs.2.trans_lt hu.2)).ne')
    have hlog_eq : ∫ s in u₁..u, (1 : ℝ) / (1 - s) =
        -Real.log (1 - u) - (-Real.log (1 - u₁)) := by
      have hderiv_l : ∀ s ∈ uIcc u₁ u,
          HasDerivAt (fun z ↦ -Real.log (1 - z)) ((1 : ℝ) / (1 - s)) s := by
        intro s hs
        rw [uIcc_of_le hu.1.le] at hs
        have hs_pos : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt hu.2)
        rw [show (1 : ℝ) / (1 - s) = -(-1 / (1 - s)) by ring]
        exact (((hasDerivAt_id s).const_sub 1).log hs_pos.ne').neg
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_l hint_inv
    have hmono_int : q₀ * ∫ s in u₁..u, (1 : ℝ) / (1 - s) ≤ ∫ s in u₁..u, g s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hu.1.le (hint_inv.const_mul _) hint_1 ?_
      intro s hs
      have hs_Ioo : s ∈ Ioo u₀ 1 := ⟨lt_of_lt_of_le hu₁.1 hs.1, lt_of_le_of_lt hs.2 hu.2⟩
      have hvs := (hspec s hs_Ioo).1
      have hv_le : v u₁ ≤ v s := hmono_v.monotoneOn hu₁ hs_Ioo hs.1
      have hq_le : q₀ ≤ Q₂ (v s) :=
        F₂.strictMonoOn_quantileFn.monotoneOn
          ⟨hv₀_Ico.1.trans hvu₁.1.le, hvu₁.2⟩ ⟨hv₀_Ico.1.trans hvs.1.le, hvs.2⟩ hv_le
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
      calc q₀ * (1 / (1 - s)) = q₀ / (1 - s) := by ring
        _ ≤ Q₂ (v s) / (1 - s) := div_le_div_of_nonneg_right hq_le h1s_pos.le
    have hb₁_nn : 0 ≤ b₁ u₁ := hnonneg u₁ hu₁.2
    rw [hlog_eq] at hmono_int
    linarith
  exact ⟨hzero, hnonneg, hmono, hcont, hderiv, hatTop⟩

private lemma shiftedExposure₂_comp_shiftedRankMatch (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {u : ℝ}
    (hu : u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    shiftedExposure₂ F₁.quantileFn F₂.quantileFn k
        (shiftedRankMatch F₁.quantileFn F₂.quantileFn k u) =
      shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
  let v := shiftedRankMatch Q₁ Q₂ k
  let b₁ := shiftedExposure₁ Q₁ Q₂ k
  let b₂ := shiftedExposure₂ Q₁ Q₂ k
  obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  obtain ⟨hspec₁, hleft₁, _, _, hderiv_v⟩ := shiftedRankMatch_core_props F₁ F₂ hk
  obtain ⟨hzero₁, _, _, hcont₁, hderiv_b₁, _⟩ := shiftedExposure₁_props F₁ F₂ hk
  obtain ⟨hzero₂, _, _, hcont₂, hderiv_b₂, _⟩ := shiftedExposure₁_props F₂ F₁ hk.symm
  obtain ⟨htend_v₀, _⟩ := tendsto_shiftedRankMatch_endpoints F₁ F₂ hk
  let D : ℝ → ℝ := fun z ↦ b₂ (v z) - b₁ z
  have hD_deriv : ∀ z ∈ Ioo u₀ 1, HasDerivAt D 0 z := by
    intro z hz
    have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hz.1, hz.2⟩
    have hvz : v z ∈ Ioo v₀ 1 := (hspec₁ z hz).1
    have hdb₂ := hderiv_b₂ (v z) hvz
    rw [hleft₁ hz] at hdb₂
    have hcomp := hdb₂.comp z (hderiv_v z hz)
    have hdb₁ := hderiv_b₁ z hz
    have hsub := hcomp.sub hdb₁
    have hq₁_ne : Q₁ z ≠ 0 := (quantileFn_pos_of_mem_Ioo F₁ hz_Ioo).ne'
    have h1vz_ne : 1 - v z ≠ 0 := (sub_pos.mpr hvz.2).ne'
    have h1z_ne : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
    have hzero_eq : (Q₁ z / (1 - v z)) * ((Q₂ (v z) * (1 - v z)) / (Q₁ z * (1 - z))) -
        Q₂ (v z) / (1 - z) = 0 := by
      field_simp [hq₁_ne, h1vz_ne, h1z_ne]
      ring
    rwa [hzero_eq] at hsub
  have hD_const : ∀ z ∈ Ioo u₀ 1, D z = D u := by
    intro z hz
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hD_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hD_deriv y hy).deriv) hz hu
  have hlim_b₂v : Tendsto (fun z ↦ b₂ (v z)) (𝓝[>] u₀) (𝓝 0) := by
    have hv_nhds : Tendsto v (𝓝[>] u₀) (𝓝[Ico (0 : ℝ) 1] v₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend_v₀, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hu₀_Ico.2] with z hz
      have hvz := (hspec₁ z hz).1
      exact ⟨hv₀_Ico.1.trans hvz.1.le, hvz.2⟩
    have h_lim := (hcont₂ v₀ hv₀_Ico).tendsto.comp hv_nhds
    change Tendsto (fun z ↦ shiftedExposure₁ F₂.quantileFn F₁.quantileFn (-k) (v z))
      (𝓝[>] u₀) (𝓝 (shiftedExposure₁ F₂.quantileFn F₁.quantileFn (-k) v₀)) at h_lim
    simpa [b₂, shiftedExposure₂, hzero₂ v₀ le_rfl, Q₁, Q₂] using h_lim
  have hlim_b₁ : Tendsto b₁ (𝓝[>] u₀) (𝓝 0) := by
    have hid_nhds : Tendsto (id : ℝ → ℝ) (𝓝[>] u₀) (𝓝[Ico (0 : ℝ) 1] u₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hu₀_Ico.2] with z hz
      exact ⟨hu₀_Ico.1.trans hz.1.le, hz.2⟩
    simpa [hzero₁ u₀ le_rfl] using (hcont₁ u₀ hu₀_Ico).tendsto.comp hid_nhds
  have hlim_D : Tendsto D (𝓝[>] u₀) (𝓝 0) := by
    simpa [D] using hlim_b₂v.sub hlim_b₁
  have hlim_const : Tendsto D (𝓝[>] u₀) (𝓝 (D u)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu₀_Ico.2] with z hz
    exact (hD_const z hz).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_const hlim_D)

/-- Structural properties of the rank-matching bijection $v_k : (u_{0,k}, 1) \leftrightarrow
(v_{0,k}, 1)$ and planned exposures $(b_{1,k}, b_{2,k})$ in any admissible equilibrium $E_k$
(`IsAdmissibleShift`), exported for `AsymPeaceFormula` and `GlobalPeace`. -/
theorem admissibleShift_props (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    let u_inv := shiftedRankMatch Q₂ Q₁ (-k)
    let b₁ := shiftedExposure₁ Q₁ Q₂ k
    let b₂ := shiftedExposure₂ Q₁ Q₂ k
    u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧
      (∀ u ∈ Ioo (0 : ℝ) 1,
        (lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + k : ℝ) : EReal) ↔ u ∈ Ioo u₀ 1)) ∧
      (∀ u ∈ Ioo u₀ 1,
        v u ∈ Ioo v₀ 1 ∧
          matchingIndex Q₂ (v u) = matchingIndex Q₁ u + k ∧
          (∀ w ∈ Ioo (0 : ℝ) 1, matchingIndex Q₂ w = matchingIndex Q₁ u + k → w = v u)) ∧
      ContinuousOn v (Ioo u₀ 1) ∧ StrictMonoOn v (Ioo u₀ 1) ∧
      MapsTo v (Ioo u₀ 1) (Ioo v₀ 1) ∧ MapsTo u_inv (Ioo v₀ 1) (Ioo u₀ 1) ∧
      LeftInvOn u_inv v (Ioo u₀ 1) ∧ RightInvOn u_inv v (Ioo v₀ 1) ∧
      Tendsto v (𝓝[>] u₀) (𝓝 v₀) ∧ Tendsto v (𝓝[<] 1) (𝓝 1) ∧
      (∀ u ∈ Ioo u₀ 1, HasDerivAt v ((Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u))) u) ∧
      ContinuousOn b₁ (Ico 0 1) ∧ ContinuousOn b₂ (Ico 0 1) ∧
      (∀ u ≤ u₀, b₁ u = 0) ∧ (∀ w ≤ v₀, b₂ w = 0) ∧
      StrictMonoOn b₁ (Ico u₀ 1) ∧ StrictMonoOn b₂ (Ico v₀ 1) ∧
      Tendsto b₁ (𝓝[<] 1) atTop ∧ Tendsto b₂ (𝓝[<] 1) atTop ∧
      (∀ u ∈ Ioo u₀ 1, b₂ (v u) = b₁ u ∧ HasDerivAt b₁ (Q₂ (v u) / (1 - u)) u) ∧
      (∀ w ∈ Ioo v₀ 1, b₁ (u_inv w) = b₂ w ∧ HasDerivAt b₂ (Q₁ (u_inv w) / (1 - w)) w) := by
  intro Q₁ Q₂ u₀ v₀ v u_inv b₁ b₂
  obtain ⟨hu₀_Ico, hiff₁⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  obtain ⟨hspec₁, hleft₁, hmono₁, hcont₁, hderiv_v⟩ := shiftedRankMatch_core_props F₁ F₂ hk
  obtain ⟨hspec₂, hleft₂, _, _, _⟩ := shiftedRankMatch_core_props F₂ F₁ hk.symm
  obtain ⟨htend_v₀, htend_v1⟩ := tendsto_shiftedRankMatch_endpoints F₁ F₂ hk
  obtain ⟨hzero₁, _, hmono_b₁, hcont_b₁, hderiv_b₁, hatTop₁⟩ := shiftedExposure₁_props F₁ F₂ hk
  obtain ⟨hzero₂, _, hmono_b₂, hcont_b₂, hderiv_b₂, hatTop₂⟩ :=
    shiftedExposure₁_props F₂ F₁ hk.symm
  have hmaps₂ : MapsTo u_inv (Ioo v₀ 1) (Ioo u₀ 1) := fun w hw ↦ by
    have h := (hspec₂ w hw).1
    rwa [show shiftedLowestRank₂ Q₂ Q₁ (-k) = u₀ by simp [shiftedLowestRank₂, u₀]] at h
  have hright : RightInvOn u_inv v (Ioo v₀ 1) := fun w hw ↦ by
    have h := hleft₂ hw
    simpa [v, neg_neg] using h
  have hfoc₂ : ∀ w ∈ Ioo v₀ 1, b₁ (u_inv w) = b₂ w ∧ HasDerivAt b₂ (Q₁ (u_inv w) / (1 - w)) w := by
    intro w hw
    have heq := shiftedExposure₂_comp_shiftedRankMatch F₂ F₁ hk.symm hw
    have heq' : b₁ (u_inv w) = b₂ w := by
      simpa [b₁, b₂, shiftedExposure₂, neg_neg] using heq
    exact ⟨heq', hderiv_b₂ w hw⟩
  exact ⟨hu₀_Ico, hv₀_Ico, shiftedLowestRank_mul_eq_zero F₁ F₂ hk, hiff₁, hspec₁,
    hcont₁, hmono₁, fun u hu ↦ (hspec₁ u hu).1, hmaps₂, hleft₁, hright, htend_v₀, htend_v1,
    hderiv_v, hcont_b₁, hcont_b₂, hzero₁, hzero₂, hmono_b₁, hmono_b₂, hatTop₁, hatTop₂,
    fun u hu ↦ ⟨shiftedExposure₂_comp_shiftedRankMatch F₁ F₂ hk hu, hderiv_b₁ u hu⟩, hfoc₂⟩

/-! ### 2. Unperturbed Equilibrium Optimality of $E_k$ -/

private lemma measurableSet_halfOpenSupport' (F : RegularValueDist) :
    MeasurableSet F.halfOpenSupport :=
  measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

private lemma cdfFn_mem_Ico_of_mem_halfOpen (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.halfOpenSupport) :
    F.cdfFn x ∈ Ico (0 : ℝ) 1 :=
  ⟨ProbabilityTheory.cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩

private lemma measurable_shiftedExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {k : ℝ} (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    Measurable (shiftedExtendedStrategy₁ G F₁ F₂ k) := by
  classical
  obtain ⟨_, hnn, _, hcont_b₁, _, _⟩ := shiftedExposure₁_props F₁ F₂ hk
  have hcont_τ : ContinuousOn (shiftedPhysicalStrategy₁ G F₁ F₂ k) F₁.halfOpenSupport :=
    G.continuousOn_invHazardClock.comp
      (hcont_b₁.comp F₁.continuous_cdfFn.continuousOn
        fun _ hx ↦ cdfFn_mem_Ico_of_mem_halfOpen F₁ hx)
      (fun _ hx ↦ hnn _ (cdfFn_mem_Ico_of_mem_halfOpen F₁ hx).2)
  let mid : ℝ → ℝ≥0∞ := F₁.halfOpenSupport.piecewise
    (fun x ↦ ENNReal.ofReal (shiftedPhysicalStrategy₁ G F₁ F₂ k x)) (fun _ ↦ ⊤)
  have hmid : Measurable mid :=
    (ENNReal.continuous_ofReal.comp_continuousOn hcont_τ).measurable_piecewise
      continuousOn_const (measurableSet_halfOpenSupport' F₁)
  have heq : shiftedExtendedStrategy₁ G F₁ F₂ k =
      fun x ↦ if x < F₁.θMin then 0 else mid x := by
    ext x
    by_cases h1 : x < F₁.θMin
    · simp [shiftedExtendedStrategy₁, toExtendedStrategy, h1]
    · have h1' : F₁.θMin ≤ x := not_lt.mp h1
      by_cases h2 : ENNReal.ofReal x < F₁.θMax
      · have hx : x ∈ F₁.halfOpenSupport := ⟨h1', h2⟩
        simp [shiftedExtendedStrategy₁, toExtendedStrategy, h1, h2, mid,
          piecewise_eq_of_mem _ _ _ hx]
      · have hx : x ∉ F₁.halfOpenSupport := fun h ↦ h2 h.2
        simp [shiftedExtendedStrategy₁, toExtendedStrategy, h1, h2, mid,
          piecewise_eq_of_notMem _ _ _ hx]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hmid

private lemma toHazardAction_comp_shiftedExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {k : ℝ} (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    G.toHazardAction ∘ shiftedExtendedStrategy₁ G F₁ F₂ k =
      shiftedExtendedStrategy₁ expTech F₁ F₂ k := by
  obtain ⟨_, hnn, _, _, _, _⟩ := shiftedExposure₁_props F₁ F₂ hk
  ext x
  simp only [Function.comp_apply, shiftedExtendedStrategy₁, toExtendedStrategy]
  split_ifs with h1 h2
  · simp [EscalationTech.toHazardAction, G.tMax_pos, EscalationTech.hazardClock,
      G.survivalFn_of_nonpos le_rfl]
  · have hx : x ∈ F₁.halfOpenSupport := ⟨not_lt.mp h1, h2⟩
    have hb : 0 ≤ shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn x) :=
      hnn _ (cdfFn_mem_Ico_of_mem_halfOpen F₁ hx).2
    have hfrom : ENNReal.ofReal (shiftedPhysicalStrategy₁ G F₁ F₂ k x) =
        G.fromHazardAction
          (ENNReal.ofReal (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn x))) := by
      simp [EscalationTech.fromHazardAction, ENNReal.toReal_ofReal hb, shiftedPhysicalStrategy₁]
    rw [hfrom, G.toHazardAction_fromHazardAction]
    simp [shiftedPhysicalStrategy₁, expTech_invHazardClock_of_nonneg hb]
  · simp

private lemma shiftedExtendedStrategy₁_expTech_quantileFn (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {w : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) :
    shiftedExtendedStrategy₁ expTech F₁ F₂ k (F₁.quantileFn w) =
      ENNReal.ofReal (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k w) := by
  have hq := F₁.quantileFn_mem_halfOpenSupport hw
  have hb := (shiftedExposure₁_props F₁ F₂ hk).2.1 w hw.2
  simp [shiftedExtendedStrategy₁, toExtendedStrategy, not_lt.mpr hq.1, hq.2,
    shiftedPhysicalStrategy₁, F₁.cdfFn_quantileFn hw, expTech_invHazardClock_of_nonneg hb]

private lemma integrable_actionPayoff_comp (G : EscalationTech) (F : RegularValueDist)
    (θ : ℝ) (a : ℝ≥0∞) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    Integrable (fun y ↦ actionPayoff G θ a (σ y)) F.μ := by
  have heq : (fun y ↦ actionPayoff G θ a (σ y)) = fun y ↦
      if σ y < a then (1 + θ) * G.extSurvivalFn (σ y)
      else if a < σ y then G.extSurvivalFn a
      else (1 + θ / 2) * G.extSurvivalFn a := by
    ext y
    rcases lt_trichotomy (σ y) a with hlt | heq' | hgt
    · simp [hlt, actionPayoff_of_gt G θ hlt]
    · simp [heq', actionPayoff_self G θ a]
    · simp [hgt, not_lt.mpr hgt.le, actionPayoff_of_lt G θ hgt]
  have hmeas : Measurable (fun y ↦ actionPayoff G θ a (σ y)) := by
    rw [heq]
    exact Measurable.ite (measurableSet_lt hσ measurable_const)
      (measurable_const.mul (G.continuous_extSurvivalFn.measurable.comp hσ))
      (Measurable.ite (measurableSet_lt measurable_const hσ) measurable_const measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (1 + |θ|) ?_
  filter_upwards with y
  rw [congrFun heq y]
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G.extSurvivalFn_nonneg _)]
    have h_abs : |1 + θ| ≤ 1 + |θ| := (abs_add_le 1 θ).trans_eq (by simp)
    nlinarith [G.extSurvivalFn_le_one (σ y), abs_nonneg (1 + θ)]
  · rw [Real.norm_eq_abs, abs_of_nonneg (G.extSurvivalFn_nonneg _)]
    linarith [G.extSurvivalFn_le_one a, abs_nonneg θ]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G.extSurvivalFn_nonneg _)]
    have h_abs : |1 + θ / 2| ≤ 1 + |θ| := by
      calc |1 + θ / 2| ≤ |1| + |θ / 2| := abs_add_le _ _
        _ = 1 + |θ| / 2 := by simp [abs_div]
        _ ≤ 1 + |θ| := by linarith [abs_nonneg θ]
    nlinarith [G.extSurvivalFn_le_one a, abs_nonneg (1 + θ / 2)]

private lemma intervalIntegrable_exp_neg_shiftedExposure (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) (a b : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun w ↦ Real.exp (-shiftedExposure₁ F₁.quantileFn F₂.quantileFn k w)) volume a b := by
  obtain ⟨_, hnonneg, _, hcont, _, _⟩ := shiftedExposure₁_props F₁ F₂ hk
  have hfull : IntegrableOn
      (fun w ↦ Real.exp (-shiftedExposure₁ F₁.quantileFn F₂.quantileFn k w))
      (Ioo (0 : ℝ) 1) volume := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    refine hc.mono'
      ((Real.continuous_exp.comp_continuousOn
        (hcont.mono Ioo_subset_Ico_self).neg).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnonneg w hw.2))
  have hfull_iv : IntervalIntegrable
      (fun w ↦ Real.exp (-shiftedExposure₁ F₁.quantileFn F₂.quantileFn k w)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hfull
  exact hfull_iv.mono_set ((uIcc_subset_Icc ha hb).trans (uIcc_of_le zero_le_one).symm.subset)

private lemma unperturbedInterimPayoff_shifted_bestResponse₁_expTech
    (F₁ F₂ : RegularValueDist) {k : ℝ} (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ F₁.interiorInterval) (a : ℝ≥0∞) :
    let σ₁ := shiftedExtendedStrategy₁ expTech F₁ F₂ k
    let σ₂ := shiftedExtendedStrategy₂ expTech F₁ F₂ k
    unperturbedInterimPayoff expTech F₂ θ₁ a σ₂ ≤
      unperturbedInterimPayoff expTech F₂ θ₁ (σ₁ θ₁) σ₂ := by
  intro σ₁ σ₂
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
  let v := shiftedRankMatch Q₁ Q₂ k
  let b₁ := shiftedExposure₁ Q₁ Q₂ k
  let b₂ := shiftedExposure₂ Q₁ Q₂ k
  obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  obtain ⟨hspec₁, _, _, _, hderiv_v⟩ := shiftedRankMatch_core_props F₁ F₂ hk
  obtain ⟨htend_v₀, htend_v1⟩ := tendsto_shiftedRankMatch_endpoints F₁ F₂ hk
  obtain ⟨hzero₁, hnn₁, hmono_b₁, hcont_b₁, hderiv_b₁, hatTop₁⟩ :=
    shiftedExposure₁_props F₁ F₂ hk
  obtain ⟨hzero₂, hnn₂, hmono_b₂, hcont_b₂, _, _⟩ := shiftedExposure₁_props F₂ F₁ hk.symm
  have hσ₂_meas : Measurable σ₂ := measurable_shiftedExtendedStrategy₁ expTech F₂ F₁ hk.symm
  have h_qint : ∀ act : ℝ≥0∞,
      unperturbedInterimPayoff expTech F₂ θ₁ act σ₂ =
        ∫ w in (0 : ℝ)..1, actionPayoff expTech θ₁ act (σ₂ (Q₂ w)) :=
    fun act ↦ integral_eq_integral_quantile F₂.measure_compl_Ici_θMin
      (integrable_actionPayoff_comp expTech F₂ θ₁ act hσ₂_meas)
  let U₁ : ℝ → ℝ := fun u ↦
    Real.exp (-b₁ u) * (1 - v u) + (1 + θ₁) * ∫ w in (0 : ℝ)..(v u), Real.exp (-b₂ w)
  have h_payoff_top : unperturbedInterimPayoff expTech F₂ θ₁ ⊤ σ₂ =
      (1 + θ₁) * ∫ w in (0 : ℝ)..1, Real.exp (-b₂ w) := by
    rw [h_qint ⊤, intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    have hae1 : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ 1 := ae_iff.mpr (by simp)
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hae1] with w hw1 hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1.le, lt_of_le_of_ne hw.2 hw1⟩
    have hσ₂_w : σ₂ (Q₂ w) = ENNReal.ofReal (b₂ w) :=
      shiftedExtendedStrategy₁_expTech_quantileFn F₂ F₁ hk.symm hw_Ico
    have hb₂_nn : 0 ≤ b₂ w := hnn₂ w hw_Ico.2
    rw [hσ₂_w, actionPayoff_of_gt expTech θ₁ ENNReal.ofReal_lt_top, expTech_extSurvivalFn,
      if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb₂_nn]
  have h_payoff_zero : unperturbedInterimPayoff expTech F₂ θ₁ 0 σ₂ =
      (1 + θ₁ / 2) * v₀ + (1 - v₀) := by
    rw [h_qint 0]
    let g0 : ℝ → ℝ := fun w ↦ actionPayoff expTech θ₁ 0 (σ₂ (Q₂ w))
    have hg0_int : IntegrableOn g0 (Ioo (0 : ℝ) 1) volume := by
      have hq := integrable_actionPayoff_comp expTech F₂ θ₁ 0 hσ₂_meas
      rw [← map_quantile_eq F₂.measure_compl_Ici_θMin] at hq
      exact (integrable_map_measure hq.aestronglyMeasurable
        (aemeasurable_quantile F₂.measure_compl_Ici_θMin)).mp hq
    have hv₀_nn : 0 ≤ v₀ := hv₀_Ico.1
    have hv₀_lt1 : v₀ < 1 := hv₀_Ico.2
    have hint1 : IntervalIntegrable g0 volume 0 v₀ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀_nn).mpr
        (hg0_int.mono_set (Ioo_subset_Ioo_right hv₀_lt1.le))
    have hint2 : IntervalIntegrable g0 volume v₀ 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀_lt1.le).mpr
        (hg0_int.mono_set (Ioo_subset_Ioo_left hv₀_nn))
    change ∫ w in (0 : ℝ)..1, g0 w = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hS0 : expTech.extSurvivalFn 0 = 1 := by simp [expTech_extSurvivalFn]
    have hp1 : ∫ w in (0 : ℝ)..v₀, g0 w = (1 + θ₁ / 2) * v₀ := by
      rw [intervalIntegral.integral_of_le hv₀_nn, integral_Ioc_eq_integral_Ioo]
      have hcongr : EqOn g0 (fun _ ↦ 1 + θ₁ / 2) (Ioo 0 v₀) := by
        intro w hw
        have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1.le, hw.2.trans hv₀_lt1⟩
        have hσ0 : σ₂ (Q₂ w) = 0 := by
          change shiftedExtendedStrategy₁ expTech F₂ F₁ (-k) (F₂.quantileFn w) = 0
          rw [shiftedExtendedStrategy₁_expTech_quantileFn F₂ F₁ hk.symm hw_Ico,
            hzero₂ w hw.2.le, ENNReal.ofReal_zero]
        simp [g0, hσ0, actionPayoff_self, hS0]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
        mul_comm, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hv₀_nn]
    have hp2 : ∫ w in v₀..1, g0 w = 1 - v₀ := by
      rw [intervalIntegral.integral_of_le hv₀_lt1.le, integral_Ioc_eq_integral_Ioo]
      have hcongr : EqOn g0 (fun _ ↦ (1 : ℝ)) (Ioo v₀ 1) := by
        intro w hw
        have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hv₀_nn.trans hw.1.le, hw.2⟩
        have hb2_pos : 0 < b₂ w := by
          change 0 < shiftedExposure₁ Q₂ Q₁ (-k) w
          rw [← hzero₂ v₀ le_rfl]
          exact hmono_b₂ ⟨le_rfl, hv₀_lt1⟩ ⟨hw.1.le, hw.2⟩ hw.1
        have hσ_pos : 0 < σ₂ (Q₂ w) := by
          change 0 < shiftedExtendedStrategy₁ expTech F₂ F₁ (-k) (F₂.quantileFn w)
          rw [shiftedExtendedStrategy₁_expTech_quantileFn F₂ F₁ hk.symm hw_Ico]
          exact ENNReal.ofReal_pos.mpr hb2_pos
        simp [g0, actionPayoff_of_lt expTech θ₁ hσ_pos, hS0]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
        mul_one, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hv₀_lt1.le)]
    rw [hp1, hp2]
  have h_payoff_mid : ∀ u ∈ Ioo u₀ 1,
      unperturbedInterimPayoff expTech F₂ θ₁ (ENNReal.ofReal (b₁ u)) σ₂ = U₁ u := by
    intro u hu
    let act := ENNReal.ofReal (b₁ u)
    rw [h_qint act]
    let g_u : ℝ → ℝ := fun w ↦ actionPayoff expTech θ₁ act (σ₂ (Q₂ w))
    have hgu_int : IntegrableOn g_u (Ioo (0 : ℝ) 1) volume := by
      have hq := integrable_actionPayoff_comp expTech F₂ θ₁ act hσ₂_meas
      rw [← map_quantile_eq F₂.measure_compl_Ici_θMin] at hq
      exact (integrable_map_measure hq.aestronglyMeasurable
        (aemeasurable_quantile F₂.measure_compl_Ici_θMin)).mp hq
    have hvu := (hspec₁ u hu).1
    have hvu_Icc : v u ∈ Icc (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans hvu.1.le, hvu.2.le⟩
    have hint1 : IntervalIntegrable g_u volume 0 (v u) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hvu_Icc.1).mpr
        (hgu_int.mono_set (Ioo_subset_Ioo_right hvu_Icc.2))
    have hint2 : IntervalIntegrable g_u volume (v u) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hvu_Icc.2).mpr
        (hgu_int.mono_set (Ioo_subset_Ioo_left hvu_Icc.1))
    change ∫ w in (0 : ℝ)..1, g_u w = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hb₁_pos : 0 < b₁ u := by
      rw [← hzero₁ u₀ le_rfl]; exact hmono_b₁ ⟨le_rfl, hu₀_Ico.2⟩ ⟨hu.1.le, hu.2⟩ hu.1
    have hb_eq : b₂ (v u) = b₁ u := shiftedExposure₂_comp_shiftedRankMatch F₁ F₂ hk hu
    have hS_act : expTech.extSurvivalFn act = Real.exp (-b₁ u) := by
      simp [act, expTech_extSurvivalFn, ENNReal.toReal_ofReal hb₁_pos.le]
    have hp1 : ∫ w in (0 : ℝ)..(v u), g_u w =
        (1 + θ₁) * ∫ w in (0 : ℝ)..(v u), Real.exp (-b₂ w) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hvu_Icc.1, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hvu_Icc.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1.le, hw.2.trans hvu.2⟩
      have hb_lt : b₂ w < b₁ u := by
        by_cases hw_v₀ : w ≤ v₀
        · rw [show b₂ w = 0 from hzero₂ w hw_v₀]; exact hb₁_pos
        · push Not at hw_v₀
          rw [← hb_eq]
          exact hmono_b₂ ⟨hw_v₀.le, hw_Ico.2⟩ ⟨hvu.1.le, hvu.2⟩ hw.2
      have hσ_w : σ₂ (Q₂ w) = ENNReal.ofReal (b₂ w) :=
        shiftedExtendedStrategy₁_expTech_quantileFn F₂ F₁ hk.symm hw_Ico
      have hb₂_nn : 0 ≤ b₂ w := hnn₂ w hw_Ico.2
      have hσ_lt : σ₂ (Q₂ w) < act := by
        rw [hσ_w]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₂_nn).mpr hb_lt
      dsimp only [g_u]
      rw [actionPayoff_of_gt expTech θ₁ hσ_lt, hσ_w, expTech_extSurvivalFn,
        if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb₂_nn]
    have hp2 : ∫ w in (v u)..1, g_u w = Real.exp (-b₁ u) * (1 - v u) := by
      rw [intervalIntegral.integral_of_le hvu_Icc.2, integral_Ioc_eq_integral_Ioo]
      have hcongr : EqOn g_u (fun _ ↦ Real.exp (-b₁ u)) (Ioo (v u) 1) := by
        intro w hw
        have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hvu_Icc.1.trans hw.1.le, hw.2⟩
        have hb_gt : b₁ u < b₂ w := by
          rw [← hb_eq]
          exact hmono_b₂ ⟨hvu.1.le, hvu.2⟩ ⟨(hvu.1.trans hw.1).le, hw.2⟩ hw.1
        have hσ_w : σ₂ (Q₂ w) = ENNReal.ofReal (b₂ w) :=
          shiftedExtendedStrategy₁_expTech_quantileFn F₂ F₁ hk.symm hw_Ico
        have hσ_gt : act < σ₂ (Q₂ w) := by
          rw [hσ_w]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁_pos.le).mpr hb_gt
        simp [g_u, actionPayoff_of_lt expTech θ₁ hσ_gt, hS_act]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
        mul_comm, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hvu_Icc.2)]
    rw [hp1, hp2, add_comm]
  have hprim_cont : ContinuousOn (fun y ↦ ∫ w in (0 : ℝ)..y, Real.exp (-b₂ w)) (Icc 0 1) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_exp_neg_shiftedExposure F₂ F₁ hk.symm 0 1
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
      left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at hp
  have hU₁_deriv : ∀ u ∈ Ioo u₀ 1,
      HasDerivAt U₁
        (Real.exp (-b₁ u) * ((Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u))) * (θ₁ - Q₁ u)) u := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu.1, hu.2⟩
    have hvu := (hspec₁ u hu).1
    have hvu_Ioo : v u ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hvu.1, hvu.2⟩
    have hd_exp : HasDerivAt (fun z ↦ Real.exp (-b₁ z))
        (Real.exp (-b₁ u) * -(Q₂ (v u) / (1 - u))) u :=
      (hderiv_b₁ u hu).neg.exp
    have hd_1v : HasDerivAt (fun z ↦ 1 - v z)
        (-((Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u)))) u :=
      (hderiv_v u hu).const_sub 1
    have hd_t1 := hd_exp.mul hd_1v
    have hcexp : ContinuousOn (fun w ↦ Real.exp (-b₂ w)) (Ioo (0 : ℝ) 1) :=
      Real.continuous_exp.comp_continuousOn (hcont_b₂.mono Ioo_subset_Ico_self).neg
    have hd_prim : HasDerivAt (fun y ↦ ∫ w in (0 : ℝ)..y, Real.exp (-b₂ w))
        (Real.exp (-b₂ (v u))) (v u) :=
      intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_exp_neg_shiftedExposure F₂ F₁ hk.symm 0 (v u)
          ⟨le_rfl, zero_le_one⟩ ⟨hvu_Ioo.1.le, hvu_Ioo.2.le⟩)
        (hcexp.stronglyMeasurableAtFilter isOpen_Ioo (v u) hvu_Ioo)
        (hcexp.continuousAt (isOpen_Ioo.mem_nhds hvu_Ioo))
    rw [show b₂ (v u) = b₁ u from shiftedExposure₂_comp_shiftedRankMatch F₁ F₂ hk hu] at hd_prim
    have hd_t2 := (hd_prim.comp u (hderiv_v u hu)).const_mul (1 + θ₁)
    have hd_sum := hd_t1.add hd_t2
    have hq₁_ne : Q₁ u ≠ 0 := (quantileFn_pos_of_mem_Ioo F₁ hu_Ioo).ne'
    have h1u_ne : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have halg : Real.exp (-b₁ u) * ((Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u))) * (θ₁ - Q₁ u) =
        Real.exp (-b₁ u) * -(Q₂ (v u) / (1 - u)) * (1 - v u) +
          Real.exp (-b₁ u) * -((Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u))) +
          (1 + θ₁) * (Real.exp (-b₁ u) * ((Q₂ (v u) * (1 - v u)) / (Q₁ u * (1 - u)))) := by
      field_simp [hq₁_ne, h1u_ne]
      ring
    rw [halg]
    exact hd_sum
  have hU₁_cont : ContinuousOn U₁ (Ioo u₀ 1) :=
    fun u hu ↦ (hU₁_deriv u hu).continuousAt.continuousWithinAt
  have hU₁_lim_u₀ : Tendsto U₁ (𝓝[>] u₀) (𝓝 ((1 - v₀) + (1 + θ₁) * v₀)) := by
    have hb₁_lim : Tendsto b₁ (𝓝[>] u₀) (𝓝 0) := by
      have hid_nhds : Tendsto (id : ℝ → ℝ) (𝓝[>] u₀) (𝓝[Ico (0 : ℝ) 1] u₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hu₀_Ico.2] with z hz
        exact ⟨hu₀_Ico.1.trans hz.1.le, hz.2⟩
      simpa [hzero₁ u₀ le_rfl] using (hcont_b₁ u₀ hu₀_Ico).tendsto.comp hid_nhds
    have hv_nhds : Tendsto v (𝓝[>] u₀) (𝓝[Icc (0 : ℝ) 1] v₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend_v₀, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hu₀_Ico.2] with z hz
      have hvz := (hspec₁ z hz).1
      exact ⟨hv₀_Ico.1.trans hvz.1.le, hvz.2.le⟩
    have hint_v₀ : ∫ w in (0 : ℝ)..v₀, Real.exp (-b₂ w) = v₀ := by
      have hv₀_nn : 0 ≤ v₀ := hv₀_Ico.1
      have hz : ∀ w ∈ uIcc (0 : ℝ) v₀, Real.exp (-b₂ w) = 1 := by
        intro w hw; rw [uIcc_of_le hv₀_nn] at hw
        dsimp only [b₂, shiftedExposure₂, Q₁, Q₂]
        rw [hzero₂ w hw.2]
        simp
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, mul_one]
    have ht1 : Tendsto (fun z ↦ Real.exp (-b₁ z) * (1 - v z)) (𝓝[>] u₀) (𝓝 (1 - v₀)) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp hb₁_lim.neg).mul
        (tendsto_const_nhds.sub htend_v₀)
    have ht2 : Tendsto (fun z ↦ (1 + θ₁) * ∫ w in (0 : ℝ)..(v z), Real.exp (-b₂ w))
        (𝓝[>] u₀) (𝓝 ((1 + θ₁) * v₀)) := by
      rw [← hint_v₀]
      exact tendsto_const_nhds.mul
        ((hprim_cont v₀ ⟨hv₀_Ico.1, hv₀_Ico.2.le⟩).tendsto.comp hv_nhds)
    exact ht1.add ht2
  have hU₁_lim_1 : Tendsto U₁ (𝓝[<] (1 : ℝ))
      (𝓝 ((1 + θ₁) * ∫ w in (0 : ℝ)..1, Real.exp (-b₂ w))) := by
    have ht1 : Tendsto (fun z ↦ Real.exp (-b₁ z) * (1 - v z)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_v1)
      · filter_upwards [Ioo_mem_nhdsLT hu₀_Ico.2] with z hz
        exact mul_nonneg (Real.exp_pos _).le (sub_pos.mpr (hspec₁ z hz).1.2).le
      · filter_upwards [Ioo_mem_nhdsLT hu₀_Ico.2] with z hz
        have hexp_le : Real.exp (-b₁ z) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnn₁ z hz.2))
        calc Real.exp (-b₁ z) * (1 - v z) ≤ 1 * (1 - v z) :=
            mul_le_mul_of_nonneg_right hexp_le (sub_pos.mpr (hspec₁ z hz).1.2).le
          _ = 1 - v z := one_mul _
    have hv_nhds1 : Tendsto v (𝓝[<] (1 : ℝ)) (𝓝[Icc (0 : ℝ) 1] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend_v1, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hu₀_Ico.2] with z hz
      have hvz := (hspec₁ z hz).1
      exact ⟨hv₀_Ico.1.trans hvz.1.le, hvz.2.le⟩
    have ht2 : Tendsto (fun z ↦ (1 + θ₁) * ∫ w in (0 : ℝ)..(v z), Real.exp (-b₂ w))
        (𝓝[<] (1 : ℝ)) (𝓝 ((1 + θ₁) * ∫ w in (0 : ℝ)..1, Real.exp (-b₂ w))) :=
      tendsto_const_nhds.mul ((hprim_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hv_nhds1)
    simpa [U₁, zero_add] using ht1.add ht2
  let u_star := F₁.cdfFn θ₁
  have hu_star_Ioo : u_star ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, F₁.cdfFn_lt_one hθ₁.2⟩
    rw [← F₁.cdfFn_of_le_θMin le_rfl]
    exact F₁.strictMonoOn_cdfFn ⟨le_rfl, F₁.θMin_lt_θMax.le⟩ ⟨hθ₁.1.le, hθ₁.2.le⟩ hθ₁.1
  have hQ₁_ustar : Q₁ u_star = θ₁ := F₁.quantileFn_cdfFn ⟨hθ₁.1.le, hθ₁.2.le⟩
  have hσ₁_eq : σ₁ θ₁ = ENNReal.ofReal (b₁ u_star) := by
    have hb_nn := hnn₁ u_star hu_star_Ioo.2
    simp [σ₁, shiftedExtendedStrategy₁, toExtendedStrategy, not_lt.mpr hθ₁.1.le, hθ₁.2,
      shiftedPhysicalStrategy₁, expTech_invHazardClock_of_nonneg hb_nn, u_star, b₁, Q₁, Q₂]
  have hexists_u : ∀ act : ℝ≥0∞, act ≠ 0 → act ≠ ⊤ →
      ∃ u ∈ Ioo u₀ 1, act = ENNReal.ofReal (b₁ u) := by
    intro act hne0 hnetop
    let B := act.toReal
    have hB_pos : 0 < B := ENNReal.toReal_pos hne0 hnetop
    have hev := hatTop₁.eventually_ge_atTop B
    obtain ⟨u₁, hu₁_ge, hu₁_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT hu₀_Ico.2)).exists
    have hcont_Icc : ContinuousOn b₁ (Icc u₀ u₁) :=
      hcont_b₁.mono fun z hz ↦ ⟨hu₀_Ico.1.trans hz.1, hz.2.trans_lt hu₁_Ioo.2⟩
    have hb₁_u₀ : b₁ u₀ = 0 := hzero₁ u₀ le_rfl
    have hmem_B : B ∈ Icc (b₁ u₀) (b₁ u₁) := ⟨hb₁_u₀ ▸ hB_pos.le, hu₁_ge⟩
    obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc hu₁_Ioo.1.le hcont_Icc hmem_B
    have hu_gt : u₀ < u := lt_of_le_of_ne hu_Icc.1 fun heq ↦ by
      rw [← heq, hb₁_u₀] at hu_eq; linarith
    refine ⟨u, ⟨hu_gt, hu_Icc.2.trans_lt hu₁_Ioo.2⟩, ?_⟩
    rw [hu_eq, ENNReal.ofReal_toReal hnetop]
  have hcoeff_pos : ∀ z ∈ Ioo u₀ 1,
      0 < Real.exp (-b₁ z) * ((Q₂ (v z) * (1 - v z)) / (Q₁ z * (1 - z))) := by
    intro z hz
    have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hz.1, hz.2⟩
    have hvz := (hspec₁ z hz).1
    exact mul_pos (Real.exp_pos _)
      (div_pos (mul_pos (quantileFn_pos_of_mem_Ioo F₂ ⟨hv₀_Ico.1.trans_lt hvz.1, hvz.2⟩)
        (sub_pos.mpr hvz.2))
        (mul_pos (quantileFn_pos_of_mem_Ioo F₁ hz_Ioo) (sub_pos.mpr hz.2)))
  rcases le_or_gt u_star u₀ with hle_u₀ | hgt_u₀
  · have hu₀_pos : 0 < u₀ := hu_star_Ioo.1.trans_le hle_u₀
    have hv₀_eq0 : v₀ = 0 := by
      have hmul := shiftedLowestRank_mul_eq_zero F₁ F₂ hk
      rcases mul_eq_zero.mp hmul with h1 | h2
      · linarith
      · exact h2
    have hσ₁_zero : σ₁ θ₁ = 0 := by
      have hb0 : b₁ u_star = 0 := hzero₁ u_star hle_u₀
      rw [hσ₁_eq, hb0, ENNReal.ofReal_zero]
    have hval_σ₁ : unperturbedInterimPayoff expTech F₂ θ₁ (σ₁ θ₁) σ₂ = 1 := by
      rw [hσ₁_zero, h_payoff_zero, hv₀_eq0]; ring
    have hU₁_anti : AntitoneOn U₁ (Ioo u₀ 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo u₀ 1) hU₁_cont
      · intro z hz; rw [interior_Ioo] at hz
        exact (hU₁_deriv z hz).differentiableAt.differentiableWithinAt
      · intro z hz; rw [interior_Ioo] at hz
        rw [(hU₁_deriv z hz).deriv, ← hQ₁_ustar]
        have hq_lt : Q₁ u_star < Q₁ z :=
          F₁.strictMonoOn_quantileFn ⟨hu_star_Ioo.1.le, hu_star_Ioo.2⟩
            ⟨(hu₀_pos.trans hz.1).le, hz.2⟩ (hle_u₀.trans_lt hz.1)
        exact mul_nonpos_of_nonneg_of_nonpos (hcoeff_pos z hz).le (sub_nonpos.mpr hq_lt.le)
    have hU₁_le_one : ∀ u ∈ Ioo u₀ 1, U₁ u ≤ 1 := by
      intro u hu
      have hlim1 : Tendsto U₁ (𝓝[>] u₀) (𝓝 1) := by simpa [hv₀_eq0] using hU₁_lim_u₀
      refine ge_of_tendsto hlim1 ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with z hz
      exact hU₁_anti ⟨hz.1, hz.2.trans hu.2⟩ hu hz.2.le
    rw [hval_σ₁]
    by_cases ha0 : a = 0
    · rw [ha0, ← hσ₁_zero, hval_σ₁]
    · by_cases hatop : a = ⊤
      · rw [hatop, h_payoff_top]
        refine le_of_tendsto hU₁_lim_1 ?_
        filter_upwards [Ioo_mem_nhdsLT hu₀_Ico.2] with u hu
        exact hU₁_le_one u hu
      · obtain ⟨u, hu, rfl⟩ := hexists_u a ha0 hatop
        rw [h_payoff_mid u hu]
        exact hU₁_le_one u hu
  · have hu_star_esc : u_star ∈ Ioo u₀ 1 := ⟨hgt_u₀, hu_star_Ioo.2⟩
    have hval_σ₁ : unperturbedInterimPayoff expTech F₂ θ₁ (σ₁ θ₁) σ₂ = U₁ u_star := by
      rw [hσ₁_eq]; exact h_payoff_mid u_star hu_star_esc
    have hU₁_le_ustar : ∀ u ∈ Ioo u₀ 1, U₁ u ≤ U₁ u_star := by
      intro u hu
      rcases le_or_gt u u_star with hle | hgt
      · have hmono : MonotoneOn U₁ (Icc u u_star) := by
          have hsub : Icc u u_star ⊆ Ioo u₀ 1 :=
            fun z hz ↦ ⟨hu.1.trans_le hz.1, hz.2.trans_lt hu_star_esc.2⟩
          apply monotoneOn_of_deriv_nonneg (convex_Icc u u_star) (hU₁_cont.mono hsub)
          · intro z hz; rw [interior_Icc] at hz
            exact (hU₁_deriv z (hsub ⟨hz.1.le, hz.2.le⟩)).differentiableAt.differentiableWithinAt
          · intro z hz; rw [interior_Icc] at hz
            have hz_esc : z ∈ Ioo u₀ 1 := hsub ⟨hz.1.le, hz.2.le⟩
            rw [(hU₁_deriv z hz_esc).deriv, ← hQ₁_ustar]
            have hq_le : Q₁ z ≤ Q₁ u_star :=
              F₁.strictMonoOn_quantileFn.monotoneOn
                ⟨(hu₀_Ico.1.trans_lt hz_esc.1).le, hz_esc.2⟩
                ⟨hu_star_Ioo.1.le, hu_star_Ioo.2⟩ hz.2.le
            exact mul_nonneg (hcoeff_pos z hz_esc).le (sub_nonneg.mpr hq_le)
        exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      · have hanti : AntitoneOn U₁ (Icc u_star u) := by
          have hsub : Icc u_star u ⊆ Ioo u₀ 1 :=
            fun z hz ↦ ⟨hu_star_esc.1.trans_le hz.1, hz.2.trans_lt hu.2⟩
          apply antitoneOn_of_deriv_nonpos (convex_Icc u_star u) (hU₁_cont.mono hsub)
          · intro z hz; rw [interior_Icc] at hz
            exact (hU₁_deriv z (hsub ⟨hz.1.le, hz.2.le⟩)).differentiableAt.differentiableWithinAt
          · intro z hz; rw [interior_Icc] at hz
            have hz_esc : z ∈ Ioo u₀ 1 := hsub ⟨hz.1.le, hz.2.le⟩
            rw [(hU₁_deriv z hz_esc).deriv, ← hQ₁_ustar]
            have hq_ge : Q₁ u_star ≤ Q₁ z :=
              F₁.strictMonoOn_quantileFn.monotoneOn
                ⟨hu_star_Ioo.1.le, hu_star_Ioo.2⟩
                ⟨(hu₀_Ico.1.trans_lt hz_esc.1).le, hz_esc.2⟩ hz.1.le
            exact mul_nonpos_of_nonneg_of_nonpos (hcoeff_pos z hz_esc).le (sub_nonpos.mpr hq_ge)
        exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    rw [hval_σ₁]
    by_cases ha0 : a = 0
    · rw [ha0, h_payoff_zero]
      have hθ₁_nn : 0 ≤ θ₁ := F₁.θMin_nonneg.trans hθ₁.1.le
      have hv₀_nn : 0 ≤ v₀ := hv₀_Ico.1
      have h0_le_lim : (1 + θ₁ / 2) * v₀ + (1 - v₀) ≤ (1 - v₀) + (1 + θ₁) * v₀ := by nlinarith
      refine h0_le_lim.trans (le_of_tendsto hU₁_lim_u₀ ?_)
      filter_upwards [Ioo_mem_nhdsGT hu_star_esc.1] with u hu
      exact hU₁_le_ustar u ⟨hu.1, hu.2.trans hu_star_esc.2⟩
    · by_cases hatop : a = ⊤
      · rw [hatop, h_payoff_top]
        refine le_of_tendsto hU₁_lim_1 ?_
        filter_upwards [Ioo_mem_nhdsLT hu₀_Ico.2] with u hu
        exact hU₁_le_ustar u hu
      · obtain ⟨u, hu, rfl⟩ := hexists_u a ha0 hatop
        rw [h_payoff_mid u hu]
        exact hU₁_le_ustar u hu

private lemma unperturbedInterimPayoff_shifted_bestResponse₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {k : ℝ} (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ F₁.interiorInterval) (a : ℝ≥0∞) :
    let σ₁ := shiftedExtendedStrategy₁ G F₁ F₂ k
    let σ₂ := shiftedExtendedStrategy₂ G F₁ F₂ k
    unperturbedInterimPayoff G F₂ θ₁ a σ₂ ≤
      unperturbedInterimPayoff G F₂ θ₁ (σ₁ θ₁) σ₂ := by
  intro σ₁ σ₂
  have h1 : G.toHazardAction (σ₁ θ₁) = shiftedExtendedStrategy₁ expTech F₁ F₂ k θ₁ :=
    congrFun (toHazardAction_comp_shiftedExtendedStrategy₁ G F₁ F₂ hk) θ₁
  have h2 : G.toHazardAction ∘ σ₂ = shiftedExtendedStrategy₂ expTech F₁ F₂ k :=
    toHazardAction_comp_shiftedExtendedStrategy₁ G F₂ F₁ hk.symm
  rw [unperturbedInterimPayoff_eq_expTech G F₂ θ₁ a σ₂,
    unperturbedInterimPayoff_eq_expTech G F₂ θ₁ (σ₁ θ₁) σ₂, h2, h1]
  exact unperturbedInterimPayoff_shifted_bestResponse₁_expTech F₁ F₂ hk hθ₁ (G.toHazardAction a)

/-! ### 3. Sequential Convergence to $E_k$ along $c_n \uparrow 1$ -/

private lemma continuousOn_perturbedMatchingIntegrand_Ioo (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun s ↦ 1 / (F.quantileFn s * (1 - c * s))) (Ioo (0 : ℝ) 1) := by
  refine continuousOn_const.div
    ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))) ?_
  intro s hs
  have h1cs : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs.1, hs.2]
  exact (mul_pos (quantileFn_pos_of_mem_Ioo F hs) h1cs).ne'

private lemma integrableOn_perturbedMatchingIntegrand_Ioo (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1)
    (hab : a ≤ b) :
    IntegrableOn (fun s ↦ 1 / (F.quantileFn s * (1 - c * s))) (Ioo a b) volume := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Ioo_self]; exact integrableOn_empty
  · have ha_Ioo : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, hlt.trans_le hb.2⟩
    have hqa_pos : 0 < F.quantileFn a := quantileFn_pos_of_mem_Ioo F ha_Ioo
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
    have hc_int : IntegrableOn (fun _ : ℝ ↦ 1 / (F.quantileFn a * (1 - c))) (Ioo a b) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    refine hc_int.mono'
      (((continuousOn_perturbedMatchingIntegrand_Ioo F hc).mono
        (fun s hs ↦ ⟨ha.1.trans hs.1, hs.2.trans_le hb.2⟩)).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans_le hb.2⟩
    have hqs_ge : F.quantileFn a ≤ F.quantileFn s :=
      F.strictMonoOn_quantileFn.monotoneOn ⟨ha_Ioo.1.le, ha_Ioo.2⟩ ⟨hs_Ioo.1.le, hs_Ioo.2⟩ hs.1.le
    have h1cs_ge : 1 - c ≤ 1 - c * s := by nlinarith [hc.1, hs_Ioo.2]
    have hden_ge : F.quantileFn a * (1 - c) ≤ F.quantileFn s * (1 - c * s) :=
      mul_le_mul hqs_ge h1cs_ge h1c_pos.le (hqa_pos.le.trans hqs_ge)
    have hden_pos : 0 < F.quantileFn s * (1 - c * s) :=
      (mul_pos hqa_pos h1c_pos).trans_le hden_ge
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden_pos)]
    exact one_div_le_one_div_of_le (mul_pos hqa_pos h1c_pos) hden_ge

private lemma intervalIntegrable_perturbedMatchingIntegrand (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ 1 / (F.quantileFn s * (1 - c * s))) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (integrableOn_perturbedMatchingIntegrand_Ioo F hc ha hb hab)
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (integrableOn_perturbedMatchingIntegrand_Ioo F hc hb ha hba)).symm

private lemma strictMonoOn_perturbedMatchingIndex (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (perturbedMatchingIndex F.quantileFn c) (Ioc (0 : ℝ) 1) := by
  intro u hu v hv huv
  let f : ℝ → ℝ := fun s ↦ 1 / (F.quantileFn s * (1 - c * s))
  have h12 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := intervalIntegrable_perturbedMatchingIntegrand F hc h12 hu
  have h2 := intervalIntegrable_perturbedMatchingIntegrand F hc hu hv
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hpos : 0 < ∫ s in u..v, f s := by
    rw [intervalIntegral.integral_of_le huv.le, integral_Ioc_eq_integral_Ioo]
    have hint_on : IntegrableOn f (Ioo u v) volume :=
      integrableOn_perturbedMatchingIntegrand_Ioo F hc hu hv huv.le
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo u v)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2.trans_le hv.2⟩
      have h1cs : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs_Ioo.1, hs_Ioo.2]
      exact (one_div_pos.mpr (mul_pos (quantileFn_pos_of_mem_Ioo F hs_Ioo) h1cs)).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint_on]
    have hsub : Ioo u v ⊆ Function.support f ∩ Ioo u v := by
      intro s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2.trans_le hv.2⟩
      have h1cs : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs_Ioo.1, hs_Ioo.2]
      exact ⟨(one_div_pos.mpr (mul_pos (quantileFn_pos_of_mem_Ioo F hs_Ioo) h1cs)).ne', hs⟩
    have hvol : 0 < volume (Ioo u v) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  change perturbedMatchingIndex F.quantileFn c u < perturbedMatchingIndex F.quantileFn c v
  unfold perturbedMatchingIndex
  linarith

private lemma perturbedMatchingShift_symm (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) :
    perturbedMatchingShift Q₂ Q₁ c = -perturbedMatchingShift Q₁ Q₂ c := by
  unfold perturbedMatchingShift
  ring

private lemma perturbedMatchingShift_eq_integral (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    perturbedMatchingShift F₁.quantileFn F₂.quantileFn c =
      ∫ s in Ioo (1 / 2 : ℝ) 1,
        (F₁.quantileFn s - F₂.quantileFn s) /
          (F₁.quantileFn s * F₂.quantileFn s * (1 - c * s)) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have h12 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hint₂ := intervalIntegrable_perturbedMatchingIntegrand F₂ hc h12 h1
  have hint₁ := intervalIntegrable_perturbedMatchingIntegrand F₁ hc h12 h1
  unfold perturbedMatchingShift perturbedMatchingIndex
  rw [← intervalIntegral.integral_sub hint₂ hint₁,
    intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hq₁_ne : Q₁ s ≠ 0 := (quantileFn_pos_of_mem_Ioo F₁ ⟨by linarith [hs.1], hs.2⟩).ne'
  have hq₂_ne : Q₂ s ≠ 0 := (quantileFn_pos_of_mem_Ioo F₂ ⟨by linarith [hs.1], hs.2⟩).ne'
  have h1cs_ne : 1 - c * s ≠ 0 := (by nlinarith [hc.1, hc.2, hs.1, hs.2] : 0 < 1 - c * s).ne'
  dsimp only [Q₁, Q₂] at hq₁_ne hq₂_ne
  field_simp [hq₁_ne, hq₂_ne, h1cs_ne]

private lemma tendsto_perturbedMatchingIndex (F : RegularValueDist) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun c ↦ perturbedMatchingIndex F.quantileFn c w) (𝓝[<] (1 : ℝ))
      (𝓝 (matchingIndex F.quantileFn w)) := by
  let Q := F.quantileFn
  let a := min (1 / 2 : ℝ) w
  let b := max (1 / 2 : ℝ) w
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) hw.1, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _),
    max_lt (by norm_num) hw.2⟩
  have hqa_pos : 0 < Q a := quantileFn_pos_of_mem_Ioo F ha
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  let B := 1 / (Q a * (1 - b))
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
    have hcont : ContinuousOn (fun s ↦ 1 / (Q s * (1 - c * s))) (uIcc (1 / 2 : ℝ) w) :=
      (continuousOn_perturbedMatchingIntegrand_Ioo F hc).mono
        (ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ hw)
    exact (hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
    filter_upwards with s hs
    have hs_ab : s ∈ Icc a b := uIoc_subset_uIcc hs
    have hqs_ge : Q a ≤ Q s :=
      F.strictMonoOn_quantileFn.monotoneOn ⟨ha.1.le, ha.2⟩
        ⟨ha.1.le.trans hs_ab.1, hs_ab.2.trans_lt hb.2⟩ hs_ab.1
    have h1cs_ge : 1 - b ≤ 1 - c * s := by
      have hs_pos : 0 < s := ha.1.trans_le hs_ab.1
      nlinarith [hc.2, hs_pos, hs_ab.2]
    have hden_ge : Q a * (1 - b) ≤ Q s * (1 - c * s) :=
      mul_le_mul hqs_ge h1cs_ge h1b_pos.le (hqa_pos.le.trans hqs_ge)
    have hden_pos : 0 < Q s * (1 - c * s) := (mul_pos hqa_pos h1b_pos).trans_le hden_ge
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden_pos)]
    exact one_div_le_one_div_of_le (mul_pos hqa_pos h1b_pos) hden_ge
  · exact intervalIntegrable_const
  · filter_upwards with s hs
    have hs_ab : s ∈ Icc a b := uIoc_subset_uIcc hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_le hs_ab.1, hs_ab.2.trans_lt hb.2⟩
    have hden_ne : Q s * (1 - 1 * s) ≠ 0 := by
      rw [one_mul]
      exact (mul_pos (quantileFn_pos_of_mem_Ioo F hs_Ioo) (sub_pos.mpr hs_Ioo.2)).ne'
    have hcont_c : ContinuousAt (fun c : ℝ ↦ 1 / (Q s * (1 - c * s))) 1 :=
      ContinuousAt.div continuousAt_const (by fun_prop) hden_ne
    simpa using hcont_c.tendsto.mono_left nhdsWithin_le_nhds

private lemma perturbedMatchingIndex_one_le_upperMatchingLimit (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    (perturbedMatchingIndex F.quantileFn c 1 : EReal) ≤ upperMatchingLimit F.quantileFn := by
  let Q := F.quantileFn
  let fc : ℝ → ℝ := fun s ↦ 1 / (Q s * (1 - c * s))
  have hint : IntegrableOn fc (Ioo (1 / 2 : ℝ) 1) volume :=
    integrableOn_perturbedMatchingIntegrand_Ioo F hc ⟨by norm_num, by norm_num⟩
      ⟨zero_lt_one, le_rfl⟩ (by norm_num)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fc := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have h1cs : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs.1, hs.2]
    exact (one_div_pos.mpr (mul_pos (quantileFn_pos_of_mem_Ioo F hs_Ioo) h1cs)).le
  have heq : perturbedMatchingIndex Q c 1 = ∫ s in Ioo (1 / 2 : ℝ) 1, fc s := by
    rw [perturbedMatchingIndex, intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  have hint_nn : 0 ≤ perturbedMatchingIndex Q c 1 := by
    rw [heq]; exact setIntegral_nonneg_of_ae_restrict hnn
  have hle_lin : ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (fc s) ≤
      ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (1 / (Q s * (1 - s))) := by
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hqs_pos : 0 < Q s := quantileFn_pos_of_mem_Ioo F hs_Ioo
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have h1cs_ge : 1 - s ≤ 1 - c * s := by nlinarith [hc.2, hs.1]
    exact one_div_le_one_div_of_le (mul_pos hqs_pos h1s_pos)
      (mul_le_mul_of_nonneg_left h1cs_ge hqs_pos.le)
  have hcoe : (perturbedMatchingIndex Q c 1 : EReal) =
      ((∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (fc s)) : EReal) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← heq, EReal.coe_ennreal_ofReal,
      max_eq_left hint_nn]
  rw [hcoe, upperMatchingLimit]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_lin

private lemma tendsto_perturbedMatchingIndex_one_nhdsLT (F : RegularValueDist) :
    Tendsto (fun c ↦ (perturbedMatchingIndex F.quantileFn c 1 : EReal)) (𝓝[<] (1 : ℝ))
      (𝓝 (upperMatchingLimit F.quantileFn)) := by
  let Q := F.quantileFn
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hev_w : ∀ᶠ w in 𝓝[<] (1 : ℝ), a < (matchingIndex Q w : EReal) :=
      (tendsto_matchingIndex_nhdsLT_one F) (Ioi_mem_nhds ha)
    obtain ⟨w, hw_gt, hw_Ioo⟩ :=
      (hev_w.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
    obtain ⟨a', ha'_lt, ha'_gt⟩ := exists_real_between_ereal_and_coe hw_gt
    have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw_Ioo.1], hw_Ioo.2⟩
    have hev_c := (tendsto_perturbedMatchingIndex F hw_01) (Ioi_mem_nhds ha'_lt)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_c] with c hc hcw
    have hle_w1 : perturbedMatchingIndex Q c w ≤ perturbedMatchingIndex Q c 1 :=
      (strictMonoOn_perturbedMatchingIndex F hc).monotoneOn
        ⟨hw_01.1, hw_01.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hw_01.2.le
    exact ha'_gt.trans (EReal.coe_lt_coe_iff.mpr (hcw.trans_le hle_w1))
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
    exact (perturbedMatchingIndex_one_le_upperMatchingLimit F hc).trans_lt hb

private lemma isAdmissibleShift_of_tendsto_perturbedMatchingShift (F₁ F₂ : RegularValueDist)
    {c_seq : ℕ → ℝ} {k : ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_lim : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop (𝓝 k)) :
    IsAdmissibleShift F₁.quantileFn F₂.quantileFn k := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
  have hlim₁ : Tendsto (fun n ↦ (perturbedMatchingIndex Q₁ (c_seq n) 1 : EReal)) atTop
      (𝓝 (upperMatchingLimit Q₁)) :=
    (tendsto_perturbedMatchingIndex_one_nhdsLT F₁).comp hc_lt
  have hlim₂ : Tendsto (fun n ↦ (perturbedMatchingIndex Q₂ (c_seq n) 1 : EReal)) atTop
      (𝓝 (upperMatchingLimit Q₂)) :=
    (tendsto_perturbedMatchingIndex_one_nhdsLT F₂).comp hc_lt
  by_cases htop₁ : upperMatchingLimit Q₁ = ⊤
  · by_cases htop₂ : upperMatchingLimit Q₂ = ⊤
    · exact Or.inl ⟨htop₁, htop₂⟩
    · exfalso
      have hbot₂ : upperMatchingLimit Q₂ ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe 0) (upperMatchingLimit_nonneg Q₂)).ne'
      lift upperMatchingLimit Q₂ to ℝ using ⟨htop₂, hbot₂⟩ with L₂ hL₂
      have hreal₂ : Tendsto (fun n ↦ perturbedMatchingIndex Q₂ (c_seq n) 1) atTop (𝓝 L₂) :=
        tendsto_of_tendsto_ereal_coe hlim₂
      have hreal₁ : Tendsto (fun n ↦ perturbedMatchingIndex Q₁ (c_seq n) 1) atTop (𝓝 (L₂ - k)) := by
        have heq : (fun n ↦ perturbedMatchingIndex Q₁ (c_seq n) 1) =
            fun n ↦ perturbedMatchingIndex Q₂ (c_seq n) 1 -
              perturbedMatchingShift Q₁ Q₂ (c_seq n) := by
          ext n; unfold perturbedMatchingShift; ring
        rw [heq]
        exact hreal₂.sub hC_lim
      have hereal₁ : Tendsto (fun n ↦ (perturbedMatchingIndex Q₁ (c_seq n) 1 : EReal)) atTop
          (𝓝 ((L₂ - k : ℝ) : EReal)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp hreal₁
      have heq_top := tendsto_nhds_unique hlim₁ hereal₁
      rw [htop₁] at heq_top
      exact (EReal.coe_ne_top _) heq_top.symm
  · have hbot₁ : upperMatchingLimit Q₁ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (upperMatchingLimit_nonneg Q₁)).ne'
    lift upperMatchingLimit Q₁ to ℝ using ⟨htop₁, hbot₁⟩ with L₁ hL₁
    have hreal₁ : Tendsto (fun n ↦ perturbedMatchingIndex Q₁ (c_seq n) 1) atTop (𝓝 L₁) :=
      tendsto_of_tendsto_ereal_coe hlim₁
    have hreal₂ : Tendsto (fun n ↦ perturbedMatchingIndex Q₂ (c_seq n) 1) atTop (𝓝 (L₁ + k)) := by
      have heq : (fun n ↦ perturbedMatchingIndex Q₂ (c_seq n) 1) =
          fun n ↦ perturbedMatchingIndex Q₁ (c_seq n) 1 +
            perturbedMatchingShift Q₁ Q₂ (c_seq n) := by
        ext n; unfold perturbedMatchingShift; ring
      rw [heq]
      exact hreal₁.add hC_lim
    have hereal₂ : Tendsto (fun n ↦ (perturbedMatchingIndex Q₂ (c_seq n) 1 : EReal)) atTop
        (𝓝 ((L₁ + k : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hreal₂
    have heq₂ : upperMatchingLimit Q₂ = ((L₁ + k : ℝ) : EReal) :=
      tendsto_nhds_unique hlim₂ hereal₂
    refine Or.inr ⟨hL₁ ▸ EReal.coe_lt_top L₁, heq₂ ▸ EReal.coe_lt_top _, ?_⟩
    rw [heq₂, ← hL₁, EReal.coe_add]

private lemma lowerPerturbedMatchingLimit_lt_perturbedMatchingIndex (F : RegularValueDist)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    lowerPerturbedMatchingLimit F.quantileFn c <
      (perturbedMatchingIndex F.quantileFn c w : EReal) := by
  let Q := F.quantileFn
  let f : ℝ → ℝ := fun s ↦ 1 / (Q s * (1 - c * s))
  let w₀ := min w (1 / 4)
  have hw₀_pos : 0 < w₀ := lt_min hw.1 (by norm_num)
  have hw₀_le12 : w₀ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hq12_pos : 0 < Q (1 / 2) := quantileFn_pos_of_mem_Ioo F ⟨by norm_num, by norm_num⟩
  have hpos_w₀ : 0 < ∫⁻ s in Ioo (0 : ℝ) w₀, ENNReal.ofReal (f s) := by
    have hge : ∀ s ∈ Ioo (0 : ℝ) w₀, ENNReal.ofReal (1 / Q (1 / 2)) ≤ ENNReal.ofReal (f s) := by
      intro s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, (hs.2.le.trans hw₀_le12).trans_lt (by norm_num)⟩
      have hqs_pos : 0 < Q s := quantileFn_pos_of_mem_Ioo F hs_Ioo
      have hqs_le : Q s ≤ Q (1 / 2) :=
        F.strictMonoOn_quantileFn.monotoneOn ⟨hs_Ioo.1.le, hs_Ioo.2⟩ ⟨by norm_num, by norm_num⟩
          (hs.2.le.trans hw₀_le12)
      have h1cs_pos : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs_Ioo.1, hs_Ioo.2]
      have h1cs_le : 1 - c * s ≤ 1 := by nlinarith [hc.1, hs_Ioo.1]
      refine ENNReal.ofReal_le_ofReal ?_
      exact one_div_le_one_div_of_le (mul_pos hqs_pos h1cs_pos)
        ((mul_le_mul hqs_le h1cs_le h1cs_pos.le hq12_pos.le).trans_eq (mul_one _))
    calc (0 : ℝ≥0∞)
      _ < ENNReal.ofReal (1 / Q (1 / 2)) * volume (Ioo (0 : ℝ) w₀) := by
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hq12_pos)).ne' ?_
        rw [Real.volume_Ioo, sub_zero]
        exact (ENNReal.ofReal_pos.mpr hw₀_pos).ne'
      _ = ∫⁻ _ in Ioo (0 : ℝ) w₀, ENNReal.ofReal (1 / Q (1 / 2)) := by simp
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) w₀, ENNReal.ofReal (f s) :=
        setLIntegral_mono' measurableSet_Ioo hge
  rcases le_or_gt (1 / 2 : ℝ) w with h12_le | hw_lt
  · have hidx_nn : 0 ≤ perturbedMatchingIndex Q c w := by
      have h12 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hidx_12 : perturbedMatchingIndex Q c (1 / 2) = 0 := by simp [perturbedMatchingIndex]
      rw [← hidx_12]
      exact (strictMonoOn_perturbedMatchingIndex F hc).monotoneOn h12 ⟨hw.1, hw.2.le⟩ h12_le
    have hlin_pos : 0 < ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (f s) :=
      lt_of_lt_of_le hpos_w₀ (lintegral_mono_set (Ioo_subset_Ioo_right hw₀_le12))
    have hlt0 : lowerPerturbedMatchingLimit Q c < 0 := by
      unfold lowerPerturbedMatchingLimit
      rw [← show -(0 : EReal) = 0 from by simp, EReal.neg_lt_neg_iff]
      exact EReal.coe_ennreal_pos.mpr hlin_pos
    exact hlt0.trans_le (EReal.coe_nonneg.mpr hidx_nn)
  · have hunion : Ioo (0 : ℝ) w ∪ Ico w (1 / 2) = Ioo 0 (1 / 2) :=
      Ioo_union_Ico_eq_Ioo hw.1 hw_lt.le
    have hdisj : Disjoint (Ioo (0 : ℝ) w) (Ico w (1 / 2)) :=
      disjoint_iff_inter_eq_empty.mpr (by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ico, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hsw⟩, ⟨hws, _⟩⟩; linarith)
    have hsplit : ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (f s) =
        (∫⁻ s in Ioo (0 : ℝ) w, ENNReal.ofReal (f s)) +
          ∫⁻ s in Ioo w (1 / 2), ENNReal.ofReal (f s) := by
      rw [← hunion, lintegral_union measurableSet_Ico hdisj,
        Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    have hint_iv : IntervalIntegrable f volume w (1 / 2) :=
      intervalIntegrable_perturbedMatchingIntegrand F hc
        ⟨hw.1, hw.2.le⟩ ⟨by norm_num, by norm_num⟩
    have hint : IntegrableOn f (Ioo w (1 / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hw_lt.le).mp hint_iv
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo w (1 / 2))] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hw.1.trans hs.1, hs.2.trans (by norm_num)⟩
      have h1cs : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs_Ioo.1, hs_Ioo.2]
      exact (one_div_pos.mpr (mul_pos (quantileFn_pos_of_mem_Ioo F hs_Ioo) h1cs)).le
    have hint_nonneg : 0 ≤ ∫ s in Ioo w (1 / 2), f s := setIntegral_nonneg_of_ae_restrict hnn
    have heq_int : ∫ s in Ioo w (1 / 2), f s = -perturbedMatchingIndex Q c w := by
      rw [perturbedMatchingIndex, intervalIntegral.integral_symm, neg_neg,
        intervalIntegral.integral_of_le hw_lt.le, integral_Ioc_eq_integral_Ioo]
    have hB_eq : ∫⁻ s in Ioo w (1 / 2), ENNReal.ofReal (f s) =
        ENNReal.ofReal (-perturbedMatchingIndex Q c w) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, heq_int]
    have hA_pos : 0 < ∫⁻ s in Ioo (0 : ℝ) w, ENNReal.ofReal (f s) :=
      lt_of_lt_of_le hpos_w₀ (lintegral_mono_set (Ioo_subset_Ioo_right (min_le_left _ _)))
    have hlt_enn : ENNReal.ofReal (-perturbedMatchingIndex Q c w) <
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (f s) := by
      rw [hsplit, hB_eq, add_comm]
      exact ENNReal.lt_add_right ENNReal.ofReal_ne_top hA_pos.ne'
    have hneg_nn : 0 ≤ -perturbedMatchingIndex Q c w := by rw [← heq_int]; exact hint_nonneg
    unfold lowerPerturbedMatchingLimit
    have hrhs : (perturbedMatchingIndex Q c w : EReal) =
        -((ENNReal.ofReal (-perturbedMatchingIndex Q c w) : EReal)) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hneg_nn, EReal.coe_neg, neg_neg]
    rw [hrhs, EReal.neg_lt_neg_iff]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hlt_enn

private lemma lowerMatchingLimit_le_lowerPerturbedMatchingLimit (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    lowerMatchingLimit F.quantileFn ≤ lowerPerturbedMatchingLimit F.quantileFn c := by
  unfold lowerMatchingLimit lowerPerturbedMatchingLimit
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hqs_pos : 0 < F.quantileFn s := quantileFn_pos_of_mem_Ioo F hs_Ioo
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
  have h1cs_ge : 1 - s ≤ 1 - c * s := by nlinarith [hc.2, hs.1]
  exact one_div_le_one_div_of_le (mul_pos hqs_pos h1s_pos)
    (mul_le_mul_of_nonneg_left h1cs_ge hqs_pos.le)

private lemma eventually_perturbedRankMatch_seq_and_tendsto (F₁ F₂ : RegularValueDist)
    {c_seq : ℕ → ℝ} {k : ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_lim : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop (𝓝 k))
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {u : ℝ} (hu : u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    (∀ᶠ n in atTop, u ∈ Ioo (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1) ∧
      Tendsto (fun n ↦ perturbedRankMatch Q₁ Q₂ (c_seq n) u) atTop
        (𝓝 (shiftedRankMatch Q₁ Q₂ k u)) := by
  intro Q₁ Q₂
  let v := shiftedRankMatch Q₁ Q₂ k
  obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  obtain ⟨hspec, _, _, _, _⟩ := shiftedRankMatch_core_props F₁ F₂ hk
  obtain ⟨hvu_v₀, hvu_eq, _⟩ := hspec u hu
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu.1, hu.2⟩
  have hvu_Ioo : v u ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hvu_v₀.1, hvu_v₀.2⟩
  have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
  have hrhs_lim : Tendsto
      (fun n ↦ perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n))
      atTop (𝓝 (matchingIndex Q₁ u + k)) :=
    ((tendsto_perturbedMatchingIndex F₁ hu_Ioo).comp hc_lt).add hC_lim
  have hev_u : ∀ᶠ n in atTop, u ∈ Ioo (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 := by
    let w₀ := v u / 2
    have hw₀_Ioo : w₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₀]; linarith [hvu_Ioo.1], by dsimp [w₀]; linarith [hvu_Ioo.2]⟩
    have hw₀_lt : w₀ < v u := by dsimp [w₀]; linarith [hvu_Ioo.1]
    have hlt_lim : matchingIndex Q₂ w₀ < matchingIndex Q₁ u + k := by
      rw [← hvu_eq]; exact strictMonoOn_matchingIndex F₂ hw₀_Ioo hvu_Ioo hw₀_lt
    have hev_pos : ∀ᶠ n in atTop,
        0 < (perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n)) -
          perturbedMatchingIndex Q₂ (c_seq n) w₀ :=
      (hrhs_lim.sub ((tendsto_perturbedMatchingIndex F₂ hw₀_Ioo).comp hc_lt))
        (Ioi_mem_nhds (sub_pos.mpr hlt_lim))
    filter_upwards [hev_pos] with n hpos
    have hc := hc_mem n
    have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
    have hiff_c := hcan.2.2.2.2.2.2.2.2.2.1 u hu_Ioo
    refine hiff_c.mp ?_
    exact (lowerPerturbedMatchingLimit_lt_perturbedMatchingIndex F₂ hc hw₀_Ioo).trans
      (EReal.coe_lt_coe_iff.mpr (sub_pos.mp hpos))
  refine ⟨hev_u, ?_⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let w₁ := (max 0 a + v u) / 2
    have hw₁_Ioo : w₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₁]; linarith [hvu_Ioo.1, le_max_left 0 a],
       by dsimp [w₁]; linarith [hvu_Ioo.2, ha, max_lt hvu_Ioo.1 ha]⟩
    have hw₁_lt : w₁ < v u := by dsimp [w₁]; linarith [ha, max_lt hvu_Ioo.1 ha]
    have haw₁ : a < w₁ := by dsimp [w₁]; linarith [ha, le_max_right 0 a]
    have hlt₁ : matchingIndex Q₂ w₁ < matchingIndex Q₁ u + k := by
      rw [← hvu_eq]; exact strictMonoOn_matchingIndex F₂ hw₁_Ioo hvu_Ioo hw₁_lt
    have hev₁ : ∀ᶠ n in atTop,
        0 < (perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n)) -
          perturbedMatchingIndex Q₂ (c_seq n) w₁ :=
      (hrhs_lim.sub ((tendsto_perturbedMatchingIndex F₂ hw₁_Ioo).comp hc_lt))
        (Ioi_mem_nhds (sub_pos.mpr hlt₁))
    let w₂ := (v u + 1) / 2
    have hw₂_Ioo : w₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₂]; linarith [hvu_Ioo.1], by dsimp [w₂]; linarith [hvu_Ioo.2]⟩
    have hw₂_gt : v u < w₂ := by dsimp [w₂]; linarith [hvu_Ioo.2]
    have hlt₂ : matchingIndex Q₁ u + k < matchingIndex Q₂ w₂ := by
      rw [← hvu_eq]; exact strictMonoOn_matchingIndex F₂ hvu_Ioo hw₂_Ioo hw₂_gt
    have hev₂ : ∀ᶠ n in atTop,
        0 < perturbedMatchingIndex Q₂ (c_seq n) w₂ -
          (perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n)) :=
      (((tendsto_perturbedMatchingIndex F₂ hw₂_Ioo).comp hc_lt).sub hrhs_lim)
        (Ioi_mem_nhds (sub_pos.mpr hlt₂))
    filter_upwards [hev_u, hev₁, hev₂] with n huc h1 h2
    have hc := hc_mem n
    have hvc_eq : perturbedRankMatch Q₁ Q₂ (c_seq n) u =
        sInf {w ∈ Ioo (0 : ℝ) 1 |
          perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n) ≤
            perturbedMatchingIndex Q₂ (c_seq n) w} := by
      unfold perturbedRankMatch
      rw [if_neg (not_le.mpr huc.1), if_neg (not_le.mpr huc.2)]
    rw [hvc_eq]
    have hne : {w ∈ Ioo (0 : ℝ) 1 |
        perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n) ≤
          perturbedMatchingIndex Q₂ (c_seq n) w}.Nonempty :=
      ⟨w₂, hw₂_Ioo, (sub_pos.mp h2).le⟩
    have hw₁_le : w₁ ≤ sInf {w ∈ Ioo (0 : ℝ) 1 |
        perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n) ≤
          perturbedMatchingIndex Q₂ (c_seq n) w} := by
      refine le_csInf hne fun w ⟨hw, hle⟩ ↦ ?_
      have hlt_w : perturbedMatchingIndex Q₂ (c_seq n) w₁ <
          perturbedMatchingIndex Q₂ (c_seq n) w :=
        (sub_pos.mp h1).trans_le hle
      exact ((strictMonoOn_perturbedMatchingIndex F₂ hc).lt_iff_lt
        ⟨hw₁_Ioo.1, hw₁_Ioo.2.le⟩ ⟨hw.1, hw.2.le⟩ |>.mp hlt_w).le
    exact haw₁.trans_le hw₁_le
  · let w₂ := (v u + min 1 b) / 2
    have hw₂_Ioo : w₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₂]; linarith [hvu_Ioo.1, hb, lt_min hvu_Ioo.2 hb],
       by dsimp [w₂]; linarith [hvu_Ioo.2, min_le_left 1 b]⟩
    have hw₂_gt : v u < w₂ := by dsimp [w₂]; linarith [hb, lt_min hvu_Ioo.2 hb]
    have hw₂b : w₂ < b := by dsimp [w₂]; linarith [hb, min_le_right 1 b]
    have hlt₂ : matchingIndex Q₁ u + k < matchingIndex Q₂ w₂ := by
      rw [← hvu_eq]; exact strictMonoOn_matchingIndex F₂ hvu_Ioo hw₂_Ioo hw₂_gt
    have hev₂ : ∀ᶠ n in atTop,
        0 < perturbedMatchingIndex Q₂ (c_seq n) w₂ -
          (perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n)) :=
      (((tendsto_perturbedMatchingIndex F₂ hw₂_Ioo).comp hc_lt).sub hrhs_lim)
        (Ioi_mem_nhds (sub_pos.mpr hlt₂))
    filter_upwards [hev_u, hev₂] with n huc h2
    have hvc_eq : perturbedRankMatch Q₁ Q₂ (c_seq n) u =
        sInf {w ∈ Ioo (0 : ℝ) 1 |
          perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n) ≤
            perturbedMatchingIndex Q₂ (c_seq n) w} := by
      unfold perturbedRankMatch
      rw [if_neg (not_le.mpr huc.1), if_neg (not_le.mpr huc.2)]
    rw [hvc_eq]
    have hbdd : BddBelow {w ∈ Ioo (0 : ℝ) 1 |
        perturbedMatchingIndex Q₁ (c_seq n) u + perturbedMatchingShift Q₁ Q₂ (c_seq n) ≤
          perturbedMatchingIndex Q₂ (c_seq n) w} := ⟨0, fun w hw ↦ hw.1.1.le⟩
    exact (csInf_le hbdd ⟨hw₂_Ioo, (sub_pos.mp h2).le⟩).trans_lt hw₂b

private lemma eventually_le_perturbedLowestRank₁_seq_of_lt (F₁ F₂ : RegularValueDist)
    {c_seq : ℕ → ℝ} {k : ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_lim : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop (𝓝 k))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hlt : ((matchingIndex F₁.quantileFn u + k : ℝ) : EReal) < lowerMatchingLimit F₂.quantileFn) :
    ∀ᶠ n in atTop, u ≤ perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn (c_seq n) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
  have hrhs_lim : Tendsto
      (fun n ↦ ((perturbedMatchingIndex Q₁ (c_seq n) u +
        perturbedMatchingShift Q₁ Q₂ (c_seq n) : ℝ) : EReal))
      atTop (𝓝 ((matchingIndex Q₁ u + k : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp
      (((tendsto_perturbedMatchingIndex F₁ hu).comp hc_lt).add hC_lim)
  have hev_lt : ∀ᶠ n in atTop,
      ((perturbedMatchingIndex Q₁ (c_seq n) u +
        perturbedMatchingShift Q₁ Q₂ (c_seq n) : ℝ) : EReal) < lowerMatchingLimit Q₂ :=
    hrhs_lim (Iio_mem_nhds hlt)
  filter_upwards [hev_lt] with n hlt_n
  have hc := hc_mem n
  have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
  have hiff_c := hcan.2.2.2.2.2.2.2.2.2.1 u hu
  have hle_lim := lowerMatchingLimit_le_lowerPerturbedMatchingLimit F₂ hc
  have hnlt : ¬ lowerPerturbedMatchingLimit Q₂ (c_seq n) <
      ((perturbedMatchingIndex Q₁ (c_seq n) u +
        perturbedMatchingShift Q₁ Q₂ (c_seq n) : ℝ) : EReal) :=
    not_lt.mpr (lt_of_lt_of_le hlt_n hle_lim).le
  have hnmem : u ∉ Ioo (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 := mt hiff_c.mpr hnlt
  by_contra hgt
  push Not at hgt
  exact hnmem ⟨hgt, hu.2⟩

private lemma asymPerturbedExposure₁_nonneg (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) :
    0 ≤ asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c w := by
  obtain ⟨_, _, _, _, hb_eq, _, hu₀_Ico, _, _, _, _, _, _, _, _, _, hb_zero, _, hb_mono, _⟩ :=
    asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
  rw [← hb_eq w hw]
  rcases le_or_gt w (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) with hle | hgt
  · rw [hb_zero w ⟨hw.1, hle⟩]
  · rw [← hb_zero (perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c) ⟨hu₀_Ico.1, le_rfl⟩]
    exact (hb_mono ⟨le_rfl, hu₀_Ico.2⟩ ⟨hgt.le, hw.2⟩ hgt).le

private lemma asymPerturbedExposure₁_eq_integral_zero (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c u =
      ∫ s in (0 : ℝ)..u,
        if s ≤ perturbedLowestRank₁ F₁.quantileFn F₂.quantileFn c then 0
        else c * F₂.quantileFn (perturbedRankMatch F₁.quantileFn F₂.quantileFn c s) /
          (1 - c * s) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀c := perturbedLowestRank₁ Q₁ Q₂ c
  let h_c : ℝ → ℝ := fun s ↦
    if s ≤ u₀c then 0 else c * Q₂ (perturbedRankMatch Q₁ Q₂ c s) / (1 - c * s)
  obtain ⟨_, _, _, _, _, _, hu₀c_Ico, hv₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _,
    hvc_cont, hvc_mono, hvc_maps, _, _, _, _, hvc_1, _⟩ :=
    asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
  by_cases hle : u ≤ u₀c
  · have hzero_on : ∀ s ∈ uIcc (0 : ℝ) u, h_c s = 0 := by
      intro s hs; rw [uIcc_of_le hu.1.le] at hs; exact if_pos (hs.2.trans hle)
    rw [asymPerturbedExposure₁, if_pos hle, intervalIntegral.integral_congr hzero_on,
      intervalIntegral.integral_zero]
  · push Not at hle
    have hint_1 : IntervalIntegrable h_c volume 0 u₀c := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀c_Ico.1]
      exact integrableOn_zero.congr_fun (fun s hs ↦ (if_pos hs.2.le).symm) measurableSet_Ioo
    have hint_2 : IntervalIntegrable h_c volume u₀c u := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle.le]
      have hcont_pos : ContinuousOn
          (fun s ↦ c * Q₂ (perturbedRankMatch Q₁ Q₂ c s) / (1 - c * s)) (Icc u₀c u) := by
        refine (continuousOn_const.mul (F₂.continuousOn_quantileFn.comp
          (hvc_cont.mono (Icc_subset_Icc_right hu.2.le)) ?_)).div
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
        · intro s hs
          have hm := hvc_maps ⟨hs.1, hs.2.trans hu.2.le⟩
          have hlt1 : perturbedRankMatch Q₁ Q₂ c s < 1 := by
            rw [← hvc_1]
            exact hvc_mono ⟨hs.1, hs.2.trans hu.2.le⟩ ⟨hu₀c_Ico.2.le, le_rfl⟩
              (hs.2.trans_lt hu.2)
          exact ⟨hv₀c_Ico.1.trans hm.1, hlt1⟩
        · intro s hs
          have h1cs : 0 < 1 - c * s := by
            nlinarith [hc.1, hc.2, hu₀c_Ico.1.trans hs.1, hs.2.trans hu.2.le]
          exact h1cs.ne'
      exact hcont_pos.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun
        (fun s hs ↦ (if_neg (not_le.mpr hs.1)).symm) measurableSet_Ioo
    change asymPerturbedExposure₁ Q₁ Q₂ c u = ∫ s in (0 : ℝ)..u, h_c s
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
    have hpart1 : ∫ s in (0 : ℝ)..u₀c, h_c s = 0 := by
      have hz : ∀ s ∈ uIcc (0 : ℝ) u₀c, h_c s = 0 := by
        intro s hs; rw [uIcc_of_le hu₀c_Ico.1] at hs; exact if_pos hs.2
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    have hpart2 : ∫ s in u₀c..u, h_c s =
        ∫ s in u₀c..u, c * Q₂ (perturbedRankMatch Q₁ Q₂ c s) / (1 - c * s) := by
      rw [intervalIntegral.integral_of_le hle.le, intervalIntegral.integral_of_le hle.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ if_neg (not_le.mpr hs.1)
    rw [hpart1, zero_add, hpart2, asymPerturbedExposure₁, if_neg (not_le.mpr hle)]

private lemma measurable_perturbedExposureIntegrand (F₁ F₂ : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀c := perturbedLowestRank₁ Q₁ Q₂ c
    AEStronglyMeasurable
      (fun s ↦ if s ≤ u₀c then 0
        else c * Q₂ (perturbedRankMatch Q₁ Q₂ c s) / (1 - c * s))
      (volume.restrict (uIoc (0 : ℝ) u)) := by
  intro Q₁ Q₂ u₀c
  obtain ⟨_, _, _, _, _, _, hu₀c_Ico, hv₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _,
    hvc_cont, hvc_mono, hvc_maps, _, _, _, _, hvc_1, _⟩ :=
    asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
  rw [uIoc_of_le hu.1.le]
  let f_pos : ℝ → ℝ :=
    (Icc u₀c u).piecewise (fun s ↦ c * Q₂ (perturbedRankMatch Q₁ Q₂ c s) / (1 - c * s))
      (fun _ ↦ 0)
  have hf_meas : Measurable f_pos := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_Icc
    refine (continuousOn_const.mul (F₂.continuousOn_quantileFn.comp
      (hvc_cont.mono (Icc_subset_Icc_right hu.2.le)) ?_)).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
    · intro s hs
      have hm := hvc_maps ⟨hs.1, hs.2.trans hu.2.le⟩
      have hlt1 : perturbedRankMatch Q₁ Q₂ c s < 1 := by
        rw [← hvc_1]
        exact hvc_mono ⟨hs.1, hs.2.trans hu.2.le⟩ ⟨hu₀c_Ico.2.le, le_rfl⟩ (hs.2.trans_lt hu.2)
      exact ⟨hv₀c_Ico.1.trans hm.1, hlt1⟩
    · intro s hs
      have h1cs : 0 < 1 - c * s := by
        nlinarith [hc.1, hc.2, hu₀c_Ico.1.trans hs.1, hs.2.trans hu.2.le]
      exact h1cs.ne'
  have hhc_meas : Measurable (fun s ↦ if s ≤ u₀c then (0 : ℝ) else f_pos s) :=
    Measurable.ite measurableSet_Iic measurable_const hf_meas
  refine hhc_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases hsc : s ≤ u₀c
  · simp [hsc]
  · have hs_mem : s ∈ Icc u₀c u := ⟨(lt_of_not_ge hsc).le, hs.2⟩
    simp [hsc, f_pos, piecewise_eq_of_mem _ _ _ hs_mem]

private lemma tendsto_asymPerturbedExposure₁_seq (F₁ F₂ : RegularValueDist)
    {c_seq : ℕ → ℝ} {k : ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_lim : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop (𝓝 k))
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n ↦ asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn (c_seq n) u)
      atTop (𝓝 (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u)) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v := shiftedRankMatch Q₁ Q₂ k
  obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
  obtain ⟨hspec, _, _, _, _⟩ := shiftedRankMatch_core_props F₁ F₂ hk
  rcases hu.1.eq_or_lt with rfl | hu_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards with n
    have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech (hc_mem n)
    have hu₀c_nn : 0 ≤ perturbedLowestRank₁ Q₁ Q₂ (c_seq n) := hcan.2.2.2.2.2.2.1.1
    dsimp only [Q₁, Q₂] at hu₀c_nn
    simp [asymPerturbedExposure₁, shiftedExposure₁, hu₀c_nn, hu₀_Ico.1]
  · have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, hu.2⟩
    let h_n : ℕ → ℝ → ℝ := fun n s ↦
      if s ≤ perturbedLowestRank₁ Q₁ Q₂ (c_seq n) then 0
      else c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) / (1 - c_seq n * s)
    let h_lim : ℝ → ℝ := fun s ↦ if s ≤ u₀ then 0 else Q₂ (v s) / (1 - s)
    have h_int_lim : shiftedExposure₁ Q₁ Q₂ k u = ∫ s in (0 : ℝ)..u, h_lim s := by
      by_cases hle : u ≤ u₀
      · have hz : ∀ s ∈ uIcc (0 : ℝ) u, h_lim s = 0 := by
          intro s hs; rw [uIcc_of_le hu_pos.le] at hs; exact if_pos (hs.2.trans hle)
        rw [shiftedExposure₁, if_pos hle, intervalIntegral.integral_congr hz,
          intervalIntegral.integral_zero]
      · push Not at hle
        have hint_1 : IntervalIntegrable h_lim volume 0 u₀ := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀_Ico.1]
          exact integrableOn_zero.congr_fun (fun s hs ↦ (if_pos hs.2.le).symm) measurableSet_Ioo
        have hint_2 : IntervalIntegrable h_lim volume u₀ u := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle.le]
          exact (integrableOn_shiftedExposureIntegrand F₁ F₂ hk ⟨hle.le, hu.2⟩).congr_fun
            (fun s hs ↦ (if_neg (not_le.mpr hs.1)).symm) measurableSet_Ioo
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
        have hpart1 : ∫ s in (0 : ℝ)..u₀, h_lim s = 0 := by
          have hz : ∀ s ∈ uIcc (0 : ℝ) u₀, h_lim s = 0 := by
            intro s hs; rw [uIcc_of_le hu₀_Ico.1] at hs; exact if_pos hs.2
          rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
        have hpart2 : ∫ s in u₀..u, h_lim s = ∫ s in u₀..u, Q₂ (v s) / (1 - s) := by
          rw [intervalIntegral.integral_of_le hle.le, intervalIntegral.integral_of_le hle.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ if_neg (not_le.mpr hs.1)
        rw [hpart1, zero_add, hpart2, shiftedExposure₁, if_neg (not_le.mpr hle)]
    let u_hi := (max u₀ u + 1) / 2
    have hu_hi_esc : u_hi ∈ Ioo u₀ 1 :=
      ⟨by dsimp [u_hi]; linarith [hu₀_Ico.2, hu.2, le_max_left u₀ u],
       by dsimp [u_hi]; linarith [hu₀_Ico.2, hu.2, max_lt hu₀_Ico.2 hu.2]⟩
    have hu_lt_hi : u < u_hi := by
      dsimp [u_hi]; linarith [hu₀_Ico.2, hu.2, le_max_right u₀ u]
    have hv_uhi := (hspec u_hi hu_hi_esc).1
    have hv_uhi_pos : 0 < v u_hi := hv₀_Ico.1.trans_lt hv_uhi.1
    let w_top := (v u_hi + 1) / 2
    have hw_top_Ioo : w_top ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w_top]; linarith [hv_uhi_pos],
       by dsimp [w_top]; linarith [hv_uhi.2]⟩
    have hv_lt_wtop : v u_hi < w_top := by dsimp [w_top]; linarith [hv_uhi.2]
    obtain ⟨hev_uhi, htend_uhi⟩ :=
      eventually_perturbedRankMatch_seq_and_tendsto F₁ F₂ hc_mem hc_lim hC_lim hk hu_hi_esc
    have hev_wtop : ∀ᶠ n in atTop,
        perturbedRankMatch Q₁ Q₂ (c_seq n) u_hi < w_top :=
      htend_uhi (Iio_mem_nhds hv_lt_wtop)
    let B := Q₂ w_top / (1 - u)
    have hB_nn : 0 ≤ B :=
      div_nonneg (quantileFn_pos_of_mem_Ioo F₂ hw_top_Ioo).le (sub_pos.mpr hu.2).le
    rw [h_int_lim]
    have hdct : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..u, h_n n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..u, h_lim s)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      · exact Eventually.of_forall fun n ↦
          measurable_perturbedExposureIntegrand F₁ F₂ (hc_mem n) hu_Ioo
      · filter_upwards [hev_uhi, hev_wtop] with n huhi_n hwtop_n
        have hc := hc_mem n
        obtain ⟨_, _, _, _, _, _, _, hv₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _,
          _, hvc_mono, hvc_maps, _⟩ := asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
        filter_upwards with s hs
        rw [uIoc_of_le hu_pos.le] at hs
        have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
        by_cases hsc : s ≤ perturbedLowestRank₁ Q₁ Q₂ (c_seq n)
        · simp only [h_n, if_pos hsc, norm_zero]
          exact hB_nn
        · simp only [h_n, if_neg hsc]
          have hs_mem : s ∈ Icc (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 :=
            ⟨(lt_of_not_ge hsc).le, hs.2.trans hu.2.le⟩
          have huhi_mem : u_hi ∈ Icc (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 :=
            ⟨huhi_n.1.le, huhi_n.2.le⟩
          have hm := hvc_maps hs_mem
          have hvc_le_wtop : perturbedRankMatch Q₁ Q₂ (c_seq n) s < w_top :=
            (hvc_mono.monotoneOn hs_mem huhi_mem (hs.2.trans hu_lt_hi.le)).trans_lt hwtop_n
          have hvc_Ico : perturbedRankMatch Q₁ Q₂ (c_seq n) s ∈ Ico (0 : ℝ) 1 :=
            ⟨hv₀c_Ico.1.trans hm.1, hvc_le_wtop.trans hw_top_Ioo.2⟩
          have hq_nn : 0 ≤ Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) :=
            quantileFn_nonneg_of_mem_Ico F₂ hvc_Ico
          have hq_le : Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) ≤ Q₂ w_top :=
            F₂.strictMonoOn_quantileFn.monotoneOn hvc_Ico ⟨hw_top_Ioo.1.le, hw_top_Ioo.2⟩
              hvc_le_wtop.le
          have h1cs_ge : 1 - u ≤ 1 - c_seq n * s := by nlinarith [hc.1, hc.2, hs.1, hs.2]
          have hnum_nn : 0 ≤ c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) :=
            mul_nonneg hc.1.le hq_nn
          have hnum_le : c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) ≤ Q₂ w_top := by
            nlinarith [hc.1, hc.2, hq_nn, hq_le]
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn (h1u_pos.le.trans h1cs_ge))]
          exact (div_le_div_of_nonneg_left hnum_nn h1u_pos h1cs_ge).trans
            (div_le_div_of_nonneg_right hnum_le h1u_pos.le)
      · exact intervalIntegrable_const
      · have hae_u : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ u := ae_iff.mpr (by simp)
        have hae_u₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ u₀ := ae_iff.mpr (by simp)
        filter_upwards [hae_u, hae_u₀] with s hsu hsu₀ hs
        rw [uIoc_of_le hu_pos.le] at hs
        have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, (lt_of_le_of_ne hs.2 hsu).trans hu.2⟩
        rcases lt_or_gt_of_ne hsu₀ with hslt | hsgt
        · have hu₀_pos : 0 < u₀ := hs.1.trans hslt
          have heq_lim := lowerMatchingLimit_eq_of_shiftedLowestRank₁_pos F₁ F₂ hk hu₀_pos
          have hlt_idx := strictMonoOn_matchingIndex F₁ hs_Ioo ⟨hu₀_pos, hu₀_Ico.2⟩ hslt
          have hlt_ereal : ((matchingIndex Q₁ s + k : ℝ) : EReal) < lowerMatchingLimit Q₂ := by
            rw [heq_lim]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
          have hev_le :=
            eventually_le_perturbedLowestRank₁_seq_of_lt F₁ F₂ hc_mem hc_lim hC_lim hs_Ioo
              hlt_ereal
          rw [show h_lim s = 0 from if_pos hslt.le]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev_le] with n hn_le
          exact (if_pos hn_le).symm
        · have hs_esc : s ∈ Ioo u₀ 1 := ⟨hsgt, hs_Ioo.2⟩
          obtain ⟨hev_gt, htend_vc⟩ :=
            eventually_perturbedRankMatch_seq_and_tendsto F₁ F₂ hc_mem hc_lim hC_lim hk hs_esc
          have hvs := (hspec s hs_esc).1
          have hvs_Ioo : v s ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hvs.1, hvs.2⟩
          have hq_cont : ContinuousAt Q₂ (v s) :=
            F₂.continuousOn_quantileFn.continuousAt (Ico_mem_nhds hvs_Ioo.1 hvs_Ioo.2)
          have hlim_pos : Tendsto
              (fun n ↦ c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) / (1 - c_seq n * s))
              atTop (𝓝 (Q₂ (v s) / (1 - s))) := by
            have hnum := hc_lim.mul (hq_cont.tendsto.comp htend_vc)
            have hden : Tendsto (fun n ↦ 1 - c_seq n * s) atTop (𝓝 (1 - 1 * s)) :=
              tendsto_const_nhds.sub (hc_lim.mul tendsto_const_nhds)
            dsimp only [Q₁, Q₂] at hnum ⊢
            have hdiv := hnum.div hden (by rw [one_mul]; exact (sub_pos.mpr hs_Ioo.2).ne')
            rw [one_mul, one_mul] at hdiv
            exact hdiv
          rw [show h_lim s = Q₂ (v s) / (1 - s) from if_neg (not_le.mpr hsgt)]
          refine hlim_pos.congr' ?_
          filter_upwards [hev_gt] with n hn_gt
          exact (if_neg (not_le.mpr hn_gt.1)).symm
    refine hdct.congr' ?_
    filter_upwards with n
    exact (asymPerturbedExposure₁_eq_integral_zero F₁ F₂ (hc_mem n) hu_Ioo).symm

private def unitOpenMeasure' : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitOpenMeasure' :=
  ⟨by rw [unitOpenMeasure', Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private def clampedQuantile' (F : RegularValueDist) : ℝ → ℝ :=
  (Ico (0 : ℝ) 1).piecewise F.quantileFn (fun _ ↦ 0)

private lemma measurable_clampedQuantile' (F : RegularValueDist) :
    Measurable (clampedQuantile' F) :=
  F.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico

private lemma map_clampedQuantile_eq' (F : RegularValueDist) :
    unitOpenMeasure'.map (clampedQuantile' F) = F.μ := by
  have hae : clampedQuantile' F =ᵐ[unitOpenMeasure'] F.quantileFn := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact piecewise_eq_of_mem _ _ _ ⟨hu.1.le, hu.2⟩
  rw [Measure.map_congr hae]
  exact map_quantile_eq F.measure_compl_Ici_θMin

private lemma prod_map_clampedQuantile_eq₂' (F₁ F₂ : RegularValueDist) :
    (unitOpenMeasure'.prod unitOpenMeasure').map
      (Prod.map (clampedQuantile' F₁) (clampedQuantile' F₂)) = F₁.μ.prod F₂.μ := by
  rw [← Measure.map_prod_map unitOpenMeasure' unitOpenMeasure'
    (measurable_clampedQuantile' F₁) (measurable_clampedQuantile' F₂),
    map_clampedQuantile_eq', map_clampedQuantile_eq']

private lemma ae_mem_prod_unitOpen' :
    ∀ᵐ p ∂(unitOpenMeasure'.prod unitOpenMeasure'),
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : unitOpenMeasure' (Ioo (0 : ℝ) 1) = 1 := by
    rw [unitOpenMeasure', Measure.restrict_apply_self, Real.volume_Ioo]; norm_num
  have hprod : (unitOpenMeasure'.prod unitOpenMeasure') (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, h1, mul_one]
  refine ae_iff.mpr ?_
  have hcompl : {p : ℝ × ℝ | ¬(p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1)} =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ := rfl
  rw [hcompl, measure_compl (measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _),
    measure_univ, hprod, tsub_self]

private lemma asymPerturbedExtendedStrategy₁_quantileFn_Ioo (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    asymPerturbedExtendedStrategy₁ G F₁ F₂ c (F₁.quantileFn w) =
      ENNReal.ofReal (G.invHazardClock
        (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c w)) := by
  have hq := F₁.quantileFn_mem_interiorInterval hw
  have _ := hc
  rw [asymPerturbedExtendedStrategy₁, if_neg (not_lt.mpr hq.1.le),
    asymPerturbedPhysicalStrategy₁, F₁.cdfFn_quantileFn ⟨hw.1.le, hw.2⟩]

private lemma strategyPeaceProb_asymPerturbed_eq_unitOpen (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {r₁ r₂ : ℝ → ℝ≥0∞} (heq : IsAsymPerturbedEquilibrium G F₁ F₂ c r₁ r₂) :
    strategyPeaceProb G F₁.μ F₂.μ r₁ r₂ =
      ∫ p : ℝ × ℝ,
        Real.exp (-min (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c p.1)
          (asymPerturbedExposure₂ F₁.quantileFn F₂.quantileFn c p.2))
        ∂(unitOpenMeasure'.prod unitOpenMeasure') := by
  have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
  have huniq := hcan.2.1 r₁ r₂ heq
  rw [strategyPeaceProb_eq_integral_extSurvivalFn G F₁.μ F₂.μ heq.1 heq.2.1]
  let φ := Prod.map (clampedQuantile' F₁) (clampedQuantile' F₂)
  have hφ_meas : Measurable φ :=
    (measurable_clampedQuantile' F₁).prodMap (measurable_clampedQuantile' F₂)
  have hH_meas : Measurable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (r₁ θ.1) (r₂ θ.2))) :=
    G.continuous_extSurvivalFn.measurable.comp
      ((heq.1.comp measurable_fst).min (heq.2.1.comp measurable_snd))
  rw [← prod_map_clampedQuantile_eq₂' F₁ F₂,
    integral_map hφ_meas.aemeasurable
      (by rw [prod_map_clampedQuantile_eq₂' F₁ F₂]; exact hH_meas.aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_prod_unitOpen'] with p hp
  have hq1_eq : (φ p).1 = F₁.quantileFn p.1 := by
    change clampedQuantile' F₁ p.1 = F₁.quantileFn p.1
    exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.1.1.le, hp.1.2⟩
  have hq2_eq : (φ p).2 = F₂.quantileFn p.2 := by
    change clampedQuantile' F₂ p.2 = F₂.quantileFn p.2
    exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.2.1.le, hp.2.2⟩
  have hq1_int := F₁.quantileFn_mem_interiorInterval hp.1
  have hq2_int := F₂.quantileFn_mem_interiorInterval hp.2
  have hr1 : r₁ (F₁.quantileFn p.1) =
      ENNReal.ofReal (G.invHazardClock
        (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c p.1)) :=
    (huniq.1 ⟨hq1_int.1, hq1_int.2.le⟩).trans
      (asymPerturbedExtendedStrategy₁_quantileFn_Ioo G F₁ F₂ hc hp.1)
  have hr2 : r₂ (F₂.quantileFn p.2) =
      ENNReal.ofReal (G.invHazardClock
        (asymPerturbedExposure₂ F₁.quantileFn F₂.quantileFn c p.2)) :=
    (huniq.2 ⟨hq2_int.1, hq2_int.2.le⟩).trans
      (asymPerturbedExtendedStrategy₁_quantileFn_Ioo G F₂ F₁ hc hp.2)
  have hb1_nn : 0 ≤ asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c p.1 :=
    asymPerturbedExposure₁_nonneg F₁ F₂ hc ⟨hp.1.1.le, hp.1.2⟩
  have hb2_nn : 0 ≤ asymPerturbedExposure₂ F₁.quantileFn F₂.quantileFn c p.2 :=
    asymPerturbedExposure₁_nonneg F₂ F₁ hc ⟨hp.2.1.le, hp.2.2⟩
  change G.extSurvivalFn (min (r₁ (φ p).1) (r₂ (φ p).2)) = _
  rw [hq1_eq, hq2_eq, hr1, hr2]
  have hmin_eq : min (ENNReal.ofReal (G.invHazardClock
        (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c p.1)))
      (ENNReal.ofReal (G.invHazardClock
        (asymPerturbedExposure₂ F₁.quantileFn F₂.quantileFn c p.2))) =
      ENNReal.ofReal (G.invHazardClock
        (min (asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c p.1)
          (asymPerturbedExposure₂ F₁.quantileFn F₂.quantileFn c p.2))) := by
    by_cases hle : asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c p.1 ≤
        asymPerturbedExposure₂ F₁.quantileFn F₂.quantileFn c p.2
    · have hτ := G.strictMonoOn_invHazardClock.monotoneOn hb1_nn hb2_nn hle
      rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hτ)]
    · have hle' := le_of_not_ge hle
      have hτ := G.strictMonoOn_invHazardClock.monotoneOn hb2_nn hb1_nn hle'
      rw [min_eq_right hle', min_eq_right (ENNReal.ofReal_le_ofReal hτ)]
  have hmin_nn := le_min hb1_nn hb2_nn
  rw [hmin_eq, EscalationTech.extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (G.invHazardClock_nonneg hmin_nn),
    G.survivalFn_invHazardClock hmin_nn]

private lemma shiftedPeaceProb_eq_unitOpen (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {k : ℝ} (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    shiftedPeaceProb G F₁ F₂ k =
      ∫ p : ℝ × ℝ,
        Real.exp (-min (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k p.1)
          (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k p.2))
        ∂(unitOpenMeasure'.prod unitOpenMeasure') := by
  let σ₁ := shiftedExtendedStrategy₁ G F₁ F₂ k
  let σ₂ := shiftedExtendedStrategy₂ G F₁ F₂ k
  have hσ₁_meas : Measurable σ₁ := measurable_shiftedExtendedStrategy₁ G F₁ F₂ hk
  have hσ₂_meas : Measurable σ₂ := measurable_shiftedExtendedStrategy₁ G F₂ F₁ hk.symm
  rw [shiftedPeaceProb, strategyPeaceProb_eq_integral_extSurvivalFn G F₁.μ F₂.μ hσ₁_meas hσ₂_meas]
  let φ := Prod.map (clampedQuantile' F₁) (clampedQuantile' F₂)
  have hφ_meas : Measurable φ :=
    (measurable_clampedQuantile' F₁).prodMap (measurable_clampedQuantile' F₂)
  have hH_meas : Measurable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₁ θ.1) (σ₂ θ.2))) :=
    G.continuous_extSurvivalFn.measurable.comp
      ((hσ₁_meas.comp measurable_fst).min (hσ₂_meas.comp measurable_snd))
  rw [← prod_map_clampedQuantile_eq₂' F₁ F₂,
    integral_map hφ_meas.aemeasurable
      (by rw [prod_map_clampedQuantile_eq₂' F₁ F₂]; exact hH_meas.aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_prod_unitOpen'] with p hp
  have hq1_eq : (φ p).1 = F₁.quantileFn p.1 := by
    change clampedQuantile' F₁ p.1 = F₁.quantileFn p.1
    exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.1.1.le, hp.1.2⟩
  have hq2_eq : (φ p).2 = F₂.quantileFn p.2 := by
    change clampedQuantile' F₂ p.2 = F₂.quantileFn p.2
    exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.2.1.le, hp.2.2⟩
  have hq1_ho := F₁.quantileFn_mem_halfOpenSupport ⟨hp.1.1.le, hp.1.2⟩
  have hq2_ho := F₂.quantileFn_mem_halfOpenSupport ⟨hp.2.1.le, hp.2.2⟩
  have hb1_nn : 0 ≤ shiftedExposure₁ F₁.quantileFn F₂.quantileFn k p.1 :=
    (shiftedExposure₁_props F₁ F₂ hk).2.1 p.1 hp.1.2
  have hb2_nn : 0 ≤ shiftedExposure₂ F₁.quantileFn F₂.quantileFn k p.2 :=
    (shiftedExposure₁_props F₂ F₁ hk.symm).2.1 p.2 hp.2.2
  have hσ1_p : σ₁ (F₁.quantileFn p.1) =
      ENNReal.ofReal (G.invHazardClock (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k p.1)) := by
    simp [σ₁, shiftedExtendedStrategy₁, toExtendedStrategy, not_lt.mpr hq1_ho.1, hq1_ho.2,
      shiftedPhysicalStrategy₁, F₁.cdfFn_quantileFn ⟨hp.1.1.le, hp.1.2⟩]
  have hσ2_p : σ₂ (F₂.quantileFn p.2) =
      ENNReal.ofReal (G.invHazardClock (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k p.2)) := by
    simp [σ₂, shiftedExtendedStrategy₂, toExtendedStrategy,
      not_lt.mpr hq2_ho.1, hq2_ho.2, shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁,
      F₂.cdfFn_quantileFn ⟨hp.2.1.le, hp.2.2⟩, shiftedExposure₂]
  change G.extSurvivalFn (min (σ₁ (φ p).1) (σ₂ (φ p).2)) = _
  rw [hq1_eq, hq2_eq, hσ1_p, hσ2_p]
  have hmin_eq : min (ENNReal.ofReal (G.invHazardClock
        (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k p.1)))
      (ENNReal.ofReal (G.invHazardClock
        (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k p.2))) =
      ENNReal.ofReal (G.invHazardClock
        (min (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k p.1)
          (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k p.2))) := by
    by_cases hle : shiftedExposure₁ F₁.quantileFn F₂.quantileFn k p.1 ≤
        shiftedExposure₂ F₁.quantileFn F₂.quantileFn k p.2
    · have hτ := G.strictMonoOn_invHazardClock.monotoneOn hb1_nn hb2_nn hle
      rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hτ)]
    · have hle' := le_of_not_ge hle
      have hτ := G.strictMonoOn_invHazardClock.monotoneOn hb2_nn hb1_nn hle'
      rw [min_eq_right hle', min_eq_right (ENNReal.ofReal_le_ofReal hτ)]
  have hmin_nn := le_min hb1_nn hb2_nn
  rw [hmin_eq, EscalationTech.extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (G.invHazardClock_nonneg hmin_nn),
    G.survivalFn_invHazardClock hmin_nn]

private lemma tendsto_perturbedStrategyPeaceProb_of_strategyPeaceProb (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c_seq : ℕ → ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    {s₁ s₂ : ℝ → ℝ → ℝ≥0∞} {q_lim : ℝ}
    (hq : Tendsto (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (s₁ (c_seq n)) (s₂ (c_seq n)))
      atTop (𝓝 q_lim)) :
    Tendsto (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n)
      (s₁ (c_seq n)) (s₂ (c_seq n))) atTop (𝓝 q_lim) := by
  have hprob_bdd : ∀ a b : ℝ → ℝ≥0∞, 0 ≤ strategyPeaceProb G F₁.μ F₂.μ a b ∧
      strategyPeaceProb G F₁.μ F₂.μ a b ≤ 1 := fun a b ↦
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have h_wild : ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ 1) →
      Tendsto (fun n ↦ c_seq n * (1 - c_seq n) * f n) atTop (𝓝 0) := by
    intro f hf
    have h0 : Tendsto (fun n ↦ c_seq n * (1 - c_seq n)) atTop (𝓝 0) := by
      simpa using hc_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hc_lim)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_) h0
    · exact mul_nonneg (mul_nonneg (hc_mem n).1.le (sub_pos.mpr (hc_mem n).2).le) (hf n).1
    · calc c_seq n * (1 - c_seq n) * f n ≤ c_seq n * (1 - c_seq n) * 1 :=
          mul_le_mul_of_nonneg_left (hf n).2
            (mul_nonneg (hc_mem n).1.le (sub_pos.mpr (hc_mem n).2).le)
        _ = c_seq n * (1 - c_seq n) := mul_one _
  have ht1 : Tendsto (fun n ↦ (c_seq n) ^ 2 *
      strategyPeaceProb G F₁.μ F₂.μ (s₁ (c_seq n)) (s₂ (c_seq n))) atTop (𝓝 q_lim) := by
    simpa using (hc_lim.pow 2).mul hq
  have ht2 := h_wild (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (s₁ (c_seq n)) (fun _ ↦ ⊤))
    (fun n ↦ hprob_bdd _ _)
  have ht3 : Tendsto (fun n ↦ (1 - c_seq n) * c_seq n *
      strategyPeaceProb G F₁.μ F₂.μ (fun _ ↦ ⊤) (s₂ (c_seq n))) atTop (𝓝 0) := by
    have h := h_wild (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (fun _ ↦ ⊤) (s₂ (c_seq n)))
      (fun n ↦ hprob_bdd _ _)
    exact h.congr fun n ↦ by ring
  simpa [perturbedStrategyPeaceProb] using (ht1.add ht2).add ht3

private lemma sequential_convergence_to_shifted (F₁ F₂ : RegularValueDist) (G : EscalationTech)
    {c_seq : ℕ → ℝ} {k : ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_lim : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop (𝓝 k))
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {s₁ s₂ : ℝ → ℝ → ℝ≥0∞}
    (heq : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    let b₁ := shiftedExposure₁ Q₁ Q₂ k
    let b₂ := shiftedExposure₂ Q₁ Q₂ k
    (∀ u ∈ Ioo u₀ 1,
      Tendsto
        (fun n ↦ sInf {w ∈ Ioo (0 : ℝ) 1 | s₁ (c_seq n) (Q₁ u) ≤ s₂ (c_seq n) (Q₂ w)})
        atTop (𝓝 (v u))) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal) atTop (𝓝 (b₁ u))) ∧
      (∀ w ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal) atTop (𝓝 (b₂ w))) ∧
      Tendsto
        (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n)
          (s₁ (c_seq n)) (s₂ (c_seq n)))
        atTop (𝓝 (shiftedPeaceProb G F₁ F₂ k)) := by
  intro Q₁ Q₂ u₀ v b₁ b₂
  obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
  have hC_symm : Tendsto (fun n ↦ perturbedMatchingShift Q₂ Q₁ (c_seq n)) atTop (𝓝 (-k)) := by
    have heq_s : (fun n ↦ perturbedMatchingShift Q₂ Q₁ (c_seq n)) =
        fun n ↦ -perturbedMatchingShift Q₁ Q₂ (c_seq n) := by
      ext n; exact perturbedMatchingShift_symm Q₁ Q₂ (c_seq n)
    rw [heq_s]
    exact hC_lim.neg
  have hb₁_seq : ∀ u ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal) atTop (𝓝 (b₁ u)) := by
    intro u hu
    refine (tendsto_asymPerturbedExposure₁_seq F₁ F₂ hc_mem hc_lim hC_lim hk
      ⟨hu.1.le, hu.2⟩).congr' ?_
    filter_upwards with n
    have hc := hc_mem n
    have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
    have hq_int := F₁.quantileFn_mem_interiorInterval hu
    have huniq := (hcan.2.1 (s₁ (c_seq n)) (s₂ (c_seq n)) (heq _ hc)).1 ⟨hq_int.1, hq_int.2.le⟩
    rw [huniq]
    exact (hcan.2.2.2.2.1 u ⟨hu.1.le, hu.2⟩).symm
  have hb₂_seq : ∀ w ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal) atTop (𝓝 (b₂ w)) := by
    intro w hw
    refine (tendsto_asymPerturbedExposure₁_seq F₂ F₁ hc_mem hc_lim hC_symm hk.symm
      ⟨hw.1.le, hw.2⟩).congr' ?_
    filter_upwards with n
    have hc := hc_mem n
    have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
    have hq_int := F₂.quantileFn_mem_interiorInterval hw
    have huniq := (hcan.2.1 (s₁ (c_seq n)) (s₂ (c_seq n)) (heq _ hc)).2 ⟨hq_int.1, hq_int.2.le⟩
    rw [huniq]
    exact (hcan.2.2.2.2.2.1 w ⟨hw.1.le, hw.2⟩).symm
  have hv_seq : ∀ u ∈ Ioo u₀ 1,
      Tendsto (fun n ↦ sInf {w ∈ Ioo (0 : ℝ) 1 | s₁ (c_seq n) (Q₁ u) ≤ s₂ (c_seq n) (Q₂ w)})
        atTop (𝓝 (v u)) := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu.1, hu.2⟩
    obtain ⟨hev_u, htend_vc⟩ :=
      eventually_perturbedRankMatch_seq_and_tendsto F₁ F₂ hc_mem hc_lim hC_lim hk hu
    refine htend_vc.congr' ?_
    filter_upwards [hev_u] with n huc
    have hc := hc_mem n
    obtain ⟨_, huniq, _, _, hb₁_eq, hb₂_eq, hu₀c_Ico, hv₀c_Ico, _, _,
      _, _, _, _, _, _, hb₁_zero, hb₂_zero, hb₁_mono, hb₂_mono, _, hvc_mono,
      _, _, _, _, hvc_u₀, hvc_1, _, hb_match, _, _⟩ :=
      asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
    let v_c := perturbedRankMatch Q₁ Q₂ (c_seq n)
    have hvc_Ioo : v_c u ∈ Ioo (perturbedLowestRank₂ Q₁ Q₂ (c_seq n)) 1 := by
      refine ⟨?_, ?_⟩
      · rw [← hvc_u₀]
        exact hvc_mono ⟨le_rfl, hu₀c_Ico.2.le⟩ ⟨huc.1.le, huc.2.le⟩ huc.1
      · rw [← hvc_1]
        exact hvc_mono ⟨huc.1.le, huc.2.le⟩ ⟨hu₀c_Ico.2.le, le_rfl⟩ huc.2
    have hb₁_pos : 0 < asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u := by
      rw [← hb₁_eq u ⟨hu_Ioo.1.le, hu_Ioo.2⟩,
        ← hb₁_zero (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) ⟨hu₀c_Ico.1, le_rfl⟩]
      exact hb₁_mono ⟨le_rfl, hu₀c_Ico.2⟩ ⟨huc.1.le, huc.2⟩ huc.1
    have hb_eq_vc : asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u =
        asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) (v_c u) := by
      rw [← hb₁_eq u ⟨hu_Ioo.1.le, hu_Ioo.2⟩,
        ← hb₂_eq (v_c u) ⟨hv₀c_Ico.1.trans hvc_Ioo.1.le, hvc_Ioo.2⟩]
      exact (hb_match u huc).1
    have hset : {w ∈ Ioo (0 : ℝ) 1 | s₁ (c_seq n) (Q₁ u) ≤ s₂ (c_seq n) (Q₂ w)} =
        Ico (v_c u) 1 := by
      ext w
      simp only [mem_Ioo, mem_Ico]
      refine ⟨fun ⟨hw, hle⟩ ↦ ⟨?_, hw.2⟩, fun ⟨hle, hw2⟩ ↦ ?_⟩
      · have hq1 := F₁.quantileFn_mem_interiorInterval hu_Ioo
        have hq2 := F₂.quantileFn_mem_interiorInterval hw
        have hs1 := (huniq (s₁ (c_seq n)) (s₂ (c_seq n)) (heq _ hc)).1 ⟨hq1.1, hq1.2.le⟩
        have hs2 := (huniq (s₁ (c_seq n)) (s₂ (c_seq n)) (heq _ hc)).2 ⟨hq2.1, hq2.2.le⟩
        rw [hs1, hs2, asymPerturbedExtendedStrategy₁_quantileFn_Ioo G F₁ F₂ hc hu_Ioo,
          show asymPerturbedExtendedStrategy₂ G F₁ F₂ (c_seq n) =
            asymPerturbedExtendedStrategy₁ G F₂ F₁ (c_seq n) from rfl,
          asymPerturbedExtendedStrategy₁_quantileFn_Ioo G F₂ F₁ hc hw] at hle
        have hb₂_nn := asymPerturbedExposure₁_nonneg F₂ F₁ hc ⟨hw.1.le, hw.2⟩
        have hinv_le : G.invHazardClock (asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u) ≤
            G.invHazardClock (asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) w) :=
          (ENNReal.ofReal_le_ofReal_iff (G.invHazardClock_nonneg hb₂_nn)).mp hle
        have hb_le : asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u ≤
            asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) w :=
          (G.strictMonoOn_invHazardClock.le_iff_le hb₁_pos.le hb₂_nn).mp hinv_le
        by_cases hw_v₀ : w ≤ perturbedLowestRank₂ Q₁ Q₂ (c_seq n)
        · have hb₂0 : asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) w = 0 := by
            rw [← hb₂_eq w ⟨hw.1.le, hw.2⟩, hb₂_zero w ⟨hw.1.le, hw_v₀⟩]
          linarith
        · push Not at hw_v₀
          rw [hb_eq_vc, ← hb₂_eq (v_c u) ⟨hv₀c_Ico.1.trans hvc_Ioo.1.le, hvc_Ioo.2⟩,
            ← hb₂_eq w ⟨hw.1.le, hw.2⟩] at hb_le
          exact (hb₂_mono.le_iff_le ⟨hvc_Ioo.1.le, hvc_Ioo.2⟩ ⟨hw_v₀.le, hw.2⟩).mp hb_le
      · have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨(hv₀c_Ico.1.trans_lt hvc_Ioo.1).trans_le hle, hw2⟩
        refine ⟨hw_Ioo, ?_⟩
        have hq1 := F₁.quantileFn_mem_interiorInterval hu_Ioo
        have hq2 := F₂.quantileFn_mem_interiorInterval hw_Ioo
        have hs1 := (huniq (s₁ (c_seq n)) (s₂ (c_seq n)) (heq _ hc)).1 ⟨hq1.1, hq1.2.le⟩
        have hs2 := (huniq (s₁ (c_seq n)) (s₂ (c_seq n)) (heq _ hc)).2 ⟨hq2.1, hq2.2.le⟩
        rw [hs1, hs2, asymPerturbedExtendedStrategy₁_quantileFn_Ioo G F₁ F₂ hc hu_Ioo,
          show asymPerturbedExtendedStrategy₂ G F₁ F₂ (c_seq n) =
            asymPerturbedExtendedStrategy₁ G F₂ F₁ (c_seq n) from rfl,
          asymPerturbedExtendedStrategy₁_quantileFn_Ioo G F₂ F₁ hc hw_Ioo]
        have hb_le : asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u ≤
            asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) w := by
          rw [hb_eq_vc, ← hb₂_eq (v_c u) ⟨hv₀c_Ico.1.trans hvc_Ioo.1.le, hvc_Ioo.2⟩,
            ← hb₂_eq w ⟨hw_Ioo.1.le, hw_Ioo.2⟩]
          exact hb₂_mono.monotoneOn ⟨hvc_Ioo.1.le, hvc_Ioo.2⟩
            ⟨hvc_Ioo.1.le.trans hle, hw_Ioo.2⟩ hle
        exact ENNReal.ofReal_le_ofReal
          (G.strictMonoOn_invHazardClock.monotoneOn hb₁_pos.le (hb₁_pos.le.trans hb_le) hb_le)
    rw [hset, csInf_Ico hvc_Ioo.2]
  have hpeace_seq : Tendsto
      (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (s₁ (c_seq n)) (s₂ (c_seq n)))
      atTop (𝓝 (shiftedPeaceProb G F₁ F₂ k)) := by
    rw [shiftedPeaceProb_eq_unitOpen G F₁ F₂ hk]
    have hcongr_n : (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (s₁ (c_seq n)) (s₂ (c_seq n))) =
        fun n ↦ ∫ p : ℝ × ℝ,
          Real.exp (-min (asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) p.1)
            (asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) p.2))
          ∂(unitOpenMeasure'.prod unitOpenMeasure') := by
      ext n
      exact strategyPeaceProb_asymPerturbed_eq_unitOpen G F₁ F₂ (hc_mem n) (heq _ (hc_mem n))
    rw [hcongr_n]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · refine Eventually.of_forall fun n ↦ ?_
      have hc := hc_mem n
      obtain ⟨_, _, _, _, hb₁_eq, hb₂_eq, _, _, _, _, hb1_cont, hb2_cont, _⟩ :=
        asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
      have hb1_c : ContinuousOn (asymPerturbedExposure₁ Q₁ Q₂ (c_seq n)) (Ico 0 1) :=
        hb1_cont.congr fun u hu ↦ (hb₁_eq u hu).symm
      have hb2_c : ContinuousOn (asymPerturbedExposure₂ Q₁ Q₂ (c_seq n)) (Ico 0 1) :=
        hb2_cont.congr fun w hw ↦ (hb₂_eq w hw).symm
      let cb1 := (Ico (0 : ℝ) 1).piecewise (asymPerturbedExposure₁ Q₁ Q₂ (c_seq n)) (fun _ ↦ 0)
      let cb2 := (Ico (0 : ℝ) 1).piecewise (asymPerturbedExposure₂ Q₁ Q₂ (c_seq n)) (fun _ ↦ 0)
      have hm1 : Measurable cb1 := hb1_c.measurable_piecewise continuousOn_const measurableSet_Ico
      have hm2 : Measurable cb2 := hb2_c.measurable_piecewise continuousOn_const measurableSet_Ico
      have hm : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-min (cb1 p.1) (cb2 p.2))) :=
        Real.continuous_exp.measurable.comp
          (((hm1.comp measurable_fst).min (hm2.comp measurable_snd)).neg)
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_mem_prod_unitOpen'] with p hp
      simp [cb1, cb2, piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.1.1.le, hp.1.2⟩,
        piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.2.1.le, hp.2.2⟩]
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [ae_mem_prod_unitOpen'] with p hp
      have hb1_nn := asymPerturbedExposure₁_nonneg F₁ F₂ (hc_mem n) ⟨hp.1.1.le, hp.1.2⟩
      have hb2_nn := asymPerturbedExposure₁_nonneg F₂ F₁ (hc_mem n) ⟨hp.2.1.le, hp.2.2⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min hb1_nn hb2_nn))
    · exact integrable_const (1 : ℝ)
    · filter_upwards [ae_mem_prod_unitOpen'] with p hp
      have ht1 := tendsto_asymPerturbedExposure₁_seq F₁ F₂ hc_mem hc_lim hC_lim hk
        ⟨hp.1.1.le, hp.1.2⟩
      have ht2 := tendsto_asymPerturbedExposure₁_seq F₂ F₁ hc_mem hc_lim hC_symm hk.symm
        ⟨hp.2.1.le, hp.2.2⟩
      exact Real.continuous_exp.continuousAt.tendsto.comp ((ht1.min ht2).neg)
  exact ⟨hv_seq, hb₁_seq, hb₂_seq,
    tendsto_perturbedStrategyPeaceProb_of_strategyPeaceProb G F₁ F₂ hc_mem hc_lim hpeace_seq⟩

/-! ### 4. Comparable Upper Tails, Sufficient Conditions, and Selection of $E_\kappa$ -/

private lemma matchingShiftIntegrand_symm (Q₁ Q₂ : ℝ → ℝ) (s : ℝ) :
    matchingShiftIntegrand Q₂ Q₁ s = -matchingShiftIntegrand Q₁ Q₂ s := by
  unfold matchingShiftIntegrand
  ring

private lemma hasConvergentMatchingShift_symm {Q₁ Q₂ : ℝ → ℝ}
    (hκ : HasConvergentMatchingShift Q₁ Q₂) :
    HasConvergentMatchingShift Q₂ Q₁ := by
  unfold HasConvergentMatchingShift at hκ ⊢
  have hcongr : matchingShiftIntegrand Q₂ Q₁ = fun s ↦ -matchingShiftIntegrand Q₁ Q₂ s := by
    ext s; exact matchingShiftIntegrand_symm Q₁ Q₂ s
  rw [hcongr]
  exact hκ.neg

/-- Antisymmetry of the limiting rank-matching shift $\kappa(Q_2, Q_1) = -\kappa(Q_1, Q_2)$. -/
theorem matchingShift_symm (Q₁ Q₂ : ℝ → ℝ) :
    matchingShift Q₂ Q₁ = -matchingShift Q₁ Q₂ := by
  unfold matchingShift
  have hcongr : matchingShiftIntegrand Q₂ Q₁ = fun s ↦ -matchingShiftIntegrand Q₁ Q₂ s := by
    ext s; exact matchingShiftIntegrand_symm Q₁ Q₂ s
  rw [hcongr, integral_neg]

private lemma continuousOn_matchingShiftIntegrand (F₁ F₂ : RegularValueDist) :
    ContinuousOn (matchingShiftIntegrand F₁.quantileFn F₂.quantileFn) (Ioo (0 : ℝ) 1) := by
  refine ((F₁.continuousOn_quantileFn.mono Ioo_subset_Ico_self).sub
    (F₂.continuousOn_quantileFn.mono Ioo_subset_Ico_self)).div
    (((F₁.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
      (F₂.continuousOn_quantileFn.mono Ioo_subset_Ico_self)).mul
      (continuousOn_const.sub continuousOn_id)) ?_
  intro s hs
  exact (mul_pos (mul_pos (quantileFn_pos_of_mem_Ioo F₁ hs)
    (quantileFn_pos_of_mem_Ioo F₂ hs)) (sub_pos.mpr hs.2)).ne'

private lemma hasConvergentMatchingShift_of_eqOn_top (F₁ F₂ : RegularValueDist)
    (h : ∃ δ > 0, EqOn F₁.quantileFn F₂.quantileFn (Ioo (1 - δ) 1)) :
    HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn := by
  obtain ⟨δ, hδ, hEq⟩ := h
  unfold HasConvergentMatchingShift
  by_cases hle : 1 - δ ≤ 1 / 2
  · have hzero : EqOn (0 : ℝ → ℝ)
        (matchingShiftIntegrand F₁.quantileFn F₂.quantileFn) (Ioo (1 / 2 : ℝ) 1) := by
      intro s hs
      have hs' : s ∈ Ioo (1 - δ) 1 := ⟨lt_of_le_of_lt hle hs.1, hs.2⟩
      simp [matchingShiftIntegrand, hEq hs']
    exact integrableOn_zero.congr_fun hzero measurableSet_Ioo
  · push Not at hle
    have hint_left : IntegrableOn (matchingShiftIntegrand F₁.quantileFn F₂.quantileFn)
        (Icc (1 / 2 : ℝ) (1 - δ / 2)) volume := by
      refine ((continuousOn_matchingShiftIntegrand F₁ F₂).mono ?_).integrableOn_Icc
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2, hδ]⟩
    have hint_right : IntegrableOn (matchingShiftIntegrand F₁.quantileFn F₂.quantileFn)
        (Ioo (1 - δ) 1) volume := by
      refine integrableOn_zero.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      simp [matchingShiftIntegrand, hEq hs]
    refine (hint_left.union hint_right).mono_set ?_
    intro s hs
    by_cases hs_mid : s ≤ 1 - δ / 2
    · exact Or.inl ⟨hs.1.le, hs_mid⟩
    · exact Or.inr ⟨by linarith, hs.2⟩

private lemma exists_upper_quantile_lip (F : RegularValueDist) {θTop l : ℝ}
    (hθ : F.θMax = ENNReal.ofReal θTop) (hl : 0 < l)
    (hlim : Tendsto F.f (𝓝[<] θTop) (𝓝 l)) :
    ∃ u₁ ∈ Ioo (1 / 2 : ℝ) 1, ∀ s ∈ Ioo u₁ 1, θTop - F.quantileFn s ≤ (2 / l) * (1 - s) := by
  have hθ_pos : 0 < θTop := ENNReal.ofReal_pos.mp (hθ ▸ F.θMax_pos)
  have hint_eq : F.interiorInterval = Ioo F.θMin θTop := by
    ext x
    simp only [RegularValueDist.interiorInterval, mem_ofPred_eq, mem_Ioo, hθ]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    · exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp h2
    · exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr h2
  have hev : {x : ℝ | l / 2 < F.f x} ∈ 𝓝[<] θTop := hlim (Ioi_mem_nhds (by linarith))
  obtain ⟨a₀, ha₀_lt, ha₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  let q34 := F.quantileFn (3 / 4)
  have hq34 : q34 ∈ Ioo F.θMin θTop := by
    rw [← hint_eq]; exact F.quantileFn_mem_interiorInterval ⟨by norm_num, by norm_num⟩
  let a := max a₀ q34
  have ha_mem : a ∈ Ioo F.θMin θTop :=
    ⟨lt_of_lt_of_le hq34.1 (le_max_right _ _), max_lt ha₀_lt hq34.2⟩
  have ha_int : a ∈ F.interiorInterval := hint_eq ▸ ha_mem
  let u₁ := F.cdfFn a
  have hu₁ : u₁ ∈ Ioo (1 / 2 : ℝ) 1 := by
    refine ⟨?_, F.cdfFn_lt_one ha_int.2⟩
    have h34 : (3 / 4 : ℝ) ≤ u₁ := by
      have h1 : F.cdfFn q34 = 3 / 4 := F.cdfFn_quantileFn ⟨by norm_num, by norm_num⟩
      have hq34_int : q34 ∈ F.interiorInterval := hint_eq ▸ hq34
      rw [← h1]
      exact F.strictMonoOn_cdfFn.monotoneOn ⟨hq34_int.1.le, hq34_int.2.le⟩
        ⟨ha_int.1.le, ha_int.2.le⟩ (le_max_right _ _)
    linarith
  refine ⟨u₁, hu₁, fun s hs ↦ ?_⟩
  let x := F.quantileFn s
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu₁.1, hs.1], hs.2⟩
  have hx_int : x ∈ F.interiorInterval := F.quantileFn_mem_interiorInterval hs_Ioo
  have hx_Ioo : x ∈ Ioo F.θMin θTop := hint_eq ▸ hx_int
  have hax : a < x := by
    have hqa : F.quantileFn u₁ = a := F.quantileFn_cdfFn ⟨ha_int.1.le, ha_int.2.le⟩
    rw [← hqa]
    exact F.strictMonoOn_quantileFn ⟨by linarith [hu₁.1], hu₁.2⟩ ⟨hs_Ioo.1.le, hs_Ioo.2⟩ hs.1
  have h1s : 1 - s = ∫ t in x..θTop, F.f t := by
    have hs_eq : F.cdfFn x = s := F.cdfFn_quantileFn ⟨hs_Ioo.1.le, hs_Ioo.2⟩
    have hf_full : IntegrableOn F.f (Ioo F.θMin θTop) volume := hint_eq ▸ F.integrableOn_f
    have hf1 : IntervalIntegrable F.f volume F.θMin x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx_Ioo.1.le).mpr
        (hf_full.mono_set (Ioo_subset_Ioo_right hx_Ioo.2.le))
    have hf2 : IntervalIntegrable F.f volume x θTop :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx_Ioo.2.le).mpr
        (hf_full.mono_set (Ioo_subset_Ioo_left hx_Ioo.1.le))
    have hsum := intervalIntegral.integral_add_adjacent_intervals hf1 hf2
    have hfull_val : ∫ t in F.θMin..θTop, F.f t = 1 := by
      rw [intervalIntegral.integral_of_le (hx_Ioo.1.trans hx_Ioo.2).le,
        integral_Ioc_eq_integral_Ioo, ← hint_eq, F.integral_f_eq_one]
    rw [hfull_val, ← F.cdfFn_eq_integral ⟨hx_int.1.le, hx_int.2.le⟩, hs_eq] at hsum
    linarith
  have hint_x : IntegrableOn F.f (Ioo x θTop) volume :=
    (hint_eq ▸ F.integrableOn_f).mono_set (Ioo_subset_Ioo_left hx_Ioo.1.le)
  have hint_c : IntegrableOn (fun _ : ℝ ↦ l / 2) (Ioo x θTop) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hge : (θTop - x) * (l / 2) ≤ 1 - s := by
    rw [h1s, intervalIntegral.integral_of_le hx_Ioo.2.le, integral_Ioc_eq_integral_Ioo]
    have hc_val : ∫ _ in Ioo x θTop, (l / 2 : ℝ) = (θTop - x) * (l / 2) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hx_Ioo.2.le), mul_comm]
    rw [← hc_val]
    refine setIntegral_mono_on hint_c hint_x measurableSet_Ioo fun t ht ↦ ?_
    exact (ha₀_sub ⟨lt_of_le_of_lt (le_max_left _ _) (hax.trans ht.1), ht.2⟩).le
  have hmul : θTop - x ≤ (2 / l) * ((θTop - x) * (l / 2)) := by
    field_simp [hl.ne']
    exact le_rfl
  exact hmul.trans (mul_le_mul_of_nonneg_left hge (div_nonneg zero_le_two hl.le))

private lemma hasConvergentMatchingShift_of_pos_top_density (F₁ F₂ : RegularValueDist)
    (h : ∃ θTop : ℝ, F₁.θMax = ENNReal.ofReal θTop ∧ F₂.θMax = ENNReal.ofReal θTop ∧
      (∃ l₁ > 0, Tendsto F₁.f (𝓝[<] θTop) (𝓝 l₁)) ∧
      (∃ l₂ > 0, Tendsto F₂.f (𝓝[<] θTop) (𝓝 l₂))) :
    HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn := by
  rcases h with ⟨θTop, hθ₁, hθ₂, ⟨l₁, hl₁, hlim₁⟩, ⟨l₂, hl₂, hlim₂⟩⟩
  have hθ_pos : 0 < θTop := ENNReal.ofReal_pos.mp (hθ₁ ▸ F₁.θMax_pos)
  obtain ⟨u₁, hu₁, hlip₁⟩ := exists_upper_quantile_lip F₁ hθ₁ hl₁ hlim₁
  obtain ⟨u₂, hu₂, hlip₂⟩ := exists_upper_quantile_lip F₂ hθ₂ hl₂ hlim₂
  let u_star := max u₁ u₂
  have hu_star : u_star ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hu₁.1 (le_max_left _ _), max_lt hu₁.2 hu₂.2⟩
  have hint_left : IntegrableOn (matchingShiftIntegrand F₁.quantileFn F₂.quantileFn)
      (Icc (1 / 2 : ℝ) u_star) volume := by
    refine ((continuousOn_matchingShiftIntegrand F₁ F₂).mono ?_).integrableOn_Icc
    intro s hs
    exact ⟨by linarith [hs.1], hs.2.trans_lt hu_star.2⟩
  let q_min := F₁.quantileFn (1 / 2) * F₂.quantileFn (1 / 2)
  have hq_min_pos : 0 < q_min :=
    mul_pos (quantileFn_pos_of_mem_Ioo F₁ ⟨by norm_num, by norm_num⟩)
      (quantileFn_pos_of_mem_Ioo F₂ ⟨by norm_num, by norm_num⟩)
  let M := (2 / l₁ + 2 / l₂) / q_min
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M) (Ioo u_star 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint_right : IntegrableOn (matchingShiftIntegrand F₁.quantileFn F₂.quantileFn)
      (Ioo u_star 1) volume := by
    refine hint_const.mono'
      (((continuousOn_matchingShiftIntegrand F₁ F₂).mono
        (Ioo_subset_Ioo_left (by linarith [hu_star.1]))).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs1 : s ∈ Ioo u₁ 1 := ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2⟩
    have hs2 : s ∈ Ioo u₂ 1 := ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, hs.2⟩
    have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu_star.1, hs.1], hs.2⟩
    have hq1_le : F₁.quantileFn s ≤ θTop := by
      have hi := (F₁.quantileFn_mem_halfOpenSupport hs_Ico).2
      rw [hθ₁] at hi
      exact ((ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp hi).le
    have hq2_le : F₂.quantileFn s ≤ θTop := by
      have hi := (F₂.quantileFn_mem_halfOpenSupport hs_Ico).2
      rw [hθ₂] at hi
      exact ((ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp hi).le
    have hq1_ge : F₁.quantileFn (1 / 2) ≤ F₁.quantileFn s :=
      F₁.strictMonoOn_quantileFn.monotoneOn ⟨by norm_num, by norm_num⟩ hs_Ico
        (by linarith [hu_star.1, hs.1])
    have hq2_ge : F₂.quantileFn (1 / 2) ≤ F₂.quantileFn s :=
      F₂.strictMonoOn_quantileFn.monotoneOn ⟨by norm_num, by norm_num⟩ hs_Ico
        (by linarith [hu_star.1, hs.1])
    have hprod_ge : q_min ≤ F₁.quantileFn s * F₂.quantileFn s :=
      mul_le_mul hq1_ge hq2_ge
        (quantileFn_pos_of_mem_Ioo F₂ ⟨by norm_num, by norm_num⟩).le
        ((quantileFn_pos_of_mem_Ioo F₁ ⟨by norm_num, by norm_num⟩).le.trans hq1_ge)
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have hnum : |F₁.quantileFn s - F₂.quantileFn s| ≤ (2 / l₁ + 2 / l₂) * (1 - s) := by
      have h1 := hlip₁ s hs1
      have h2 := hlip₂ s hs2
      rw [abs_le]
      constructor <;> nlinarith [hl₁, hl₂]
    rw [Real.norm_eq_abs, matchingShiftIntegrand, abs_div,
      abs_of_pos (mul_pos (lt_of_lt_of_le hq_min_pos hprod_ge) h1s_pos)]
    calc |F₁.quantileFn s - F₂.quantileFn s| / (F₁.quantileFn s * F₂.quantileFn s * (1 - s))
      _ ≤ ((2 / l₁ + 2 / l₂) * (1 - s)) / (F₁.quantileFn s * F₂.quantileFn s * (1 - s)) :=
        div_le_div_of_nonneg_right hnum
          (mul_pos (lt_of_lt_of_le hq_min_pos hprod_ge) h1s_pos).le
      _ = (2 / l₁ + 2 / l₂) / (F₁.quantileFn s * F₂.quantileFn s) := by
        field_simp [h1s_pos.ne']
      _ ≤ (2 / l₁ + 2 / l₂) / q_min :=
        div_le_div_of_nonneg_left
          (add_nonneg (div_nonneg zero_le_two hl₁.le) (div_nonneg zero_le_two hl₂.le))
          hq_min_pos hprod_ge
  refine (hint_left.union hint_right).mono_set ?_
  intro s hs
  by_cases hs_le : s ≤ u_star
  · exact Or.inl ⟨hs.1.le, hs_le⟩
  · exact Or.inr ⟨lt_of_not_ge hs_le, hs.2⟩

private lemma lintegral_inv_sq_Ioo {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (c / x ^ 2) =
      ENNReal.ofReal (c * (b - a) / (a * b)) := by
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ c / x ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx ↦ pow_ne_zero 2 (ha.trans_le hx.1).ne')
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun z : ℝ ↦ -(c / z)) (c / x ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx_ne : x ≠ 0 := (ha.trans_le hx.1).ne'
    have hd := ((((hasDerivAt_id x).inv hx_ne).const_mul c).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by ring)
    have heq : c / x ^ 2 = -(c * (-1 / x ^ 2)) := by ring
    rw [heq]
    exact hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
  have hint_on : IntegrableOn (fun x : ℝ ↦ c / x ^ 2) (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun x : ℝ ↦ c / x ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonneg hc (sq_nonneg x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, hftc]
  congr 1
  have ha_ne : a ≠ 0 := ha.ne'
  have hb_ne : b ≠ 0 := (ha.trans_le hab).ne'
  field_simp [ha_ne, hb_ne]
  ring

private lemma lintegral_inv_one_sub_Ioo {u₁ u₂ c : ℝ}
    (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ c) :
    ∫⁻ s in Ioo (min u₁ u₂) (max u₁ u₂), ENNReal.ofReal (c / (1 - s)) =
      ENNReal.ofReal (c * |Real.log ((1 - u₁) / (1 - u₂))|) := by
  let lo := min u₁ u₂
  let hi := max u₁ u₂
  have hle : lo ≤ hi := min_le_max
  have hlo_pos : 0 < lo := lt_min hu₁.1 hu₂.1
  have hhi_lt1 : hi < 1 := max_lt hu₁.2 hu₂.2
  have hint_iv : IntervalIntegrable (fun s : ℝ ↦ c / (1 - s)) volume lo hi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs ↦ (sub_pos.mpr (hs.2.trans_lt hhi_lt1)).ne')
  have hderiv : ∀ s ∈ uIcc lo hi,
      HasDerivAt (fun z : ℝ ↦ -(c * Real.log (1 - z))) (c / (1 - s)) s := by
    intro s hs
    rw [uIcc_of_le hle] at hs
    have hs_pos : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt hhi_lt1)
    have hd := ((((hasDerivAt_id s).const_sub 1).log hs_pos.ne').const_mul c).neg
    have heq : c / (1 - s) = -(c * (-1 / (1 - s))) := by ring
    rw [heq]
    exact hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
  have hint_on : IntegrableOn (fun s : ℝ ↦ c / (1 - s)) (Ioo lo hi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo lo hi)] fun s : ℝ ↦ c / (1 - s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact div_nonneg hc (sub_pos.mpr (hs.2.trans hhi_lt1)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, hftc]
  congr 1
  have h1_pos : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
  have h2_pos : 0 < 1 - u₂ := sub_pos.mpr hu₂.2
  rw [Real.log_div h1_pos.ne' h2_pos.ne']
  rcases le_total u₁ u₂ with h12 | h21
  · have hlog_le : Real.log (1 - u₂) ≤ Real.log (1 - u₁) :=
      Real.log_le_log h2_pos (by linarith)
    simp only [lo, hi, min_eq_left h12, max_eq_right h12, abs_of_nonneg (sub_nonneg.mpr hlog_le)]
    ring
  · have hlog_le : Real.log (1 - u₁) ≤ Real.log (1 - u₂) :=
      Real.log_le_log h1_pos (by linarith)
    simp only [lo, hi, min_eq_right h21, max_eq_left h21, abs_of_nonpos (sub_nonpos.mpr hlog_le)]
    ring

private lemma tonelli_tail_bounds (F₁ F₂ : RegularValueDist) (hθMax : F₁.θMax = F₂.θMax)
    {x₀ : ℝ} (hx₀_gt : max (F₁.quantileFn (1 / 2)) (F₂.quantileFn (1 / 2)) < x₀)
    (hx₀_lt : ENNReal.ofReal x₀ < F₁.θMax) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let X_tail := {x : ℝ | x₀ < x ∧ ENNReal.ofReal x < F₁.θMax}
    let s₀ := max (F₁.cdfFn x₀) (F₂.cdfFn x₀)
    s₀ ∈ Ioo (1 / 2 : ℝ) 1 ∧
      (∫⁻ x in X_tail, ENNReal.ofReal (|Real.log (F₁.survivalFn x / F₂.survivalFn x)| / x ^ 2)) ≤
        ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal |matchingShiftIntegrand Q₁ Q₂ s| ∧
      (∫⁻ s in Ioo s₀ 1, ENNReal.ofReal |matchingShiftIntegrand Q₁ Q₂ s|) ≤
        ∫⁻ x in X_tail,
          ENNReal.ofReal (|Real.log (F₁.survivalFn x / F₂.survivalFn x)| / x ^ 2) := by
  intro Q₁ Q₂ X_tail s₀
  have h12_01 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq1_12_lt : Q₁ (1 / 2) < x₀ := (le_max_left _ _).trans_lt hx₀_gt
  have hq2_12_lt : Q₂ (1 / 2) < x₀ := (le_max_right _ _).trans_lt hx₀_gt
  have hx₀_pos : 0 < x₀ := (quantileFn_pos_of_mem_Ioo F₁ h12_01).trans hq1_12_lt
  have hx₀_int₁ : x₀ ∈ F₁.interiorInterval :=
    ⟨(F₁.quantileFn_mem_interiorInterval h12_01).1.trans hq1_12_lt, hx₀_lt⟩
  have hx₀_int₂ : x₀ ∈ F₂.interiorInterval :=
    ⟨(F₂.quantileFn_mem_interiorInterval h12_01).1.trans hq2_12_lt, hθMax ▸ hx₀_lt⟩
  have hs₀_Ioo : s₀ ∈ Ioo (1 / 2 : ℝ) 1 := by
    refine ⟨?_, max_lt (F₁.cdfFn_lt_one hx₀_int₁.2) (F₂.cdfFn_lt_one hx₀_int₂.2)⟩
    have h12_lt : (1 / 2 : ℝ) < F₁.cdfFn x₀ := by
      have hq_int := F₁.quantileFn_mem_interiorInterval h12_01
      calc (1 / 2 : ℝ) = F₁.cdfFn (Q₁ (1 / 2)) :=
            (F₁.cdfFn_quantileFn ⟨by norm_num, by norm_num⟩).symm
        _ < F₁.cdfFn x₀ := F₁.strictMonoOn_cdfFn ⟨hq_int.1.le, hq_int.2.le⟩
            ⟨hx₀_int₁.1.le, hx₀_int₁.2.le⟩ hq1_12_lt
    exact h12_lt.trans_le (le_max_left _ _)
  have hX_meas : MeasurableSet X_tail :=
    measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  let cq₁ := clampedQuantile' F₁
  let cq₂ := clampedQuantile' F₂
  let E : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Ioo (1 / 2 : ℝ) 1 ∧ p.2 ∈ X_tail ∧
      min (cq₁ p.1) (cq₂ p.1) < p.2 ∧ p.2 < max (cq₁ p.1) (cq₂ p.1)}
  have hE_meas : MeasurableSet E := by
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (1 / 2 : ℝ) 1} :=
      measurableSet_Ioo.preimage measurable_fst
    have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ X_tail} := hX_meas.preimage measurable_snd
    have hm3 : MeasurableSet {p : ℝ × ℝ | min (cq₁ p.1) (cq₂ p.1) < p.2} :=
      measurableSet_lt (((measurable_clampedQuantile' F₁).comp measurable_fst).min
        ((measurable_clampedQuantile' F₂).comp measurable_fst)) measurable_snd
    have hm4 : MeasurableSet {p : ℝ × ℝ | p.2 < max (cq₁ p.1) (cq₂ p.1)} :=
      measurableSet_lt measurable_snd (((measurable_clampedQuantile' F₁).comp measurable_fst).max
        ((measurable_clampedQuantile' F₂).comp measurable_fst))
    have hE_eq : E =
        ({p | p.1 ∈ Ioo (1 / 2 : ℝ) 1} ∩ ({p | p.2 ∈ X_tail} ∩
          ({p | min (cq₁ p.1) (cq₂ p.1) < p.2} ∩ {p | p.2 < max (cq₁ p.1) (cq₂ p.1)}))) := rfl
    rw [hE_eq]
    exact hm1.inter (hm2.inter (hm3.inter hm4))
  let K : ℝ × ℝ → ℝ≥0∞ :=
    E.indicator (fun p ↦ ENNReal.ofReal (1 / ((1 - p.1) * p.2 ^ 2)))
  have hK_meas : Measurable K := by
    refine (ENNReal.measurable_ofReal.comp ?_).indicator hE_meas
    exact measurable_const.div
      ((measurable_const.sub measurable_fst).mul (measurable_snd.pow_const 2))
  have htonelli : (∫⁻ s, ∫⁻ x, K (s, x)) = ∫⁻ x, ∫⁻ s, K (s, x) := by
    rw [← lintegral_prod K hK_meas.aemeasurable, lintegral_prod_symm' K hK_meas]
  have hx_slice : (∫⁻ x, ∫⁻ s, K (s, x)) =
      ∫⁻ x in X_tail, ENNReal.ofReal (|Real.log (F₁.survivalFn x / F₂.survivalFn x)| / x ^ 2) := by
    rw [← lintegral_indicator hX_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ X_tail
    · rw [indicator_of_mem hx]
      have hx_int₁ : x ∈ F₁.interiorInterval := ⟨hx₀_int₁.1.trans hx.1, hx.2⟩
      have hx_int₂ : x ∈ F₂.interiorInterval := ⟨hx₀_int₂.1.trans hx.1, hθMax ▸ hx.2⟩
      let u₁ := F₁.cdfFn x
      let u₂ := F₂.cdfFn x
      have hu₁ : u₁ ∈ Ioo (1 / 2 : ℝ) 1 := by
        refine ⟨?_, F₁.cdfFn_lt_one hx_int₁.2⟩
        have hq_int := F₁.quantileFn_mem_interiorInterval h12_01
        calc (1 / 2 : ℝ) = F₁.cdfFn (Q₁ (1 / 2)) :=
              (F₁.cdfFn_quantileFn ⟨by norm_num, by norm_num⟩).symm
          _ < F₁.cdfFn x := F₁.strictMonoOn_cdfFn ⟨hq_int.1.le, hq_int.2.le⟩
              ⟨hx_int₁.1.le, hx_int₁.2.le⟩ (hq1_12_lt.trans hx.1)
      have hu₂ : u₂ ∈ Ioo (1 / 2 : ℝ) 1 := by
        refine ⟨?_, F₂.cdfFn_lt_one hx_int₂.2⟩
        have hq_int := F₂.quantileFn_mem_interiorInterval h12_01
        calc (1 / 2 : ℝ) = F₂.cdfFn (Q₂ (1 / 2)) :=
              (F₂.cdfFn_quantileFn ⟨by norm_num, by norm_num⟩).symm
          _ < F₂.cdfFn x := F₂.strictMonoOn_cdfFn ⟨hq_int.1.le, hq_int.2.le⟩
              ⟨hx_int₂.1.le, hx_int₂.2.le⟩ (hq2_12_lt.trans hx.1)
      have hQ₁_u₁ : Q₁ u₁ = x := F₁.quantileFn_cdfFn ⟨hx_int₁.1.le, hx_int₁.2.le⟩
      have hQ₂_u₂ : Q₂ u₂ = x := F₂.quantileFn_cdfFn ⟨hx_int₂.1.le, hx_int₂.2.le⟩
      have hmem_iff : ∀ s : ℝ, (s, x) ∈ E ↔ s ∈ Ioo (min u₁ u₂) (max u₁ u₂) := by
        intro s
        refine ⟨fun ⟨hs, _, hmin_lt, hlt_max⟩ ↦ ?_, fun hs_between ↦ ?_⟩
        · have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
          have hcq1 : cq₁ s = Q₁ s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hs_Ico
          have hcq2 : cq₂ s = Q₂ s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hs_Ico
          rw [hcq1, hcq2] at hmin_lt hlt_max
          refine ⟨?_, ?_⟩
          · rcases lt_max_iff.mp hlt_max with h1 | h2
            · rw [← hQ₁_u₁] at h1
              exact (min_le_left _ _).trans_lt
                ((F₁.strictMonoOn_quantileFn.lt_iff_lt ⟨by linarith [hu₁.1], hu₁.2⟩ hs_Ico).mp h1)
            · rw [← hQ₂_u₂] at h2
              exact (min_le_right _ _).trans_lt
                ((F₂.strictMonoOn_quantileFn.lt_iff_lt ⟨by linarith [hu₂.1], hu₂.2⟩ hs_Ico).mp h2)
          · rcases min_lt_iff.mp hmin_lt with h1 | h2
            · rw [← hQ₁_u₁] at h1
              exact ((F₁.strictMonoOn_quantileFn.lt_iff_lt hs_Ico
                ⟨by linarith [hu₁.1], hu₁.2⟩).mp h1).trans_le (le_max_left _ _)
            · rw [← hQ₂_u₂] at h2
              exact ((F₂.strictMonoOn_quantileFn.lt_iff_lt hs_Ico
                ⟨by linarith [hu₂.1], hu₂.2⟩).mp h2).trans_le (le_max_right _ _)
        · have hs : s ∈ Ioo (1 / 2 : ℝ) 1 :=
            ⟨(lt_min hu₁.1 hu₂.1).trans hs_between.1, hs_between.2.trans (max_lt hu₁.2 hu₂.2)⟩
          have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
          have hcq1 : cq₁ s = Q₁ s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hs_Ico
          have hcq2 : cq₂ s = Q₂ s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hs_Ico
          refine ⟨hs, hx, ?_, ?_⟩
          · rw [hcq1, hcq2, min_lt_iff]
            rcases lt_max_iff.mp hs_between.2 with h1 | h2
            · left; rw [← hQ₁_u₁]
              exact F₁.strictMonoOn_quantileFn hs_Ico ⟨by linarith [hu₁.1], hu₁.2⟩ h1
            · right; rw [← hQ₂_u₂]
              exact F₂.strictMonoOn_quantileFn hs_Ico ⟨by linarith [hu₂.1], hu₂.2⟩ h2
          · rw [hcq1, hcq2, lt_max_iff]
            rcases min_lt_iff.mp hs_between.1 with h1 | h2
            · left; rw [← hQ₁_u₁]
              exact F₁.strictMonoOn_quantileFn ⟨by linarith [hu₁.1], hu₁.2⟩ hs_Ico h1
            · right; rw [← hQ₂_u₂]
              exact F₂.strictMonoOn_quantileFn ⟨by linarith [hu₂.1], hu₂.2⟩ hs_Ico h2
      have hcongr : (fun s : ℝ ↦ K (s, x)) =
          (Ioo (min u₁ u₂) (max u₁ u₂)).indicator
            (fun s ↦ ENNReal.ofReal ((1 / x ^ 2) / (1 - s))) := by
        ext s
        by_cases hm : (s, x) ∈ E
        · have hm' := (hmem_iff s).mp hm
          dsimp only [K]
          rw [indicator_of_mem hm, indicator_of_mem hm']
          congr 1; rw [div_div, mul_comm]
        · have hm' : s ∉ Ioo (min u₁ u₂) (max u₁ u₂) := mt (hmem_iff s).mpr hm
          simp [K, hm, hm']
      have hu₁_01 : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu₁.1], hu₁.2⟩
      have hu₂_01 : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu₂.1], hu₂.2⟩
      rw [hcongr, lintegral_indicator measurableSet_Ioo,
        lintegral_inv_one_sub_Ioo hu₁_01 hu₂_01 (one_div_nonneg.mpr (sq_nonneg x))]
      congr 1
      change (1 / x ^ 2) * |Real.log (F₁.survivalFn x / F₂.survivalFn x)| = _
      ring
    · rw [indicator_of_notMem hx]
      have hzero : ∀ s : ℝ, K (s, x) = 0 := fun s ↦ indicator_of_notMem (fun hm ↦ hx hm.2.1) _
      simp [hzero]
  have hs_eval : ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      let a := min (Q₁ s) (Q₂ s)
      let b := max (Q₁ s) (Q₂ s)
      ∫⁻ x in Ioo a b, ENNReal.ofReal ((1 / (1 - s)) / x ^ 2) =
        ENNReal.ofReal |matchingShiftIntegrand Q₁ Q₂ s| := by
    intro s hs a b
    have hs_01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hq1_pos : 0 < Q₁ s := quantileFn_pos_of_mem_Ioo F₁ hs_01
    have hq2_pos : 0 < Q₂ s := quantileFn_pos_of_mem_Ioo F₂ hs_01
    have ha_pos : 0 < a := lt_min hq1_pos hq2_pos
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    rw [lintegral_inv_sq_Ioo ha_pos min_le_max (one_div_nonneg.mpr h1s_pos.le)]
    congr 1
    have hba : b - a = |Q₁ s - Q₂ s| := by
      rcases le_total (Q₁ s) (Q₂ s) with h12 | h21
      · simp only [a, b, min_eq_left h12, max_eq_right h12,
          abs_of_nonpos (sub_nonpos.mpr h12)]; ring
      · simp only [a, b, min_eq_right h21, max_eq_left h21,
          abs_of_nonneg (sub_nonneg.mpr h21)]
    have hab_mul : a * b = Q₁ s * Q₂ s := min_mul_max (Q₁ s) (Q₂ s)
    rw [hba, hab_mul, matchingShiftIntegrand, abs_div,
      abs_of_pos (mul_pos (mul_pos hq1_pos hq2_pos) h1s_pos)]
    field_simp [hq1_pos.ne', hq2_pos.ne', h1s_pos.ne']
  have hs_upper : (∫⁻ s, ∫⁻ x, K (s, x)) ≤
      ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal |matchingShiftIntegrand Q₁ Q₂ s| := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : s ∈ Ioo (1 / 2 : ℝ) 1
    · rw [indicator_of_mem hs, ← hs_eval s hs, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun x ↦ ?_
      by_cases hm : (s, x) ∈ E
      · have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
        have hcq1 : cq₁ s = Q₁ s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hs_Ico
        have hcq2 : cq₂ s = Q₂ s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hs_Ico
        have hx_ab : x ∈ Ioo (min (Q₁ s) (Q₂ s)) (max (Q₁ s) (Q₂ s)) := by
          have h3 : min (cq₁ s) (cq₂ s) < x := hm.2.2.1
          have h4 : x < max (cq₁ s) (cq₂ s) := hm.2.2.2
          rw [hcq1, hcq2] at h3 h4
          exact ⟨h3, h4⟩
        dsimp only [K]
        rw [indicator_of_mem hm, indicator_of_mem hx_ab]
        exact le_of_eq (by congr 1; rw [div_div])
      · simp [K, hm]
    · rw [indicator_of_notMem hs]
      have hzero : ∀ x : ℝ, K (s, x) = 0 := fun x ↦ indicator_of_notMem (fun hm ↦ hs hm.1) _
      simp [hzero]
  have hs_lower : (∫⁻ s in Ioo s₀ 1, ENNReal.ofReal |matchingShiftIntegrand Q₁ Q₂ s|) ≤
      ∫⁻ s, ∫⁻ x, K (s, x) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : s ∈ Ioo s₀ 1
    · have hs_12 : s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hs₀_Ioo.1.trans hs.1, hs.2⟩
      have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs_12.1], hs.2⟩
      have hcq1 : cq₁ s = Q₁ s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hs_Ico
      have hcq2 : cq₂ s = Q₂ s := piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hs_Ico
      rw [indicator_of_mem hs, ← hs_eval s hs_12]
      have hx₀_lt_q1 : x₀ < Q₁ s := by
        have hc1 : F₁.cdfFn x₀ < s := (le_max_left _ _).trans_lt hs.1
        rw [← F₁.quantileFn_cdfFn ⟨hx₀_int₁.1.le, hx₀_int₁.2.le⟩]
        exact F₁.strictMonoOn_quantileFn
          ⟨ProbabilityTheory.cdf_nonneg F₁.μ x₀, F₁.cdfFn_lt_one hx₀_int₁.2⟩ hs_Ico hc1
      have hx₀_lt_q2 : x₀ < Q₂ s := by
        have hc2 : F₂.cdfFn x₀ < s := (le_max_right _ _).trans_lt hs.1
        rw [← F₂.quantileFn_cdfFn ⟨hx₀_int₂.1.le, hx₀_int₂.2.le⟩]
        exact F₂.strictMonoOn_quantileFn
          ⟨ProbabilityTheory.cdf_nonneg F₂.μ x₀, F₂.cdfFn_lt_one hx₀_int₂.2⟩ hs_Ico hc2
      have hcongr : (fun x : ℝ ↦ K (s, x)) =
          (Ioo (min (Q₁ s) (Q₂ s)) (max (Q₁ s) (Q₂ s))).indicator
            (fun x ↦ ENNReal.ofReal ((1 / (1 - s)) / x ^ 2)) := by
        ext x
        have hiff_x : (s, x) ∈ E ↔ x ∈ Ioo (min (Q₁ s) (Q₂ s)) (max (Q₁ s) (Q₂ s)) := by
          refine ⟨fun hm ↦ ?_, fun hx_ab ↦ ⟨hs_12, ?_, ?_, ?_⟩⟩
          · have h3 : min (cq₁ s) (cq₂ s) < x := hm.2.2.1
            have h4 : x < max (cq₁ s) (cq₂ s) := hm.2.2.2
            rw [hcq1, hcq2] at h3 h4
            exact ⟨h3, h4⟩
          · have hx_gt_x₀ : x₀ < x := (lt_min hx₀_lt_q1 hx₀_lt_q2).trans hx_ab.1
            have hx_nn : 0 ≤ x := (hx₀_pos.trans hx_gt_x₀).le
            refine ⟨hx_gt_x₀, ?_⟩
            rcases lt_max_iff.mp hx_ab.2 with h1 | h2
            · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx_nn).mpr h1).trans
                (F₁.quantileFn_mem_halfOpenSupport hs_Ico).2
            · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx_nn).mpr h2).trans
                (hθMax.symm ▸ (F₂.quantileFn_mem_halfOpenSupport hs_Ico).2)
          · change min (cq₁ s) (cq₂ s) < x
            rw [hcq1, hcq2]; exact hx_ab.1
          · change x < max (cq₁ s) (cq₂ s)
            rw [hcq1, hcq2]; exact hx_ab.2
        by_cases hm : (s, x) ∈ E
        · have hm' := hiff_x.mp hm
          dsimp only [K]
          rw [indicator_of_mem hm, indicator_of_mem hm']
          congr 1; rw [div_div]
        · have hm' := mt hiff_x.mpr hm
          simp [K, hm, hm']
      rw [hcongr, lintegral_indicator measurableSet_Ioo]
    · simp [hs]
  exact ⟨hs₀_Ioo, hx_slice ▸ htonelli ▸ hs_upper, hx_slice ▸ htonelli ▸ hs_lower⟩

private lemma hasConvergentMatchingShift_iff_hasComparableUpperTails
    (F₁ F₂ : RegularValueDist) (hθMax : F₁.θMax = F₂.θMax) :
    HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn ↔ HasComparableUpperTails F₁ F₂ := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let g_tail : ℝ → ℝ := fun x ↦ |Real.log (F₁.survivalFn x / F₂.survivalFn x)| / x ^ 2
  have hg_meas : Measurable g_tail := by
    refine (continuous_abs.measurable.comp (Real.measurable_log.comp ?_)).div
      (measurable_id.pow_const 2)
    exact F₁.continuous_survivalFn.measurable.div F₂.continuous_survivalFn.measurable
  refine ⟨fun hκ ↦ ⟨hθMax, ?_⟩, fun ⟨_, x₀, hx₀_gt, hx₀_lt, hint_tail⟩ ↦ ?_⟩
  · have h12_01 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let m := max (Q₁ (1 / 2)) (Q₂ (1 / 2))
    have hm_pos : 0 < m :=
      (quantileFn_pos_of_mem_Ioo F₁ h12_01).trans_le (le_max_left _ _)
    have hm_lt : ENNReal.ofReal m < F₁.θMax := by
      dsimp only [m]
      rcases max_choice (Q₁ (1 / 2)) (Q₂ (1 / 2)) with heq | heq <;> rw [heq]
      · exact (F₁.quantileFn_mem_interiorInterval h12_01).2
      · exact hθMax ▸ (F₂.quantileFn_mem_interiorInterval h12_01).2
    have hex_x₀ : ∃ x₀ : ℝ, m < x₀ ∧ ENNReal.ofReal x₀ < F₁.θMax := by
      by_cases htop : F₁.θMax = ⊤
      · exact ⟨m + 1, lt_add_one m, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hm_lt_tr : m < F₁.θMax.toReal := by
          rw [← ENNReal.ofReal_toReal htop] at hm_lt
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm_pos.le).mp hm_lt
        let x₀ := (m + F₁.θMax.toReal) / 2
        refine ⟨x₀, by dsimp [x₀]; linarith, ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by dsimp [x₀]; linarith)).mpr
          (by dsimp [x₀]; linarith)
    obtain ⟨x₀, hx₀_gt, hx₀_lt⟩ := hex_x₀
    obtain ⟨_, hupper, _⟩ := tonelli_tail_bounds F₁ F₂ hθMax hx₀_gt hx₀_lt
    let X_tail := {x : ℝ | x₀ < x ∧ ENNReal.ofReal x < F₁.θMax}
    have hX_meas : MeasurableSet X_tail :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    refine ⟨x₀, hx₀_gt, hx₀_lt, hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hcongr_x : (fun x ↦ ‖g_tail x‖ₑ) =ᵐ[volume.restrict X_tail]
        fun x ↦ ENNReal.ofReal (g_tail x) := by
      filter_upwards [ae_restrict_mem hX_meas] with x _
      exact Real.enorm_eq_ofReal (div_nonneg (abs_nonneg _) (sq_nonneg x))
    have hcongr_s : ∀ s, ENNReal.ofReal |matchingShiftIntegrand Q₁ Q₂ s| =
        ‖matchingShiftIntegrand Q₁ Q₂ s‖ₑ := fun s ↦ by
      rw [← Real.norm_eq_abs, ← Real.enorm_eq_ofReal (norm_nonneg _), enorm_norm]
    rw [lintegral_congr_ae hcongr_x]
    refine hupper.trans_lt ?_
    rw [lintegral_congr hcongr_s]
    exact hκ.hasFiniteIntegral
  · obtain ⟨hs₀_Ioo, _, hlower⟩ := tonelli_tail_bounds F₁ F₂ hθMax hx₀_gt hx₀_lt
    let s₀ := max (F₁.cdfFn x₀) (F₂.cdfFn x₀)
    let X_tail := {x : ℝ | x₀ < x ∧ ENNReal.ofReal x < F₁.θMax}
    have hX_meas : MeasurableSet X_tail :=
      measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hint_left : IntegrableOn (matchingShiftIntegrand Q₁ Q₂) (Icc (1 / 2 : ℝ) s₀) volume := by
      refine ((continuousOn_matchingShiftIntegrand F₁ F₂).mono ?_).integrableOn_Icc
      intro s hs
      exact ⟨by linarith [hs.1], hs.2.trans_lt hs₀_Ioo.2⟩
    have hint_right : IntegrableOn (matchingShiftIntegrand Q₁ Q₂) (Ioo s₀ 1) volume := by
      refine ⟨((continuousOn_matchingShiftIntegrand F₁ F₂).mono
        (Ioo_subset_Ioo_left (by linarith [hs₀_Ioo.1]))).aestronglyMeasurable measurableSet_Ioo,
        ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hcongr_s : ∀ s, ‖matchingShiftIntegrand Q₁ Q₂ s‖ₑ =
          ENNReal.ofReal |matchingShiftIntegrand Q₁ Q₂ s| := fun s ↦ by
        rw [← Real.norm_eq_abs, ← Real.enorm_eq_ofReal (norm_nonneg _), enorm_norm]
      have hcongr_x : (fun x ↦ ENNReal.ofReal (g_tail x)) =ᵐ[volume.restrict X_tail]
          fun x ↦ ‖g_tail x‖ₑ := by
        filter_upwards [ae_restrict_mem hX_meas] with x _
        exact (Real.enorm_eq_ofReal (div_nonneg (abs_nonneg _) (sq_nonneg x))).symm
      simp_rw [hcongr_s]
      refine hlower.trans_lt ?_
      rw [lintegral_congr_ae hcongr_x]
      exact hint_tail.hasFiniteIntegral
    refine (hint_left.union hint_right).mono_set ?_
    intro s hs
    by_cases hs_le : s ≤ s₀
    · exact Or.inl ⟨hs.1.le, hs_le⟩
    · exact Or.inr ⟨lt_of_not_ge hs_le, hs.2⟩

private lemma tendsto_perturbedMatchingShift (F₁ F₂ : RegularValueDist)
    (hκ : HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn) :
    Tendsto (perturbedMatchingShift F₁.quantileFn F₂.quantileFn) (𝓝[<] (1 : ℝ))
      (𝓝 (matchingShift F₁.quantileFn F₂.quantileFn)) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let F_c : ℝ → ℝ → ℝ := fun c s ↦ (Q₁ s - Q₂ s) / (Q₁ s * Q₂ s * (1 - c * s))
  have hlim : Tendsto (fun c ↦ ∫ s in Ioo (1 / 2 : ℝ) 1, F_c c s) (𝓝[<] (1 : ℝ))
      (𝓝 (matchingShift Q₁ Q₂)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ ‖matchingShiftIntegrand Q₁ Q₂ s‖)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      have hcont : ContinuousOn (F_c c) (Ioo (1 / 2 : ℝ) 1) := by
        refine ((F₁.continuousOn_quantileFn.mono (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)).sub
          (F₂.continuousOn_quantileFn.mono (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩))).div
          (((F₁.continuousOn_quantileFn.mono (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)).mul
            (F₂.continuousOn_quantileFn.mono (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩))).mul
            (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))) ?_
        intro s hs
        have hs_01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
        have h1cs : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs.1, hs.2]
        exact (mul_pos (mul_pos (quantileFn_pos_of_mem_Ioo F₁ hs_01)
          (quantileFn_pos_of_mem_Ioo F₂ hs_01)) h1cs).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have hq_pos : 0 < Q₁ s * Q₂ s :=
        mul_pos (quantileFn_pos_of_mem_Ioo F₁ hs_01) (quantileFn_pos_of_mem_Ioo F₂ hs_01)
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
      have h1cs_ge : 1 - s ≤ 1 - c * s := by nlinarith [hc.2, hs.1]
      dsimp only [F_c]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, matchingShiftIntegrand, abs_div, abs_div,
        abs_of_pos (mul_pos hq_pos (h1s_pos.trans_le h1cs_ge)),
        abs_of_pos (mul_pos hq_pos h1s_pos)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hq_pos h1s_pos)
        (mul_le_mul_of_nonneg_left h1cs_ge hq_pos.le)
    · exact hκ.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have hden_ne : Q₁ s * Q₂ s * (1 - 1 * s) ≠ 0 := by
        rw [one_mul]
        exact (mul_pos (mul_pos (quantileFn_pos_of_mem_Ioo F₁ hs_01)
          (quantileFn_pos_of_mem_Ioo F₂ hs_01)) (sub_pos.mpr hs.2)).ne'
      have hcont_c : ContinuousAt (fun c : ℝ ↦ F_c c s) 1 :=
        ContinuousAt.div continuousAt_const (by fun_prop) hden_ne
      simpa [F_c, matchingShiftIntegrand] using hcont_c.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
  exact (perturbedMatchingShift_eq_integral F₁ F₂ hc).symm

/-- Whenever `HasConvergentMatchingShift` holds, $\kappa = \mathrm{matchingShift}\,Q_1\,Q_2$ is an
admissible shift. -/
theorem isAdmissibleShift_matchingShift (F₁ F₂ : RegularValueDist)
    (hκ : HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn) :
    IsAdmissibleShift F₁.quantileFn F₂.quantileFn (matchingShift F₁.quantileFn F₂.quantileFn) := by
  let c_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1 := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · dsimp [c_seq]
      have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn_pos).mpr hgt1
      linarith
    · dsimp [c_seq]
      have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
      linarith
  have hc_lim : Tendsto c_seq atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        push_cast
        ring
    simpa [c_seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
  exact isAdmissibleShift_of_tendsto_perturbedMatchingShift F₁ F₂ hc_mem hc_lim
    ((tendsto_perturbedMatchingShift F₁ F₂ hκ).comp hc_lt)

private lemma isAsymWildTypeSelectedProfile_canonical (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (hκ : HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn) :
    IsAsymWildTypeSelectedProfile G F₁ F₂
      (asymSelectedPhysicalStrategy₁ G F₁ F₂) (asymSelectedPhysicalStrategy₂ G F₁ F₂) := by
  have hk := isAdmissibleShift_matchingShift F₁ F₂ hκ
  have hk_symm := isAdmissibleShift_matchingShift F₂ F₁ (hasConvergentMatchingShift_symm hκ)
  refine ⟨fun x hx ↦ G.invHazardClock_mem_halfOpenSupport
      ((shiftedExposure₁_props F₁ F₂ hk).2.1 _ (cdfFn_mem_Ico_of_mem_halfOpen F₁ hx).2),
    fun y hy ↦ G.invHazardClock_mem_halfOpenSupport
      ((shiftedExposure₁_props F₂ F₁ hk_symm).2.1 _ (cdfFn_mem_Ico_of_mem_halfOpen F₂ hy).2),
    fun c hc ↦ ⟨asymPerturbedExtendedStrategy₁ G F₁ F₂ c,
      asymPerturbedExtendedStrategy₂ G F₁ F₂ c,
      (asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc).1⟩, ?_⟩
  intro σ₁ σ₂ heq
  have h_one : ∀ F₁' F₂' : RegularValueDist,
      HasConvergentMatchingShift F₁'.quantileFn F₂'.quantileFn →
      ∀ (r₁ r₂ : ℝ → ℝ → ℝ≥0∞),
        (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁' F₂' c (r₁ c) (r₂ c)) →
        ∀ x ∈ F₁'.interiorInterval,
          Tendsto (fun c ↦ r₁ c x) (𝓝[<] (1 : ℝ))
            (𝓝 (ENNReal.ofReal (asymSelectedPhysicalStrategy₁ G F₁' F₂' x))) := by
    intro F₁' F₂' hκ' r₁ r₂ heq' x hx
    have hk' := isAdmissibleShift_matchingShift F₁' F₂' hκ'
    let u := F₁'.cdfFn x
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, F₁'.cdfFn_lt_one hx.2⟩
      rw [← F₁'.cdfFn_of_le_θMin le_rfl]
      exact F₁'.strictMonoOn_cdfFn ⟨le_rfl, F₁'.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hqx : F₁'.quantileFn u = x := F₁'.quantileFn_cdfFn ⟨hx.1.le, hx.2.le⟩
    rw [tendsto_iff_seq_tendsto]
    intro c_raw hc_raw
    have hev_Ioo : ∀ᶠ n in atTop, c_raw n ∈ Ioo (0 : ℝ) 1 :=
      hc_raw (Ioo_mem_nhdsLT zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_Ioo
    let c_seq : ℕ → ℝ := fun n ↦ c_raw (n + N)
    have hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ hN (n + N) (Nat.le_add_left N n)
    have hc_seq_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
      hc_raw.comp (tendsto_add_atTop_nat N)
    have hc_lim : Tendsto c_seq atTop (𝓝 1) := hc_seq_lt.mono_right nhdsWithin_le_nhds
    have hC_lim := (tendsto_perturbedMatchingShift F₁' F₂' hκ').comp hc_seq_lt
    have hb_lim : Tendsto
        (fun n ↦ asymPerturbedExposure₁ F₁'.quantileFn F₂'.quantileFn (c_seq n) u)
        atTop (𝓝[Ici (0 : ℝ)] (asymLimitExposure₁ F₁'.quantileFn F₂'.quantileFn u)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_asymPerturbedExposure₁_seq F₁' F₂' hc_mem hc_lim hC_lim hk'
        ⟨hu_Ioo.1.le, hu_Ioo.2⟩,
        Eventually.of_forall fun n ↦ asymPerturbedExposure₁_nonneg F₁' F₂' (hc_mem n)
          ⟨hu_Ioo.1.le, hu_Ioo.2⟩⟩
    have hb_nn := (shiftedExposure₁_props F₁' F₂' hk').2.1 u hu_Ioo.2
    have hτ_lim : Tendsto (fun n ↦ asymPerturbedPhysicalStrategy₁ G F₁' F₂' (c_seq n) x)
        atTop (𝓝 (asymSelectedPhysicalStrategy₁ G F₁' F₂' x)) :=
      (G.continuousOn_invHazardClock _ hb_nn).tendsto.comp hb_lim
    have hofReal_lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hτ_lim
    have hseq_eq : Tendsto (fun n ↦ r₁ (c_seq n) x) atTop
        (𝓝 (ENNReal.ofReal (asymSelectedPhysicalStrategy₁ G F₁' F₂' x))) := by
      refine hofReal_lim.congr' ?_
      filter_upwards with n
      have hc := hc_mem n
      have huniq := ((asymPerturbedEquilibrium_canonical_props F₁' F₂' G hc).2.1
        (r₁ (c_seq n)) (r₂ (c_seq n)) (heq' _ hc)).1 ⟨hx.1, hx.2.le⟩
      dsimp only [Function.comp_apply]
      rw [huniq, asymPerturbedExtendedStrategy₁, if_neg (not_lt.mpr hx.1.le)]
    exact (tendsto_add_atTop_iff_nat N).mp hseq_eq
  have heq_symm : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (σ₂ c) (σ₁ c) := by
    intro c hc
    rcases heq c hc with ⟨hm1, hm2, hbr1, hbr2⟩
    exact ⟨hm2, hm1, hbr2, hbr1⟩
  exact ⟨h_one F₁ F₂ hκ σ₁ σ₂ heq,
    h_one F₂ F₁ (hasConvergentMatchingShift_symm hκ) σ₂ σ₁ heq_symm⟩

/-- Diagonal specialization of $E_0$ when $Q_1 = Q_2$ on $(0, 1)$, exported for
`AsymPeaceFormula`. -/
theorem diagonal_shiftedRankMatch_of_eqOn (F₁ F₂ : RegularValueDist)
    (hEq : EqOn F₁.quantileFn F₂.quantileFn (Ioo (0 : ℝ) 1)) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    shiftedLowestRank₁ Q₁ Q₂ 0 = 0 ∧
      shiftedLowestRank₂ Q₁ Q₂ 0 = 0 ∧
      EqOn (shiftedRankMatch Q₁ Q₂ 0) id (Ioo (0 : ℝ) 1) := by
  intro Q₁ Q₂
  have hk0 : IsAdmissibleShift Q₁ Q₂ 0 := isAdmissibleShift_zero_of_eqOn hEq
  have h_u₀_zero : ∀ F₁' F₂' : RegularValueDist,
      EqOn F₁'.quantileFn F₂'.quantileFn (Ioo (0 : ℝ) 1) →
      shiftedLowestRank₁ F₁'.quantileFn F₂'.quantileFn 0 = 0 := by
    intro F₁' F₂' hEq'
    obtain ⟨hu₀_Ico, hiff⟩ :=
      shiftedLowestRank₁_mem_and_iff F₁' F₂' (isAdmissibleShift_zero_of_eqOn hEq')
    by_contra hne
    have hpos : 0 < shiftedLowestRank₁ F₁'.quantileFn F₂'.quantileFn 0 :=
      lt_of_le_of_ne hu₀_Ico.1 (Ne.symm hne)
    let u_m := shiftedLowestRank₁ F₁'.quantileFn F₂'.quantileFn 0 / 2
    have hum_Ioo : u_m ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [u_m]; linarith, by dsimp [u_m]; linarith [hu₀_Ico.2]⟩
    have hum_lt : u_m < shiftedLowestRank₁ F₁'.quantileFn F₂'.quantileFn 0 := by
      dsimp [u_m]; linarith
    have hidx_eq : matchingIndex F₁'.quantileFn u_m = matchingIndex F₂'.quantileFn u_m := by
      unfold matchingIndex
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset h12 hum_Ioo hs
      simp [hEq' hs_Ioo]
    have hgt : lowerMatchingLimit F₂'.quantileFn <
        ((matchingIndex F₁'.quantileFn u_m + 0 : ℝ) : EReal) := by
      rw [add_zero, hidx_eq]
      exact lowerMatchingLimit_lt_matchingIndex F₂' hum_Ioo
    have hmem := (hiff u_m hum_Ioo).mp hgt
    linarith [hmem.1]
  have hu₀0 : shiftedLowestRank₁ Q₁ Q₂ 0 = 0 := h_u₀_zero F₁ F₂ hEq
  have hv₀0 : shiftedLowestRank₂ Q₁ Q₂ 0 = 0 := by
    simpa [shiftedLowestRank₂] using h_u₀_zero F₂ F₁ hEq.symm
  refine ⟨hu₀0, hv₀0, fun u hu ↦ ?_⟩
  obtain ⟨hspec, _, _, _, _⟩ := shiftedRankMatch_core_props F₁ F₂ hk0
  have hu_esc : u ∈ Ioo (shiftedLowestRank₁ Q₁ Q₂ 0) 1 := by rwa [hu₀0]
  have hidx_eq : matchingIndex Q₂ u = matchingIndex Q₁ u + 0 := by
    rw [add_zero]
    unfold matchingIndex
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset h12 hu hs
    dsimp only [Q₁, Q₂]
    simp [hEq hs_Ioo]
  exact ((hspec u hu_esc).2.2 u hu hidx_eq).symm

private lemma diagonal_limitRankMatch_of_eqOn (F₁ F₂ : RegularValueDist)
    (hEq : EqOn F₁.quantileFn F₂.quantileFn (Ioo (0 : ℝ) 1)) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    matchingShift Q₁ Q₂ = 0 ∧
      lowestEscalatingRank₁ Q₁ Q₂ = 0 ∧
      lowestEscalatingRank₂ Q₁ Q₂ = 0 ∧
      EqOn (limitRankMatch Q₁ Q₂) id (Ioo (0 : ℝ) 1) := by
  intro Q₁ Q₂
  have hκ0 : matchingShift Q₁ Q₂ = 0 := by
    unfold matchingShift
    have hz : EqOn (matchingShiftIntegrand Q₁ Q₂) 0 (Ioo (1 / 2 : ℝ) 1) := by
      intro s hs
      have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      dsimp only [Q₁, Q₂]
      simp [matchingShiftIntegrand, hEq hs']
    rw [setIntegral_congr_fun measurableSet_Ioo hz]
    simp
  have hκ0_symm : matchingShift Q₂ Q₁ = 0 := by rw [matchingShift_symm Q₁ Q₂, hκ0, neg_zero]
  obtain ⟨hu₀0, _, hvid⟩ := diagonal_shiftedRankMatch_of_eqOn F₁ F₂ hEq
  obtain ⟨hv₀0, _, _⟩ := diagonal_shiftedRankMatch_of_eqOn F₂ F₁ hEq.symm
  refine ⟨hκ0, ?_, ?_, ?_⟩
  · change shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn (matchingShift Q₁ Q₂) = 0
    rw [hκ0, hu₀0]
  · change shiftedLowestRank₁ F₂.quantileFn F₁.quantileFn (matchingShift Q₂ Q₁) = 0
    rw [hκ0_symm, hv₀0]
  · intro u hu
    simpa [limitRankMatch, hκ0] using hvid hu

/-! ### 5. Immediate Concession ($C_{c_n} \to +\infty$) and Unequal Upper Endpoints -/

private lemma instantExitExposure_nonneg (F₁ F₂ : RegularValueDist) {x : ℝ}
    (hx : x ∈ F₁.halfOpenSupport) :
    0 ≤ F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x)) := by
  have hc := cdfFn_mem_Ico_of_mem_halfOpen F₁ hx
  have h1c_pos : 0 < 1 - F₁.cdfFn x := sub_pos.mpr hc.2
  have hge1 : 1 ≤ 1 / (1 - F₁.cdfFn x) := (one_le_div h1c_pos).mpr (by linarith [hc.1])
  exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg hge1)

private lemma measurable_instantExitExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) :
    Measurable (instantExitExtendedStrategy₁ G F₁ F₂) := by
  classical
  let raw_τ : ℝ → ℝ := fun x ↦
    G.invHazardClock (F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x)))
  have hcont_τ : ContinuousOn raw_τ F₁.halfOpenSupport := by
    refine G.continuousOn_invHazardClock.comp ?_ (fun _ hx ↦ instantExitExposure_nonneg F₁ F₂ hx)
    refine continuousOn_const.mul (Real.continuousOn_log.comp ?_ ?_)
    · refine continuousOn_const.div (continuousOn_const.sub F₁.continuous_cdfFn.continuousOn) ?_
      intro x hx
      exact (sub_pos.mpr (cdfFn_mem_Ico_of_mem_halfOpen F₁ hx).2).ne'
    · intro x hx
      exact (one_div_pos.mpr (sub_pos.mpr (cdfFn_mem_Ico_of_mem_halfOpen F₁ hx).2)).ne'
  let br_mid : ℝ → ℝ≥0∞ :=
    if F₂.θMax = ⊤ then fun _ ↦ G.tMax
    else F₁.halfOpenSupport.piecewise (fun x ↦ ENNReal.ofReal (raw_τ x)) (fun _ ↦ ⊤)
  have hbr_meas : Measurable br_mid := by
    by_cases htop : F₂.θMax = ⊤
    · simp [br_mid, htop, measurable_const]
    · simp only [br_mid, if_neg htop]
      exact (ENNReal.continuous_ofReal.comp_continuousOn hcont_τ).measurable_piecewise
        continuousOn_const (measurableSet_halfOpenSupport' F₁)
  have heq : instantExitExtendedStrategy₁ G F₁ F₂ = fun x ↦
      if x ≤ F₁.θMin then 0
      else if ENNReal.ofReal x < F₁.θMax then br_mid x
      else ⊤ := by
    ext x
    by_cases h1 : x ≤ F₁.θMin
    · simp [instantExitExtendedStrategy₁, h1]
    · by_cases h2 : ENNReal.ofReal x < F₁.θMax
      · have hx : x ∈ F₁.halfOpenSupport := ⟨(not_le.mp h1).le, h2⟩
        by_cases htop : F₂.θMax = ⊤
        · simp [instantExitExtendedStrategy₁, h1, h2, br_mid, htop]
        · simp [instantExitExtendedStrategy₁, h1, h2, br_mid, htop, raw_τ,
            piecewise_eq_of_mem _ _ _ hx]
      · simp [instantExitExtendedStrategy₁, h1, h2]
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      hbr_meas measurable_const)

private lemma toHazardAction_comp_instantExitExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) :
    G.toHazardAction ∘ instantExitExtendedStrategy₁ G F₁ F₂ =
      instantExitExtendedStrategy₁ expTech F₁ F₂ := by
  ext x
  simp only [Function.comp_apply, instantExitExtendedStrategy₁]
  split_ifs with h1 h2 htop
  · simp [EscalationTech.toHazardAction, G.tMax_pos, EscalationTech.hazardClock,
      G.survivalFn_of_nonpos le_rfl]
  · simp [EscalationTech.toHazardAction]
  · have hx : x ∈ F₁.halfOpenSupport := ⟨(not_le.mp h1).le, h2⟩
    have hb : 0 ≤ F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x)) :=
      instantExitExposure_nonneg F₁ F₂ hx
    have hfrom : ENNReal.ofReal
          (G.invHazardClock (F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x)))) =
        G.fromHazardAction
          (ENNReal.ofReal (F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x)))) := by
      rw [EscalationTech.fromHazardAction, if_neg ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hb]
    rw [hfrom, G.toHazardAction_fromHazardAction, expTech_invHazardClock_of_nonneg hb]
  · simp

private lemma instantExitExtendedStrategy₁_expTech_pos (F₁ F₂ : RegularValueDist) {x : ℝ}
    (hx : x ∈ F₁.interiorInterval) :
    0 < instantExitExtendedStrategy₁ expTech F₁ F₂ x := by
  rw [instantExitExtendedStrategy₁, if_neg (not_le.mpr hx.1), if_pos hx.2]
  split_ifs with htop
  · simp
  · have hM₂_pos : 0 < F₂.θMax.toReal :=
      ENNReal.toReal_pos (zero_le.trans_lt F₂.θMin_lt_θMax).ne' htop
    have hc_pos : 0 < F₁.cdfFn x := by
      rw [← F₁.cdfFn_of_le_θMin le_rfl]
      exact F₁.strictMonoOn_cdfFn ⟨le_rfl, F₁.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hc_lt1 : F₁.cdfFn x < 1 := F₁.cdfFn_lt_one hx.2
    have h1c_pos : 0 < 1 - F₁.cdfFn x := sub_pos.mpr hc_lt1
    have hgt1 : 1 < 1 / (1 - F₁.cdfFn x) := (one_lt_div h1c_pos).mpr (by linarith)
    have hb_pos : 0 < F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x)) :=
      mul_pos hM₂_pos (Real.log_pos hgt1)
    rw [expTech_invHazardClock_of_nonneg hb_pos.le]
    exact ENNReal.ofReal_pos.mpr hb_pos

private lemma unperturbedInterimPayoff_instantExit_bestResponse₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ F₁.interiorInterval) (a : ℝ≥0∞) :
    let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₂
    let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
    unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
      unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit := by
  intro σ₁_exit σ₂_exit
  have h2 : G.toHazardAction ∘ σ₂_exit = σ₂_exit := by
    ext y
    simp [σ₂_exit, EscalationTech.toHazardAction, G.tMax_pos, EscalationTech.hazardClock,
      G.survivalFn_of_nonpos le_rfl]
  have h1 : G.toHazardAction (σ₁_exit θ₁) = instantExitExtendedStrategy₁ expTech F₁ F₂ θ₁ :=
    congrFun (toHazardAction_comp_instantExitExtendedStrategy₁ G F₁ F₂) θ₁
  rw [unperturbedInterimPayoff_eq_expTech G F₂ θ₁ a σ₂_exit,
    unperturbedInterimPayoff_eq_expTech G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit, h2, h1]
  let a' := G.toHazardAction a
  have hS0 : expTech.extSurvivalFn 0 = 1 := by simp [expTech_extSurvivalFn]
  have h_eval_pos : ∀ act : ℝ≥0∞, 0 < act →
      unperturbedInterimPayoff expTech F₂ θ₁ act σ₂_exit = 1 + θ₁ := by
    intro act hact
    unfold unperturbedInterimPayoff
    have hcongr : (fun y ↦ actionPayoff expTech θ₁ act (σ₂_exit y)) = fun _ ↦ 1 + θ₁ := by
      ext y; simp [σ₂_exit, actionPayoff_of_gt expTech θ₁ hact, hS0]
    rw [hcongr, integral_const, probReal_univ, one_smul]
  rw [h_eval_pos _ (instantExitExtendedStrategy₁_expTech_pos F₁ F₂ hθ₁)]
  change unperturbedInterimPayoff expTech F₂ θ₁ a' σ₂_exit ≤ 1 + θ₁
  rcases eq_zero_or_pos a' with ha'0 | ha'_pos
  · rw [ha'0]
    unfold unperturbedInterimPayoff
    have hcongr0 : (fun y ↦ actionPayoff expTech θ₁ 0 (σ₂_exit y)) = fun _ ↦ 1 + θ₁ / 2 := by
      ext y; simp [σ₂_exit, actionPayoff_self, hS0]
    rw [hcongr0, integral_const, probReal_univ, one_smul]
    linarith [F₁.θMin_nonneg.trans hθ₁.1.le]
  · rw [h_eval_pos a' ha'_pos]

private lemma unperturbedInterimPayoff_instantExit_bestResponse₂ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {θ₂ : ℝ} (hθ₂ : θ₂ ∈ F₂.interiorInterval) (a : ℝ≥0∞) :
    let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₂
    let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
    unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
      unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit := by
  intro σ₁_exit σ₂_exit
  have h1 : G.toHazardAction ∘ σ₁_exit = instantExitExtendedStrategy₁ expTech F₁ F₂ :=
    toHazardAction_comp_instantExitExtendedStrategy₁ G F₁ F₂
  have h2 : G.toHazardAction (σ₂_exit θ₂) = 0 := by
    simp [σ₂_exit, EscalationTech.toHazardAction, G.tMax_pos, EscalationTech.hazardClock,
      G.survivalFn_of_nonpos le_rfl]
  rw [unperturbedInterimPayoff_eq_expTech G F₁ θ₂ a σ₁_exit,
    unperturbedInterimPayoff_eq_expTech G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit, h1, h2]
  let σ₁_exp := instantExitExtendedStrategy₁ expTech F₁ F₂
  let Q₁ := F₁.quantileFn
  have hσ₁_meas : Measurable σ₁_exp := measurable_instantExitExtendedStrategy₁ expTech F₁ F₂
  have h_qint : ∀ act : ℝ≥0∞,
      unperturbedInterimPayoff expTech F₁ θ₂ act σ₁_exp =
        ∫ u in (0 : ℝ)..1, actionPayoff expTech θ₂ act (σ₁_exp (Q₁ u)) :=
    fun act ↦ integral_eq_integral_quantile F₁.measure_compl_Ici_θMin
      (integrable_actionPayoff_comp expTech F₁ θ₂ act hσ₁_meas)
  have hS0 : expTech.extSurvivalFn 0 = 1 := by simp [expTech_extSurvivalFn]
  have h_zero : unperturbedInterimPayoff expTech F₁ θ₂ 0 σ₁_exp = 1 := by
    rw [h_qint 0, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn (fun u ↦ actionPayoff expTech θ₂ 0 (σ₁_exp (Q₁ u))) (fun _ ↦ 1)
        (Ioo 0 1) := by
      intro u hu
      have hpos : 0 < σ₁_exp (Q₁ u) := instantExitExtendedStrategy₁_expTech_pos F₁ F₂
        (F₁.quantileFn_mem_interiorInterval hu)
      dsimp only
      rw [actionPayoff_of_lt expTech θ₂ hpos, hS0]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioo]
    norm_num
  rw [h_zero]
  let act := G.toHazardAction a
  change unperturbedInterimPayoff expTech F₁ θ₂ act σ₁_exp ≤ 1
  rcases eq_zero_or_pos act with hact0 | hact_pos
  · rw [hact0, h_zero]
  · by_cases htop₂ : F₂.θMax = ⊤
    · rw [h_qint act, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hg_int : IntegrableOn (fun u ↦ actionPayoff expTech θ₂ act (σ₁_exp (Q₁ u)))
          (Ioo 0 1) volume := by
        have hq := integrable_actionPayoff_comp expTech F₁ θ₂ act hσ₁_meas
        rw [← map_quantile_eq F₁.measure_compl_Ici_θMin] at hq
        exact (integrable_map_measure hq.aestronglyMeasurable
          (aemeasurable_quantile F₁.measure_compl_Ici_θMin)).mp hq
      have hle_one : ∀ u ∈ Ioo (0 : ℝ) 1,
          actionPayoff expTech θ₂ act (σ₁_exp (Q₁ u)) ≤ 1 := by
        intro u hu
        have hq := F₁.quantileFn_mem_interiorInterval hu
        have hσ_top : σ₁_exp (Q₁ u) = ⊤ := by
          dsimp only [σ₁_exp, Q₁]
          rw [instantExitExtendedStrategy₁, if_neg (not_le.mpr hq.1), if_pos hq.2, if_pos htop₂]
          rfl
        rw [hσ_top]
        by_cases hact_top : act = ⊤
        · simp [hact_top, actionPayoff_self, expTech_extSurvivalFn]
        · have hlt : act < ⊤ := lt_top_iff_ne_top.mpr hact_top
          rw [actionPayoff_of_lt expTech θ₂ hlt]
          exact expTech.extSurvivalFn_le_one act
      have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
        integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      calc ∫ u in Ioo (0 : ℝ) 1, actionPayoff expTech θ₂ act (σ₁_exp (Q₁ u))
        _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) :=
          setIntegral_mono_on hg_int hc_int measurableSet_Ioo hle_one
        _ = 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo]
          norm_num
    · let M₂ := F₂.θMax.toReal
      have hθ₂_pos : 0 < θ₂ := lt_of_le_of_lt F₂.θMin_nonneg hθ₂.1
      have hθ₂_lt_M₂ : θ₂ < M₂ := by
        have hlt := hθ₂.2
        rw [← ENNReal.ofReal_toReal htop₂] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hθ₂_pos.le).mp hlt
      have hM₂_pos : 0 < M₂ := hθ₂_pos.trans hθ₂_lt_M₂
      have h1M₂_pos : 0 < 1 + M₂ := by linarith
      let L : ℝ → ℝ := fun u ↦ M₂ * Real.log (1 / (1 - u))
      let S_L : ℝ → ℝ := fun u ↦ Real.exp (M₂ * Real.log (1 - u))
      have hSL_eq : ∀ u : ℝ, Real.exp (-L u) = S_L u := fun u ↦ by
        dsimp only [L, S_L]
        congr 1
        rw [one_div, Real.log_inv]
        ring
      have hσ_u : ∀ u ∈ Ioo (0 : ℝ) 1, σ₁_exp (Q₁ u) = ENNReal.ofReal (L u) := by
        intro u hu
        have hq := F₁.quantileFn_mem_interiorInterval hu
        have hL_nn : 0 ≤ L u := by
          have hge1 : 1 ≤ 1 / (1 - u) := (one_le_div (sub_pos.mpr hu.2)).mpr (by linarith [hu.1])
          exact mul_nonneg hM₂_pos.le (Real.log_nonneg hge1)
        dsimp only [σ₁_exp, Q₁, L, M₂]
        rw [instantExitExtendedStrategy₁, if_neg (not_le.mpr hq.1), if_pos hq.2, if_neg htop₂,
          F₁.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩, expTech_invHazardClock_of_nonneg hL_nn]
      let P : ℝ → ℝ := fun u ↦ -(1 / (1 + M₂)) * (1 - u) * S_L u
      have hP_deriv : ∀ u < (1 : ℝ), HasDerivAt P (S_L u) u := by
        intro u hu1
        have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
        have hd_1u : HasDerivAt (fun z ↦ 1 - z) (-1) u := (hasDerivAt_id u).const_sub 1
        have hd_log : HasDerivAt (fun z ↦ Real.log (1 - z)) (-1 / (1 - u)) u :=
          (hd_1u.log h1u_pos.ne').congr_deriv (by ring)
        have hd_SL : HasDerivAt S_L (S_L u * (M₂ * (-1 / (1 - u)))) u :=
          (hd_log.const_mul M₂).exp
        have hd_prod := (hd_1u.const_mul (-(1 / (1 + M₂)))).mul hd_SL
        have halg : -(1 / (1 + M₂)) * -1 * S_L u +
            -(1 / (1 + M₂)) * (1 - u) * (S_L u * (M₂ * (-1 / (1 - u)))) = S_L u := by
          field_simp [h1M₂_pos.ne', h1u_pos.ne']
        rw [halg] at hd_prod
        exact hd_prod
      have hP0 : P 0 = -(1 / (1 + M₂)) := by simp [P, S_L]
      have hSL_int_on : IntegrableOn S_L (Ioo (0 : ℝ) 1) volume := by
        have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
          integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        have hcont : ContinuousOn S_L (Ioo (0 : ℝ) 1) :=
          Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul
              (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
                fun u hu ↦ (sub_pos.mpr hu.2).ne'))
        refine hc_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hlog_np : Real.log (1 - u) ≤ 0 :=
          Real.log_nonpos (sub_pos.mpr hu.2).le (by linarith [hu.1])
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hM₂_pos.le hlog_np)
      have hSL_iv : ∀ w ∈ Icc (0 : ℝ) 1, IntervalIntegrable S_L volume 0 w := by
        intro w hw
        have hfull : IntervalIntegrable S_L volume 0 1 :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hSL_int_on
        exact hfull.mono_set
          ((uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hw).trans (uIcc_of_le zero_le_one).symm.subset)
      have hprim_eval : ∀ w ∈ Ioo (0 : ℝ) 1,
          ∫ u in (0 : ℝ)..w, S_L u =
            (1 / (1 + M₂)) * (1 - (1 - w) * S_L w) := by
        intro w hw
        have hd_on : ∀ u ∈ uIcc (0 : ℝ) w, HasDerivAt P (S_L u) u := by
          intro u hu
          rw [uIcc_of_le hw.1.le] at hu
          exact hP_deriv u (hu.2.trans_lt hw.2)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_on (hSL_iv w ⟨hw.1.le, hw.2.le⟩),
          hP0]
        dsimp only [P]
        ring
      by_cases hact_top : act = ⊤
      · rw [hact_top, h_qint ⊤]
        have hcongr_top : ∫ u in (0 : ℝ)..1, actionPayoff expTech θ₂ ⊤ (σ₁_exp (Q₁ u)) =
            (1 + θ₂) * ∫ u in (0 : ℝ)..1, S_L u := by
          rw [← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hL_nn : 0 ≤ L u := by
            have hge1 : 1 ≤ 1 / (1 - u) :=
              (one_le_div (sub_pos.mpr hu.2)).mpr (by linarith [hu.1])
            exact mul_nonneg hM₂_pos.le (Real.log_nonneg hge1)
          rw [hσ_u u hu, actionPayoff_of_gt expTech θ₂ ENNReal.ofReal_lt_top,
            expTech_extSurvivalFn, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hL_nn,
            hSL_eq]
        rw [hcongr_top]
        have hprim_cont : ContinuousOn (fun w ↦ ∫ u in (0 : ℝ)..w, S_L u) (Icc 0 1) := by
          have hp := intervalIntegral.continuousOn_primitive_interval'
            (hSL_iv 1 ⟨zero_le_one, le_rfl⟩) left_mem_uIcc
          rwa [uIcc_of_le zero_le_one] at hp
        have hlim : Tendsto (fun w ↦ ∫ u in (0 : ℝ)..w, S_L u) (𝓝[<] (1 : ℝ))
            (𝓝 (∫ u in (0 : ℝ)..1, S_L u)) := by
          have hid : Tendsto (id : ℝ → ℝ) (𝓝[<] (1 : ℝ)) (𝓝[Icc (0 : ℝ) 1] 1) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
            exact ⟨hw.1.le, hw.2.le⟩
          exact (hprim_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hid
        have hint_le : ∫ u in (0 : ℝ)..1, S_L u ≤ 1 / (1 + M₂) := by
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
          rw [hprim_eval w hw]
          have hprod_nn : 0 ≤ (1 - w) * S_L w :=
            mul_nonneg (sub_pos.mpr hw.2).le (Real.exp_pos _).le
          calc (1 / (1 + M₂)) * (1 - (1 - w) * S_L w)
            _ ≤ (1 / (1 + M₂)) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr h1M₂_pos).le
            _ = 1 / (1 + M₂) := mul_one _
        calc (1 + θ₂) * ∫ u in (0 : ℝ)..1, S_L u
          _ ≤ (1 + θ₂) * (1 / (1 + M₂)) :=
            mul_le_mul_of_nonneg_left hint_le (by linarith)
          _ = (1 + θ₂) / (1 + M₂) := by ring
          _ ≤ 1 := (div_le_one h1M₂_pos).mpr (by linarith)
      · let B := act.toReal
        have hB_pos : 0 < B := ENNReal.toReal_pos hact_pos.ne' hact_top
        have hact_eq : act = ENNReal.ofReal B := (ENNReal.ofReal_toReal hact_top).symm
        let w_B := 1 - Real.exp (-B / M₂)
        have hexp_lt1 : Real.exp (-B / M₂) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hB_pos) hM₂_pos)
        have hwB_Ioo : w_B ∈ Ioo (0 : ℝ) 1 :=
          ⟨sub_pos.mpr hexp_lt1, by dsimp [w_B]; linarith [Real.exp_pos (-B / M₂)]⟩
        have h1wB : 1 - w_B = Real.exp (-B / M₂) := by dsimp [w_B]; ring
        rw [hact_eq, h_qint (ENNReal.ofReal B)]
        let gB : ℝ → ℝ := fun u ↦ actionPayoff expTech θ₂ (ENNReal.ofReal B) (σ₁_exp (Q₁ u))
        have hgB_int : IntegrableOn gB (Ioo (0 : ℝ) 1) volume := by
          have hq := integrable_actionPayoff_comp expTech F₁ θ₂ (ENNReal.ofReal B) hσ₁_meas
          rw [← map_quantile_eq F₁.measure_compl_Ici_θMin] at hq
          exact (integrable_map_measure hq.aestronglyMeasurable
            (aemeasurable_quantile F₁.measure_compl_Ici_θMin)).mp hq
        have hint1 : IntervalIntegrable gB volume 0 w_B :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hwB_Ioo.1.le).mpr
            (hgB_int.mono_set (Ioo_subset_Ioo_right hwB_Ioo.2.le))
        have hint2 : IntervalIntegrable gB volume w_B 1 :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hwB_Ioo.2.le).mpr
            (hgB_int.mono_set (Ioo_subset_Ioo_left hwB_Ioo.1.le))
        change ∫ u in (0 : ℝ)..1, gB u ≤ 1
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        have hp1 : ∫ u in (0 : ℝ)..w_B, gB u =
            (1 + θ₂) * ∫ u in (0 : ℝ)..w_B, S_L u := by
          rw [← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le hwB_Ioo.1.le, integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le hwB_Ioo.1.le, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hwB_Ioo.2⟩
          have h1wB_lt : 1 - w_B < 1 - u := by linarith [hu.2]
          have hlog_gt : -B / M₂ < Real.log (1 - u) := by
            rw [← Real.log_exp (-B / M₂), ← h1wB]
            exact Real.log_lt_log (sub_pos.mpr hwB_Ioo.2) h1wB_lt
          have hL_lt_B : L u < B := by
            have hmul := mul_lt_mul_of_pos_left hlog_gt hM₂_pos
            have hlhs : M₂ * (-B / M₂) = -B := by field_simp [hM₂_pos.ne']
            rw [hlhs] at hmul
            have hLu : L u = -M₂ * Real.log (1 - u) := by
              dsimp only [L]; rw [one_div, Real.log_inv]; ring
            linarith
          have hL_nn : 0 ≤ L u := by
            have hge1 : 1 ≤ 1 / (1 - u) :=
              (one_le_div (sub_pos.mpr hu_01.2)).mpr (by linarith [hu_01.1])
            exact mul_nonneg hM₂_pos.le (Real.log_nonneg hge1)
          have hσ_lt : σ₁_exp (Q₁ u) < ENNReal.ofReal B := by
            rw [hσ_u u hu_01]
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL_nn).mpr hL_lt_B
          dsimp only [gB]
          rw [actionPayoff_of_gt expTech θ₂ hσ_lt, hσ_u u hu_01, expTech_extSurvivalFn,
            if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hL_nn, hSL_eq]
        have hp2 : ∫ u in w_B..1, gB u = Real.exp (-B) * (1 - w_B) := by
          rw [intervalIntegral.integral_of_le hwB_Ioo.2.le, integral_Ioc_eq_integral_Ioo]
          have hcongr : EqOn gB (fun _ ↦ Real.exp (-B)) (Ioo w_B 1) := by
            intro u hu
            have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hwB_Ioo.1.trans hu.1, hu.2⟩
            have h1u_lt : 1 - u < 1 - w_B := by linarith [hu.1]
            have hlog_lt : Real.log (1 - u) < -B / M₂ := by
              rw [← Real.log_exp (-B / M₂), ← h1wB]
              exact Real.log_lt_log (sub_pos.mpr hu.2) h1u_lt
            have hB_lt_L : B < L u := by
              have hmul := mul_lt_mul_of_pos_left hlog_lt hM₂_pos
              have hrhs : M₂ * (-B / M₂) = -B := by field_simp [hM₂_pos.ne']
              rw [hrhs] at hmul
              have hLu : L u = -M₂ * Real.log (1 - u) := by
                dsimp only [L]; rw [one_div, Real.log_inv]; ring
              linarith
            have hσ_gt : ENNReal.ofReal B < σ₁_exp (Q₁ u) := by
              rw [hσ_u u hu_01]
              exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hB_pos.le).mpr hB_lt_L
            simp [gB, actionPayoff_of_lt expTech θ₂ hσ_gt, expTech_extSurvivalFn,
              ENNReal.toReal_ofReal hB_pos.le]
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
            mul_comm, measureReal_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hwB_Ioo.2.le)]
        have hSL_wB : S_L w_B = Real.exp (-B) := by
          dsimp only [S_L]
          rw [h1wB, Real.log_exp]
          congr 1
          field_simp [hM₂_pos.ne']
        rw [hp1, hp2, hprim_eval w_B hwB_Ioo, hSL_wB]
        let E := (1 - w_B) * Real.exp (-B)
        have hE_le1 : E ≤ 1 := by
          dsimp only [E]
          rw [h1wB]
          exact mul_le_one₀ hexp_lt1.le (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB_pos.le))
        have h1E_nn : 0 ≤ 1 - E := sub_nonneg.mpr hE_le1
        have hfrac_le1 : (1 + θ₂) * (1 / (1 + M₂)) ≤ 1 := by
          rw [mul_one_div]
          exact (div_le_one h1M₂_pos).mpr (by linarith)
        have hmul_le := mul_le_mul_of_nonneg_right hfrac_le1 h1E_nn
        have heq_sum : (1 + θ₂) * (1 / (1 + M₂) * (1 - E)) + Real.exp (-B) * (1 - w_B) =
            ((1 + θ₂) * (1 / (1 + M₂))) * (1 - E) + E := by dsimp [E]; ring
        linarith

private lemma tendsto_perturbedRankMatch_one_of_atTop (F₁ F₂ : RegularValueDist)
    {c_seq : ℕ → ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_top : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop atTop)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    (∀ᶠ n in atTop, s ∈ Ioo (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1) ∧
      Tendsto (fun n ↦ perturbedRankMatch Q₁ Q₂ (c_seq n) s) atTop (𝓝 1) := by
  intro Q₁ Q₂
  have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
  have hev_gt : ∀ w₀ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      perturbedMatchingIndex Q₂ (c_seq n) w₀ <
        perturbedMatchingIndex Q₁ (c_seq n) s + perturbedMatchingShift Q₁ Q₂ (c_seq n) := by
    intro w₀ hw₀
    have hev₁ : ∀ᶠ n in atTop,
        matchingIndex Q₁ s - 1 < perturbedMatchingIndex Q₁ (c_seq n) s :=
      ((tendsto_perturbedMatchingIndex F₁ hs).comp hc_lt)
        (Ioi_mem_nhds (sub_one_lt (matchingIndex Q₁ s)))
    have hev₂ : ∀ᶠ n in atTop,
        perturbedMatchingIndex Q₂ (c_seq n) w₀ < matchingIndex Q₂ w₀ + 1 :=
      ((tendsto_perturbedMatchingIndex F₂ hw₀).comp hc_lt)
        (Iio_mem_nhds (lt_add_one (matchingIndex Q₂ w₀)))
    have hevC := hC_top.eventually_gt_atTop (matchingIndex Q₂ w₀ - matchingIndex Q₁ s + 2)
    filter_upwards [hev₁, hev₂, hevC] with n h1 h2 hC
    linarith
  have hev_s : ∀ᶠ n in atTop, s ∈ Ioo (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 := by
    have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [hev_gt (1 / 2) h12] with n hgt
    have hc := hc_mem n
    have hiff_c := (asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc).2.2.2.2.2.2.2.2.2.1
      s hs
    exact hiff_c.mp ((lowerPerturbedMatchingLimit_lt_perturbedMatchingIndex F₂ hc h12).trans
      (EReal.coe_lt_coe_iff.mpr hgt))
  refine ⟨hev_s, ?_⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let w₀ := (max 0 a + 1) / 2
    have hw₀_Ioo : w₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₀]; linarith [le_max_left 0 a],
       by dsimp [w₀]; linarith [ha, max_lt zero_lt_one ha]⟩
    have haw₀ : a < w₀ := by dsimp [w₀]; linarith [ha, le_max_right 0 a]
    filter_upwards [hev_s, hev_gt w₀ hw₀_Ioo] with n hs_n hgt_w₀
    have hc := hc_mem n
    obtain ⟨_, _, _, _, _, _, hu₀c_Ico, hv₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hvc_mono, _, _, _, _, hvc_u₀, hvc_1, hmatch_iff, hfoc₁, _, _⟩ :=
      asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
    have hvc_Ioo : perturbedRankMatch Q₁ Q₂ (c_seq n) s ∈
        Ioo (perturbedLowestRank₂ Q₁ Q₂ (c_seq n)) 1 := by
      refine ⟨?_, ?_⟩
      · rw [← hvc_u₀]
        exact hvc_mono ⟨le_rfl, hu₀c_Ico.2.le⟩ ⟨hs_n.1.le, hs_n.2.le⟩ hs_n.1
      · rw [← hvc_1]
        exact hvc_mono ⟨hs_n.1.le, hs_n.2.le⟩ ⟨hu₀c_Ico.2.le, le_rfl⟩ hs_n.2
    have hidx_eq : perturbedMatchingIndex Q₂ (c_seq n) (perturbedRankMatch Q₁ Q₂ (c_seq n) s) =
        perturbedMatchingIndex Q₁ (c_seq n) s + perturbedMatchingShift Q₁ Q₂ (c_seq n) :=
      (hmatch_iff s hs_n _ hvc_Ioo).mp (hfoc₁ s hs_n).1
    have hlt_idx : perturbedMatchingIndex Q₂ (c_seq n) w₀ <
        perturbedMatchingIndex Q₂ (c_seq n) (perturbedRankMatch Q₁ Q₂ (c_seq n) s) := by
      rwa [hidx_eq]
    have hw₀_lt_vc := ((strictMonoOn_perturbedMatchingIndex F₂ hc).lt_iff_lt
      ⟨hw₀_Ioo.1, hw₀_Ioo.2.le⟩
      ⟨hv₀c_Ico.1.trans_lt hvc_Ioo.1, hvc_Ioo.2.le⟩).mp hlt_idx
    exact haw₀.trans hw₀_lt_vc
  · filter_upwards [hev_s] with n hs_n
    obtain ⟨_, _, _, _, _, _, hu₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hvc_mono, _, _, _, _, _, hvc_1, _⟩ :=
      asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech (hc_mem n)
    have hlt_1 : perturbedRankMatch Q₁ Q₂ (c_seq n) s < 1 := by
      rw [← hvc_1]
      exact hvc_mono ⟨hs_n.1.le, hs_n.2.le⟩ ⟨hu₀c_Ico.2.le, le_rfl⟩ hs_n.2
    exact hlt_1.trans hb

private lemma tendsto_asymPerturbedExposure₂_zero_of_atTop (F₁ F₂ : RegularValueDist)
    {c_seq : ℕ → ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_top : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop atTop)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ asymPerturbedExposure₂ F₁.quantileFn F₂.quantileFn (c_seq n) w)
      atTop (𝓝 0) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
  have hrhs_atBot : ∀ R : ℝ, ∀ᶠ n in atTop,
      perturbedMatchingIndex Q₂ (c_seq n) w + perturbedMatchingShift Q₂ Q₁ (c_seq n) < R := by
    intro R
    have hev₂ : ∀ᶠ n in atTop,
        perturbedMatchingIndex Q₂ (c_seq n) w < matchingIndex Q₂ w + 1 :=
      ((tendsto_perturbedMatchingIndex F₂ hw).comp hc_lt)
        (Iio_mem_nhds (lt_add_one (matchingIndex Q₂ w)))
    have hevC := hC_top.eventually_gt_atTop (matchingIndex Q₂ w + 1 - R)
    filter_upwards [hev₂, hevC] with n h2 hC
    have hsym := perturbedMatchingShift_symm Q₁ Q₂ (c_seq n)
    linarith
  rcases F₁.θMin_nonneg.eq_or_lt with hθMin0 | hθMin_pos
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have h1w_pos : 0 < 1 - w := sub_pos.mpr hw.2
    have hQ₁_0 : F₁.quantileFn 0 = 0 := by
      have h := F₁.quantileFn_cdfFn (x := F₁.θMin) ⟨le_rfl, F₁.θMin_lt_θMax.le⟩
      rw [F₁.cdfFn_of_le_θMin le_rfl, ← hθMin0] at h
      exact h
    have hQ₁_lim : Tendsto Q₁ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝[Ico (0 : ℝ) 1] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
        exact ⟨hz.1.le, hz.2⟩
      dsimp only [Q₁]
      simpa [hQ₁_0] using (F₁.continuousOn_quantileFn 0 ⟨le_rfl, zero_lt_one⟩).tendsto.comp hid
    have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q₁ δ < ε * (1 - w) :=
      hQ₁_lim (Iio_mem_nhds (mul_pos hε h1w_pos))
    obtain ⟨δ, hQ₁_δ, hδ_Ioo⟩ := (hev_δ.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hQ₁_δ_pos : 0 < Q₁ δ := quantileFn_pos_of_mem_Ioo F₁ hδ_Ioo
    have hev₁ : ∀ᶠ n in atTop,
        matchingIndex Q₁ δ - 1 < perturbedMatchingIndex Q₁ (c_seq n) δ :=
      ((tendsto_perturbedMatchingIndex F₁ hδ_Ioo).comp hc_lt)
        (Ioi_mem_nhds (sub_one_lt (matchingIndex Q₁ δ)))
    have hev_lt := hrhs_atBot (matchingIndex Q₁ δ - 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev₁.and hev_lt)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨h1_n, hlt_n⟩ := hN n hn
    have hc := hc_mem n
    have hb₂_nn := asymPerturbedExposure₁_nonneg F₂ F₁ hc ⟨hw.1.le, hw.2⟩
    dsimp only [asymPerturbedExposure₂, Q₁, Q₂]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb₂_nn]
    change asymPerturbedExposure₁ Q₂ Q₁ (c_seq n) w < ε
    rw [asymPerturbedExposure₁_eq_integral_zero F₂ F₁ hc hw,
      intervalIntegral.integral_of_le hw.1.le]
    obtain ⟨_, _, _, _, _, _, hv₀c_Ico, hu₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _,
      _, huc_mono, _, _, _, _, huc_v₀, huc_1, hmatch_iff, hfoc₂, _, _⟩ :=
      asymPerturbedEquilibrium_canonical_props F₂ F₁ expTech hc
    let h_n : ℝ → ℝ := fun s ↦
      if s ≤ perturbedLowestRank₁ Q₂ Q₁ (c_seq n) then 0
      else c_seq n * Q₁ (perturbedRankMatch Q₂ Q₁ (c_seq n) s) / (1 - c_seq n * s)
    have hhn_int : IntegrableOn h_n (Ioc (0 : ℝ) w) volume := by
      have hiv : IntervalIntegrable h_n volume 0 w := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1.le]
        by_cases hle_v₀ : w ≤ perturbedLowestRank₁ Q₂ Q₁ (c_seq n)
        · exact integrableOn_zero.congr_fun
            (fun s hs ↦ (if_pos (hs.2.le.trans hle_v₀)).symm) measurableSet_Ioo
        · push Not at hle_v₀
          have hm := measurable_perturbedExposureIntegrand F₂ F₁ hc hw
          dsimp only at hm
          rw [uIoc_of_le hw.1.le] at hm
          have hm_Ioo : AEStronglyMeasurable h_n (volume.restrict (Ioo (0 : ℝ) w)) :=
            hm.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, huc_maps, _⟩ := asymPerturbedEquilibrium_canonical_props F₂ F₁ expTech hc
          let w_top := (perturbedRankMatch Q₂ Q₁ (c_seq n) ((w + 1) / 2) + 1) / 2
          have hw_mid : (w + 1) / 2 ∈ Ioo (perturbedLowestRank₁ Q₂ Q₁ (c_seq n)) 1 :=
            ⟨by linarith, by linarith [hw.2]⟩
          have huc_mid_lt1 : perturbedRankMatch Q₂ Q₁ (c_seq n) ((w + 1) / 2) < 1 := by
            conv_rhs => rw [← huc_1]
            exact huc_mono ⟨hw_mid.1.le, hw_mid.2.le⟩ ⟨hv₀c_Ico.2.le, le_rfl⟩ hw_mid.2
          have hw_top_Ioo : w_top ∈ Ioo (0 : ℝ) 1 := by
            have hm_mid := huc_maps ⟨hw_mid.1.le, hw_mid.2.le⟩
            exact ⟨by dsimp [w_top]; linarith [hu₀c_Ico.1.trans hm_mid.1],
              by dsimp [w_top]; linarith [huc_mid_lt1]⟩
          have hc_int : IntegrableOn (fun _ : ℝ ↦ Q₁ w_top / (1 - w)) (Ioo (0 : ℝ) w) volume :=
            integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          refine hc_int.mono' hm_Ioo ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          by_cases hsc : s ≤ perturbedLowestRank₁ Q₂ Q₁ (c_seq n)
          · simp only [h_n, if_pos hsc, norm_zero]
            exact div_nonneg (quantileFn_pos_of_mem_Ioo F₁ hw_top_Ioo).le h1w_pos.le
          · push Not at hsc
            have hs_Icc : s ∈ Icc (perturbedLowestRank₁ Q₂ Q₁ (c_seq n)) 1 :=
              ⟨hsc.le, hs.2.le.trans hw.2.le⟩
            have huc_lt : perturbedRankMatch Q₂ Q₁ (c_seq n) s < w_top := by
              have hle_mid := huc_mono.monotoneOn hs_Icc ⟨hw_mid.1.le, hw_mid.2.le⟩
                (by linarith [hs.2, hw.2])
              dsimp [w_top]; linarith [huc_mid_lt1]
            have huc_Ico : perturbedRankMatch Q₂ Q₁ (c_seq n) s ∈ Ico (0 : ℝ) 1 :=
              ⟨hu₀c_Ico.1.trans (huc_maps hs_Icc).1, huc_lt.trans hw_top_Ioo.2⟩
            have hq_nn := quantileFn_nonneg_of_mem_Ico F₁ huc_Ico
            have hq_le := F₁.strictMonoOn_quantileFn.monotoneOn huc_Ico
              ⟨hw_top_Ioo.1.le, hw_top_Ioo.2⟩ huc_lt.le
            have h1cs : 1 - w ≤ 1 - c_seq n * s := by nlinarith [hc.1, hc.2, hs.1, hs.2]
            have hnum_nn := mul_nonneg hc.1.le hq_nn
            simp only [h_n, if_neg (not_le.mpr hsc)]
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn (h1w_pos.le.trans h1cs))]
            exact (div_le_div_of_nonneg_left hnum_nn h1w_pos h1cs).trans
              (div_le_div_of_nonneg_right (by nlinarith [hc.2, hq_nn, hq_le]) h1w_pos.le)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.1.le).mp hiv
    have hbound_s : ∀ s ∈ Ioc (0 : ℝ) w, h_n s ≤ Q₁ δ / (1 - w) := by
      intro s hs
      by_cases hsc : s ≤ perturbedLowestRank₁ Q₂ Q₁ (c_seq n)
      · simp only [h_n, if_pos hsc]
        exact div_nonneg hQ₁_δ_pos.le h1w_pos.le
      · push Not at hsc
        simp only [h_n, if_neg (not_le.mpr hsc)]
        have hs_esc : s ∈ Ioo (perturbedLowestRank₁ Q₂ Q₁ (c_seq n)) 1 :=
          ⟨hsc, hs.2.trans_lt hw.2⟩
        have huc_Ioo : perturbedRankMatch Q₂ Q₁ (c_seq n) s ∈
            Ioo (perturbedLowestRank₂ Q₂ Q₁ (c_seq n)) 1 := by
          refine ⟨?_, ?_⟩
          · rw [← huc_v₀]
            exact huc_mono ⟨le_rfl, hv₀c_Ico.2.le⟩ ⟨hs_esc.1.le, hs_esc.2.le⟩ hs_esc.1
          · rw [← huc_1]
            exact huc_mono ⟨hs_esc.1.le, hs_esc.2.le⟩ ⟨hv₀c_Ico.2.le, le_rfl⟩ hs_esc.2
        have hidx_eq : perturbedMatchingIndex Q₁ (c_seq n)
              (perturbedRankMatch Q₂ Q₁ (c_seq n) s) =
            perturbedMatchingIndex Q₂ (c_seq n) s + perturbedMatchingShift Q₂ Q₁ (c_seq n) :=
          (hmatch_iff s hs_esc _ huc_Ioo).mp (hfoc₂ s hs_esc).1
        have hidx_le : perturbedMatchingIndex Q₂ (c_seq n) s ≤
            perturbedMatchingIndex Q₂ (c_seq n) w :=
          (strictMonoOn_perturbedMatchingIndex F₂ hc).monotoneOn
            ⟨hs.1, hs.2.trans hw.2.le⟩ ⟨hw.1, hw.2.le⟩ hs.2
        have hidx_lt : perturbedMatchingIndex Q₁ (c_seq n)
              (perturbedRankMatch Q₂ Q₁ (c_seq n) s) <
            perturbedMatchingIndex Q₁ (c_seq n) δ := by
          linarith
        have huc_pos : 0 < perturbedRankMatch Q₂ Q₁ (c_seq n) s :=
          hu₀c_Ico.1.trans_lt huc_Ioo.1
        have huc_lt_δ := ((strictMonoOn_perturbedMatchingIndex F₁ hc).lt_iff_lt
          ⟨huc_pos, huc_Ioo.2.le⟩ ⟨hδ_Ioo.1, hδ_Ioo.2.le⟩).mp hidx_lt
        have hq_nn := quantileFn_nonneg_of_mem_Ico F₁ ⟨huc_pos.le, huc_Ioo.2⟩
        have hq_le := F₁.strictMonoOn_quantileFn.monotoneOn ⟨huc_pos.le, huc_Ioo.2⟩
          ⟨hδ_Ioo.1.le, hδ_Ioo.2⟩ huc_lt_δ.le
        have h1cs : 1 - w ≤ 1 - c_seq n * s := by nlinarith [hc.1, hc.2, hs.1, hs.2]
        have hnum_nn := mul_nonneg hc.1.le hq_nn
        exact (div_le_div_of_nonneg_left hnum_nn h1w_pos h1cs).trans
          (div_le_div_of_nonneg_right (by nlinarith [hc.2, hq_nn, hq_le]) h1w_pos.le)
    have hc_int : IntegrableOn (fun _ : ℝ ↦ Q₁ δ / (1 - w)) (Ioc (0 : ℝ) w) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    calc ∫ s in Ioc (0 : ℝ) w, h_n s
      _ ≤ ∫ _ in Ioc (0 : ℝ) w, (Q₁ δ / (1 - w)) :=
        setIntegral_mono_on hhn_int hc_int measurableSet_Ioc hbound_s
      _ = w * (Q₁ δ / (1 - w)) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hw.1.le]
      _ ≤ 1 * (Q₁ δ / (1 - w)) :=
        mul_le_mul_of_nonneg_right hw.2.le (div_nonneg hQ₁_δ_pos.le h1w_pos.le)
      _ = Q₁ δ / (1 - w) := one_mul _
      _ < ε := (div_lt_iff₀ h1w_pos).mpr hQ₁_δ
  · have hlow_bdd : ((-(1 / F₁.θMin) : ℝ) : EReal) ≤ lowerMatchingLimit Q₁ := by
      unfold lowerMatchingLimit
      have hge0 : 0 ≤ 1 / F₁.θMin := (one_div_pos.mpr hθMin_pos).le
      have hlhs : ((-(1 / F₁.θMin) : ℝ) : EReal) =
          -((ENNReal.ofReal (1 / F₁.θMin) : EReal)) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hge0, EReal.coe_neg]
      rw [hlhs, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
      calc ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 / (Q₁ s * (1 - s)))
        _ ≤ ∫⁻ _ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (2 / F₁.θMin) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
          have hs_01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
          have hq_ge : F₁.θMin ≤ Q₁ s := (F₁.quantileFn_mem_interiorInterval hs_01).1.le
          have h1s_ge : (1 / 2 : ℝ) ≤ 1 - s := by linarith [hs.2]
          have hden_ge : F₁.θMin * (1 / 2) ≤ Q₁ s * (1 - s) :=
            mul_le_mul hq_ge h1s_ge (by norm_num) (hθMin_pos.le.trans hq_ge)
          have h2_eq : 2 / F₁.θMin = 1 / (F₁.θMin * (1 / 2)) := by field_simp [hθMin_pos.ne']
          rw [h2_eq]
          exact one_div_le_one_div_of_le (mul_pos hθMin_pos (by norm_num)) hden_ge
        _ = ENNReal.ofReal (2 / F₁.θMin) * ENNReal.ofReal (1 / 2) := by
          rw [setLIntegral_const, Real.volume_Ioo]; norm_num
        _ = ENNReal.ofReal (1 / F₁.θMin) := by
          rw [← ENNReal.ofReal_mul (div_pos zero_lt_two hθMin_pos).le]
          congr 1; ring
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrhs_atBot (-(1 / F₁.θMin))] with n hlt_n
    have hc := hc_mem n
    have hiff_c := (asymPerturbedEquilibrium_canonical_props F₂ F₁ expTech hc).2.2.2.2.2.2.2.2.2.1
      w hw
    have hle_pert := hlow_bdd.trans (lowerMatchingLimit_le_lowerPerturbedMatchingLimit F₁ hc)
    have hnlt : ¬ lowerPerturbedMatchingLimit Q₁ (c_seq n) <
        ((perturbedMatchingIndex Q₂ (c_seq n) w +
          perturbedMatchingShift Q₂ Q₁ (c_seq n) : ℝ) : EReal) :=
      not_lt.mpr ((EReal.coe_lt_coe_iff.mpr hlt_n).trans_le hle_pert).le
    have hnmem : w ∉ Ioo (perturbedLowestRank₁ Q₂ Q₁ (c_seq n)) 1 := mt hiff_c.mpr hnlt
    have hw_le : w ≤ perturbedLowestRank₁ Q₂ Q₁ (c_seq n) := by
      by_contra hgt; push Not at hgt; exact hnmem ⟨hgt, hw.2⟩
    exact (if_pos hw_le).symm

private lemma tendsto_asymPerturbedExposure₁_of_atTop (F₁ F₂ : RegularValueDist)
    {c_seq : ℕ → ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_top : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop atTop)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    (F₂.θMax < ⊤ →
      Tendsto (fun n ↦ asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u)
        atTop (𝓝 (F₂.θMax.toReal * Real.log (1 / (1 - u))))) ∧
      (F₂.θMax = ⊤ →
        Tendsto (fun n ↦ asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u) atTop atTop) := by
  intro Q₁ Q₂
  refine ⟨fun htop₂ ↦ ?_, fun htop₂ ↦ ?_⟩
  · have hne_top : F₂.θMax ≠ ⊤ := htop₂.ne
    let M₂ := F₂.θMax.toReal
    have hM₂_pos : 0 < M₂ :=
      ENNReal.toReal_pos (zero_le.trans_lt F₂.θMin_lt_θMax).ne' hne_top
    have hQ₂_1 : Q₂ 1 = M₂ := F₂.quantileFn_one_of_ne_top hne_top
    have hQ₂_cont1 := F₂.continuousOn_quantileFn_Icc hne_top 1 ⟨zero_le_one, le_rfl⟩
    let h_n : ℕ → ℝ → ℝ := fun n s ↦
      if s ≤ perturbedLowestRank₁ Q₁ Q₂ (c_seq n) then 0
      else c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) / (1 - c_seq n * s)
    have h_int_eval : ∫ s in (0 : ℝ)..u, M₂ / (1 - s) = M₂ * Real.log (1 / (1 - u)) := by
      let F_log : ℝ → ℝ := fun s ↦ -M₂ * Real.log (1 - s)
      have hd : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt F_log (M₂ / (1 - s)) s := by
        intro s hs
        rw [uIcc_of_le hu.1.le] at hs
        have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt hu.2)
        have h1 : HasDerivAt (fun z ↦ 1 - z) (-1) s := (hasDerivAt_id s).const_sub 1
        exact ((h1.log h1s.ne').const_mul (-M₂)).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun s ↦ M₂ / (1 - s)) volume 0 u := by
        refine (continuousOn_const.div
          (continuousOn_const.sub continuousOn_id) ?_).intervalIntegrable
        intro s hs; rw [uIcc_of_le hu.1.le] at hs
        exact (sub_pos.mpr (hs.2.trans_lt hu.2)).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      dsimp only [F_log]
      rw [sub_zero, Real.log_one, mul_zero, sub_zero, one_div, Real.log_inv]
      ring
    rw [← h_int_eval]
    have hdct : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..u, h_n n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..u, M₂ / (1 - s))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ M₂ / (1 - u))
      · exact Eventually.of_forall fun n ↦
          measurable_perturbedExposureIntegrand F₁ F₂ (hc_mem n) hu
      · refine Eventually.of_forall fun n ↦ ?_
        have hc := hc_mem n
        obtain ⟨_, _, _, _, _, _, hu₀c_Ico, hv₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _,
          _, hvc_mono, hvc_maps, _, _, _, _, hvc_1, _⟩ :=
          asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
        filter_upwards with s hs
        rw [uIoc_of_le hu.1.le] at hs
        have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
        by_cases hsc : s ≤ perturbedLowestRank₁ Q₁ Q₂ (c_seq n)
        · simp only [h_n, if_pos hsc, norm_zero]
          exact div_nonneg hM₂_pos.le h1u_pos.le
        · push Not at hsc
          simp only [h_n, if_neg (not_le.mpr hsc)]
          have hs_Icc : s ∈ Icc (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 :=
            ⟨hsc.le, hs.2.trans hu.2.le⟩
          have hvc_lt1 : perturbedRankMatch Q₁ Q₂ (c_seq n) s < 1 := by
            rw [← hvc_1]
            exact hvc_mono hs_Icc ⟨hu₀c_Ico.2.le, le_rfl⟩ (hs.2.trans_lt hu.2)
          have hvc_Ico : perturbedRankMatch Q₁ Q₂ (c_seq n) s ∈ Ico (0 : ℝ) 1 :=
            ⟨hv₀c_Ico.1.trans (hvc_maps hs_Icc).1, hvc_lt1⟩
          have hq_nn := quantileFn_nonneg_of_mem_Ico F₂ hvc_Ico
          have hq_le : Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) ≤ M₂ := by
            have hlt := (F₂.quantileFn_mem_halfOpenSupport hvc_Ico).2
            rw [← ENNReal.ofReal_toReal hne_top] at hlt
            exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq_nn).mp hlt).le
          have h1cs : 1 - u ≤ 1 - c_seq n * s := by nlinarith [hc.1, hc.2, hs.1, hs.2]
          have hnum_nn := mul_nonneg hc.1.le hq_nn
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn (h1u_pos.le.trans h1cs))]
          exact (div_le_div_of_nonneg_left hnum_nn h1u_pos h1cs).trans
            (div_le_div_of_nonneg_right (by nlinarith [hc.2, hq_nn, hq_le]) h1u_pos.le)
      · exact intervalIntegrable_const
      · have hae_u : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ u := ae_iff.mpr (by simp)
        filter_upwards [hae_u] with s hsu hs
        rw [uIoc_of_le hu.1.le] at hs
        have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, (lt_of_le_of_ne hs.2 hsu).trans hu.2⟩
        obtain ⟨hev_s, htend_vc⟩ :=
          tendsto_perturbedRankMatch_one_of_atTop F₁ F₂ hc_mem hc_lim hC_top hs_Ioo
        have hvc_nhds : Tendsto (fun n ↦ perturbedRankMatch Q₁ Q₂ (c_seq n) s) atTop
            (𝓝[Icc (0 : ℝ) 1] 1) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨htend_vc, ?_⟩
          filter_upwards [hev_s] with n hs_n
          obtain ⟨_, _, _, _, _, _, _, hv₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, hvc_maps, _⟩ := asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech (hc_mem n)
          have hm := hvc_maps ⟨hs_n.1.le, hs_n.2.le⟩
          exact ⟨hv₀c_Ico.1.trans hm.1, hm.2⟩
        have hq_lim : Tendsto (fun n ↦ Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s))
            atTop (𝓝 M₂) := by
          rw [← hQ₂_1]; exact hQ₂_cont1.tendsto.comp hvc_nhds
        have hnum := hc_lim.mul hq_lim
        have hden : Tendsto (fun n ↦ 1 - c_seq n * s) atTop (𝓝 (1 - 1 * s)) :=
          tendsto_const_nhds.sub (hc_lim.mul tendsto_const_nhds)
        have hdiv := hnum.div hden (by rw [one_mul]; exact (sub_pos.mpr hs_Ioo.2).ne')
        rw [one_mul, one_mul] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hev_s] with n hs_n
        exact (if_neg (not_le.mpr hs_n.1)).symm
    refine hdct.congr' ?_
    filter_upwards with n
    exact (asymPerturbedExposure₁_eq_integral_zero F₁ F₂ (hc_mem n) hu).symm
  · rw [tendsto_atTop]
    intro M
    let M' := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let x_R := max (4 * M' / u) (F₂.θMin + 1)
    have hx_R_int : x_R ∈ F₂.interiorInterval :=
      ⟨by dsimp [x_R]; linarith [le_max_right (4 * M' / u) (F₂.θMin + 1)],
       htop₂ ▸ ENNReal.ofReal_lt_top⟩
    let w_R := F₂.cdfFn x_R
    have hw_R_Ioo : w_R ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, F₂.cdfFn_lt_one hx_R_int.2⟩
      rw [← F₂.cdfFn_of_le_θMin le_rfl]
      exact F₂.strictMonoOn_cdfFn ⟨le_rfl, F₂.θMin_lt_θMax.le⟩
        ⟨hx_R_int.1.le, hx_R_int.2.le⟩ hx_R_int.1
    have hQ₂_wR : 4 * M' / u ≤ Q₂ w_R := by
      have heq : Q₂ w_R = x_R := F₂.quantileFn_cdfFn ⟨hx_R_int.1.le, hx_R_int.2.le⟩
      rw [heq]; exact le_max_left _ _
    let s₀ := u / 2
    have hs₀_Ioo : s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [s₀]; linarith [hu.1], by dsimp [s₀]; linarith [hu.2]⟩
    obtain ⟨hev_s₀, htend_s₀⟩ :=
      tendsto_perturbedRankMatch_one_of_atTop F₁ F₂ hc_mem hc_lim hC_top hs₀_Ioo
    have hev_wR : ∀ᶠ n in atTop, w_R < perturbedRankMatch Q₁ Q₂ (c_seq n) s₀ :=
      htend_s₀ (Ioi_mem_nhds hw_R_Ioo.2)
    have hev_c : ∀ᶠ n in atTop, (1 / 2 : ℝ) < c_seq n :=
      hc_lim (Ioi_mem_nhds (by norm_num))
    filter_upwards [hev_s₀, hev_wR, hev_c] with n hs₀_n hwR_n hc_gt
    have hc := hc_mem n
    obtain ⟨_, _, _, _, _, _, hu₀c_Ico, hv₀c_Ico, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hvc_mono, hvc_maps, _, _, _, _, hvc_1, _⟩ :=
      asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech hc
    let h_n : ℝ → ℝ := fun s ↦
      if s ≤ perturbedLowestRank₁ Q₁ Q₂ (c_seq n) then 0
      else c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) / (1 - c_seq n * s)
    have h_eq := asymPerturbedExposure₁_eq_integral_zero F₁ F₂ hc hu
    have hs₀_nn : 0 ≤ s₀ := hs₀_Ioo.1.le
    have hs₀_le_u : s₀ ≤ u := by dsimp [s₀]; linarith [hu.1]
    have hhn_iv : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ u → IntervalIntegrable h_n volume a b := by
      intro a b ha hab hbu
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
      have hm := measurable_perturbedExposureIntegrand F₁ F₂ hc hu
      dsimp only at hm
      rw [uIoc_of_le hu.1.le] at hm
      have hsub_ab : Ioo a b ⊆ Ioc 0 u := fun s hs ↦ ⟨ha.trans_lt hs.1, hs.2.le.trans hbu⟩
      have hm_sub : AEStronglyMeasurable h_n (volume.restrict (Ioo a b)) :=
        hm.mono_measure (Measure.restrict_mono hsub_ab le_rfl)
      let w_top := (perturbedRankMatch Q₁ Q₂ (c_seq n) ((u + 1) / 2) + 1) / 2
      have hu_mid : (u + 1) / 2 ∈ Ioo (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 :=
        ⟨hs₀_n.1.trans (by dsimp [s₀]; linarith [hu.1, hu.2]), by linarith [hu.2]⟩
      have hvc_mid_lt1 : perturbedRankMatch Q₁ Q₂ (c_seq n) ((u + 1) / 2) < 1 := by
        conv_rhs => rw [← hvc_1]
        exact hvc_mono ⟨hu_mid.1.le, hu_mid.2.le⟩ ⟨hu₀c_Ico.2.le, le_rfl⟩ hu_mid.2
      have hw_top_Ioo : w_top ∈ Ioo (0 : ℝ) 1 := by
        have hm_mid := hvc_maps ⟨hu_mid.1.le, hu_mid.2.le⟩
        exact ⟨by dsimp [w_top]; linarith [hv₀c_Ico.1.trans hm_mid.1],
          by dsimp [w_top]; linarith [hvc_mid_lt1]⟩
      have hc_int : IntegrableOn (fun _ : ℝ ↦ Q₂ w_top / (1 - u)) (Ioo a b) volume :=
        integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      refine hc_int.mono' hm_sub ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
      by_cases hsc : s ≤ perturbedLowestRank₁ Q₁ Q₂ (c_seq n)
      · simp only [h_n, if_pos hsc, norm_zero]
        exact div_nonneg (quantileFn_pos_of_mem_Ioo F₂ hw_top_Ioo).le h1u_pos.le
      · push Not at hsc
        have hs_Icc : s ∈ Icc (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 :=
          ⟨hsc.le, (hs.2.le.trans hbu).trans hu.2.le⟩
        have hvc_lt : perturbedRankMatch Q₁ Q₂ (c_seq n) s < w_top := by
          have hle_mid := hvc_mono.monotoneOn hs_Icc ⟨hu_mid.1.le, hu_mid.2.le⟩
            (by linarith [hs.2, hbu, hu.2])
          dsimp [w_top]; linarith [hvc_mid_lt1]
        have hvc_Ico : perturbedRankMatch Q₁ Q₂ (c_seq n) s ∈ Ico (0 : ℝ) 1 :=
          ⟨hv₀c_Ico.1.trans (hvc_maps hs_Icc).1, hvc_lt.trans hw_top_Ioo.2⟩
        have hq_nn := quantileFn_nonneg_of_mem_Ico F₂ hvc_Ico
        have hq_le := F₂.strictMonoOn_quantileFn.monotoneOn hvc_Ico
          ⟨hw_top_Ioo.1.le, hw_top_Ioo.2⟩ hvc_lt.le
        have h1cs : 1 - u ≤ 1 - c_seq n * s := by
          nlinarith [hc.1, hc.2, ha.trans hs.1.le, hs.2.le.trans hbu]
        have hnum_nn := mul_nonneg hc.1.le hq_nn
        simp only [h_n, if_neg (not_le.mpr hsc)]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn (h1u_pos.le.trans h1cs))]
        exact (div_le_div_of_nonneg_left hnum_nn h1u_pos h1cs).trans
          (div_le_div_of_nonneg_right (by nlinarith [hc.2, hq_nn, hq_le]) h1u_pos.le)
    change M ≤ asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u
    rw [h_eq]
    change M ≤ ∫ s in (0 : ℝ)..u, h_n s
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hhn_iv 0 s₀ le_rfl hs₀_nn hs₀_le_u) (hhn_iv s₀ u hs₀_nn hs₀_le_u le_rfl)]
    have hp1_nn : 0 ≤ ∫ s in (0 : ℝ)..s₀, h_n s := by
      rw [intervalIntegral.integral_of_le hs₀_nn]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      by_cases hsc : s ≤ perturbedLowestRank₁ Q₁ Q₂ (c_seq n)
      · simp [h_n, hsc]
      · push Not at hsc
        simp only [h_n, if_neg (not_le.mpr hsc)]
        have hs_Icc : s ∈ Icc (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 :=
          ⟨hsc.le, (hs.2.trans hs₀_le_u).trans hu.2.le⟩
        have hvc_lt1 : perturbedRankMatch Q₁ Q₂ (c_seq n) s < 1 := by
          rw [← hvc_1]
          exact hvc_mono hs_Icc ⟨(hs₀_n.1.trans hs₀_n.2).le, le_rfl⟩
            ((hs.2.trans hs₀_le_u).trans_lt hu.2)
        have hvc_Ico : perturbedRankMatch Q₁ Q₂ (c_seq n) s ∈ Ico (0 : ℝ) 1 :=
          ⟨hv₀c_Ico.1.trans (hvc_maps hs_Icc).1, hvc_lt1⟩
        have h1cs : 0 < 1 - c_seq n * s := by
          nlinarith [hc.1, hc.2, hs.1, (hs.2.trans hs₀_le_u).trans hu.2.le]
        exact div_nonneg (mul_nonneg hc.1.le (quantileFn_nonneg_of_mem_Ico F₂ hvc_Ico)) h1cs.le
    have hp2_ge : M' ≤ ∫ s in s₀..u, h_n s := by
      rw [intervalIntegral.integral_of_le hs₀_le_u]
      have hc_int : IntegrableOn (fun _ : ℝ ↦ 2 * M' / u) (Ioc s₀ u) volume :=
        integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      have hhn_on : IntegrableOn h_n (Ioc s₀ u) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀_le_u).mp
          (hhn_iv s₀ u hs₀_nn hs₀_le_u le_rfl)
      have hge_on : ∀ s ∈ Ioc s₀ u, 2 * M' / u ≤ h_n s := by
        intro s hs
        have hsc : perturbedLowestRank₁ Q₁ Q₂ (c_seq n) < s := hs₀_n.1.trans hs.1
        simp only [h_n, if_neg (not_le.mpr hsc)]
        have hs_Icc : s ∈ Icc (perturbedLowestRank₁ Q₁ Q₂ (c_seq n)) 1 :=
          ⟨hsc.le, hs.2.trans hu.2.le⟩
        have hvc_lt1 : perturbedRankMatch Q₁ Q₂ (c_seq n) s < 1 := by
          rw [← hvc_1]
          exact hvc_mono hs_Icc ⟨(hs₀_n.1.trans hs₀_n.2).le, le_rfl⟩ (hs.2.trans_lt hu.2)
        have hvc_gt_wR : w_R < perturbedRankMatch Q₁ Q₂ (c_seq n) s :=
          hwR_n.trans_le
            (hvc_mono.monotoneOn ⟨hs₀_n.1.le, hs₀_n.2.le⟩ hs_Icc hs.1.le)
        have hq_ge : 4 * M' / u ≤ Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) :=
          hQ₂_wR.trans (F₂.strictMonoOn_quantileFn.monotoneOn ⟨hw_R_Ioo.1.le, hw_R_Ioo.2⟩
            ⟨(hw_R_Ioo.1.trans hvc_gt_wR).le, hvc_lt1⟩ hvc_gt_wR.le)
        have h1cs_pos : 0 < 1 - c_seq n * s := by
          nlinarith [hc.1, hc.2, hs₀_nn.trans hs.1.le, hs.2.trans hu.2.le]
        have h1cs_le1 : 1 - c_seq n * s ≤ 1 := by nlinarith [hc.1, hs₀_nn.trans hs.1.le]
        have hnum_ge : 2 * M' / u ≤ c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) := by
          have h4_pos : 0 < 4 * M' / u := div_pos (by linarith) hu.1
          calc 2 * M' / u = (1 / 2) * (4 * M' / u) := by ring
            _ ≤ c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) :=
              mul_le_mul hc_gt.le hq_ge h4_pos.le hc.1.le
        calc 2 * M' / u = (2 * M' / u) / 1 := (div_one _).symm
          _ ≤ (c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s)) / 1 :=
            div_le_div_of_nonneg_right hnum_ge zero_le_one
          _ ≤ c_seq n * Q₂ (perturbedRankMatch Q₁ Q₂ (c_seq n) s) / (1 - c_seq n * s) :=
            div_le_div_of_nonneg_left
              (le_trans (div_pos (by linarith) hu.1).le hnum_ge) h1cs_pos h1cs_le1
      calc M' = (u - s₀) * (2 * M' / u) := by
            dsimp [s₀]; field_simp [hu.1.ne']; ring
        _ = ∫ _ in Ioc s₀ u, (2 * M' / u) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hs₀_le_u)]
        _ ≤ ∫ s in Ioc s₀ u, h_n s :=
            setIntegral_mono_on hc_int hhn_on measurableSet_Ioc hge_on
    have hM_le : M ≤ M' := le_max_left M 1
    linarith

private lemma sequential_convergence_instantExit (F₁ F₂ : RegularValueDist) (G : EscalationTech)
    {c_seq : ℕ → ℝ} (hc_mem : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    (hc_lim : Tendsto c_seq atTop (𝓝 1))
    (hC_top : Tendsto (fun n ↦ perturbedMatchingShift F₁.quantileFn F₂.quantileFn (c_seq n))
      atTop atTop)
    {s₁ s₂ : ℝ → ℝ → ℝ≥0∞}
    (heq : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    (∀ w ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal) atTop (𝓝 0)) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1,
        (F₂.θMax < ⊤ →
          Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal)
            atTop (𝓝 (F₂.θMax.toReal * Real.log (1 / (1 - u))))) ∧
          (F₂.θMax = ⊤ →
            Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal) atTop atTop)) ∧
      Tendsto
        (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n)
          (s₁ (c_seq n)) (s₂ (c_seq n)))
        atTop (𝓝 1) := by
  intro Q₁ Q₂
  have hb₁_eq_n : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ n,
      G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal =
        asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) u := by
    intro u hu n
    have hc := hc_mem n
    have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
    have hq := F₁.quantileFn_mem_interiorInterval hu
    rw [(hcan.2.1 _ _ (heq _ hc)).1 ⟨hq.1, hq.2.le⟩]
    exact hcan.2.2.2.2.1 u ⟨hu.1.le, hu.2⟩
  have hb₂_eq_n : ∀ w ∈ Ioo (0 : ℝ) 1, ∀ n,
      G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal =
        asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) w := by
    intro w hw n
    have hc := hc_mem n
    have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
    have hq := F₂.quantileFn_mem_interiorInterval hw
    rw [(hcan.2.1 _ _ (heq _ hc)).2 ⟨hq.1, hq.2.le⟩]
    exact hcan.2.2.2.2.2.1 w ⟨hw.1.le, hw.2⟩
  refine ⟨fun w hw ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · exact (tendsto_asymPerturbedExposure₂_zero_of_atTop F₁ F₂ hc_mem hc_lim hC_top hw).congr
      fun n ↦ (hb₂_eq_n w hw n).symm
  · obtain ⟨hfin, hinf⟩ :=
      tendsto_asymPerturbedExposure₁_of_atTop F₁ F₂ hc_mem hc_lim hC_top hu
    exact ⟨fun ht ↦ (hfin ht).congr fun n ↦ (hb₁_eq_n u hu n).symm,
      fun ht ↦ (hinf ht).congr fun n ↦ (hb₁_eq_n u hu n).symm⟩
  · apply tendsto_perturbedStrategyPeaceProb_of_strategyPeaceProb G F₁ F₂ hc_mem hc_lim
    have hcongr_n : (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (s₁ (c_seq n)) (s₂ (c_seq n))) =
        fun n ↦ ∫ p : ℝ × ℝ,
          Real.exp (-min (asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) p.1)
            (asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) p.2))
          ∂(unitOpenMeasure'.prod unitOpenMeasure') := by
      ext n
      exact strategyPeaceProb_asymPerturbed_eq_unitOpen G F₁ F₂ (hc_mem n) (heq _ (hc_mem n))
    rw [hcongr_n]
    have h1_int : (1 : ℝ) = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(unitOpenMeasure'.prod unitOpenMeasure') := by
      rw [integral_const, probReal_univ, one_smul]
    rw [h1_int]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · refine Eventually.of_forall fun n ↦ ?_
      obtain ⟨_, _, _, _, hb₁_c, hb₂_c, _, _, _, _, hb1_cont, hb2_cont, _⟩ :=
        asymPerturbedEquilibrium_canonical_props F₁ F₂ expTech (hc_mem n)
      let cb1 := (Ico (0 : ℝ) 1).piecewise (asymPerturbedExposure₁ Q₁ Q₂ (c_seq n)) (fun _ ↦ 0)
      let cb2 := (Ico (0 : ℝ) 1).piecewise (asymPerturbedExposure₂ Q₁ Q₂ (c_seq n)) (fun _ ↦ 0)
      have hm1 : Measurable cb1 :=
        (hb1_cont.congr fun u hu ↦ (hb₁_c u hu).symm).measurable_piecewise
          continuousOn_const measurableSet_Ico
      have hm2 : Measurable cb2 :=
        (hb2_cont.congr fun w hw ↦ (hb₂_c w hw).symm).measurable_piecewise
          continuousOn_const measurableSet_Ico
      have hm : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-min (cb1 p.1) (cb2 p.2))) :=
        Real.continuous_exp.measurable.comp
          (((hm1.comp measurable_fst).min (hm2.comp measurable_snd)).neg)
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_mem_prod_unitOpen'] with p hp
      simp [cb1, cb2, piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.1.1.le, hp.1.2⟩,
        piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.2.1.le, hp.2.2⟩]
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [ae_mem_prod_unitOpen'] with p hp
      have hb1_nn := asymPerturbedExposure₁_nonneg F₁ F₂ (hc_mem n) ⟨hp.1.1.le, hp.1.2⟩
      have hb2_nn := asymPerturbedExposure₁_nonneg F₂ F₁ (hc_mem n) ⟨hp.2.1.le, hp.2.2⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min hb1_nn hb2_nn))
    · exact integrable_const (1 : ℝ)
    · filter_upwards [ae_mem_prod_unitOpen'] with p hp
      have ht2 := tendsto_asymPerturbedExposure₂_zero_of_atTop F₁ F₂ hc_mem hc_lim hC_top hp.2
      have hmin0 : Tendsto (fun n ↦ min (asymPerturbedExposure₁ Q₁ Q₂ (c_seq n) p.1)
          (asymPerturbedExposure₂ Q₁ Q₂ (c_seq n) p.2)) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_)
          (Eventually.of_forall fun n ↦ min_le_right _ _) ht2
        exact le_min (asymPerturbedExposure₁_nonneg F₁ F₂ (hc_mem n) ⟨hp.1.1.le, hp.1.2⟩)
          (asymPerturbedExposure₁_nonneg F₂ F₁ (hc_mem n) ⟨hp.2.1.le, hp.2.2⟩)
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hmin0.neg
      rw [neg_zero, Real.exp_zero] at hexp
      exact hexp

private lemma tendsto_perturbedMatchingShift_atTop_of_θMax_lt (F₁ F₂ : RegularValueDist)
    (hθ : F₂.θMax < F₁.θMax) :
    Tendsto (perturbedMatchingShift F₁.quantileFn F₂.quantileFn) (𝓝[<] (1 : ℝ)) atTop := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have hne_top₂ : F₂.θMax ≠ ⊤ := (lt_of_lt_of_le hθ le_top).ne
  let M₂ := F₂.θMax.toReal
  have hM₂_pos : 0 < M₂ :=
    ENNReal.toReal_pos (zero_le.trans_lt F₂.θMin_lt_θMax).ne' hne_top₂
  have hex_M₁ : ∃ M₁ : ℝ, max M₂ F₁.θMin < M₁ ∧ ENNReal.ofReal M₁ < F₁.θMax := by
    by_cases htop₁ : F₁.θMax = ⊤
    · exact ⟨max M₂ F₁.θMin + 1, lt_add_one _, htop₁ ▸ ENNReal.ofReal_lt_top⟩
    · have hM₁_pos_top : 0 < F₁.θMax.toReal :=
        ENNReal.toReal_pos (zero_le.trans_lt F₁.θMin_lt_θMax).ne' htop₁
      have hlt₁ : M₂ < F₁.θMax.toReal := by
        have hlt := hθ
        rw [← ENNReal.ofReal_toReal hne_top₂, ← ENNReal.ofReal_toReal htop₁] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM₂_pos.le).mp hlt
      have hlt₂ : F₁.θMin < F₁.θMax.toReal := by
        have hlt := F₁.θMin_lt_θMax
        rw [← ENNReal.ofReal_toReal htop₁] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hM₁_pos_top).mp hlt
      have hm_lt : max M₂ F₁.θMin < F₁.θMax.toReal := max_lt hlt₁ hlt₂
      let M₁ := (max M₂ F₁.θMin + F₁.θMax.toReal) / 2
      refine ⟨M₁, by dsimp [M₁]; linarith, ?_⟩
      rw [← ENNReal.ofReal_toReal htop₁]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by dsimp [M₁]; linarith [hM₂_pos, le_max_left M₂ F₁.θMin])).mpr
        (by dsimp [M₁]; linarith)
  obtain ⟨M₁, hM₁_gt, hM₁_lt⟩ := hex_M₁
  have hM₂_lt_M₁ : M₂ < M₁ := (le_max_left M₂ F₁.θMin).trans_lt hM₁_gt
  have hM₁_int : M₁ ∈ F₁.interiorInterval :=
    ⟨(le_max_right M₂ F₁.θMin).trans_lt hM₁_gt, hM₁_lt⟩
  let u_star := max (3 / 4 : ℝ) (F₁.cdfFn M₁)
  have hu_star_Ioo : u_star ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
     max_lt (by norm_num) (F₁.cdfFn_lt_one hM₁_int.2)⟩
  let δ := 1 / M₂ - 1 / M₁
  have hδ_pos : 0 < δ := sub_pos.mpr (one_div_lt_one_div_of_lt hM₂_pos hM₂_lt_M₁)
  have hq1_12_pos : 0 < Q₁ (1 / 2) := quantileFn_pos_of_mem_Ioo F₁ ⟨by norm_num, by norm_num⟩
  let K₀ := 1 / (Q₁ (1 / 2) * (1 - u_star))
  have hK₀_pos : 0 < K₀ := one_div_pos.mpr (mul_pos hq1_12_pos (sub_pos.mpr hu_star_Ioo.2))
  have hlower_fn : Tendsto
      (fun c : ℝ ↦ -K₀ + δ * (Real.log (1 - c * u_star) - Real.log (1 - c)))
      (𝓝[<] (1 : ℝ)) atTop := by
    have ht_ustar : Tendsto (fun c : ℝ ↦ Real.log (1 - c * u_star)) (𝓝[<] (1 : ℝ))
        (𝓝 (Real.log (1 - u_star))) := by
      have hcont : ContinuousAt (fun c : ℝ ↦ Real.log (1 - c * u_star)) 1 :=
        Real.continuousAt_log (by rw [one_mul]; exact (sub_pos.mpr hu_star_Ioo.2).ne') |>.comp
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht_1c_nhds : Tendsto (fun c : ℝ ↦ 1 - c) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun c : ℝ ↦ 1 - c) 1 := continuousAt_const.sub continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht_1c : Tendsto (fun c : ℝ ↦ 1 - c) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨ht_1c_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact sub_pos.mpr (mem_Iio.mp hc)
    have ht_neg_log : Tendsto (fun c : ℝ ↦ -Real.log (1 - c)) (𝓝[<] (1 : ℝ)) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht_1c)
    rw [tendsto_atTop]
    intro R
    have hev1 : ∀ᶠ c in 𝓝[<] (1 : ℝ),
        Real.log (1 - u_star) - 1 < Real.log (1 - c * u_star) :=
      ht_ustar (Ioi_mem_nhds (sub_one_lt (Real.log (1 - u_star))))
    have hev2 := ht_neg_log.eventually_gt_atTop
      ((R + K₀) / δ - Real.log (1 - u_star) + 1)
    filter_upwards [hev1, hev2] with c hc1 hc2
    have hc2' : (R + K₀) / δ - Real.log (1 - u_star) + 1 < -Real.log (1 - c) := hc2
    have hsum : (R + K₀) / δ < Real.log (1 - c * u_star) - Real.log (1 - c) := by linarith
    have hmul := (div_lt_iff₀ hδ_pos).mp hsum
    linarith
  refine Filter.tendsto_atTop_mono' _ ?_ hlower_fn
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with c hc
  have hc_01 : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
  let g_c : ℝ → ℝ := fun s ↦ (Q₁ s - Q₂ s) / (Q₁ s * Q₂ s * (1 - c * s))
  have hg_eq_diff : ∀ s ∈ Ioo (0 : ℝ) 1,
      g_c s = 1 / (Q₂ s * (1 - c * s)) - 1 / (Q₁ s * (1 - c * s)) := by
    intro s hs
    have hq1 := (quantileFn_pos_of_mem_Ioo F₁ hs).ne'
    have hq2 := (quantileFn_pos_of_mem_Ioo F₂ hs).ne'
    have h1cs : 0 < 1 - c * s := by nlinarith [hc_01.1, hc_01.2, hs.1, hs.2]
    dsimp only [g_c, Q₁, Q₂]
    field_simp [hq1, hq2, h1cs.ne']
  have hg_iv : ∀ a b : ℝ, a ∈ Ioc (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 → a ≤ b →
      IntervalIntegrable g_c volume a b := by
    intro a b ha hb hab
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have h1 := integrableOn_perturbedMatchingIntegrand_Ioo F₂ hc_01 ha hb hab
    have h2 := integrableOn_perturbedMatchingIntegrand_Ioo F₁ hc_01 ha hb hab
    exact (h1.sub h2).congr_fun
      (fun s hs ↦ (hg_eq_diff s ⟨ha.1.trans hs.1, hs.2.trans_le hb.2⟩).symm) measurableSet_Ioo
  have h12_Ioc : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hust_Ioc : u_star ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hu_star_Ioo.1], hu_star_Ioo.2.le⟩
  have h1_Ioc : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hshift_iv : perturbedMatchingShift Q₁ Q₂ c = ∫ s in (1 / 2 : ℝ)..1, g_c s := by
    rw [perturbedMatchingShift_eq_integral F₁ F₂ hc_01,
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  rw [hshift_iv, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_iv (1 / 2) u_star h12_Ioc hust_Ioc hu_star_Ioo.1.le)
    (hg_iv u_star 1 hust_Ioc h1_Ioc hu_star_Ioo.2.le)]
  have hp1_ge : -K₀ ≤ ∫ s in (1 / 2 : ℝ)..u_star, g_c s := by
    rw [intervalIntegral.integral_of_le hu_star_Ioo.1.le, integral_Ioc_eq_integral_Ioo]
    have hc_int : IntegrableOn (fun _ : ℝ ↦ -K₀) (Ioo (1 / 2 : ℝ) u_star) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hg_on : IntegrableOn g_c (Ioo (1 / 2 : ℝ) u_star) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu_star_Ioo.1.le).mp
        (hg_iv (1 / 2) u_star h12_Ioc hust_Ioc hu_star_Ioo.1.le)
    have hge_on : ∀ s ∈ Ioo (1 / 2 : ℝ) u_star, -K₀ ≤ g_c s := by
      intro s hs
      have hs_01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans hu_star_Ioo.2⟩
      rw [hg_eq_diff s hs_01]
      have h1cs : 1 - u_star ≤ 1 - c * s := by nlinarith [hc_01.1, hc_01.2, hs.1, hs.2]
      have hq1_ge : Q₁ (1 / 2) ≤ Q₁ s :=
        F₁.strictMonoOn_quantileFn.monotoneOn ⟨by norm_num, by norm_num⟩
          ⟨hs_01.1.le, hs_01.2⟩ hs.1.le
      have h2_nn : 0 ≤ 1 / (Q₂ s * (1 - c * s)) :=
        (one_div_pos.mpr (mul_pos (quantileFn_pos_of_mem_Ioo F₂ hs_01)
          ((sub_pos.mpr hu_star_Ioo.2).trans_le h1cs))).le
      have h1_le : 1 / (Q₁ s * (1 - c * s)) ≤ K₀ :=
        one_div_le_one_div_of_le (mul_pos hq1_12_pos (sub_pos.mpr hu_star_Ioo.2))
          (mul_le_mul hq1_ge h1cs (sub_pos.mpr hu_star_Ioo.2).le (hq1_12_pos.le.trans hq1_ge))
      linarith
    calc -K₀ = -1 * K₀ := by ring
      _ ≤ -(u_star - 1 / 2) * K₀ := by
          nlinarith [hu_star_Ioo.1, hu_star_Ioo.2, hK₀_pos]
      _ = ∫ _ in Ioo (1 / 2 : ℝ) u_star, (-K₀) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hu_star_Ioo.1.le)]
          ring
      _ ≤ ∫ s in Ioo (1 / 2 : ℝ) u_star, g_c s :=
          setIntegral_mono_on hc_int hg_on measurableSet_Ioo hge_on
  have hp2_ge : δ * (Real.log (1 - c * u_star) - Real.log (1 - c)) ≤
      ∫ s in u_star..1, g_c s := by
    let P_c : ℝ → ℝ := fun s ↦ -(δ / c) * Real.log (1 - c * s)
    have hd_Pc : ∀ s ∈ uIcc u_star 1, HasDerivAt P_c (δ / (1 - c * s)) s := by
      intro s hs
      rw [uIcc_of_le hu_star_Ioo.2.le] at hs
      have h1cs : 0 < 1 - c * s := by nlinarith [hc_01.1, hc_01.2, hu_star_Ioo.1, hs.1, hs.2]
      have h1 : HasDerivAt (fun z ↦ 1 - c * z) (-c) s :=
        ((hasDerivAt_id s).const_mul c).const_sub 1 |>.congr_deriv (by ring)
      exact ((h1.log h1cs.ne').const_mul (-(δ / c))).congr_deriv
        (by field_simp [hc_01.1.ne', h1cs.ne'])
    have hint_δ : IntervalIntegrable (fun s ↦ δ / (1 - c * s)) volume u_star 1 := by
      refine (continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_).intervalIntegrable
      intro s hs; rw [uIcc_of_le hu_star_Ioo.2.le] at hs
      have h1cs : 0 < 1 - c * s := by nlinarith [hc_01.1, hc_01.2, hu_star_Ioo.1, hs.1, hs.2]
      exact h1cs.ne'
    have heval_δ : ∫ s in u_star..1, δ / (1 - c * s) =
        (δ / c) * (Real.log (1 - c * u_star) - Real.log (1 - c)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_Pc hint_δ]
      dsimp only [P_c]; rw [mul_one]; ring
    have hlog_diff_nn : 0 ≤ Real.log (1 - c * u_star) - Real.log (1 - c) := by
      refine sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr hc_01.2) ?_)
      nlinarith [hc_01.1, hu_star_Ioo.2]
    have hδc_ge : δ ≤ δ / c := by
      rw [le_div_iff₀ hc_01.1]
      nlinarith [hc_01.2, hδ_pos]
    calc δ * (Real.log (1 - c * u_star) - Real.log (1 - c))
      _ ≤ (δ / c) * (Real.log (1 - c * u_star) - Real.log (1 - c)) :=
        mul_le_mul_of_nonneg_right hδc_ge hlog_diff_nn
      _ = ∫ s in u_star..1, δ / (1 - c * s) := heval_δ.symm
      _ ≤ ∫ s in u_star..1, g_c s := by
        rw [intervalIntegral.integral_of_le hu_star_Ioo.2.le, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le hu_star_Ioo.2.le, integral_Ioc_eq_integral_Ioo]
        have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu_star_Ioo.2.le).mp hint_δ
        have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu_star_Ioo.2.le).mp
          (hg_iv u_star 1 hust_Ioc h1_Ioc hu_star_Ioo.2.le)
        refine setIntegral_mono_on h1 h2 measurableSet_Ioo fun s hs ↦ ?_
        have hs_01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu_star_Ioo.1, hs.1], hs.2⟩
        have h1cs_pos : 0 < 1 - c * s := by nlinarith [hc_01.1, hc_01.2, hs_01.1, hs_01.2]
        have hcM₁_lt : F₁.cdfFn M₁ < s := (le_max_right _ _).trans_lt hs.1
        have hM₁_lt_q1 : M₁ < Q₁ s := by
          rw [← F₁.quantileFn_cdfFn ⟨hM₁_int.1.le, hM₁_int.2.le⟩]
          exact F₁.strictMonoOn_quantileFn
            ⟨ProbabilityTheory.cdf_nonneg F₁.μ M₁, F₁.cdfFn_lt_one hM₁_int.2⟩
            ⟨hs_01.1.le, hs_01.2⟩ hcM₁_lt
        have hq2_pos : 0 < Q₂ s := quantileFn_pos_of_mem_Ioo F₂ hs_01
        have hq2_lt_M₂ : Q₂ s < M₂ := by
          have hlt := (F₂.quantileFn_mem_halfOpenSupport ⟨hs_01.1.le, hs_01.2⟩).2
          rw [← ENNReal.ofReal_toReal hne_top₂] at hlt
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq2_pos.le).mp hlt
        have hq1_pos : 0 < Q₁ s := quantileFn_pos_of_mem_Ioo F₁ hs_01
        have hdiff_ge : δ ≤ 1 / Q₂ s - 1 / Q₁ s := by
          have h1_ge : 1 / M₂ ≤ 1 / Q₂ s := (one_div_lt_one_div_of_lt hq2_pos hq2_lt_M₂).le
          have h2_le : 1 / Q₁ s ≤ 1 / M₁ :=
            (one_div_lt_one_div_of_lt (hM₂_pos.trans hM₂_lt_M₁) hM₁_lt_q1).le
          dsimp [δ]; linarith
        have hg_form : g_c s = (1 / Q₂ s - 1 / Q₁ s) / (1 - c * s) := by
          rw [hg_eq_diff s hs_01]
          field_simp [hq1_pos.ne', hq2_pos.ne', h1cs_pos.ne']
        rw [hg_form]
        exact div_le_div_of_nonneg_right hdiff_ge h1cs_pos.le
  linarith

private lemma tendsto_perturbedMatchingShift_atBot_of_θMax_lt (F₁ F₂ : RegularValueDist)
    (hθ : F₁.θMax < F₂.θMax) :
    Tendsto (perturbedMatchingShift F₁.quantileFn F₂.quantileFn) (𝓝[<] (1 : ℝ)) atBot := by
  have htop := tendsto_perturbedMatchingShift_atTop_of_θMax_lt F₂ F₁ hθ
  have hneg := Filter.tendsto_neg_atTop_atBot.comp htop
  refine hneg.congr fun c ↦ ?_
  dsimp only [Function.comp_apply]
  rw [perturbedMatchingShift_symm, neg_neg]

/-! ### 6. Main Theorem: Lemma 3 (`lemmaLimitMatching`) -/

/-- **Lemma 3 (core form)** (`\ref{limit-matching}`, Selected rank matching and wild-type limits;
`main.tex`, Appendix A). -/
theorem lemmaLimitMatching (F₁ F₂ : RegularValueDist) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    (∀ (c_seq : ℕ → ℝ) (k : ℝ),
        (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) →
        Tendsto c_seq atTop (𝓝 1) →
        Tendsto (fun n ↦ perturbedMatchingShift Q₁ Q₂ (c_seq n)) atTop (𝓝 k) →
        IsAdmissibleShift Q₁ Q₂ k ∧
          ∀ G : EscalationTech,
            let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
            let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
            let v := shiftedRankMatch Q₁ Q₂ k
            let b₁ := shiftedExposure₁ Q₁ Q₂ k
            let b₂ := shiftedExposure₂ Q₁ Q₂ k
            let σ₁ := shiftedExtendedStrategy₁ G F₁ F₂ k
            let σ₂ := shiftedExtendedStrategy₂ G F₁ F₂ k
            u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧
              (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₂ θ₁ a σ₂ ≤
                  unperturbedInterimPayoff G F₂ θ₁ (σ₁ θ₁) σ₂) ∧
              (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₁ θ₂ a σ₁ ≤
                  unperturbedInterimPayoff G F₁ θ₂ (σ₂ θ₂) σ₁) ∧
              ∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) →
                (∀ u ∈ Ioo u₀ 1,
                  Tendsto
                    (fun n ↦ sInf {w ∈ Ioo (0 : ℝ) 1 | s₁ (c_seq n) (Q₁ u) ≤ s₂ (c_seq n) (Q₂ w)})
                    atTop (𝓝 (v u))) ∧
                  (∀ u ∈ Ioo (0 : ℝ) 1,
                    Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal)
                      atTop (𝓝 (b₁ u))) ∧
                  (∀ w ∈ Ioo (0 : ℝ) 1,
                    Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal)
                      atTop (𝓝 (b₂ w))) ∧
                  Tendsto
                    (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n)
                      (s₁ (c_seq n)) (s₂ (c_seq n)))
                    atTop (𝓝 (shiftedPeaceProb G F₁ F₂ k))) ∧
      ((∃ δ > 0, EqOn Q₁ Q₂ (Ioo (1 - δ) 1)) → HasConvergentMatchingShift Q₁ Q₂) ∧
      ((∃ θTop : ℝ, F₁.θMax = ENNReal.ofReal θTop ∧ F₂.θMax = ENNReal.ofReal θTop ∧
          (∃ l₁ > 0, Tendsto F₁.f (𝓝[<] θTop) (𝓝 l₁)) ∧
          (∃ l₂ > 0, Tendsto F₂.f (𝓝[<] θTop) (𝓝 l₂))) →
        HasConvergentMatchingShift Q₁ Q₂) ∧
      (F₁.θMax = F₂.θMax → (HasConvergentMatchingShift Q₁ Q₂ ↔ HasComparableUpperTails F₁ F₂)) ∧
      (HasConvergentMatchingShift Q₁ Q₂ →
        Tendsto (perturbedMatchingShift Q₁ Q₂) (𝓝[<] (1 : ℝ)) (𝓝 (matchingShift Q₁ Q₂)) ∧
          ∀ G : EscalationTech,
            let u₀ := lowestEscalatingRank₁ Q₁ Q₂
            let v₀ := lowestEscalatingRank₂ Q₁ Q₂
            let v := limitRankMatch Q₁ Q₂
            let u_inv := limitRankMatch Q₂ Q₁
            let b₁ := asymLimitExposure₁ Q₁ Q₂
            let b₂ := asymLimitExposure₂ Q₁ Q₂
            let τ₁ := asymSelectedPhysicalStrategy₁ G F₁ F₂
            let τ₂ := asymSelectedPhysicalStrategy₂ G F₁ F₂
            let σ₁ := asymSelectedExtendedStrategy₁ G F₁ F₂
            let σ₂ := asymSelectedExtendedStrategy₂ G F₁ F₂
            u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧
              (∀ u ∈ Ioo (0 : ℝ) 1,
                (lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + matchingShift Q₁ Q₂ : ℝ) : EReal) ↔
                  u ∈ Ioo u₀ 1)) ∧
              (∀ u ∈ Ioo u₀ 1,
                v u ∈ Ioo v₀ 1 ∧
                  matchingIndex Q₂ (v u) = matchingIndex Q₁ u + matchingShift Q₁ Q₂ ∧
                  (∀ w ∈ Ioo (0 : ℝ) 1,
                    matchingIndex Q₂ w = matchingIndex Q₁ u + matchingShift Q₁ Q₂ → w = v u)) ∧
              Tendsto v (𝓝[>] u₀) (𝓝 v₀) ∧
              IsAsymWildTypeSelectedProfile G F₁ F₂ τ₁ τ₂ ∧
              (∀ τ₁' τ₂' : ℝ → ℝ, IsAsymWildTypeSelectedProfile G F₁ F₂ τ₁' τ₂' →
                EqOn τ₁' τ₁ F₁.interiorInterval ∧ EqOn τ₂' τ₂ F₂.interiorInterval) ∧
              τ₁ F₁.θMin = 0 ∧ τ₂ F₂.θMin = 0 ∧
              b₁ u₀ = 0 ∧ b₂ v₀ = 0 ∧
              (∀ u ∈ Ioo u₀ 1,
                DifferentiableAt ℝ b₁ u ∧ deriv b₁ u = Q₂ (v u) / (1 - u)) ∧
              (∀ w ∈ Ioo v₀ 1,
                DifferentiableAt ℝ b₂ w ∧ deriv b₂ w = Q₁ (u_inv w) / (1 - w)) ∧
              (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₂ θ₁ a σ₂ ≤
                  unperturbedInterimPayoff G F₂ θ₁ (σ₁ θ₁) σ₂) ∧
              (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₁ θ₂ a σ₁ ≤
                  unperturbedInterimPayoff G F₁ θ₂ (σ₂ θ₂) σ₁) ∧
              (EqOn Q₁ Q₂ (Ioo 0 1) →
                matchingShift Q₁ Q₂ = 0 ∧ u₀ = 0 ∧ v₀ = 0 ∧ EqOn v id (Ioo 0 1))) ∧
      (∀ (c_seq : ℕ → ℝ) (G : EscalationTech),
        (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) →
        Tendsto c_seq atTop (𝓝 1) →
        Tendsto (fun n ↦ perturbedMatchingShift Q₁ Q₂ (c_seq n)) atTop atTop →
        let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₂
        let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
        (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
            unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
          (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
            unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
              unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
          ∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
            (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) →
            (∀ w ∈ Ioo (0 : ℝ) 1,
              Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal) atTop (𝓝 0)) ∧
              (∀ u ∈ Ioo (0 : ℝ) 1,
                (F₂.θMax < ⊤ →
                  Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal)
                    atTop (𝓝 (F₂.θMax.toReal * Real.log (1 / (1 - u))))) ∧
                  (F₂.θMax = ⊤ →
                    Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal) atTop atTop)) ∧
              Tendsto
                (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n)
                  (s₁ (c_seq n)) (s₂ (c_seq n)))
                atTop (𝓝 1)) ∧
      (F₂.θMax < F₁.θMax → Tendsto (perturbedMatchingShift Q₁ Q₂) (𝓝[<] (1 : ℝ)) atTop) ∧
      (F₁.θMax < F₂.θMax → Tendsto (perturbedMatchingShift Q₁ Q₂) (𝓝[<] (1 : ℝ)) atBot) := by
  intro Q₁ Q₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c_seq k hc_mem hc_lim hC_lim
    have hk := isAdmissibleShift_of_tendsto_perturbedMatchingShift F₁ F₂ hc_mem hc_lim hC_lim
    refine ⟨hk, fun G ↦ ?_⟩
    obtain ⟨hu₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
    obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk.symm
    have hmul := shiftedLowestRank_mul_eq_zero F₁ F₂ hk
    have hbr₁ : ∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
        unperturbedInterimPayoff G F₂ θ₁ a (shiftedExtendedStrategy₂ G F₁ F₂ k) ≤
          unperturbedInterimPayoff G F₂ θ₁ (shiftedExtendedStrategy₁ G F₁ F₂ k θ₁)
            (shiftedExtendedStrategy₂ G F₁ F₂ k) :=
      fun _ hθ₁ a ↦ unperturbedInterimPayoff_shifted_bestResponse₁ G F₁ F₂ hk hθ₁ a
    have hbr₂ : ∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
        unperturbedInterimPayoff G F₁ θ₂ a (shiftedExtendedStrategy₁ G F₁ F₂ k) ≤
          unperturbedInterimPayoff G F₁ θ₂ (shiftedExtendedStrategy₂ G F₁ F₂ k θ₂)
            (shiftedExtendedStrategy₁ G F₁ F₂ k) := by
      intro θ₂ hθ₂ a
      have h := unperturbedInterimPayoff_shifted_bestResponse₁ G F₂ F₁ hk.symm hθ₂ a
      dsimp only at h
      have h_opG : shiftedExtendedStrategy₂ G F₂ F₁ (-k) =
          shiftedExtendedStrategy₁ G F₁ F₂ k := by
        unfold shiftedExtendedStrategy₂ shiftedExtendedStrategy₁
        congr 1; ext x
        simp [shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁]
      have h_selfG : shiftedExtendedStrategy₁ G F₂ F₁ (-k) =
          shiftedExtendedStrategy₂ G F₁ F₂ k := rfl
      rw [h_opG, h_selfG] at h
      exact h
    exact ⟨hu₀_Ico, hv₀_Ico, hmul, hbr₁, hbr₂,
      fun s₁ s₂ heq ↦ sequential_convergence_to_shifted F₁ F₂ G hc_mem hc_lim hC_lim hk heq⟩
  · exact hasConvergentMatchingShift_of_eqOn_top F₁ F₂
  · exact hasConvergentMatchingShift_of_pos_top_density F₁ F₂
  · exact hasConvergentMatchingShift_iff_hasComparableUpperTails F₁ F₂
  · intro hκ
    have hk := isAdmissibleShift_matchingShift F₁ F₂ hκ
    have hk_symm := isAdmissibleShift_matchingShift F₂ F₁ (hasConvergentMatchingShift_symm hκ)
    refine ⟨tendsto_perturbedMatchingShift F₁ F₂ hκ, fun G ↦ ?_⟩
    intro u₀ v₀ v u_inv b₁ b₂ τ₁ τ₂ σ₁ σ₂
    have hv₀_eq_k : lowestEscalatingRank₂ Q₁ Q₂ =
        shiftedLowestRank₂ Q₁ Q₂ (matchingShift Q₁ Q₂) := by
      change shiftedLowestRank₁ Q₂ Q₁ (matchingShift Q₂ Q₁) =
        shiftedLowestRank₁ Q₂ Q₁ (-matchingShift Q₁ Q₂)
      rw [matchingShift_symm Q₁ Q₂]
    obtain ⟨hu₀_Ico, hiff₁⟩ := shiftedLowestRank₁_mem_and_iff F₁ F₂ hk
    obtain ⟨hv₀_Ico, _⟩ := shiftedLowestRank₁_mem_and_iff F₂ F₁ hk_symm
    have hmul : u₀ * v₀ = 0 := by
      dsimp only [u₀, v₀, lowestEscalatingRank₁]
      rw [hv₀_eq_k]
      exact shiftedLowestRank_mul_eq_zero F₁ F₂ hk
    obtain ⟨hspec₁, _, _, _, _⟩ := shiftedRankMatch_core_props F₁ F₂ hk
    obtain ⟨htend_v₀, _⟩ := tendsto_shiftedRankMatch_endpoints F₁ F₂ hk
    obtain ⟨hzero₁, _, _, _, hderiv_b₁, _⟩ := shiftedExposure₁_props F₁ F₂ hk
    obtain ⟨hzero₂, _, _, _, hderiv_b₂, _⟩ := shiftedExposure₁_props F₂ F₁ hk_symm
    have hsel_can := isAsymWildTypeSelectedProfile_canonical G F₁ F₂ hκ
    have hsel_uniq : ∀ τ₁' τ₂' : ℝ → ℝ, IsAsymWildTypeSelectedProfile G F₁ F₂ τ₁' τ₂' →
        EqOn τ₁' τ₁ F₁.interiorInterval ∧ EqOn τ₂' τ₂ F₂.interiorInterval := by
      intro τ₁' τ₂' hsel'
      have hcan_eq : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c
          (asymPerturbedExtendedStrategy₁ G F₁ F₂ c)
          (asymPerturbedExtendedStrategy₂ G F₁ F₂ c) :=
        fun c hc ↦ (asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc).1
      have hlim_can := hsel_can.2.2.2 _ _ hcan_eq
      have hlim_alt := hsel'.2.2.2 _ _ hcan_eq
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have heq_enn := tendsto_nhds_unique (hlim_alt.1 x hx) (hlim_can.1 x hx)
        have h1_nn := (hsel'.1 x ⟨hx.1.le, hx.2⟩).1
        have h2_nn := (hsel_can.1 x ⟨hx.1.le, hx.2⟩).1
        simpa [ENNReal.toReal_ofReal h1_nn, ENNReal.toReal_ofReal h2_nn] using
          congrArg ENNReal.toReal heq_enn
      · have heq_enn := tendsto_nhds_unique (hlim_alt.2 y hy) (hlim_can.2 y hy)
        have h1_nn := (hsel'.2.1 y ⟨hy.1.le, hy.2⟩).1
        have h2_nn := (hsel_can.2.1 y ⟨hy.1.le, hy.2⟩).1
        simpa [ENNReal.toReal_ofReal h1_nn, ENNReal.toReal_ofReal h2_nn] using
          congrArg ENNReal.toReal heq_enn
    have hτ₁_min : τ₁ F₁.θMin = 0 := by
      change G.invHazardClock (asymLimitExposure₁ Q₁ Q₂ (F₁.cdfFn F₁.θMin)) = 0
      rw [F₁.cdfFn_of_le_θMin le_rfl, show asymLimitExposure₁ Q₁ Q₂ 0 = 0 from hzero₁ 0 hu₀_Ico.1,
        G.invHazardClock_zero]
    have hτ₂_min : τ₂ F₂.θMin = 0 := by
      change G.invHazardClock (asymLimitExposure₁ Q₂ Q₁ (F₂.cdfFn F₂.θMin)) = 0
      rw [F₂.cdfFn_of_le_θMin le_rfl, show asymLimitExposure₁ Q₂ Q₁ 0 = 0 from hzero₂ 0 hv₀_Ico.1,
        G.invHazardClock_zero]
    have hσ₁_eq : asymSelectedExtendedStrategy₁ G F₁ F₂ =
        shiftedExtendedStrategy₁ G F₁ F₂ (matchingShift Q₁ Q₂) := rfl
    have hσ₂_eq : asymSelectedExtendedStrategy₂ G F₁ F₂ =
        shiftedExtendedStrategy₂ G F₁ F₂ (matchingShift Q₁ Q₂) := by
      dsimp only [Q₁, Q₂]
      unfold asymSelectedExtendedStrategy₂ shiftedExtendedStrategy₂
      congr 1; ext y
      simp only [asymSelectedPhysicalStrategy₂, asymSelectedPhysicalStrategy₁, asymLimitExposure₁,
        shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁,
        matchingShift_symm F₁.quantileFn F₂.quantileFn]
    have hσ₁_sym : asymSelectedExtendedStrategy₁ G F₁ F₂ =
        shiftedExtendedStrategy₂ G F₂ F₁ (matchingShift Q₂ Q₁) := by
      dsimp only [Q₁, Q₂]
      unfold asymSelectedExtendedStrategy₁ shiftedExtendedStrategy₂
      congr 1; ext x
      simp only [asymSelectedPhysicalStrategy₁, asymLimitExposure₁, shiftedPhysicalStrategy₂,
        shiftedPhysicalStrategy₁, matchingShift_symm F₂.quantileFn F₁.quantileFn]
    have hσ₂_sym : asymSelectedExtendedStrategy₂ G F₁ F₂ =
        shiftedExtendedStrategy₁ G F₂ F₁ (matchingShift Q₂ Q₁) := rfl
    refine ⟨hu₀_Ico, hv₀_Ico, hmul, hiff₁,
      fun u hu ↦ by dsimp only [v₀]; rw [hv₀_eq_k]; exact hspec₁ u hu,
      by dsimp only [v₀]; rw [hv₀_eq_k]; exact htend_v₀,
      hsel_can, hsel_uniq, hτ₁_min, hτ₂_min,
      hzero₁ u₀ le_rfl, hzero₂ v₀ le_rfl,
      fun u hu ↦ ⟨(hderiv_b₁ u hu).differentiableAt, (hderiv_b₁ u hu).deriv⟩,
      fun w hw ↦ ⟨(hderiv_b₂ w hw).differentiableAt, (hderiv_b₂ w hw).deriv⟩,
      fun θ₁ hθ₁ a ↦ by
        dsimp only [σ₁, σ₂]
        rw [hσ₁_eq, hσ₂_eq]
        exact unperturbedInterimPayoff_shifted_bestResponse₁ G F₁ F₂ hk hθ₁ a,
      fun θ₂ hθ₂ a ↦ by
        dsimp only [σ₁, σ₂]
        rw [hσ₁_sym, hσ₂_sym]
        exact unperturbedInterimPayoff_shifted_bestResponse₁ G F₂ F₁ hk_symm hθ₂ a,
      diagonal_limitRankMatch_of_eqOn F₁ F₂⟩
  · intro c_seq G hc_mem hc_lim hC_top
    exact ⟨fun _ hθ₁ a ↦ unperturbedInterimPayoff_instantExit_bestResponse₁ G F₁ F₂ hθ₁ a,
      fun _ hθ₂ a ↦ unperturbedInterimPayoff_instantExit_bestResponse₂ G F₁ F₂ hθ₂ a,
      fun s₁ s₂ heq ↦ sequential_convergence_instantExit F₁ F₂ G hc_mem hc_lim hC_top heq⟩
  · exact tendsto_perturbedMatchingShift_atTop_of_θMax_lt F₁ F₂
  · exact tendsto_perturbedMatchingShift_atBot_of_θMax_lt F₁ F₂

end

end Escalation
