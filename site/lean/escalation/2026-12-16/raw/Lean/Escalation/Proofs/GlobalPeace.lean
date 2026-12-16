/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.AsymPerturbedUniqueness
import Escalation.Proofs.HarmonicBound
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

/-!
# Global Information Improvements, Tail Classification, Exposure Ordering & Any-Info Bounds

Proves (`main.tex`, Section 2.3 & Appendix C; `online.tex`, Online Appendices OA, OD, & OE),
parameterized by the core wild-type limit characterization (`lemmaLimitMatchingCoreSpec`):
* **Part 1:** Analytic rank-matching verification (`admissibleShift_isRankMatchedPair`) for every
  admissible shift `E_k` (`IsAdmissibleShift`);
* **Part 2:** **Proposition OD.1** (`corAsymExposureOrdering_core_of_limitMatching`,
  `\ref{cor:asym-exposure}`) and harmonic peace bounds for `shiftedPeaceProb`;
* **Part 3:** **Proposition OE.2** (`corAnyInfoBeatsNone_of_limitMatching`,
  `\ref{cor:noinfo-general}`), **Proposition OA.7** (`propUpperTailSelection_of_limitMatching`,
  `\ref{prop:selection}` / `\ref{cor:tail-classification}`), and **Theorem 2**
  (`thmGlobalPeace_core_of_limitMatching`, `\ref{thm:global-peace}`).
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-- Core wild-type limit specification consumed internally by `GlobalPeace` (proved directly by
`AsymLimitMatching.lemmaLimitMatching`). -/
def lemmaLimitMatchingCoreSpec : Prop :=
  ∀ (F₁ F₂ : RegularValueDist),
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
      (F₁.θMax < F₂.θMax → Tendsto (perturbedMatchingShift Q₁ Q₂) (𝓝[<] (1 : ℝ)) atBot)

/-! ## 1. Analytic Properties of Admissible Shifts `E_k` and `IsRankMatchedPair` -/

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f a = f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hfc hfd
  have hsub : f b - f a = 0 :=
    (div_eq_zero_iff.mp hz.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
  linarith

private lemma quantileFn_pos (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < F.quantileFn u :=
  F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hu).1

private def limitMatchingIntegrand (Q : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / (Q s * (1 - s))

private lemma limitMatchingIntegrand_pos (F : RegularValueDist) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < limitMatchingIntegrand F.quantileFn s :=
  div_pos one_pos (mul_pos (quantileFn_pos F hs) (sub_pos.mpr hs.2))

private lemma continuousOn_limitMatchingIntegrand (F : RegularValueDist) :
    ContinuousOn (limitMatchingIntegrand F.quantileFn) (Ioo (0 : ℝ) 1) :=
  continuousOn_const.div
    ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
      (continuousOn_const.sub continuousOn_id))
    fun _ hs ↦ (mul_pos (quantileFn_pos F hs) (sub_pos.mpr hs.2)).ne'

private lemma intervalIntegrable_limitMatchingIntegrand (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (limitMatchingIntegrand F.quantileFn) volume a b := by
  have hsub : uIcc a b ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
    ⟨(lt_min ha.1 hb.1).trans_le hs.1, hs.2.trans_lt (max_lt ha.2 hb.2)⟩
  exact ((continuousOn_limitMatchingIntegrand F).mono hsub).intervalIntegrable

private lemma hasDerivAt_matchingIndex (F : RegularValueDist) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (matchingIndex F.quantileFn) (1 / (F.quantileFn w * (1 - w))) w := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint := intervalIntegrable_limitMatchingIntegrand F hhalf hw
  have hcont := continuousOn_limitMatchingIntegrand F
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo w hw)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hw))

private lemma continuousOn_matchingIndex (F : RegularValueDist) :
    ContinuousOn (matchingIndex F.quantileFn) (Ioo (0 : ℝ) 1) :=
  fun _ hw ↦ (hasDerivAt_matchingIndex F hw).continuousAt.continuousWithinAt

private lemma strictMonoOn_matchingIndex (F : RegularValueDist) :
    StrictMonoOn (matchingIndex F.quantileFn) (Ioo (0 : ℝ) 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := intervalIntegrable_limitMatchingIntegrand F hhalf hw₁
  have h2 := intervalIntegrable_limitMatchingIntegrand F hw₁ hw₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hpos : 0 < ∫ s in w₁..w₂, limitMatchingIntegrand F.quantileFn s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ limitMatchingIntegrand_pos F ⟨hw₁.1.trans hs.1, lt_trans hs.2 hw₂.2⟩) hlt
  change (∫ s in (1 / 2 : ℝ)..w₁, limitMatchingIntegrand F.quantileFn s) <
    ∫ s in (1 / 2 : ℝ)..w₂, limitMatchingIntegrand F.quantileFn s
  linarith

private lemma matchingIndex_half (Q : ℝ → ℝ) : matchingIndex Q (1 / 2) = 0 := by
  simp [matchingIndex]

private lemma lowerMatchingLimit_nonpos (Q : ℝ → ℝ) : lowerMatchingLimit Q ≤ 0 := by
  unfold lowerMatchingLimit
  simpa using EReal.neg_strictAnti.antitone (EReal.coe_ennreal_nonneg _)

private lemma coe_matchingIndex_eq_neg_lintegral (F : RegularValueDist) {w : ℝ}
    (hw : w ∈ Ioc (0 : ℝ) (1 / 2)) :
    ((matchingIndex F.quantileFn w : ℝ) : EReal) =
      -(((∫⁻ s in Ioo w (1 / 2),
          ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s)) : ℝ≥0∞) : EReal) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans_lt (by norm_num)⟩
  have hint_iv := intervalIntegrable_limitMatchingIntegrand F hw_Ioo hhalf
  have hint_oo : IntegrableOn (limitMatchingIntegrand F.quantileFn) (Ioo w (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.2).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo w (1 / 2))] limitMatchingIntegrand F.quantileFn := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (limitMatchingIntegrand_pos F ⟨hw.1.trans hs.1, lt_trans hs.2 (by norm_num)⟩).le
  have h_eq : matchingIndex F.quantileFn w =
      -∫ s in Ioo w (1 / 2), limitMatchingIntegrand F.quantileFn s := by
    unfold matchingIndex
    change (∫ s in (1 / 2 : ℝ)..w, limitMatchingIntegrand F.quantileFn s) = _
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hw.2,
      integral_Ioc_eq_integral_Ioo]
  have h_int_nn : 0 ≤ ∫ s in Ioo w (1 / 2), limitMatchingIntegrand F.quantileFn s :=
    setIntegral_nonneg_of_ae_restrict hnn
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint_oo hnn
  rw [h_eq, EReal.coe_neg, ← h_ofReal, EReal.coe_ennreal_ofReal, max_eq_left h_int_nn]

private lemma coe_matchingIndex_eq_pos_lintegral (F : RegularValueDist) {w : ℝ}
    (hw : w ∈ Ico (1 / 2 : ℝ) 1) :
    ((matchingIndex F.quantileFn w : ℝ) : EReal) =
      (((∫⁻ s in Ioo (1 / 2) w,
          ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s)) : ℝ≥0∞) : EReal) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hw.1, hw.2⟩
  have hint_iv := intervalIntegrable_limitMatchingIntegrand F hhalf hw_Ioo
  have hint_oo : IntegrableOn (limitMatchingIntegrand F.quantileFn) (Ioo (1 / 2) w) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2) w)] limitMatchingIntegrand F.quantileFn := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (limitMatchingIntegrand_pos F ⟨lt_trans (by norm_num) hs.1, hs.2.trans hw.2⟩).le
  have h_eq : matchingIndex F.quantileFn w =
      ∫ s in Ioo (1 / 2) w, limitMatchingIntegrand F.quantileFn s := by
    unfold matchingIndex
    change (∫ s in (1 / 2 : ℝ)..w, limitMatchingIntegrand F.quantileFn s) = _
    rw [intervalIntegral.integral_of_le hw.1, integral_Ioc_eq_integral_Ioo]
  have h_int_nn : 0 ≤ ∫ s in Ioo (1 / 2) w, limitMatchingIntegrand F.quantileFn s :=
    setIntegral_nonneg_of_ae_restrict hnn
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint_oo hnn
  rw [h_eq, ← h_ofReal, EReal.coe_ennreal_ofReal, max_eq_left h_int_nn]

private lemma lowerMatchingLimit_lt_coe (F : RegularValueDist) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    lowerMatchingLimit F.quantileFn < ((matchingIndex F.quantileFn w : ℝ) : EReal) := by
  let w' := min (w / 2) (1 / 4)
  have hw'_pos : 0 < w' := lt_min (half_pos hw.1) (by norm_num)
  have hw'_lt_w : w' < w := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hw.1)
  have hw'_half : w' ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  have hmono_lint :
      (∫⁻ s in Ioo w' (1 / 2), ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s)) ≤
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s) :=
    lintegral_mono_set (Ioo_subset_Ioo_left hw'_pos.le)
  have hle : lowerMatchingLimit F.quantileFn ≤ ((matchingIndex F.quantileFn w' : ℝ) : EReal) := by
    rw [coe_matchingIndex_eq_neg_lintegral F ⟨hw'_pos, hw'_half⟩]
    exact EReal.neg_strictAnti.antitone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmono_lint)
  have hlt : matchingIndex F.quantileFn w' < matchingIndex F.quantileFn w :=
    strictMonoOn_matchingIndex F ⟨hw'_pos, lt_of_le_of_lt hw'_half (by norm_num)⟩ hw hw'_lt_w
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hlt)

private lemma coe_lt_upperMatchingLimit (F : RegularValueDist) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    ((matchingIndex F.quantileFn w : ℝ) : EReal) < upperMatchingLimit F.quantileFn := by
  let w' := max ((w + 1) / 2) (3 / 4)
  have hw'_lt1 : w' < 1 := max_lt (by linarith [hw.2]) (by norm_num)
  have hw_lt_w' : w < w' := lt_of_lt_of_le (by linarith [hw.2]) (le_max_left _ _)
  have hw'_half : 1 / 2 ≤ w' := le_trans (by norm_num) (le_max_right _ _)
  have hmono_lint :
      (∫⁻ s in Ioo (1 / 2) w', ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s)) ≤
        ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s) :=
    lintegral_mono_set (Ioo_subset_Ioo_right hw'_lt1.le)
  have hle : ((matchingIndex F.quantileFn w' : ℝ) : EReal) ≤ upperMatchingLimit F.quantileFn := by
    rw [coe_matchingIndex_eq_pos_lintegral F ⟨hw'_half, hw'_lt1⟩]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmono_lint
  have hlt : matchingIndex F.quantileFn w < matchingIndex F.quantileFn w' :=
    strictMonoOn_matchingIndex F hw ⟨lt_of_lt_of_le (by norm_num) hw'_half, hw'_lt1⟩ hw_lt_w'
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) hle

private lemma exists_matchingIndex_lt_of_gt_lower (F : RegularValueDist) {y : ℝ}
    (hy : lowerMatchingLimit F.quantileFn < (y : EReal)) :
    ∃ v ∈ Ioo (0 : ℝ) (1 / 2), matchingIndex F.quantileFn v < y := by
  rcases le_or_gt 0 y with hy_nn | hy_neg
  · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hlt : matchingIndex F.quantileFn (1 / 4) < matchingIndex F.quantileFn (1 / 2) :=
      strictMonoOn_matchingIndex F ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    rw [matchingIndex_half] at hlt
    linarith
  · let r := -y
    have hr_pos : 0 < r := neg_pos.mpr hy_neg
    have hy_coe : (y : EReal) = -((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le, ← EReal.coe_neg, neg_neg]
    rw [hy_coe, lowerMatchingLimit] at hy
    have hr_lt : ENNReal.ofReal r <
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.mp (EReal.neg_strictAnti.lt_iff_gt.mp hy)
    let ν := volume.withDensity (fun s ↦ ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s))
    let E : ℕ → Set ℝ := fun n ↦ Ioo (1 / ((n : ℝ) + 3)) (1 / 2)
    have hE_mono : Monotone E := fun m n hmn s hs ↦ by
      refine ⟨lt_of_le_of_lt ?_ hs.1, hs.2⟩
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn])
    have hE_union : (⋃ n, E n) = Ioo (0 : ℝ) (1 / 2) := by
      ext s
      simp only [mem_iUnion, mem_Ioo, E]
      refine ⟨fun ⟨_, hn⟩ ↦ ⟨lt_trans (by positivity) hn.1, hn.2⟩, fun hs ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / s)
      refine ⟨n, ?_, hs.2⟩
      have hgt : 1 / s < (n : ℝ) + 3 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr
        (by have := (div_lt_iff₀ hs.1).mp hgt; nlinarith)
    have htend : Tendsto (ν ∘ E) atTop (𝓝 (ν (Ioo (0 : ℝ) (1 / 2)))) := by
      rw [← hE_union]; exact tendsto_measure_iUnion_atTop hE_mono
    have hν_lim : ν (Ioo (0 : ℝ) (1 / 2)) =
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s) :=
      withDensity_apply _ measurableSet_Ioo
    rw [← hν_lim] at hr_lt
    obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hr_lt)).exists
    let v := 1 / ((n : ℝ) + 3)
    have hv_mem : v ∈ Ioo (0 : ℝ) (1 / 2) :=
      ⟨by positivity, by dsimp [v]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
    refine ⟨v, hv_mem, ?_⟩
    have hν_En : ν (E n) =
        ∫⁻ s in Ioo v (1 / 2), ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s) :=
      withDensity_apply _ measurableSet_Ioo
    have hlt_ereal : ((matchingIndex F.quantileFn v : ℝ) : EReal) < (y : EReal) := by
      rw [coe_matchingIndex_eq_neg_lintegral F ⟨hv_mem.1, hv_mem.2.le⟩, hy_coe, ← hν_En]
      exact EReal.neg_strictAnti (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hn)
    exact EReal.coe_lt_coe_iff.mp hlt_ereal

private lemma exists_matchingIndex_gt_of_lt_upper (F : RegularValueDist) {y : ℝ}
    (hy : (y : EReal) < upperMatchingLimit F.quantileFn) :
    ∃ v ∈ Ioo (1 / 2 : ℝ) 1, y < matchingIndex F.quantileFn v := by
  rcases le_or_gt y 0 with hy_np | hy_pos
  · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hlt : matchingIndex F.quantileFn (1 / 2) < matchingIndex F.quantileFn (3 / 4) :=
      strictMonoOn_matchingIndex F ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    rw [matchingIndex_half] at hlt
    linarith
  · have hy_coe : (y : EReal) = ((ENNReal.ofReal y : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hy_pos.le]
    rw [hy_coe, upperMatchingLimit] at hy
    have hy_lt : ENNReal.ofReal y <
        ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.mp hy
    let ν := volume.withDensity (fun s ↦ ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s))
    let E : ℕ → Set ℝ := fun n ↦ Ioo (1 / 2) (1 - 1 / ((n : ℝ) + 3))
    have hE_mono : Monotone E := fun m n hmn s hs ↦ by
      refine ⟨hs.1, lt_of_lt_of_le hs.2 ?_⟩
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn])) 1
    have hE_union : (⋃ n, E n) = Ioo (1 / 2 : ℝ) 1 := by
      ext s
      simp only [mem_iUnion, mem_Ioo, E]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨hn.1, lt_trans hn.2 ?_⟩, fun hs ↦ ?_⟩
      · have hpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
        linarith
      · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - s))
        refine ⟨n, hs.1, ?_⟩
        have h1s : 0 < 1 - s := sub_pos.mpr hs.2
        have hgt : 1 / (1 - s) < (n : ℝ) + 3 := by linarith
        have hdiv : 1 / ((n : ℝ) + 3) < 1 - s :=
          (div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ h1s).mp hgt; nlinarith)
        linarith
    have htend : Tendsto (ν ∘ E) atTop (𝓝 (ν (Ioo (1 / 2 : ℝ) 1))) := by
      rw [← hE_union]; exact tendsto_measure_iUnion_atTop hE_mono
    have hν_lim : ν (Ioo (1 / 2 : ℝ) 1) =
        ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s) :=
      withDensity_apply _ measurableSet_Ioo
    rw [← hν_lim] at hy_lt
    obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hy_lt)).exists
    let v := 1 - 1 / ((n : ℝ) + 3)
    have hv_mem : v ∈ Ioo (1 / 2 : ℝ) 1 := by
      have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hdiv_lt : 1 / ((n : ℝ) + 3) < 1 / 2 := by
        rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 3) := by positivity
      exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
    refine ⟨v, hv_mem, ?_⟩
    have hν_En : ν (E n) =
        ∫⁻ s in Ioo (1 / 2) v, ENNReal.ofReal (limitMatchingIntegrand F.quantileFn s) :=
      withDensity_apply _ measurableSet_Ioo
    have hlt_ereal : (y : EReal) < ((matchingIndex F.quantileFn v : ℝ) : EReal) := by
      rw [coe_matchingIndex_eq_pos_lintegral F ⟨hv_mem.1.le, hv_mem.2⟩, hy_coe, ← hν_En]
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hn
    exact EReal.coe_lt_coe_iff.mp hlt_ereal

private lemma upperMatchingLimit_eq_coe_of_lt_top {Q : ℝ → ℝ} (h : upperMatchingLimit Q < ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧ upperMatchingLimit Q = (L : EReal) := by
  unfold upperMatchingLimit at h ⊢
  set I := ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (1 / (Q s * (1 - s)))
  have hI_ne : I ≠ ⊤ := by
    intro htop; rw [htop] at h; exact lt_irrefl ⊤ h
  refine ⟨I.toReal, ENNReal.toReal_nonneg, ?_⟩
  conv_lhs => rw [← ENNReal.ofReal_toReal hI_ne]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

private lemma isAdmissibleShift_symm {Q₁ Q₂ : ℝ → ℝ} {k : ℝ}
    (hadm : IsAdmissibleShift Q₁ Q₂ k) :
    IsAdmissibleShift Q₂ Q₁ (-k) := by
  rcases hadm with ⟨h1, h2⟩ | ⟨h1, h2, heq⟩
  · exact Or.inl ⟨h2, h1⟩
  · obtain ⟨L₁, _, hL₁⟩ := upperMatchingLimit_eq_coe_of_lt_top h1
    refine Or.inr ⟨h2, h1, ?_⟩
    rw [heq, hL₁, ← EReal.coe_add, ← EReal.coe_add]
    exact congrArg Real.toEReal (by ring)

private lemma add_lt_upperMatchingLimit_of_admissible (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ((matchingIndex F₁.quantileFn u + k : ℝ) : EReal) < upperMatchingLimit F₂.quantileFn := by
  rcases hadm with ⟨_, h2⟩ | ⟨h1, _, heq⟩
  · rw [h2]; exact EReal.coe_lt_top _
  · obtain ⟨L₁, _, hL₁⟩ := upperMatchingLimit_eq_coe_of_lt_top h1
    have hlt_u : matchingIndex F₁.quantileFn u < L₁ := by
      have h := coe_lt_upperMatchingLimit F₁ hu
      rwa [hL₁, EReal.coe_lt_coe_iff] at h
    rw [heq, hL₁, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith

private lemma shiftedLowestRank₁_mem_Ico (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k ∈ Ico (0 : ℝ) 1 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let A := {u ∈ Ioo (0 : ℝ) 1 | lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + k : ℝ) : EReal)}
  let S := insert (1 : ℝ) A
  have hbdd : BddBelow S := ⟨0, fun u hu ↦ by
    rcases hu with rfl | huA
    · exact zero_le_one
    · exact huA.1.1.le⟩
  have h0_le : 0 ≤ shiftedLowestRank₁ Q₁ Q₂ k :=
    le_csInf (insert_nonempty _ _) fun u hu ↦ by
      rcases hu with rfl | huA
      · exact zero_le_one
      · exact huA.1.1.le
  let m := matchingIndex Q₂ (3 / 4)
  have hm_pos : 0 < m := by
    dsimp [m, Q₂]
    rw [← matchingIndex_half F₂.quantileFn]
    exact strictMonoOn_matchingIndex F₂ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have hm_lt_up : (m : EReal) < upperMatchingLimit Q₂ :=
    coe_lt_upperMatchingLimit F₂ ⟨by norm_num, by norm_num⟩
  have htarget_lt : ((m / 2 - k : ℝ) : EReal) < upperMatchingLimit Q₁ := by
    rcases hadm with ⟨h1, _⟩ | ⟨h1, _, heq⟩
    · rw [h1]; exact EReal.coe_lt_top _
    · obtain ⟨L₁, _, hL₁⟩ := upperMatchingLimit_eq_coe_of_lt_top h1
      rw [heq, hL₁, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hm_lt_up
      rw [hL₁, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨u_hi, hu_hi_mem, hu_hi_gt⟩ := exists_matchingIndex_gt_of_lt_upper F₁ htarget_lt
  have hu_hi_Ioo : u_hi ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hu_hi_mem.1, hu_hi_mem.2⟩
  have hu_hi_A : u_hi ∈ A := by
    refine ⟨hu_hi_Ioo, lt_of_le_of_lt (lowerMatchingLimit_nonpos Q₂) ?_⟩
    exact EReal.coe_pos.mpr (by dsimp [Q₁] at *; linarith)
  exact ⟨h0_le, lt_of_le_of_lt (csInf_le hbdd (Or.inr hu_hi_A)) hu_hi_Ioo.2⟩

private lemma lowerMatchingLimit_lt_iff_mem_Ioo (F₁ F₂ : RegularValueDist) (k : ℝ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerMatchingLimit F₂.quantileFn <
      ((matchingIndex F₁.quantileFn u + k : ℝ) : EReal) ↔
      u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let A := {w ∈ Ioo (0 : ℝ) 1 | lowerMatchingLimit Q₂ < ((matchingIndex Q₁ w + k : ℝ) : EReal)}
  let S := insert (1 : ℝ) A
  have hbdd : BddBelow S :=
    ⟨0, fun x hx ↦ by rcases hx with rfl | hxA; exacts [zero_le_one, hxA.1.1.le]⟩
  refine ⟨fun hlt ↦ ⟨?_, hu.2⟩, fun ⟨hu₀_lt, _⟩ ↦ ?_⟩
  · obtain ⟨y, hy_lo, hy_hi⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hy_real : y < matchingIndex Q₁ u + k := EReal.coe_lt_coe_iff.mp hy_hi
    have hcont : ContinuousAt (fun w ↦ matchingIndex Q₁ w + k) u :=
      ((continuousOn_matchingIndex F₁).continuousAt (isOpen_Ioo.mem_nhds hu)).add
        continuousAt_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont
      ((matchingIndex Q₁ u + k - y) / 2) (by linarith)
    let u' := max (u / 2) (u - δ / 2)
    have hu'_Ioo : u' ∈ Ioo (0 : ℝ) u :=
      ⟨lt_of_lt_of_le (half_pos hu.1) (le_max_left _ _),
        max_lt (half_lt_self hu.1) (by linarith)⟩
    have hu'_dist : dist u' u < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu'_Ioo.2)]
      have : u - δ / 2 ≤ u' := le_max_right _ _
      linarith
    have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hδ hu'_dist)
    have hy_lt_u' : y < matchingIndex Q₁ u' + k := by linarith
    have hu'_A : u' ∈ A :=
      ⟨⟨hu'_Ioo.1, lt_trans hu'_Ioo.2 hu.2⟩, lt_trans hy_lo (EReal.coe_lt_coe_iff.mpr hy_lt_u')⟩
    exact lt_of_le_of_lt (csInf_le hbdd (Or.inr hu'_A)) hu'_Ioo.2
  · obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hu₀_lt
    rcases hxS with rfl | hxA
    · linarith [hu.2]
    · have hmono : matchingIndex Q₁ x < matchingIndex Q₁ u :=
        strictMonoOn_matchingIndex F₁ hxA.1 hu hx_lt
      exact lt_trans hxA.2 (EReal.coe_lt_coe_iff.mpr (by linarith))

private lemma shiftedLowestRank_mul_eq_zero (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k *
      shiftedLowestRank₂ F₁.quantileFn F₂.quantileFn k = 0 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  have hv₀ := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
  rcases hu₀.1.eq_or_lt with hu0 | hu_pos
  · rw [← hu0, zero_mul]
  · suffices hv0 : shiftedLowestRank₂ F₁.quantileFn F₂.quantileFn k = 0 by rw [hv0, mul_zero]
    have hu₀_Ioo : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, hu₀.2⟩
    have hle_lim : ((matchingIndex Q₁ u₀ + k : ℝ) : EReal) ≤ lowerMatchingLimit Q₂ := by
      refine not_lt.mp ?_
      rw [lowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ k hu₀_Ioo]
      exact fun h ↦ lt_irrefl u₀ h.1
    by_contra hv_ne
    have hv_pos : 0 < v₀ := lt_of_le_of_ne hv₀.1 (Ne.symm hv_ne)
    have hv₀_Ioo : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos, hv₀.2⟩
    have hlt_v₀ : lowerMatchingLimit Q₂ < ((matchingIndex Q₂ v₀ : ℝ) : EReal) :=
      lowerMatchingLimit_lt_coe F₂ hv₀_Ioo
    have hineq_real : matchingIndex Q₁ u₀ + k < matchingIndex Q₂ v₀ :=
      EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle_lim hlt_v₀)
    have hlt_Q₁ : lowerMatchingLimit Q₁ < ((matchingIndex Q₂ v₀ + (-k) : ℝ) : EReal) := by
      refine lt_trans (lowerMatchingLimit_lt_coe F₁ hu₀_Ioo) ?_
      rw [EReal.coe_lt_coe_iff]; linarith
    have hv_in := (lowerMatchingLimit_lt_iff_mem_Ioo F₂ F₁ (-k) hv₀_Ioo).mp hlt_Q₁
    exact lt_irrefl v₀ hv_in.1

private lemma shiftedRankMatch_mem_and_index_eq (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {u : ℝ}
    (hu : u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v := shiftedRankMatch Q₁ Q₂ k u
    v ∈ Ioo (shiftedLowestRank₂ Q₁ Q₂ k) 1 ∧
      matchingIndex Q₂ v = matchingIndex Q₁ u + k := by
  intro Q₁ Q₂ v
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
  let y := matchingIndex Q₁ u + k
  have hy_gt : lowerMatchingLimit Q₂ < (y : EReal) :=
    (lowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ k hu_Ioo).mpr hu
  have hy_lt : (y : EReal) < upperMatchingLimit Q₂ :=
    add_lt_upperMatchingLimit_of_admissible F₁ F₂ hadm hu_Ioo
  obtain ⟨v_lo, hv_lo_mem, hv_lo_lt⟩ := exists_matchingIndex_lt_of_gt_lower F₂ hy_gt
  obtain ⟨v_hi, hv_hi_mem, hv_hi_gt⟩ := exists_matchingIndex_gt_of_lt_upper F₂ hy_lt
  have hlo_lt_hi : v_lo < v_hi := lt_trans hv_lo_mem.2 hv_hi_mem.1
  have hcont_Icc : ContinuousOn (matchingIndex Q₂) (Icc v_lo v_hi) :=
    (continuousOn_matchingIndex F₂).mono
      (fun s hs ↦ ⟨lt_of_lt_of_le hv_lo_mem.1 hs.1, lt_of_le_of_lt hs.2 hv_hi_mem.2⟩)
  obtain ⟨v_star, hv_star_Icc, hv_star_eq⟩ :=
    intermediate_value_Icc hlo_lt_hi.le hcont_Icc ⟨hv_lo_lt.le, hv_hi_gt.le⟩
  have hv_star_Ioo : v_star ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hv_lo_mem.1 hv_star_Icc.1, lt_of_le_of_lt hv_star_Icc.2 hv_hi_mem.2⟩
  have hset : {w ∈ Ioo (0 : ℝ) 1 | y ≤ matchingIndex Q₂ w} = Ico v_star 1 := by
    ext w
    simp only [mem_Ioo, mem_Ico]
    refine ⟨fun ⟨hw, hyw⟩ ↦ ⟨?_, hw.2⟩,
      fun ⟨hvw, hw1⟩ ↦ ⟨⟨lt_of_lt_of_le hv_star_Ioo.1 hvw, hw1⟩, ?_⟩⟩
    · by_contra! hlt
      have hmono := strictMonoOn_matchingIndex F₂ hw hv_star_Ioo hlt
      linarith [hv_star_eq]
    · rw [← hv_star_eq]
      exact (strictMonoOn_matchingIndex F₂).monotoneOn hv_star_Ioo
        ⟨lt_of_lt_of_le hv_star_Ioo.1 hvw, hw1⟩ hvw
  have hv_eq : v = v_star := by
    dsimp [v, shiftedRankMatch, y]
    rw [hset, csInf_Ico hv_star_Ioo.2]
  rw [hv_eq]
  refine ⟨?_, hv_star_eq⟩
  refine (lowerMatchingLimit_lt_iff_mem_Ioo F₂ F₁ (-k) hv_star_Ioo).mp ?_
  have heq_u : matchingIndex Q₂ v_star + (-k) = matchingIndex Q₁ u := by
    rw [hv_star_eq]; dsimp [y]; ring
  rw [heq_u]
  exact lowerMatchingLimit_lt_coe F₁ hu_Ioo

@[simp]
private lemma shiftedLowestRank₂_symm (Q₁ Q₂ : ℝ → ℝ) (k : ℝ) :
    shiftedLowestRank₂ Q₂ Q₁ (-k) = shiftedLowestRank₁ Q₁ Q₂ k := by
  simp [shiftedLowestRank₂]

private lemma leftInvOn_shiftedRankMatch_Ioo (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    LeftInvOn (shiftedRankMatch F₂.quantileFn F₁.quantileFn (-k))
      (shiftedRankMatch F₁.quantileFn F₂.quantileFn k)
      (Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) := by
  intro u hu
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  obtain ⟨hv_mem, hv_eq⟩ := shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hu
  obtain ⟨hu'_mem, hu'_eq⟩ :=
    shiftedRankMatch_mem_and_index_eq F₂ F₁ (isAdmissibleShift_symm hadm) hv_mem
  rw [shiftedLowestRank₂_symm] at hu'_mem
  have h_idx_eq : matchingIndex F₁.quantileFn
      (shiftedRankMatch F₂.quantileFn F₁.quantileFn (-k)
        (shiftedRankMatch F₁.quantileFn F₂.quantileFn k u)) =
      matchingIndex F₁.quantileFn u := by linarith
  exact (strictMonoOn_matchingIndex F₁).injOn
    ⟨lt_of_le_of_lt hu₀.1 hu'_mem.1, hu'_mem.2⟩ ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩ h_idx_eq

private lemma strictMonoOn_shiftedRankMatch_Ioo (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    StrictMonoOn (shiftedRankMatch F₁.quantileFn F₂.quantileFn k)
      (Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  have hv₀ := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
  obtain ⟨hv₁_mem, hv₁_eq⟩ := shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hu₁
  obtain ⟨hv₂_mem, hv₂_eq⟩ := shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hu₂
  have hlt_idx : matchingIndex F₁.quantileFn u₁ < matchingIndex F₁.quantileFn u₂ :=
    strictMonoOn_matchingIndex F₁ ⟨lt_of_le_of_lt hu₀.1 hu₁.1, hu₁.2⟩
      ⟨lt_of_le_of_lt hu₀.1 hu₂.1, hu₂.2⟩ hlt
  have hlt_idx₂ : matchingIndex F₂.quantileFn (shiftedRankMatch F₁.quantileFn F₂.quantileFn k u₁) <
      matchingIndex F₂.quantileFn (shiftedRankMatch F₁.quantileFn F₂.quantileFn k u₂) := by
    linarith
  by_contra! hge
  have hle := (strictMonoOn_matchingIndex F₂).monotoneOn
    ⟨lt_of_le_of_lt hv₀.1 hv₂_mem.1, hv₂_mem.2⟩ ⟨lt_of_le_of_lt hv₀.1 hv₁_mem.1, hv₁_mem.2⟩ hge
  linarith

private lemma tendsto_shiftedRankMatch_right_u₀ (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    Tendsto (shiftedRankMatch F₁.quantileFn F₂.quantileFn k)
      (𝓝[>] (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k))
      (𝓝 (shiftedLowestRank₂ F₁.quantileFn F₂.quantileFn k)) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
  let v := shiftedRankMatch Q₁ Q₂ k
  let u_inv := shiftedRankMatch Q₂ Q₁ (-k)
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hu₀.2] with u hu
    exact lt_trans ha (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hu).1.1
  · change v₀ < b at hb
    let w := min ((v₀ + b) / 2) ((v₀ + 1) / 2)
    have hw_mem : w ∈ Ioo v₀ 1 :=
      ⟨lt_min (by linarith) (by linarith [hv₀.2]),
        lt_of_le_of_lt (min_le_right _ _) (by linarith [hv₀.2])⟩
    have hw_lt_b : w < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let u₁ := u_inv w
    have hu₁_mem : u₁ ∈ Ioo u₀ 1 := by
      have hm := (shiftedRankMatch_mem_and_index_eq F₂ F₁ (isAdmissibleShift_symm hadm) hw_mem).1
      rwa [shiftedLowestRank₂_symm] at hm
    have hvu₁ : v u₁ = w := by
      have hl := leftInvOn_shiftedRankMatch_Ioo F₂ F₁ (isAdmissibleShift_symm hadm) hw_mem
      simpa [v, u₁, u_inv, Q₁, Q₂] using hl
    filter_upwards [Ioo_mem_nhdsGT hu₁_mem.1] with u hu
    have hu_Ioo : u ∈ Ioo u₀ 1 := ⟨hu.1, lt_trans hu.2 hu₁_mem.2⟩
    exact lt_trans (lt_of_lt_of_eq
      (strictMonoOn_shiftedRankMatch_Ioo F₁ F₂ hadm hu_Ioo hu₁_mem hu.2) hvu₁) hw_lt_b

private lemma tendsto_shiftedRankMatch_left_one (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    Tendsto (shiftedRankMatch F₁.quantileFn F₂.quantileFn k) (𝓝[<] 1) (𝓝 1) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
  let v := shiftedRankMatch Q₁ Q₂ k
  let u_inv := shiftedRankMatch Q₂ Q₁ (-k)
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let w := max ((v₀ + 1) / 2) ((a + 1) / 2)
    have hw_mem : w ∈ Ioo v₀ 1 :=
      ⟨lt_of_lt_of_le (by linarith [hv₀.2]) (le_max_left _ _),
        max_lt (by linarith [hv₀.2]) (by linarith)⟩
    have ha_lt_w : a < w := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let u₁ := u_inv w
    have hu₁_mem : u₁ ∈ Ioo u₀ 1 := by
      have hm := (shiftedRankMatch_mem_and_index_eq F₂ F₁ (isAdmissibleShift_symm hadm) hw_mem).1
      rwa [shiftedLowestRank₂_symm] at hm
    have hvu₁ : v u₁ = w := by
      have hl := leftInvOn_shiftedRankMatch_Ioo F₂ F₁ (isAdmissibleShift_symm hadm) hw_mem
      simpa [v, u₁, u_inv, Q₁, Q₂] using hl
    filter_upwards [Ioo_mem_nhdsLT hu₁_mem.2] with u hu
    have hu_Ioo : u ∈ Ioo u₀ 1 := ⟨lt_trans hu₁_mem.1 hu.1, hu.2⟩
    exact lt_trans ha_lt_w (lt_of_eq_of_lt hvu₁.symm
      (strictMonoOn_shiftedRankMatch_Ioo F₁ F₂ hadm hu₁_mem hu_Ioo hu.1))
  · filter_upwards [Ioo_mem_nhdsLT hu₀.2] with u hu
    exact lt_trans (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hu).1.2 hb

private lemma continuousOn_shiftedRankMatch_Ioo (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    ContinuousOn (shiftedRankMatch F₁.quantileFn F₂.quantileFn k)
      (Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) := by
  let u₀ := shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k
  let v₀ := shiftedLowestRank₂ F₁.quantileFn F₂.quantileFn k
  let v := shiftedRankMatch F₁.quantileFn F₂.quantileFn k
  let e : Ioo u₀ 1 ≃o Ioo v₀ 1 :=
    { toFun := fun u ↦ ⟨v u.1, (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm u.2).1⟩
      invFun := fun w ↦ ⟨shiftedRankMatch F₂.quantileFn F₁.quantileFn (-k) w.1, by
        have hm := (shiftedRankMatch_mem_and_index_eq F₂ F₁ (isAdmissibleShift_symm hadm) w.2).1
        rwa [shiftedLowestRank₂_symm] at hm⟩
      left_inv := fun u ↦ Subtype.ext (leftInvOn_shiftedRankMatch_Ioo F₁ F₂ hadm u.2)
      right_inv := fun w ↦ Subtype.ext (by
        have hl := leftInvOn_shiftedRankMatch_Ioo F₂ F₁ (isAdmissibleShift_symm hadm) w.2
        simpa [v] using hl)
      map_rel_iff' := fun {x y} ↦
        (strictMonoOn_shiftedRankMatch_Ioo F₁ F₂ hadm).le_iff_le x.2 y.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.continuous

private lemma hasDerivAt_shiftedRankMatch (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {u : ℝ}
    (hu : u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v := shiftedRankMatch Q₁ Q₂ k
    HasDerivAt v (Q₂ (v u) * (1 - v u) / (Q₁ u * (1 - u))) u := by
  intro Q₁ Q₂ v
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  have hv₀ := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
  have hv_mem := (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hu).1
  have hv_Ioo : v u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv_mem.1, hv_mem.2⟩
  have hcont : ContinuousAt v u :=
    (continuousOn_shiftedRankMatch_Ioo F₁ F₂ hadm).continuousAt (isOpen_Ioo.mem_nhds hu)
  have hf := hasDerivAt_matchingIndex F₂ hv_Ioo
  have hh := (hasDerivAt_matchingIndex F₁ hu_Ioo).add_const k
  have hden₂ : Q₂ (v u) * (1 - v u) ≠ 0 :=
    (mul_pos (quantileFn_pos F₂ hv_Ioo) (sub_pos.mpr hv_Ioo.2)).ne'
  have hden₁ : Q₁ u * (1 - u) ≠ 0 :=
    (mul_pos (quantileFn_pos F₁ hu_Ioo) (sub_pos.mpr hu_Ioo.2)).ne'
  have hf_ne : 1 / (Q₂ (v u) * (1 - v u)) ≠ 0 := one_div_ne_zero hden₂
  have hcomp : matchingIndex Q₂ ∘ v =ᶠ[𝓝 u] fun w ↦ matchingIndex Q₁ w + k := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
    exact (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hw).2
  refine (HasDerivAt.of_comp_left hcont hf hh hf_ne hcomp).congr_deriv ?_
  dsimp [Q₁, Q₂] at hden₁ hden₂ ⊢
  field_simp [hden₁, hden₂]

private def shiftedExposureIntegrand₁ (Q₁ Q₂ : ℝ → ℝ) (k s : ℝ) : ℝ :=
  Q₂ (shiftedRankMatch Q₁ Q₂ k s) / (1 - s)

private lemma continuousOn_shiftedExposureIntegrand₁ (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    ContinuousOn (shiftedExposureIntegrand₁ F₁.quantileFn F₂.quantileFn k)
      (Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) := by
  have hv₀ := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
  refine (F₂.continuousOn_quantileFn.comp (continuousOn_shiftedRankMatch_Ioo F₁ F₂ hadm)
    fun s hs ↦ ?_).div (continuousOn_const.sub continuousOn_id) fun s hs ↦ (sub_pos.mpr hs.2).ne'
  have hm := (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hs).1
  exact ⟨hv₀.1.trans hm.1.le, hm.2⟩

private lemma shiftedExposureIntegrand₁_pos (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {s : ℝ}
    (hs : s ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    0 < shiftedExposureIntegrand₁ F₁.quantileFn F₂.quantileFn k s := by
  have hv₀ := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
  have hm := (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hs).1
  exact div_pos (quantileFn_pos F₂ ⟨lt_of_le_of_lt hv₀.1 hm.1, hm.2⟩) (sub_pos.mpr hs.2)

private lemma integrableOn_shiftedExposureIntegrand₁_Ioo_right (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {r : ℝ}
    (hr : r ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    IntegrableOn (shiftedExposureIntegrand₁ F₁.quantileFn F₂.quantileFn k)
      (Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) r) volume := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v := shiftedRankMatch Q₁ Q₂ k
  have hv₀ := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
  have hsub : Ioo u₀ r ⊆ Ioo u₀ 1 := Ioo_subset_Ioo_right hr.2.le
  have hmeas : AEStronglyMeasurable (shiftedExposureIntegrand₁ Q₁ Q₂ k)
      (volume.restrict (Ioo u₀ r)) :=
    ((continuousOn_shiftedExposureIntegrand₁ F₁ F₂ hadm).mono hsub).aestronglyMeasurable
      measurableSet_Ioo
  let M := Q₂ (v r) / (1 - r)
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioo u₀ r) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_Ioo : s ∈ Ioo u₀ 1 := hsub hs
  rw [Real.norm_of_nonneg (shiftedExposureIntegrand₁_pos F₁ F₂ hadm hs_Ioo).le]
  have hvs_mem := (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hs_Ioo).1
  have hvr_mem := (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hr).1
  have hv_le : v s ≤ v r :=
    (strictMonoOn_shiftedRankMatch_Ioo F₁ F₂ hadm hs_Ioo hr hs.2).le
  have hq_le : Q₂ (v s) ≤ Q₂ (v r) :=
    F₂.strictMonoOn_quantileFn.monotoneOn ⟨hv₀.1.trans hvs_mem.1.le, hvs_mem.2⟩
      ⟨hv₀.1.trans hvr_mem.1.le, hvr_mem.2⟩ hv_le
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h1s : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
  have hqr_nn : 0 ≤ Q₂ (v r) :=
    (quantileFn_pos F₂ ⟨lt_of_le_of_lt hv₀.1 hvr_mem.1, hvr_mem.2⟩).le
  exact (div_le_div_of_nonneg_right hq_le h1s.le).trans
    (div_le_div_of_nonneg_left hqr_nn h1r (by linarith [hs.2]))

private lemma intervalIntegrable_shiftedExposureIntegrand₁ (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {a b : ℝ}
    (ha : a ∈ Ico (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1)
    (hb : b ∈ Ico (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    IntervalIntegrable (shiftedExposureIntegrand₁ F₁.quantileFn F₂.quantileFn k) volume a b := by
  let u₀ := shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  let r := max ((u₀ + 1) / 2) ((max a b + 1) / 2)
  have hr_mem : r ∈ Ioo u₀ 1 :=
    ⟨lt_of_lt_of_le (by linarith [hu₀.2]) (le_max_left _ _),
      max_lt (by linarith [hu₀.2]) (by linarith [max_lt ha.2 hb.2])⟩
  have hab_lt_r : max a b < r :=
    lt_of_lt_of_le (by linarith [max_lt ha.2 hb.2]) (le_max_right _ _)
  have hint := integrableOn_shiftedExposureIntegrand₁_Ioo_right F₁ F₂ hadm hr_mem
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hint.mono_set (Ioo_subset_Ioo ha.1 ((le_max_right a b).trans hab_lt_r.le)))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (hint.mono_set (Ioo_subset_Ioo hb.1 ((le_max_left a b).trans hab_lt_r.le)))).symm

private lemma shiftedExposure₁_of_le (Q₁ Q₂ : ℝ → ℝ) (k : ℝ) {u : ℝ}
    (hu : u ≤ shiftedLowestRank₁ Q₁ Q₂ k) :
    shiftedExposure₁ Q₁ Q₂ k u = 0 :=
  if_pos hu

private lemma shiftedExposure₁_eq_integral_on_Ici (Q₁ Q₂ : ℝ → ℝ) (k : ℝ) {u : ℝ}
    (hu : shiftedLowestRank₁ Q₁ Q₂ k ≤ u) :
    shiftedExposure₁ Q₁ Q₂ k u =
      ∫ s in shiftedLowestRank₁ Q₁ Q₂ k..u, shiftedExposureIntegrand₁ Q₁ Q₂ k s := by
  rcases hu.eq_or_lt with rfl | hgt
  · simp [shiftedExposure₁]
  · unfold shiftedExposure₁ shiftedExposureIntegrand₁
    rw [if_neg (not_le.mpr hgt)]

private lemma continuousOn_shiftedExposure₁ (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    ContinuousOn (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k) (Ico (0 : ℝ) 1) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  intro w hw
  let r := max ((u₀ + 1) / 2) ((w + 1) / 2)
  have hr_mem : r ∈ Ioo u₀ 1 :=
    ⟨lt_of_lt_of_le (by linarith [hu₀.2]) (le_max_left _ _),
      max_lt (by linarith [hu₀.2]) (by linarith [hw.2])⟩
  have hw_lt_r : w < r := lt_of_lt_of_le (by linarith [hw.2]) (le_max_right _ _)
  have hint : IntervalIntegrable (shiftedExposureIntegrand₁ Q₁ Q₂ k) volume u₀ r :=
    intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm ⟨le_rfl, hu₀.2⟩
      ⟨hr_mem.1.le, hr_mem.2⟩
  have hprim : ContinuousOn (fun z ↦ ∫ s in u₀..z, shiftedExposureIntegrand₁ Q₁ Q₂ k s)
      (Icc u₀ r) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hr_mem.1.le] at hc
  have hmax_maps : MapsTo (fun z ↦ max z u₀) (Icc (0 : ℝ) r) (Icc u₀ r) :=
    fun z hz ↦ ⟨le_max_right _ _, max_le hz.2 hr_mem.1.le⟩
  have hcont_r : ContinuousOn (shiftedExposure₁ Q₁ Q₂ k) (Icc (0 : ℝ) r) := by
    refine (hprim.comp (continuous_id.max continuous_const).continuousOn hmax_maps).congr
      fun z _ ↦ ?_
    dsimp only [Function.comp_def, id_eq]
    rcases le_or_gt z u₀ with hle | hgt
    · rw [shiftedExposure₁_of_le Q₁ Q₂ k hle, max_eq_right hle, intervalIntegral.integral_same]
    · rw [max_eq_left hgt.le, shiftedExposure₁_eq_integral_on_Ici Q₁ Q₂ k hgt.le]
  refine (hcont_r w ⟨hw.1, hw_lt_r.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio r, isOpen_Iio, hw_lt_r, fun z hz ↦ ⟨hz.2.1, hz.1.le⟩⟩

private lemma strictMonoOn_shiftedExposure₁ (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    StrictMonoOn (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k)
      (Ico (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [shiftedExposure₁_eq_integral_on_Ici Q₁ Q₂ k hu₁.1,
    shiftedExposure₁_eq_integral_on_Ici Q₁ Q₂ k hu₂.1]
  have h1 := intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm ⟨le_rfl, hu₀.2⟩ hu₁
  have h2 := intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm hu₁ hu₂
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hpos : 0 < ∫ s in u₁..u₂, shiftedExposureIntegrand₁ Q₁ Q₂ k s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ shiftedExposureIntegrand₁_pos F₁ F₂ hadm
        ⟨lt_of_le_of_lt hu₁.1 hs.1, lt_trans hs.2 hu₂.2⟩)
      hlt
  linarith

private lemma shiftedExposure₁_nonneg (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 ≤ shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u := by
  rcases le_or_gt u (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) with hle | hgt
  · rw [shiftedExposure₁_of_le _ _ _ hle]
  · rw [← shiftedExposure₁_of_le F₁.quantileFn F₂.quantileFn k le_rfl]
    exact (strictMonoOn_shiftedExposure₁ F₁ F₂ hadm).monotoneOn
      ⟨le_rfl, (shiftedLowestRank₁_mem_Ico F₁ F₂ hadm).2⟩ ⟨hgt.le, hu.2⟩ hgt.le

private lemma hasDerivAt_shiftedExposure₁ (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) {u : ℝ}
    (hu : u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    HasDerivAt (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k)
      (F₂.quantileFn (shiftedRankMatch F₁.quantileFn F₂.quantileFn k u) / (1 - u)) u := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  have hint := intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm
    ⟨le_rfl, hu₀.2⟩ ⟨hu.1.le, hu.2⟩
  have hcont := continuousOn_shiftedExposureIntegrand₁ F₁ F₂ hadm
  refine (intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
  exact shiftedExposure₁_eq_integral_on_Ici Q₁ Q₂ k hw.1.le

/-- Every admissible shift `k` for `(F₁, F₂)` induces a valid `IsRankMatchedPair` on `[0, 1]` via
`clampedRankMatch`. -/
theorem admissibleShift_isRankMatchedPair (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    let b₁ := shiftedExposure₁ Q₁ Q₂ k
    let b₂ := shiftedExposure₂ Q₁ Q₂ k
    IsRankMatchedPair F₁ F₂ u₀ v₀ (clampedRankMatch u₀ v₀ v) b₁ b₂ := by
  intro Q₁ Q₂ u₀ v₀ v b₁ b₂
  have hadm_symm := isAdmissibleShift_symm hadm
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  have hv₀ := shiftedLowestRank₁_mem_Ico F₂ F₁ hadm_symm
  have hmul := shiftedLowestRank_mul_eq_zero F₁ F₂ hadm
  have hv_mem : ∀ u ∈ Ioo u₀ 1, v u ∈ Ioo v₀ 1 :=
    fun u hu ↦ (shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hu).1
  have hv_left := tendsto_shiftedRankMatch_right_u₀ F₁ F₂ hadm
  have hv_right := tendsto_shiftedRankMatch_left_one F₁ F₂ hadm
  have hv_deriv : ∀ u ∈ Ioo u₀ 1,
      HasDerivAt v (Q₂ (v u) * (1 - v u) / (Q₁ u * (1 - u))) u :=
    fun _ hu ↦ hasDerivAt_shiftedRankMatch F₁ F₂ hadm hu
  have hb₁_zero : ∀ u ∈ Icc 0 u₀, b₁ u = 0 := fun u hu ↦ shiftedExposure₁_of_le Q₁ Q₂ k hu.2
  have hb₂_zero : ∀ w ∈ Icc 0 v₀, b₂ w = 0 := fun w hw ↦ shiftedExposure₁_of_le Q₂ Q₁ (-k) hw.2
  have hb₁_cont := continuousOn_shiftedExposure₁ F₁ F₂ hadm
  have hb₂_cont := continuousOn_shiftedExposure₁ F₂ F₁ hadm_symm
  have hb₁_mono := strictMonoOn_shiftedExposure₁ F₁ F₂ hadm
  have hb₂_mono := strictMonoOn_shiftedExposure₁ F₂ F₁ hadm_symm
  -- First establish continuity of `vc := clampedRankMatch u₀ v₀ v` on `[u₀, 1]` to differentiate
  -- `b₁ w - b₂ (vc w)` cleanly on `[u₀, u]`.
  let vc := clampedRankMatch u₀ v₀ v
  have hvc_u₀ : vc u₀ = v₀ := by simp [vc, clampedRankMatch]
  have hvc_eq : ∀ w ∈ Ioo u₀ 1, vc w = v w := fun w hw ↦ by
    simp [vc, clampedRankMatch, not_le_of_gt hw.1, not_le_of_gt hw.2]
  have hvc_cont_u : ∀ u ∈ Ioo u₀ 1, ContinuousOn vc (Icc u₀ u) := by
    intro u hu w hw
    rcases hw.1.eq_or_lt with rfl | hw_gt
    · rw [ContinuousWithinAt, hvc_u₀, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hv_left ε hε
      refine ⟨min δ (1 - u₀), lt_min hδ (sub_pos.mpr hu₀.2), fun z hz hdist ↦ ?_⟩
      rcases hz.1.eq_or_lt with rfl | hz_gt
      · simpa [hvc_u₀] using hε
      · have hz_lt1 : z < 1 := lt_of_le_of_lt hz.2 hu.2
        rw [hvc_eq z ⟨hz_gt, hz_lt1⟩]
        exact hball hz_gt (lt_of_lt_of_le hdist (min_le_left δ (1 - u₀)))
    · have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨hw_gt, lt_of_le_of_lt hw.2 hu.2⟩
      have hcont_at : ContinuousAt vc w := by
        refine ((continuousOn_shiftedRankMatch_Ioo F₁ F₂ hadm).continuousAt
          (isOpen_Ioo.mem_nhds hw_Ioo)).congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds hw_Ioo] with z hz using (hvc_eq z hz).symm
      exact hcont_at.continuousWithinAt
  have hmatch : ∀ u ∈ Ioo u₀ 1, b₁ u = b₂ (v u) ∧ HasDerivAt b₁ (Q₂ (v u) / (1 - u)) u := by
    intro u hu
    refine ⟨?_, hasDerivAt_shiftedExposure₁ F₁ F₂ hadm hu⟩
    let D : ℝ → ℝ := fun w ↦ b₁ w - b₂ (vc w)
    have hvc_maps : MapsTo vc (Icc u₀ u) (Ico (0 : ℝ) 1) := by
      intro w hw
      rcases hw.1.eq_or_lt with rfl | hw_gt
      · rw [hvc_u₀]; exact hv₀
      · have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨hw_gt, lt_of_le_of_lt hw.2 hu.2⟩
        rw [hvc_eq w hw_Ioo]
        exact ⟨hv₀.1.trans (hv_mem w hw_Ioo).1.le, (hv_mem w hw_Ioo).2⟩
    have hD_cont : ContinuousOn D (Icc u₀ u) :=
      (hb₁_cont.mono fun w hw ↦ ⟨hu₀.1.trans hw.1, lt_of_le_of_lt hw.2 hu.2⟩).sub
        (hb₂_cont.comp (hvc_cont_u u hu) hvc_maps)
    have hD_deriv : ∀ w ∈ Ioo u₀ u, HasDerivAt D 0 w := by
      intro w hw
      have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨hw.1, lt_trans hw.2 hu.2⟩
      have hvw_Ioo : v w ∈ Ioo v₀ 1 := hv_mem w hw_Ioo
      have hd₁ := hasDerivAt_shiftedExposure₁ F₁ F₂ hadm hw_Ioo
      have hd₂ : HasDerivAt b₂ (Q₁ (shiftedRankMatch Q₂ Q₁ (-k) (v w)) / (1 - v w)) (vc w) := by
        rw [hvc_eq w hw_Ioo]
        exact hasDerivAt_shiftedExposure₁ F₂ F₁ hadm_symm hvw_Ioo
      have hdv : HasDerivAt vc (Q₂ (v w) * (1 - v w) / (Q₁ w * (1 - w))) w := by
        refine (hv_deriv w hw_Ioo).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hw_Ioo] with z hz using hvc_eq z hz
      have hd_comp : HasDerivAt (fun z ↦ b₂ (vc z))
          ((Q₁ (shiftedRankMatch Q₂ Q₁ (-k) (v w)) / (1 - v w)) *
            (Q₂ (v w) * (1 - v w) / (Q₁ w * (1 - w)))) w :=
        hd₂.comp w hdv
      have hlinv : shiftedRankMatch Q₂ Q₁ (-k) (v w) = w :=
        leftInvOn_shiftedRankMatch_Ioo F₁ F₂ hadm hw_Ioo
      have hQw_ne : Q₁ w ≠ 0 :=
        (quantileFn_pos F₁ ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩).ne'
      have h1w_ne : 1 - w ≠ 0 := (sub_pos.mpr hw_Ioo.2).ne'
      have h1vw_ne : 1 - v w ≠ 0 := (sub_pos.mpr hvw_Ioo.2).ne'
      refine (hd₁.sub hd_comp).congr_deriv ?_
      rw [hlinv]
      field_simp [hQw_ne, h1w_ne, h1vw_ne]
      ring
    have hD_u₀ : D u₀ = 0 := by
      dsimp [D]
      rw [hvc_u₀, hb₁_zero u₀ ⟨hu₀.1, le_rfl⟩, hb₂_zero v₀ ⟨hv₀.1, le_rfl⟩, sub_self]
    have hD_eq := eq_of_hasDerivAt_zero hu.1.le hD_cont hD_deriv
    rw [hD_u₀] at hD_eq
    dsimp [D] at hD_eq
    rw [hvc_eq u hu] at hD_eq
    linarith
  exact isRankMatchedPair_clamped_of_Ioo hu₀ hv₀ hmul hv_mem hv_left hv_right hv_deriv
    hb₁_zero hb₂_zero hb₁_cont hb₂_cont hb₁_mono hb₂_mono hmatch

/-- Two distinct admissible shifts `k₁ < k₂` produce strictly separated planned exposures on
`(u_{0,k₁}, 1)` (used to rule out selected strategies in oscillating Case (b)). -/
private lemma exists_shiftedExposure₁_lt_of_admissible_lt (F₁ F₂ : RegularValueDist) {k₁ k₂ : ℝ}
    (hadm₁ : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k₁)
    (hadm₂ : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k₂) (hk : k₁ < k₂) :
    ∃ u ∈ Ioo (0 : ℝ) 1,
      0 ≤ shiftedExposure₁ F₁.quantileFn F₂.quantileFn k₁ u ∧
      shiftedExposure₁ F₁.quantileFn F₂.quantileFn k₁ u <
        shiftedExposure₁ F₁.quantileFn F₂.quantileFn k₂ u := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  -- Both upper matching limits must be `⊤`; finite limits uniquely pin down `k`.
  have htop : upperMatchingLimit Q₁ = ⊤ ∧ upperMatchingLimit Q₂ = ⊤ := by
    rcases hadm₁ with h1 | ⟨h1_lt, _, heq₁⟩
    · exact h1
    · rcases hadm₂ with ⟨h2_top, _⟩ | ⟨_, _, heq₂⟩
      · rw [h2_top] at h1_lt; exact absurd h1_lt (lt_irrefl ⊤)
      · obtain ⟨L₁, _, hL₁⟩ := upperMatchingLimit_eq_coe_of_lt_top h1_lt
        have heq : ((L₁ + k₁ : ℝ) : EReal) = ((L₁ + k₂ : ℝ) : EReal) := by
          rw [EReal.coe_add, EReal.coe_add, ← hL₁, ← heq₁, heq₂]
        have hk_eq : L₁ + k₁ = L₁ + k₂ := EReal.coe_eq_coe_iff.mp heq
        linarith
  let u₁ := shiftedLowestRank₁ Q₁ Q₂ k₁
  let u₂ := shiftedLowestRank₁ Q₁ Q₂ k₂
  have hu₁_mem := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm₁
  have hu₂_mem := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm₂
  have hv₀_mem := shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm₂)
  have hu₂_le_u₁ : u₂ ≤ u₁ := by
    by_contra! hlt
    let s := (u₁ + min u₂ 1) / 2
    have hs_u₁ : s ∈ Ioo u₁ 1 :=
      ⟨by dsimp [s]; linarith [lt_min hlt hu₁_mem.2],
        by dsimp [s]; linarith [hu₁_mem.2, min_le_right u₂ 1]⟩
    have hs_01 : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₁_mem.1 hs_u₁.1, hs_u₁.2⟩
    have hlo₁ : lowerMatchingLimit Q₂ < ((matchingIndex Q₁ s + k₁ : ℝ) : EReal) :=
      (lowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ k₁ hs_01).mpr hs_u₁
    have hlo₂ : lowerMatchingLimit Q₂ < ((matchingIndex Q₁ s + k₂ : ℝ) : EReal) :=
      lt_trans hlo₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hs_u₂ : s ∈ Ioo u₂ 1 := (lowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ k₂ hs_01).mp hlo₂
    have hs_le : s ≤ u₂ := by dsimp [s]; linarith [min_le_left u₂ 1, hlt]
    exact not_lt_of_ge hs_le hs_u₂.1
  have hv_lt : ∀ s ∈ Ioo u₁ 1,
      shiftedExposureIntegrand₁ Q₁ Q₂ k₁ s < shiftedExposureIntegrand₁ Q₁ Q₂ k₂ s := by
    intro s hs
    have hs₂ : s ∈ Ioo u₂ 1 := ⟨lt_of_le_of_lt hu₂_le_u₁ hs.1, hs.2⟩
    obtain ⟨hv₁_mem, hv₁_eq⟩ := shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm₁ hs
    obtain ⟨hv₂_mem, hv₂_eq⟩ := shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm₂ hs₂
    have hv₁_01 : shiftedRankMatch Q₁ Q₂ k₁ s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm₁)).1
        hv₁_mem.1, hv₁_mem.2⟩
    have hv₂_01 : shiftedRankMatch Q₁ Q₂ k₂ s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt hv₀_mem.1 hv₂_mem.1, hv₂_mem.2⟩
    have hidx_lt : matchingIndex Q₂ (shiftedRankMatch Q₁ Q₂ k₁ s) <
        matchingIndex Q₂ (shiftedRankMatch Q₁ Q₂ k₂ s) := by linarith
    have hv_strict : shiftedRankMatch Q₁ Q₂ k₁ s < shiftedRankMatch Q₁ Q₂ k₂ s := by
      by_contra! hge
      exact not_le_of_gt hidx_lt
        ((strictMonoOn_matchingIndex F₂).monotoneOn hv₂_01 hv₁_01 hge)
    have hq_lt : Q₂ (shiftedRankMatch Q₁ Q₂ k₁ s) < Q₂ (shiftedRankMatch Q₁ Q₂ k₂ s) :=
      F₂.strictMonoOn_quantileFn ⟨hv₁_01.1.le, hv₁_01.2⟩ ⟨hv₂_01.1.le, hv₂_01.2⟩ hv_strict
    exact div_lt_div_of_pos_right hq_lt (sub_pos.mpr hs.2)
  let u := (u₁ + 1) / 2
  have hu_u₁ : u ∈ Ioo u₁ 1 :=
    ⟨by dsimp [u]; linarith [hu₁_mem.2], by dsimp [u]; linarith [hu₁_mem.2]⟩
  have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₁_mem.1 hu_u₁.1, hu_u₁.2⟩
  refine ⟨u, hu_01, shiftedExposure₁_nonneg F₁ F₂ hadm₁ ⟨hu_01.1.le, hu_01.2⟩, ?_⟩
  let m := (u₁ + u) / 2
  have hm_u₁ : m ∈ Ioo u₁ u :=
    ⟨by dsimp [m]; linarith [hu_u₁.1], by dsimp [m]; linarith [hu_u₁.1]⟩
  have hm_Ico₁ : m ∈ Ico u₁ 1 := ⟨hm_u₁.1.le, lt_trans hm_u₁.2 hu_u₁.2⟩
  have hm_Ico₂ : m ∈ Ico u₂ 1 := ⟨hu₂_le_u₁.trans hm_u₁.1.le, lt_trans hm_u₁.2 hu_u₁.2⟩
  have hu_Ico₁ : u ∈ Ico u₁ 1 := ⟨hu_u₁.1.le, hu_u₁.2⟩
  have hu_Ico₂ : u ∈ Ico u₂ 1 := ⟨hu₂_le_u₁.trans hu_u₁.1.le, hu_u₁.2⟩
  rw [shiftedExposure₁_eq_integral_on_Ici Q₁ Q₂ k₁ hu_u₁.1.le,
    shiftedExposure₁_eq_integral_on_Ici Q₁ Q₂ k₂ (hu₂_le_u₁.trans hu_u₁.1.le)]
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm₁ ⟨le_rfl, hu₁_mem.2⟩ hm_Ico₁)
    (intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm₁ hm_Ico₁ hu_Ico₁)
  have hsplit₂_a := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm₂ ⟨le_rfl, hu₂_mem.2⟩
      ⟨hu₂_le_u₁, hu₁_mem.2⟩)
    (intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm₂ ⟨hu₂_le_u₁, hu₁_mem.2⟩ hm_Ico₂)
  have hsplit₂_b := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm₂ ⟨le_rfl, hu₂_mem.2⟩ hm_Ico₂)
    (intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm₂ hm_Ico₂ hu_Ico₂)
  have hpart0_nn : 0 ≤ ∫ s in u₂..u₁, shiftedExposureIntegrand₁ Q₁ Q₂ k₂ s := by
    rw [intervalIntegral.integral_of_le hu₂_le_u₁, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      (shiftedExposureIntegrand₁_pos F₁ F₂ hadm₂ ⟨hs.1, lt_trans hs.2 hu₁_mem.2⟩).le
  have hpart1_le : ∫ s in u₁..m, shiftedExposureIntegrand₁ Q₁ Q₂ k₁ s ≤
      ∫ s in u₁..m, shiftedExposureIntegrand₁ Q₁ Q₂ k₂ s := by
    rw [intervalIntegral.integral_of_le hm_u₁.1.le, intervalIntegral.integral_of_le hm_u₁.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on
      (integrableOn_shiftedExposureIntegrand₁_Ioo_right F₁ F₂ hadm₁ ⟨hm_u₁.1, hm_Ico₁.2⟩)
      ((integrableOn_shiftedExposureIntegrand₁_Ioo_right F₁ F₂ hadm₂
        ⟨lt_of_le_of_lt hu₂_le_u₁ hm_u₁.1, hm_Ico₁.2⟩).mono_set (Ioo_subset_Ioo_left hu₂_le_u₁))
      measurableSet_Ioo fun s hs ↦ (hv_lt s ⟨hs.1, lt_trans hs.2 hm_Ico₁.2⟩).le
  have hpart2_lt : ∫ s in m..u, shiftedExposureIntegrand₁ Q₁ Q₂ k₁ s <
      ∫ s in m..u, shiftedExposureIntegrand₁ Q₁ Q₂ k₂ s := by
    have hiv₁ := intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm₁ hm_Ico₁ hu_Ico₁
    have hiv₂ := intervalIntegrable_shiftedExposureIntegrand₁ F₁ F₂ hadm₂ hm_Ico₂ hu_Ico₂
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (hiv₂.sub hiv₁)
      (fun s hs ↦ sub_pos.mpr (hv_lt s ⟨lt_trans hm_u₁.1 hs.1, lt_trans hs.2 hu_u₁.2⟩))
      hm_u₁.2
    rw [intervalIntegral.integral_sub hiv₂ hiv₁] at hpos
    linarith
  linarith

/-! ## 2. Connecting `shiftedPeaceProb`, `asymFirstConcessionExposure`, and `HarmonicBound` -/

private theorem shiftedPeaceProb_eq_unitSq_integral (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    shiftedPeaceProb G F₁ F₂ k =
      ∫ p : ℝ × ℝ, Real.exp (-min (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k p.1)
          (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k p.2))
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hm := admissibleShift_isRankMatchedPair F₁ F₂ hadm
  exact strategyPeaceProb_toExtendedStrategy_invHazardClock_eq G F₁ F₂
    hm.continuousOn_b₁ hm.continuousOn_b₂
    (fun u hu ↦ shiftedExposure₁_nonneg F₁ F₂ hadm hu)
    (fun v hv ↦ shiftedExposure₁_nonneg F₂ F₁ (isAdmissibleShift_symm hadm) hv)

private theorem shiftedPeaceProb_anyInfoBeatsNone (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    2 / (2 + Real.sqrt (F₁.mean * F₂.mean)) < shiftedPeaceProb G F₁ F₂ k := by
  rw [shiftedPeaceProb_eq_unitSq_integral G F₁ F₂ hadm]
  exact rankMatched_anyInfoBeatsNone F₁ F₂ (admissibleShift_isRankMatchedPair F₁ F₂ hadm)

private theorem peaceProb_le_and_lt_shiftedPeaceProb (G : EscalationTech)
    (F₀ F₁ F₂ : RegularValueDist) (hshape : HasConvexBaselineExposure F₀)
    (hmps₁ : IsMeanPreservingSpread F₀.μ F₁.μ) (hmps₂ : IsMeanPreservingSpread F₀.μ F₂.μ)
    {k : ℝ} (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    peaceProb G F₀ ≤ shiftedPeaceProb G F₁ F₂ k ∧
      ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
        peaceProb G F₀ < shiftedPeaceProb G F₁ F₂ k) := by
  let Φ : ℝ → ℝ := fun z ↦ Real.exp (-z)
  have hΦc : ContDiff ℝ 1 Φ := Real.contDiff_exp.comp contDiff_neg
  have hΦdec : Antitone Φ := fun x y hxy ↦ Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hΦcx : ConvexOn ℝ univ Φ := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul, Φ]
    rw [show -(p * x + q * y) = p * (-x) + q * (-y) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) hp hq hpq
  have hΦ'_neg : ∀ z : ℝ, deriv Φ z < 0 := fun z ↦ by
    have hd : HasDerivAt Φ (-Real.exp (-z)) z := ((hasDerivAt_neg z).exp).congr_deriv (by ring)
    rw [hd.deriv]; linarith [Real.exp_pos (-z)]
  have hm := admissibleShift_isRankMatchedPair F₁ F₂ hadm
  obtain ⟨_, hle, hlt⟩ := rankMatched_exposure_dcx_ordering F₀ F₁ F₂ hshape hmps₁ hmps₂ hm
    hΦc hΦdec hΦcx
  have hp₀ : peaceProb G F₀ =
      2 * ∫ w in (0 : ℝ)..1, (1 - w) * Φ (quantileExposure F₀.quantileFn w) :=
    peaceProb_eq_quantilePeaceProb G F₀
  rw [hp₀, shiftedPeaceProb_eq_unitSq_integral G F₁ F₂ hadm]
  exact ⟨hle, fun hnt ↦ hlt hnt hΦ'_neg⟩

private lemma canonical_nhdsLT_one_seq :
    ∃ c_seq : ℕ → ℝ,
      (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto c_seq atTop (𝓝 1) ∧
      Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) := by
  let c_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hmem : ∀ n : ℕ, c_seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (zero_lt_one.trans hden)
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
    exact ⟨by dsimp [c_seq]; linarith, by dsimp [c_seq]; linarith⟩
  have hlim : Tendsto c_seq atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hN_lt : 1 / ε < (n : ℝ) + 2 :=
      hN.trans_le (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
    have hlt_ε : 1 / ((n : ℝ) + 2) < ε :=
      (one_div_lt hden hε).mpr (by simpa [one_div] using hN_lt)
    rw [Real.dist_eq]
    dsimp [c_seq]
    rw [show 1 - 1 / ((n : ℝ) + 2) - 1 = -(1 / ((n : ℝ) + 2)) by ring, abs_neg,
      abs_of_pos (div_pos zero_lt_one hden)]
    exact hlt_ε
  exact ⟨c_seq, hmem, hlim,
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n ↦ (hmem n).2⟩⟩

/-- Core $\mathbb R$-domain form of Proposition OD.1 (`\ref{cor:asym-exposure}`). -/
def corAsymExposureOrderingCoreSpec : Prop :=
  ∀ (F₀ F₁ F₂ : RegularValueDist),
    IsMeanPreservingSpread F₀.μ F₁.μ →
      IsMeanPreservingSpread F₀.μ F₂.μ →
      let Q₁ := F₁.quantileFn
      let Q₂ := F₂.quantileFn
      let C_c := perturbedMatchingShift Q₁ Q₂
      (Integrable (firstConcessionExposure F₀) (F₀.μ.prod F₀.μ) ∧
        0 < ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ) ∧
        (∀ k : ℝ, IsAdmissibleShift Q₁ Q₂ k →
          Integrable (asymFirstConcessionExposure F₁ F₂ k) (F₁.μ.prod F₂.μ) ∧
            (∫ θ, asymFirstConcessionExposure F₁ F₂ k θ ∂(F₁.μ.prod F₂.μ) ≤
              ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)) ∧
            ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
              ∫ θ, asymFirstConcessionExposure F₁ F₂ k θ ∂(F₁.μ.prod F₂.μ) <
                ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ))) ∧
        (∀ κ : ℝ, Tendsto C_c (𝓝[<] (1 : ℝ)) (𝓝 κ) →
          Integrable (asymFirstConcessionExposure F₁ F₂ κ) (F₁.μ.prod F₂.μ) ∧
            (∫ θ, asymFirstConcessionExposure F₁ F₂ κ θ ∂(F₁.μ.prod F₂.μ) ≤
              ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)) ∧
            ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
              ∫ θ, asymFirstConcessionExposure F₁ F₂ κ θ ∂(F₁.μ.prod F₂.μ) <
                ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)))) ∧
        (HasConvexBaselineExposure F₀ →
          ∀ Φ : ℝ → ℝ, ContDiff ℝ 1 Φ → Antitone Φ → ConvexOn ℝ univ Φ →
            Integrable (fun θ ↦ Φ (firstConcessionExposure F₀ θ)) (F₀.μ.prod F₀.μ) ∧
              (∀ κ : ℝ, Tendsto C_c (𝓝[<] (1 : ℝ)) (𝓝 κ) →
                Integrable (fun θ ↦ Φ (asymFirstConcessionExposure F₁ F₂ κ θ)) (F₁.μ.prod F₂.μ) ∧
                  (∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) ≤
                    ∫ θ, Φ (asymFirstConcessionExposure F₁ F₂ κ θ) ∂(F₁.μ.prod F₂.μ)) ∧
                  ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
                    (∀ z : ℝ, deriv Φ z < 0) →
                    ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) <
                      ∫ θ, Φ (asymFirstConcessionExposure F₁ F₂ κ θ) ∂(F₁.μ.prod F₂.μ))) ∧
              ((Tendsto C_c (𝓝[<] (1 : ℝ)) atTop ∨ Tendsto C_c (𝓝[<] (1 : ℝ)) atBot) →
                ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) ≤ Φ 0 ∧
                  ((∀ z : ℝ, deriv Φ z < 0) →
                    ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) < Φ 0)))

/-- **Proposition OD.1 (core $\mathbb R$-domain form)** (`\ref{cor:asym-exposure}`, Asymmetric
planned-exposure ordering; `online.tex`, Online Appendix OD), parameterized by Lemma OA.5
(`lemmaLimitMatchingCoreSpec`). -/
theorem corAsymExposureOrdering_core_of_limitMatching (hL2 : lemmaLimitMatchingCoreSpec) :
    corAsymExposureOrderingCoreSpec := by
  intro F₀ F₁ F₂ hmps₁ hmps₂ Q₁ Q₂ C_c
  obtain ⟨hint_Z₀, hpos_Z₀, _⟩ := baseline_mean_exposure_pos F₀
  have hadm_mean : ∀ k : ℝ, IsAdmissibleShift Q₁ Q₂ k →
      Integrable (asymFirstConcessionExposure F₁ F₂ k) (F₁.μ.prod F₂.μ) ∧
        (∫ θ, asymFirstConcessionExposure F₁ F₂ k θ ∂(F₁.μ.prod F₂.μ) ≤
          ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)) ∧
        ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
          ∫ θ, asymFirstConcessionExposure F₁ F₂ k θ ∂(F₁.μ.prod F₂.μ) <
            ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)) := by
    intro k hadm
    have hm := admissibleShift_isRankMatchedPair F₁ F₂ hadm
    obtain ⟨hint_unit, hle_unit, hlt_unit⟩ :=
      rankMatched_mean_exposure_le F₀ F₁ F₂ hmps₁ hmps₂ hm
    obtain ⟨hint_asym, hexp_asym⟩ := integrable_and_integral_min_cdfFn_eq F₁ F₂
      hm.continuousOn_b₁ hm.continuousOn_b₂ (Φ := id) measurable_id hint_unit
    dsimp only [id_eq] at hint_asym hexp_asym
    exact ⟨hint_asym, hexp_asym.trans_le hle_unit, fun hnt ↦ hexp_asym.trans_lt (hlt_unit hnt)⟩
  refine ⟨⟨hint_Z₀, hpos_Z₀, hadm_mean, fun κ hκ ↦ ?_⟩, fun hshape Φ hΦc hΦdec hΦcx ↦ ?_⟩
  · obtain ⟨c_seq, hc_mem, hc_lim, hc_lt⟩ := canonical_nhdsLT_one_seq
    exact hadm_mean κ (((hL2 F₁ F₂).1 c_seq κ hc_mem hc_lim (hκ.comp hc_lt)).1)
  · obtain ⟨hint₀, hle₀, hlt₀⟩ := baseline_exposure_le_and_lt_phi_zero F₀ hΦc hΦdec hΦcx
    refine ⟨hint₀, fun κ hκ ↦ ?_, fun _ ↦ ⟨hle₀, hlt₀⟩⟩
    obtain ⟨c_seq, hc_mem, hc_lim, hc_lt⟩ := canonical_nhdsLT_one_seq
    have hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn κ :=
      ((hL2 F₁ F₂).1 c_seq κ hc_mem hc_lim (hκ.comp hc_lt)).1
    have hm := admissibleShift_isRankMatchedPair F₁ F₂ hadm
    obtain ⟨hint_unit, hle_unit, hlt_unit⟩ :=
      rankMatched_exposure_dcx_ordering F₀ F₁ F₂ hshape hmps₁ hmps₂ hm hΦc hΦdec hΦcx
    have hdiff : Differentiable ℝ Φ := hΦc.differentiable one_ne_zero
    have hdcont : Continuous (deriv Φ) := hΦc.continuous_deriv le_rfl
    have hdmono : Monotone (deriv Φ) :=
      monotoneOn_univ.mp (hΦcx.monotoneOn_deriv fun x _ ↦ hdiff x)
    have hdnonpos : ∀ z : ℝ, deriv Φ z ≤ 0 := fun _ ↦ hΦdec.deriv_nonpos
    have hΦ_bdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C + D * z := by
      refine ⟨|Φ 0|, -deriv Φ 0, fun z hz ↦ ?_⟩
      have hftc : ∫ t in (0 : ℝ)..z, deriv Φ t = Φ z - Φ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hdiff t).hasDerivAt) (hdcont.intervalIntegrable 0 z)
      have hnorm : ‖∫ t in (0 : ℝ)..z, deriv Φ t‖ ≤ (-deriv Φ 0) * |z - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le hz] at ht
        rw [Real.norm_eq_abs, abs_of_nonpos (hdnonpos t)]
        exact neg_le_neg (hdmono ht.1.le)
      rw [hftc, Real.norm_eq_abs, sub_zero, abs_of_nonneg hz] at hnorm
      linarith [abs_sub_abs_le_abs_sub (Φ z) (Φ 0)]
    have hexp₀ := (firstConcessionExposure_expectation_eq F₀ hdiff.continuous.measurable hΦ_bdd).2
    obtain ⟨hint_asym, hexp_asym⟩ := integrable_and_integral_min_cdfFn_eq F₁ F₂
      hm.continuousOn_b₁ hm.continuousOn_b₂ hdiff.continuous.measurable hint_unit
    refine ⟨hint_asym, ?_, fun hnt hΦ'_neg ↦ ?_⟩
    · rw [hexp₀]
      exact hle_unit.trans_eq hexp_asym.symm
    · rw [hexp₀]
      exact (hlt_unit hnt hΦ'_neg).trans_eq hexp_asym.symm

/-! ## 3. Party-Swap Symmetries, Sequential Compactness, and Global Peace -/

lemma perturbedMatchingShift_symm (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) :
    perturbedMatchingShift Q₂ Q₁ c = -perturbedMatchingShift Q₁ Q₂ c := by
  unfold perturbedMatchingShift
  ring

lemma tendsto_perturbedMatchingShift_atBot_iff {α : Type*} {l : Filter α}
    (Q₁ Q₂ : ℝ → ℝ) (u : α → ℝ) :
    Tendsto (fun x ↦ perturbedMatchingShift Q₁ Q₂ (u x)) l atBot ↔
      Tendsto (fun x ↦ perturbedMatchingShift Q₂ Q₁ (u x)) l atTop := by
  refine ⟨fun h ↦ Filter.tendsto_atTop.mpr fun b ↦ ?_,
    fun h ↦ Filter.tendsto_atBot.mpr fun b ↦ ?_⟩
  · filter_upwards [Filter.tendsto_atBot.mp h (-b)] with x hx
    rw [perturbedMatchingShift_symm]
    linarith
  · filter_upwards [Filter.tendsto_atTop.mp h (-b)] with x hx
    have hs := perturbedMatchingShift_symm Q₁ Q₂ (u x)
    linarith

lemma isAsymPerturbedEquilibrium_symm_iff {G : EscalationTech} {F₁ F₂ : RegularValueDist}
    {c : ℝ} {s₁ s₂ : ℝ → ℝ≥0∞} :
    IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂ ↔ IsAsymPerturbedEquilibrium G F₂ F₁ c s₂ s₁ :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h4, h3⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h4, h3⟩⟩

private alias isAsymPerturbedEquilibrium_symm := isAsymPerturbedEquilibrium_symm_iff

private lemma isAsymWildTypeSelectedExtendedProfile_symm {G : EscalationTech}
    {F₁ F₂ : RegularValueDist} {p₁ p₂ : ℝ → ℝ≥0∞} :
    IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ ↔
      IsAsymWildTypeSelectedExtendedProfile G F₂ F₁ p₂ p₁ := by
  refine ⟨fun ⟨hex, hconv⟩ ↦ ⟨fun c hc ↦ ?_, fun s₂ s₁ hs ↦ ?_⟩,
    fun ⟨hex, hconv⟩ ↦ ⟨fun c hc ↦ ?_, fun s₁ s₂ hs ↦ ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := hex c hc
    exact ⟨b, a, isAsymPerturbedEquilibrium_symm.mp hab⟩
  · exact (hconv s₁ s₂ fun c hc ↦ isAsymPerturbedEquilibrium_symm.mpr (hs c hc)).symm
  · obtain ⟨a, b, hab⟩ := hex c hc
    exact ⟨b, a, isAsymPerturbedEquilibrium_symm.mp hab⟩
  · exact (hconv s₂ s₁ fun c hc ↦ isAsymPerturbedEquilibrium_symm.mpr (hs c hc)).symm

private lemma strategyPeaceProb_mem_Icc (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (σ₁ σ₂ : ℝ → ℝ≥0∞) :
    strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [strategyPeaceProb, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

private lemma perturbedStrategyPeaceProb_mem_Icc (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ → ℝ≥0∞) :
    perturbedStrategyPeaceProb G μ₁ μ₂ c σ₁ σ₂ ∈ Icc (0 : ℝ) 1 := by
  have hp₀ := strategyPeaceProb_mem_Icc G μ₁ μ₂ σ₁ σ₂
  have hp₁ := strategyPeaceProb_mem_Icc G μ₁ μ₂ σ₁ (fun _ ↦ ⊤)
  have hp₂ := strategyPeaceProb_mem_Icc G μ₁ μ₂ (fun _ ↦ ⊤) σ₂
  have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hc1c : 0 ≤ c * (1 - c) := mul_nonneg hc.1.le hc1.le
  have hcc1 : 0 ≤ (1 - c) * c := mul_nonneg hc1.le hc.1.le
  unfold perturbedStrategyPeaceProb
  refine ⟨by nlinarith [hp₀.1, hp₁.1, hp₂.1, hc2, hc1c, hcc1], ?_⟩
  calc c ^ 2 * strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ +
        c * (1 - c) * strategyPeaceProb G μ₁ μ₂ σ₁ (fun _ ↦ ⊤) +
        (1 - c) * c * strategyPeaceProb G μ₁ μ₂ (fun _ ↦ ⊤) σ₂
      ≤ c ^ 2 * 1 + c * (1 - c) * 1 + (1 - c) * c * 1 := by
        nlinarith [hp₀.2, hp₁.2, hp₂.2]
    _ = 1 - (1 - c) ^ 2 := by ring
    _ ≤ 1 := by nlinarith [sq_nonneg (1 - c)]

private lemma strategyPeaceProb_symm (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    strategyPeaceProb G μ₂ μ₁ σ₂ σ₁ = strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ := by
  rw [strategyPeaceProb_eq_integral_extSurvivalFn G μ₂ μ₁ hσ₂ hσ₁,
    strategyPeaceProb_eq_integral_extSurvivalFn G μ₁ μ₂ hσ₁ hσ₂]
  have hmeas₁ : Measurable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₁ θ.1) (σ₂ θ.2))) :=
    G.continuous_extSurvivalFn.measurable.comp
      ((hσ₁.comp measurable_fst).min (hσ₂.comp measurable_snd))
  have hint₁ : Integrable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₁ θ.1) (σ₂ θ.2)))
      (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono' hmeas₁.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (G.extSurvivalFn_nonneg _)]
        exact G.extSurvivalFn_le_one _)
  have hmeas₂ : Measurable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₂ θ.1) (σ₁ θ.2))) :=
    G.continuous_extSurvivalFn.measurable.comp
      ((hσ₂.comp measurable_fst).min (hσ₁.comp measurable_snd))
  have hint₂ : Integrable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₂ θ.1) (σ₁ θ.2)))
      (μ₂.prod μ₁) :=
    (integrable_const (1 : ℝ)).mono' hmeas₂.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (G.extSurvivalFn_nonneg _)]
        exact G.extSurvivalFn_le_one _)
  rw [integral_prod _ hint₂, integral_prod_symm _ hint₁]
  simp_rw [min_comm]

lemma perturbedStrategyPeaceProb_symm (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (c : ℝ) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    perturbedStrategyPeaceProb G μ₂ μ₁ c σ₂ σ₁ =
      perturbedStrategyPeaceProb G μ₁ μ₂ c σ₁ σ₂ := by
  unfold perturbedStrategyPeaceProb
  rw [strategyPeaceProb_symm G μ₁ μ₂ hσ₁ hσ₂,
    strategyPeaceProb_symm G μ₁ μ₂ measurable_const hσ₂,
    strategyPeaceProb_symm G μ₁ μ₂ hσ₁ measurable_const]
  ring

private lemma measure_eq_one_and_peaceProb_eq_one_of_eqOn_zero_right (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {p₁ p₂ : ℝ → ℝ≥0∞}
    (hp₂ : ∀ y ∈ F₂.interiorInterval, p₂ y = 0) :
    F₂.μ {y | p₂ y = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1 := by
  have hm₂ := F₂.isOpen_interiorInterval.measurableSet
  have hF₂_one : F₂.μ F₂.interiorInterval = 1 := by
    have h := measure_add_measure_compl hm₂ (μ := F₂.μ)
    rw [F₂.measure_compl_interiorInterval, add_zero, measure_univ] at h
    exact h
  have hμ₂ : F₂.μ {y | p₂ y = 0} = 1 :=
    le_antisymm prob_le_one (hF₂_one ▸ measure_mono fun y hy ↦ hp₂ y hy)
  have hmG := G.isOpen_interiorInterval.measurableSet
  have hG_one : G.μ G.interiorInterval = 1 := by
    have h := measure_add_measure_compl hmG (μ := G.μ)
    rw [G.measure_compl_interiorInterval, add_zero, measure_univ] at h
    exact h
  let A : Set ((ℝ × ℝ) × ℝ) := (univ ×ˢ F₂.interiorInterval) ×ˢ G.interiorInterval
  have hA_one : ((F₁.μ.prod F₂.μ).prod G.μ) A = 1 := by
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, hF₂_one, hG_one, mul_one, mul_one]
  have hsub : A ⊆ {q : (ℝ × ℝ) × ℝ | min (p₁ q.1.1) (p₂ q.1.2) ≤ ENNReal.ofReal q.2} := by
    intro q hq
    change min (p₁ q.1.1) (p₂ q.1.2) ≤ ENNReal.ofReal q.2
    rw [hp₂ q.1.2 hq.1.2, min_eq_right zero_le]
    exact zero_le
  have hS_one : ((F₁.μ.prod F₂.μ).prod G.μ)
      {q : (ℝ × ℝ) × ℝ | min (p₁ q.1.1) (p₂ q.1.2) ≤ ENNReal.ofReal q.2} = 1 :=
    le_antisymm prob_le_one (hA_one ▸ measure_mono hsub)
  exact ⟨hμ₂, by rw [strategyPeaceProb, measureReal_def, hS_one, ENNReal.toReal_one]⟩

private lemma measure_eq_one_and_peaceProb_eq_one_of_eqOn_zero_left (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {p₁ p₂ : ℝ → ℝ≥0∞}
    (hp₁ : ∀ x ∈ F₁.interiorInterval, p₁ x = 0) :
    F₁.μ {x | p₁ x = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1 := by
  have hm₁ := F₁.isOpen_interiorInterval.measurableSet
  have hF₁_one : F₁.μ F₁.interiorInterval = 1 := by
    have h := measure_add_measure_compl hm₁ (μ := F₁.μ)
    rw [F₁.measure_compl_interiorInterval, add_zero, measure_univ] at h
    exact h
  have hμ₁ : F₁.μ {x | p₁ x = 0} = 1 :=
    le_antisymm prob_le_one (hF₁_one ▸ measure_mono fun x hx ↦ hp₁ x hx)
  have hmG := G.isOpen_interiorInterval.measurableSet
  have hG_one : G.μ G.interiorInterval = 1 := by
    have h := measure_add_measure_compl hmG (μ := G.μ)
    rw [G.measure_compl_interiorInterval, add_zero, measure_univ] at h
    exact h
  let A : Set ((ℝ × ℝ) × ℝ) := (F₁.interiorInterval ×ˢ univ) ×ˢ G.interiorInterval
  have hA_one : ((F₁.μ.prod F₂.μ).prod G.μ) A = 1 := by
    rw [Measure.prod_prod, Measure.prod_prod, hF₁_one, measure_univ, hG_one, mul_one, mul_one]
  have hsub : A ⊆ {q : (ℝ × ℝ) × ℝ | min (p₁ q.1.1) (p₂ q.1.2) ≤ ENNReal.ofReal q.2} := by
    intro q hq
    change min (p₁ q.1.1) (p₂ q.1.2) ≤ ENNReal.ofReal q.2
    rw [hp₁ q.1.1 hq.1.1, min_eq_left zero_le]
    exact zero_le
  have hS_one : ((F₁.μ.prod F₂.μ).prod G.μ)
      {q : (ℝ × ℝ) × ℝ | min (p₁ q.1.1) (p₂ q.1.2) ≤ ENNReal.ofReal q.2} = 1 :=
    le_antisymm prob_le_one (hA_one ▸ measure_mono hsub)
  exact ⟨hμ₁, by rw [strategyPeaceProb, measureReal_def, hS_one, ENNReal.toReal_one]⟩

private lemma nhdsLT_one_neBot : (𝓝[<] (1 : ℝ)).NeBot := by
  obtain ⟨_, _, _, hc_lt⟩ := canonical_nhdsLT_one_seq
  exact hc_lt.neBot

private lemma tendsto_nhdsLT_one_of_seq {α : Type*} [TopologicalSpace α] {f : ℝ → α} {y : α}
    (hseq : ∀ c_seq : ℕ → ℝ, (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) →
      Tendsto c_seq atTop (𝓝 1) → Tendsto (fun n ↦ f (c_seq n)) atTop (𝓝 y)) :
    Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 y) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (Ioo_mem_nhdsLT zero_lt_one))
  rw [← tendsto_add_atTop_iff_nat N]
  exact hseq (fun n ↦ u (n + N)) (fun n ↦ hN (n + N) (Nat.le_add_left N n))
    ((tendsto_nhdsWithin_iff.mp hu).1.comp (tendsto_add_atTop_nat N))

lemma cdfFn_mem_Ioo_and_quantileFn_eq (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.interiorInterval) :
    F.cdfFn x ∈ Ioo (0 : ℝ) 1 ∧ F.quantileFn (F.cdfFn x) = x := by
  refine ⟨⟨?_, F.cdfFn_lt_one hx.2⟩, F.quantileFn_cdfFn ⟨hx.1.le, hx.2.le⟩⟩
  rw [← F.cdfFn_of_le_θMin le_rfl]
  exact F.strictMonoOn_cdfFn ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1

private lemma perturbed_strategy_eq_invHazardClock (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {s₁ s₂ : ℝ → ℝ≥0∞}
    (heq : IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂) {x : ℝ} (hx : x ∈ F₁.interiorInterval) :
    0 ≤ G.hazardClock (s₁ (F₁.quantileFn (F₁.cdfFn x))).toReal ∧
      s₁ x = ENNReal.ofReal
        (G.invHazardClock (G.hazardClock (s₁ (F₁.quantileFn (F₁.cdfFn x))).toReal)) := by
  obtain ⟨_, hqu⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₁ hx
  have hcan := asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
  have hs_eq : s₁ x = asymPerturbedExtendedStrategy₁ G F₁ F₂ c x :=
    (hcan.2.1 s₁ s₂ heq).1 ⟨hx.1, hx.2.le⟩
  have hlt : s₁ x < G.tMax := hs_eq ▸ hcan.2.2.1 x ⟨hx.1.le, hx.2.le⟩
  have hne : s₁ x ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
  have hmem : (s₁ x).toReal ∈ G.halfOpenSupport :=
    ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal hne]⟩
  rw [hqu]
  refine ⟨G.hazardClock_nonneg hmem, ?_⟩
  conv_lhs => rw [← ENNReal.ofReal_toReal hne, ← G.invHazardClock_hazardClock hmem]

lemma tendsto_perturbed_strategy_of_hazardClock_nhds (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c_seq : ℕ → ℝ} (hc : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    {s₁ s₂ : ℝ → ℝ → ℝ≥0∞}
    (heq : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c))
    {x b : ℝ} (hx : x ∈ F₁.interiorInterval) (hb : 0 ≤ b)
    (htend : Tendsto
      (fun n ↦ G.hazardClock (s₁ (c_seq n) (F₁.quantileFn (F₁.cdfFn x))).toReal)
      atTop (𝓝 b)) :
    Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 (ENNReal.ofReal (G.invHazardClock b))) := by
  have hprops : ∀ n, 0 ≤ G.hazardClock (s₁ (c_seq n) (F₁.quantileFn (F₁.cdfFn x))).toReal ∧
      s₁ (c_seq n) x = ENNReal.ofReal
        (G.invHazardClock (G.hazardClock (s₁ (c_seq n) (F₁.quantileFn (F₁.cdfFn x))).toReal)) :=
    fun n ↦ perturbed_strategy_eq_invHazardClock G F₁ F₂ (hc n) (heq _ (hc n)) hx
  have htend_Ici : Tendsto
      (fun n ↦ G.hazardClock (s₁ (c_seq n) (F₁.quantileFn (F₁.cdfFn x))).toReal)
      atTop (𝓝[Ici 0] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun n ↦ (hprops n).1⟩
  have hinv := (G.continuousOn_invHazardClock b hb).tendsto.comp htend_Ici
  have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv
  exact hofReal.congr' (Eventually.of_forall fun n ↦ (hprops n).2.symm)

lemma tendsto_perturbed_strategy_of_hazardClock_atTop (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c_seq : ℕ → ℝ} (hc : ∀ n, c_seq n ∈ Ioo (0 : ℝ) 1)
    {s₁ s₂ : ℝ → ℝ → ℝ≥0∞}
    (heq : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c))
    {x : ℝ} (hx : x ∈ F₁.interiorInterval)
    (htend : Tendsto
      (fun n ↦ G.hazardClock (s₁ (c_seq n) (F₁.quantileFn (F₁.cdfFn x))).toReal)
      atTop atTop) :
    Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 G.tMax) := by
  have hprops : ∀ n, s₁ (c_seq n) x = ENNReal.ofReal
      (G.invHazardClock (G.hazardClock (s₁ (c_seq n) (F₁.quantileFn (F₁.cdfFn x))).toReal)) :=
    fun n ↦ (perturbed_strategy_eq_invHazardClock G F₁ F₂ (hc n) (heq _ (hc n)) hx).2
  exact (G.tendsto_ofReal_invHazardClock_atTop.comp htend).congr'
    (Eventually.of_forall fun n ↦ (hprops n).symm)

private lemma exists_seq_of_mapClusterPt_nhdsLT_one {q_c : ℝ → ℝ} {q_star : ℝ}
    (hq : MapClusterPt q_star (𝓝[<] (1 : ℝ)) q_c) :
    ∃ c_seq : ℕ → ℝ,
      (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto c_seq atTop (𝓝 1) ∧
      Tendsto (fun n ↦ q_c (c_seq n)) atTop (𝓝 q_star) := by
  have hex : ∀ n : ℕ, ∃ c : ℝ,
      q_c c ∈ Metric.ball q_star (1 / ((n : ℝ) + 2)) ∧
      c ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1 := by
    intro n
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (zero_lt_one.trans hden)
    have hfreq := mapClusterPt_iff_frequently.mp hq (Metric.ball q_star (1 / ((n : ℝ) + 2)))
      (Metric.ball_mem_nhds q_star hr_pos)
    have hev : ∀ᶠ c in 𝓝[<] (1 : ℝ), c ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1 :=
      Ioo_mem_nhdsLT (by linarith)
    exact (hfreq.and_eventually hev).exists
  choose c_seq hc_seq using hex
  have hc_mem : ∀ n : ℕ, c_seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
    exact ⟨by linarith [(hc_seq n).2.1], (hc_seq n).2.2⟩
  have hr_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hN_lt : 1 / ε < (n : ℝ) + 2 :=
      hN.trans_le (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one hden)]
    exact (one_div_lt hden hε).mpr (by simpa [one_div] using hN_lt)
  have hc_lim : Tendsto c_seq atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_lt_ε : 1 / ((n : ℝ) + 2) < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one hden)] at h
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hc_seq n).2.2)]
    linarith [(hc_seq n).2.1]
  have hq_lim : Tendsto (fun n ↦ q_c (c_seq n)) atTop (𝓝 q_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_lt_ε : 1 / ((n : ℝ) + 2) < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one hden)] at h
    exact lt_trans (Metric.mem_ball.mp (hc_seq n).1) hr_lt_ε
  exact ⟨c_seq, hc_mem, hc_lim, hq_lim⟩

private lemma liminf_nhdsLT_one_cluster_and_ereal {q_c : ℝ → ℝ}
    (hq_bdd : ∀ c ∈ Ioo (0 : ℝ) 1, q_c c ∈ Icc (0 : ℝ) 1) :
    MapClusterPt (Filter.liminf q_c (𝓝[<] (1 : ℝ))) (𝓝[<] (1 : ℝ)) q_c ∧
      ((Filter.liminf q_c (𝓝[<] (1 : ℝ)) : ℝ) : EReal) =
        Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ)) := by
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  have h0 : ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 ≤ q_c c := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc using (hq_bdd c hc).1
  have h1 : ∀ᶠ c in 𝓝[<] (1 : ℝ), q_c c ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc using (hq_bdd c hc).2
  have hb_ge : IsBoundedUnder (· ≥ ·) (𝓝[<] (1 : ℝ)) q_c := ⟨0, h0⟩
  have hb_le : IsBoundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ)) q_c := ⟨1, h1⟩
  have hc_ge : IsCoboundedUnder (· ≥ ·) (𝓝[<] (1 : ℝ)) q_c := hb_le.isCobounded_flip
  exact ⟨MapClusterPt.liminf hc_ge hb_ge,
    EReal.coe_strictMono.monotone.map_liminf_of_continuousAt q_c
      continuous_coe_real_ereal.continuousAt hc_ge hb_ge⟩

private lemma mapClusterPt_peaceProb_dichotomy (hL2 : lemmaLimitMatchingCoreSpec)
    (F₁ F₂ : RegularValueDist) (G : EscalationTech) {σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞}
    (hσ : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c))
    {q_star : ℝ}
    (hq : MapClusterPt q_star (𝓝[<] (1 : ℝ))
      (fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c))) :
    q_star = 1 ∨
      ∃ k : ℝ, IsAdmissibleShift F₁.quantileFn F₂.quantileFn k ∧
        q_star = shiftedPeaceProb G F₁ F₂ k := by
  obtain ⟨c_seq, hc_mem, hc_lim, hq_lim⟩ := exists_seq_of_mapClusterPt_nhdsLT_one hq
  let C_c := perturbedMatchingShift F₁.quantileFn F₂.quantileFn
  obtain ⟨L, φ, hφ_mono, hL_lim⟩ :=
    CompactSpace.tendsto_subseq (fun n ↦ (C_c (c_seq n) : EReal))
  let c' : ℕ → ℝ := c_seq ∘ φ
  have hc'_mem : ∀ n, c' n ∈ Ioo (0 : ℝ) 1 := fun n ↦ hc_mem (φ n)
  have hc'_lim : Tendsto c' atTop (𝓝 1) := hc_lim.comp hφ_mono.tendsto_atTop
  have hq'_lim : Tendsto
      (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c' n) (σ₁ (c' n)) (σ₂ (c' n)))
      atTop (𝓝 q_star) :=
    hq_lim.comp hφ_mono.tendsto_atTop
  induction L using EReal.rec with
  | bot =>
    have hbot : Tendsto (fun n ↦ C_c (c' n)) atTop atBot :=
      EReal.tendsto_coe_nhds_bot_iff.mp hL_lim
    have htop_swap : Tendsto
        (fun n ↦ perturbedMatchingShift F₂.quantileFn F₁.quantileFn (c' n)) atTop atTop :=
      (tendsto_perturbedMatchingShift_atBot_iff F₁.quantileFn F₂.quantileFn c').mp hbot
    have hσ_swap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (σ₂ c) (σ₁ c) :=
      fun c hc ↦ isAsymPerturbedEquilibrium_symm.mp (hσ c hc)
    have hq_swap := (((hL2 F₂ F₁).2.2.2.2.2.1 c' G hc'_mem hc'_lim htop_swap).2.2 σ₂ σ₁
      hσ_swap).2.2
    have hq_eq : Tendsto
        (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c' n) (σ₁ (c' n)) (σ₂ (c' n)))
        atTop (𝓝 1) := by
      refine hq_swap.congr' (Eventually.of_forall fun n ↦ ?_)
      have heq_n := hσ (c' n) (hc'_mem n)
      exact perturbedStrategyPeaceProb_symm G F₁.μ F₂.μ (c' n) heq_n.1 heq_n.2.1
    exact Or.inl (tendsto_nhds_unique hq'_lim hq_eq)
  | coe k =>
    have hk_lim : Tendsto (fun n ↦ C_c (c' n)) atTop (𝓝 k) := EReal.tendsto_coe.mp hL_lim
    have hfin := (hL2 F₁ F₂).1 c' k hc'_mem hc'_lim hk_lim
    have hq_k := ((hfin.2 G).2.2.2.2.2 σ₁ σ₂ hσ).2.2.2
    exact Or.inr ⟨k, hfin.1, tendsto_nhds_unique hq'_lim hq_k⟩
  | top =>
    have htop : Tendsto (fun n ↦ C_c (c' n)) atTop atTop :=
      EReal.tendsto_coe_nhds_top_iff.mp hL_lim
    have hq_one := (((hL2 F₁ F₂).2.2.2.2.2.1 c' G hc'_mem hc'_lim htop).2.2 σ₁ σ₂ hσ).2.2
    exact Or.inl (tendsto_nhds_unique hq'_lim hq_one)

/-- **Proposition OE.2** (`\ref{cor:noinfo-general}`, Unequal means; `online.tex`, Online Appendix
OE), parameterized by Lemma OA.5 (`lemmaLimitMatchingCoreSpec`). -/
theorem corAnyInfoBeatsNone_of_limitMatching (hL2 : lemmaLimitMatchingCoreSpec) :
    corAnyInfoBeatsNoneSpec := by
  intro F₁ F₂ G
  refine ⟨fun c hc ↦ ⟨_, _, (asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc).1⟩,
    fun σ₁ σ₂ hσ ↦ ?_⟩
  let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
  obtain ⟨hcl, hereal⟩ := liminf_nhdsLT_one_cluster_and_ereal
    (q_c := q_c) (fun c hc ↦ perturbedStrategyPeaceProb_mem_Icc G F₁.μ F₂.μ hc (σ₁ c) (σ₂ c))
  have hlt_real : 2 / (2 + Real.sqrt (F₁.mean * F₂.mean)) < Filter.liminf q_c (𝓝[<] (1 : ℝ)) := by
    rcases mapClusterPt_peaceProb_dichotomy hL2 F₁ F₂ G hσ hcl with h1 | ⟨k, hadm, hqk⟩
    · rw [h1]
      have hpos : 0 < Real.sqrt (F₁.mean * F₂.mean) :=
        Real.sqrt_pos.mpr (mul_pos F₁.mean_pos F₂.mean_pos)
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · rw [hqk]
      exact shiftedPeaceProb_anyInfoBeatsNone G F₁ F₂ hadm
  exact ⟨hlt_real, hereal ▸ EReal.coe_lt_coe_iff.mpr hlt_real⟩

private lemma globalPeace_case_atTop (hL2 : lemmaLimitMatchingCoreSpec)
    (F₀ F₁ F₂ : RegularValueDist) (G : EscalationTech) {σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞}
    (hσ : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c))
    (htop : Tendsto (perturbedMatchingShift F₁.quantileFn F₂.quantileFn) (𝓝[<] (1 : ℝ)) atTop) :
    let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₂
    let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
    let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
    IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_exit σ₂_exit ∧
      (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
        unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
          unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
      (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
        unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
          unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
      (∀ p₁ p₂ : ℝ → ℝ≥0∞,
        IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
          F₂.μ {y | p₂ y = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1) ∧
      strategyPeaceProb G F₁.μ F₂.μ σ₁_exit σ₂_exit = 1 ∧
      Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 1) ∧
      peaceProb G F₀ < 1 := by
  intro σ₁_exit σ₂_exit q_c
  have hL2_top := (hL2 F₁ F₂).2.2.2.2.2.1
  have hsel : IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_exit σ₂_exit := by
    refine ⟨fun c hc ↦ ⟨_, _, (asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc).1⟩,
      fun s₁ s₂ hs ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
    · refine tendsto_nhdsLT_one_of_seq fun c_seq hc_mem hc_lim ↦ ?_
      have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
      obtain ⟨hu, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₁ hx
      have hconv_u := ((hL2_top c_seq G hc_mem hc_lim (htop.comp hc_lt)).2.2 s₁ s₂ hs).2.1
        (F₁.cdfFn x) hu
      by_cases hθ₂ : F₂.θMax = ⊤
      · have hval : σ₁_exit x = G.tMax := by
          simp [σ₁_exit, instantExitExtendedStrategy₁, not_le_of_gt hx.1, hx.2, hθ₂]
        rw [hval]
        exact tendsto_perturbed_strategy_of_hazardClock_atTop G F₁ F₂ hc_mem hs hx
          (hconv_u.2 hθ₂)
      · have hθ₂_lt : F₂.θMax < ⊤ := lt_top_iff_ne_top.mpr hθ₂
        let b := F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x))
        have hb_nn : 0 ≤ b := by
          have h1u : 0 < 1 - F₁.cdfFn x := sub_pos.mpr hu.2
          have hgt1 : 1 ≤ 1 / (1 - F₁.cdfFn x) := (le_div_iff₀ h1u).mpr (by linarith [hu.1])
          exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg hgt1)
        have hval : σ₁_exit x = ENNReal.ofReal (G.invHazardClock b) := by
          simp [σ₁_exit, instantExitExtendedStrategy₁, not_le_of_gt hx.1, hx.2, hθ₂, b]
        rw [hval]
        exact tendsto_perturbed_strategy_of_hazardClock_nhds G F₁ F₂ hc_mem hs hx hb_nn
          (hconv_u.1 hθ₂_lt)
    · refine tendsto_nhdsLT_one_of_seq fun c_seq hc_mem hc_lim ↦ ?_
      have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
      obtain ⟨hw, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₂ hy
      have hconv_w := ((hL2_top c_seq G hc_mem hc_lim (htop.comp hc_lt)).2.2 s₁ s₂ hs).1
        (F₂.cdfFn y) hw
      have hswap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (s₂ c) (s₁ c) :=
        fun c hc ↦ isAsymPerturbedEquilibrium_symm.mp (hs c hc)
      have h0 := tendsto_perturbed_strategy_of_hazardClock_nhds G F₂ F₁ hc_mem hswap hy le_rfl
        hconv_w
      simpa [σ₂_exit, G.invHazardClock_zero] using h0
  obtain ⟨c_seq₀, hc₀_mem, hc₀_lim, hc₀_lt⟩ := canonical_nhdsLT_one_seq
  obtain ⟨hbr₁, hbr₂, _⟩ := hL2_top c_seq₀ G hc₀_mem hc₀_lim (htop.comp hc₀_lt)
  have huniq : ∀ p₁ p₂ : ℝ → ℝ≥0∞,
      IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
        F₂.μ {y | p₂ y = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1 := by
    intro p₁ p₂ hp
    have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
    have hcan : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c
        (asymPerturbedExtendedStrategy₁ G F₁ F₂ c) (asymPerturbedExtendedStrategy₂ G F₁ F₂ c) :=
      fun c hc ↦ (asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc).1
    have ht1 := (hsel.2 _ _ hcan).2
    have ht2 := (hp.2 _ _ hcan).2
    exact measure_eq_one_and_peaceProb_eq_one_of_eqOn_zero_right G F₁ F₂ fun y hy ↦
      tendsto_nhds_unique (ht2 y hy) (ht1 y hy)
  have hpeace_exit : strategyPeaceProb G F₁.μ F₂.μ σ₁_exit σ₂_exit = 1 :=
    (measure_eq_one_and_peaceProb_eq_one_of_eqOn_zero_right G F₁ F₂ fun _ _ ↦ rfl).2
  have hq_lim : Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    refine tendsto_nhdsLT_one_of_seq fun c_seq hc_mem hc_lim ↦ ?_
    have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
    exact ((hL2_top c_seq G hc_mem hc_lim (htop.comp hc_lt)).2.2 σ₁ σ₂ hσ).2.2
  exact ⟨hsel, hbr₁, hbr₂, huniq, hpeace_exit, hq_lim, peaceProb_lt_one G F₀⟩

private lemma not_convergent_of_oscillating (hL2 : lemmaLimitMatchingCoreSpec)
    (F₁ F₂ : RegularValueDist) (G : EscalationTech) {s₁ s₂ : ℝ → ℝ → ℝ≥0∞}
    (hs_eq : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c))
    (hosc : ¬ ∃ L : EReal,
      Tendsto (fun c ↦ (perturbedMatchingShift F₁.quantileFn F₂.quantileFn c : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    ¬ ∃ p₁ p₂ : ℝ → ℝ≥0∞,
      (∀ x ∈ F₁.interiorInterval, Tendsto (fun c ↦ s₁ c x) (𝓝[<] (1 : ℝ)) (𝓝 (p₁ x))) ∧
        (∀ y ∈ F₂.interiorInterval, Tendsto (fun c ↦ s₂ c y) (𝓝[<] (1 : ℝ)) (𝓝 (p₂ y))) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let C_c := perturbedMatchingShift Q₁ Q₂
  · rintro ⟨p₁, p₂, hp₁_lim, hp₂_lim⟩
    -- Extract two sequences `c₁, c₂ → 1⁻` along which `C_c` converges to `L₁ ≠ L₂` in `EReal`.
    obtain ⟨seq₀, hseq₀_mem, hseq₀_lim, _⟩ := canonical_nhdsLT_one_seq
    obtain ⟨L₁, φ₁, hφ₁_mono, hL₁_lim⟩ :=
      CompactSpace.tendsto_subseq (fun n ↦ (C_c (seq₀ n) : EReal))
    let c₁ : ℕ → ℝ := seq₀ ∘ φ₁
    have hc₁_mem : ∀ n, c₁ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ hseq₀_mem (φ₁ n)
    have hc₁_lim : Tendsto c₁ atTop (𝓝 1) := hseq₀_lim.comp hφ₁_mono.tendsto_atTop
    have hnot_L₁ : ¬ Tendsto (fun c ↦ (C_c c : EReal)) (𝓝[<] (1 : ℝ)) (𝓝 L₁) :=
      fun h ↦ hosc ⟨L₁, h⟩
    have hex_d : ∃ d : ℕ → ℝ, (∀ n, d n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto d atTop (𝓝 1) ∧
        ¬ Tendsto (fun n ↦ (C_c (d n) : EReal)) atTop (𝓝 L₁) := by
      by_contra! hall
      exact hnot_L₁ (tendsto_nhdsLT_one_of_seq hall)
    obtain ⟨d, hd_mem, hd_lim, hd_not⟩ := hex_d
    have hex_U : ∃ U ∈ 𝓝 L₁, ∃ᶠ n in atTop, (C_c (d n) : EReal) ∉ U := by
      by_contra! hall
      exact hd_not (Filter.tendsto_def.mpr hall)
    obtain ⟨U, hU_nhds, hfreq_U⟩ := hex_U
    obtain ⟨ψ, hψ_mono, hψ_out⟩ := extraction_of_frequently_atTop hfreq_U
    obtain ⟨L₂, φ₂, hφ₂_mono, hL₂_lim⟩ :=
      CompactSpace.tendsto_subseq (fun n ↦ (C_c (d (ψ n)) : EReal))
    let c₂ : ℕ → ℝ := fun n ↦ d (ψ (φ₂ n))
    have hc₂_mem : ∀ n, c₂ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ hd_mem (ψ (φ₂ n))
    have hc₂_lim : Tendsto c₂ atTop (𝓝 1) :=
      hd_lim.comp (hψ_mono.comp hφ₂_mono).tendsto_atTop
    have hL₁_ne_L₂ : L₁ ≠ L₂ := by
      rintro rfl
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hL₂_lim hU_nhds)
      exact hψ_out (φ₂ N) (hN N le_rfl)
    -- Characterize `(p₁ ∘ Q₁, p₂ ∘ Q₂)` along any sequence `c_seq → 1⁻` with `(C_c · : EReal) → L`.
    have hpin_top : ∀ (cs : ℕ → ℝ), (∀ n, cs n ∈ Ioo (0 : ℝ) 1) → Tendsto cs atTop (𝓝 1) →
        Tendsto (fun n ↦ (C_c (cs n) : EReal)) atTop (𝓝 ⊤) →
        (∀ w ∈ Ioo (0 : ℝ) 1, p₂ (Q₂ w) = 0) ∧ (∀ u ∈ Ioo (0 : ℝ) 1, 0 < p₁ (Q₁ u)) := by
      intro cs hcs_mem hcs_lim hcs_top
      have hcs_lt : Tendsto cs atTop (𝓝[<] (1 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hcs_lim, Eventually.of_forall fun n ↦ (hcs_mem n).2⟩
      have htop_real := EReal.tendsto_coe_nhds_top_iff.mp hcs_top
      have htop_props := ((hL2 F₁ F₂).2.2.2.2.2.1 cs G hcs_mem hcs_lim htop_real).2.2 s₁ s₂ hs_eq
      refine ⟨fun w hw ↦ ?_, fun u hu ↦ ?_⟩
      · have hy := F₂.quantileFn_mem_interiorInterval hw
        have hswap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (s₂ c) (s₁ c) :=
          fun c hc ↦ isAsymPerturbedEquilibrium_symm.mp (hs_eq c hc)
        have h1 : Tendsto (fun n ↦ s₂ (cs n) (Q₂ w)) atTop (𝓝 (p₂ (Q₂ w))) :=
          (hp₂_lim (Q₂ w) hy).comp hcs_lt
        have hc_y : F₂.cdfFn (Q₂ w) = w := F₂.cdfFn_quantileFn ⟨hw.1.le, hw.2⟩
        have h2 : Tendsto (fun n ↦ s₂ (cs n) (Q₂ w)) atTop (𝓝 0) := by
          have hz := tendsto_perturbed_strategy_of_hazardClock_nhds G F₂ F₁ hcs_mem hswap hy le_rfl
            (by simpa [Q₂, hc_y] using htop_props.1 w hw)
          simpa [G.invHazardClock_zero] using hz
        exact tendsto_nhds_unique h1 h2
      · have hx := F₁.quantileFn_mem_interiorInterval hu
        have h1 : Tendsto (fun n ↦ s₁ (cs n) (Q₁ u)) atTop (𝓝 (p₁ (Q₁ u))) :=
          (hp₁_lim (Q₁ u) hx).comp hcs_lt
        have hc_x : F₁.cdfFn (Q₁ u) = u := F₁.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩
        by_cases hθ₂ : F₂.θMax = ⊤
        · have h2 : Tendsto (fun n ↦ s₁ (cs n) (Q₁ u)) atTop (𝓝 G.tMax) :=
            tendsto_perturbed_strategy_of_hazardClock_atTop G F₁ F₂ hcs_mem hs_eq hx
              (by simpa [Q₁, hc_x] using (htop_props.2.1 u hu).2 hθ₂)
          rw [tendsto_nhds_unique h1 h2]
          exact G.tMax_pos
        · have hθ₂_lt : F₂.θMax < ⊤ := lt_top_iff_ne_top.mpr hθ₂
          let b := F₂.θMax.toReal * Real.log (1 / (1 - u))
          have hb_pos : 0 < b := by
            have h1u : 0 < 1 - u := sub_pos.mpr hu.2
            have hgt1 : 1 < 1 / (1 - u) := (lt_div_iff₀ h1u).mpr (by linarith [hu.1])
            exact mul_pos (ENNReal.toReal_pos F₂.θMax_pos.ne' hθ₂) (Real.log_pos hgt1)
          have h2 : Tendsto (fun n ↦ s₁ (cs n) (Q₁ u)) atTop
              (𝓝 (ENNReal.ofReal (G.invHazardClock b))) :=
            tendsto_perturbed_strategy_of_hazardClock_nhds G F₁ F₂ hcs_mem hs_eq hx hb_pos.le
              (by simpa [Q₁, hc_x, b] using (htop_props.2.1 u hu).1 hθ₂_lt)
          rw [tendsto_nhds_unique h1 h2]
          have hinv_pos : 0 < G.invHazardClock b := by
            rw [← G.invHazardClock_zero]
            exact G.strictMonoOn_invHazardClock self_mem_Ici hb_pos.le hb_pos
          exact ENNReal.ofReal_pos.mpr hinv_pos
    have hpin_bot : ∀ (cs : ℕ → ℝ), (∀ n, cs n ∈ Ioo (0 : ℝ) 1) → Tendsto cs atTop (𝓝 1) →
        Tendsto (fun n ↦ (C_c (cs n) : EReal)) atTop (𝓝 ⊥) →
        (∀ u ∈ Ioo (0 : ℝ) 1, p₁ (Q₁ u) = 0) ∧ (∀ w ∈ Ioo (0 : ℝ) 1, 0 < p₂ (Q₂ w)) := by
      intro cs hcs_mem hcs_lim hcs_bot
      have hcs_lt : Tendsto cs atTop (𝓝[<] (1 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hcs_lim, Eventually.of_forall fun n ↦ (hcs_mem n).2⟩
      have htop_swap : Tendsto (fun n ↦ perturbedMatchingShift Q₂ Q₁ (cs n)) atTop atTop :=
        (tendsto_perturbedMatchingShift_atBot_iff Q₁ Q₂ cs).mp
          (EReal.tendsto_coe_nhds_bot_iff.mp hcs_bot)
      have hswap_eq : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (s₂ c) (s₁ c) :=
        fun c hc ↦ isAsymPerturbedEquilibrium_symm.mp (hs_eq c hc)
      have htop_props := ((hL2 F₂ F₁).2.2.2.2.2.1 cs G hcs_mem hcs_lim htop_swap).2.2 s₂ s₁
        hswap_eq
      refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
      · have hx := F₁.quantileFn_mem_interiorInterval hu
        have h1 : Tendsto (fun n ↦ s₁ (cs n) (Q₁ u)) atTop (𝓝 (p₁ (Q₁ u))) :=
          (hp₁_lim (Q₁ u) hx).comp hcs_lt
        have hc_x : F₁.cdfFn (Q₁ u) = u := F₁.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩
        have h2 : Tendsto (fun n ↦ s₁ (cs n) (Q₁ u)) atTop (𝓝 0) := by
          have hz := tendsto_perturbed_strategy_of_hazardClock_nhds G F₁ F₂ hcs_mem hs_eq hx le_rfl
            (by simpa [Q₁, hc_x] using htop_props.1 u hu)
          simpa [G.invHazardClock_zero] using hz
        exact tendsto_nhds_unique h1 h2
      · have hy := F₂.quantileFn_mem_interiorInterval hw
        have h1 : Tendsto (fun n ↦ s₂ (cs n) (Q₂ w)) atTop (𝓝 (p₂ (Q₂ w))) :=
          (hp₂_lim (Q₂ w) hy).comp hcs_lt
        have hc_y : F₂.cdfFn (Q₂ w) = w := F₂.cdfFn_quantileFn ⟨hw.1.le, hw.2⟩
        by_cases hθ₁ : F₁.θMax = ⊤
        · have h2 : Tendsto (fun n ↦ s₂ (cs n) (Q₂ w)) atTop (𝓝 G.tMax) :=
            tendsto_perturbed_strategy_of_hazardClock_atTop G F₂ F₁ hcs_mem hswap_eq hy
              (by simpa [Q₂, hc_y] using (htop_props.2.1 w hw).2 hθ₁)
          rw [tendsto_nhds_unique h1 h2]
          exact G.tMax_pos
        · have hθ₁_lt : F₁.θMax < ⊤ := lt_top_iff_ne_top.mpr hθ₁
          let b := F₁.θMax.toReal * Real.log (1 / (1 - w))
          have hb_pos : 0 < b := by
            have h1w : 0 < 1 - w := sub_pos.mpr hw.2
            have hgt1 : 1 < 1 / (1 - w) := (lt_div_iff₀ h1w).mpr (by linarith [hw.1])
            exact mul_pos (ENNReal.toReal_pos F₁.θMax_pos.ne' hθ₁) (Real.log_pos hgt1)
          have h2 : Tendsto (fun n ↦ s₂ (cs n) (Q₂ w)) atTop
              (𝓝 (ENNReal.ofReal (G.invHazardClock b))) :=
            tendsto_perturbed_strategy_of_hazardClock_nhds G F₂ F₁ hcs_mem hswap_eq hy hb_pos.le
              (by simpa [Q₂, hc_y, b] using (htop_props.2.1 w hw).1 hθ₁_lt)
          rw [tendsto_nhds_unique h1 h2]
          have hinv_pos : 0 < G.invHazardClock b := by
            rw [← G.invHazardClock_zero]
            exact G.strictMonoOn_invHazardClock self_mem_Ici hb_pos.le hb_pos
          exact ENNReal.ofReal_pos.mpr hinv_pos
    have hpin_coe : ∀ (cs : ℕ → ℝ) (k : ℝ), (∀ n, cs n ∈ Ioo (0 : ℝ) 1) →
        Tendsto cs atTop (𝓝 1) → Tendsto (fun n ↦ (C_c (cs n) : EReal)) atTop (𝓝 (k : EReal)) →
        IsAdmissibleShift Q₁ Q₂ k ∧
          (∀ u ∈ Ioo (0 : ℝ) 1,
            p₁ (Q₁ u) = ENNReal.ofReal (G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k u))) ∧
          (∀ w ∈ Ioo (0 : ℝ) 1,
            p₂ (Q₂ w) = ENNReal.ofReal (G.invHazardClock (shiftedExposure₂ Q₁ Q₂ k w))) ∧
          (∃ u ∈ Ioo (0 : ℝ) 1, 0 < p₁ (Q₁ u)) ∧
          (∃ w ∈ Ioo (0 : ℝ) 1, 0 < p₂ (Q₂ w)) := by
      intro cs k hcs_mem hcs_lim hcs_k
      have hcs_lt : Tendsto cs atTop (𝓝[<] (1 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hcs_lim, Eventually.of_forall fun n ↦ (hcs_mem n).2⟩
      have hfin := (hL2 F₁ F₂).1 cs k hcs_mem hcs_lim (EReal.tendsto_coe.mp hcs_k)
      have hadm := hfin.1
      have hconv := (hfin.2 G).2.2.2.2.2 s₁ s₂ hs_eq
      have hp₁_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
          p₁ (Q₁ u) = ENNReal.ofReal (G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k u)) := by
        intro u hu
        have hx := F₁.quantileFn_mem_interiorInterval hu
        have h1 := (hp₁_lim (Q₁ u) hx).comp hcs_lt
        have hc_x : F₁.cdfFn (Q₁ u) = u := F₁.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩
        have h2 := tendsto_perturbed_strategy_of_hazardClock_nhds G F₁ F₂ hcs_mem hs_eq hx
          (shiftedExposure₁_nonneg F₁ F₂ hadm ⟨hu.1.le, hu.2⟩)
          (by simpa [Q₁, hc_x] using hconv.2.1 u hu)
        exact tendsto_nhds_unique h1 h2
      have hp₂_eq : ∀ w ∈ Ioo (0 : ℝ) 1,
          p₂ (Q₂ w) = ENNReal.ofReal (G.invHazardClock (shiftedExposure₂ Q₁ Q₂ k w)) := by
        intro w hw
        have hy := F₂.quantileFn_mem_interiorInterval hw
        have h1 := (hp₂_lim (Q₂ w) hy).comp hcs_lt
        have hc_y : F₂.cdfFn (Q₂ w) = w := F₂.cdfFn_quantileFn ⟨hw.1.le, hw.2⟩
        have hswap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (s₂ c) (s₁ c) :=
          fun c hc ↦ isAsymPerturbedEquilibrium_symm.mp (hs_eq c hc)
        have h2 := tendsto_perturbed_strategy_of_hazardClock_nhds G F₂ F₁ hcs_mem hswap hy
          (shiftedExposure₁_nonneg F₂ F₁ (isAdmissibleShift_symm hadm) ⟨hw.1.le, hw.2⟩)
          (by simpa [Q₂, hc_y, shiftedExposure₂] using hconv.2.2.1 w hw)
        exact tendsto_nhds_unique h1 h2
      have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
      let u_mid := (shiftedLowestRank₁ Q₁ Q₂ k + 1) / 2
      have hu_mid : u_mid ∈ Ioo (shiftedLowestRank₁ Q₁ Q₂ k) 1 :=
        ⟨by dsimp [u_mid]; linarith [hu₀.2], by dsimp [u_mid]; linarith [hu₀.2]⟩
      have hu_mid_01 : u_mid ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu_mid.1, hu_mid.2⟩
      have hb₁_pos : 0 < shiftedExposure₁ Q₁ Q₂ k u_mid := by
        rw [← shiftedExposure₁_of_le Q₁ Q₂ k le_rfl]
        exact strictMonoOn_shiftedExposure₁ F₁ F₂ hadm ⟨le_rfl, hu₀.2⟩
          ⟨hu_mid.1.le, hu_mid.2⟩ hu_mid.1
      have hp₁_pos : 0 < p₁ (Q₁ u_mid) := by
        rw [hp₁_eq u_mid hu_mid_01]
        refine ENNReal.ofReal_pos.mpr ?_
        rw [← G.invHazardClock_zero]
        exact G.strictMonoOn_invHazardClock self_mem_Ici hb₁_pos.le hb₁_pos
      have hv₀ : shiftedLowestRank₂ Q₁ Q₂ k ∈ Ico (0 : ℝ) 1 :=
        shiftedLowestRank₁_mem_Ico F₂ F₁ (isAdmissibleShift_symm hadm)
      let w_mid := (shiftedLowestRank₂ Q₁ Q₂ k + 1) / 2
      have hw_mid : w_mid ∈ Ioo (shiftedLowestRank₂ Q₁ Q₂ k) 1 :=
        ⟨by dsimp [w_mid]; linarith [hv₀.2], by dsimp [w_mid]; linarith [hv₀.2]⟩
      have hw_mid_01 : w_mid ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hw_mid.1, hw_mid.2⟩
      have hb₂_pos : 0 < shiftedExposure₂ Q₁ Q₂ k w_mid := by
        unfold shiftedExposure₂
        rw [← shiftedExposure₁_of_le Q₂ Q₁ (-k) le_rfl]
        exact strictMonoOn_shiftedExposure₁ F₂ F₁ (isAdmissibleShift_symm hadm) ⟨le_rfl, hv₀.2⟩
          ⟨hw_mid.1.le, hw_mid.2⟩ hw_mid.1
      have hp₂_pos : 0 < p₂ (Q₂ w_mid) := by
        rw [hp₂_eq w_mid hw_mid_01]
        refine ENNReal.ofReal_pos.mpr ?_
        rw [← G.invHazardClock_zero]
        exact G.strictMonoOn_invHazardClock self_mem_Ici hb₂_pos.le hb₂_pos
      exact ⟨hadm, hp₁_eq, hp₂_eq, ⟨u_mid, hu_mid_01, hp₁_pos⟩, ⟨w_mid, hw_mid_01, hp₂_pos⟩⟩
    -- Derive contradiction from `L₁ ≠ L₂`.
    induction L₁ using EReal.rec with
    | bot =>
      have hb₁ := hpin_bot c₁ hc₁_mem hc₁_lim hL₁_lim
      induction L₂ using EReal.rec with
      | bot => exact hL₁_ne_L₂ rfl
      | coe k₂ =>
        obtain ⟨_, _, _, ⟨u, hu, hpos⟩, _⟩ := hpin_coe c₂ k₂ hc₂_mem hc₂_lim hL₂_lim
        exact (hb₁.1 u hu ▸ hpos).false
      | top =>
        have ht₂ := hpin_top c₂ hc₂_mem hc₂_lim hL₂_lim
        have hpos := ht₂.2 (1 / 2) ⟨by norm_num, by norm_num⟩
        exact (hb₁.1 (1 / 2) ⟨by norm_num, by norm_num⟩ ▸ hpos).false
    | coe k₁ =>
      obtain ⟨hadm₁, hp₁_k₁, _, ⟨u₁_pos, hu₁_pos, hpos₁⟩, ⟨w₁_pos, hw₁_pos, hpos₂⟩⟩ :=
        hpin_coe c₁ k₁ hc₁_mem hc₁_lim hL₁_lim
      induction L₂ using EReal.rec with
      | bot =>
        have hb₂ := hpin_bot c₂ hc₂_mem hc₂_lim hL₂_lim
        exact (hb₂.1 u₁_pos hu₁_pos ▸ hpos₁).false
      | coe k₂ =>
        obtain ⟨hadm₂, hp₁_k₂, _, _, _⟩ := hpin_coe c₂ k₂ hc₂_mem hc₂_lim hL₂_lim
        have hk_ne : k₁ ≠ k₂ := fun h ↦ hL₁_ne_L₂ (congrArg Real.toEReal h)
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · obtain ⟨u, hu, hb_nn, hb_lt⟩ :=
            exists_shiftedExposure₁_lt_of_admissible_lt F₁ F₂ hadm₁ hadm₂ hlt
          have hinv_lt : G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k₁ u) <
              G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k₂ u) :=
            G.strictMonoOn_invHazardClock hb_nn (hb_nn.trans hb_lt.le) hb_lt
          have hof_lt : ENNReal.ofReal (G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k₁ u)) <
              ENNReal.ofReal (G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k₂ u)) :=
            (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (G.invHazardClock_nonneg hb_nn)).mpr hinv_lt
          rw [← hp₁_k₁ u hu, ← hp₁_k₂ u hu] at hof_lt
          exact lt_irrefl _ hof_lt
        · obtain ⟨u, hu, hb_nn, hb_lt⟩ :=
            exists_shiftedExposure₁_lt_of_admissible_lt F₁ F₂ hadm₂ hadm₁ hgt
          have hinv_lt : G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k₂ u) <
              G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k₁ u) :=
            G.strictMonoOn_invHazardClock hb_nn (hb_nn.trans hb_lt.le) hb_lt
          have hof_lt : ENNReal.ofReal (G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k₂ u)) <
              ENNReal.ofReal (G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k₁ u)) :=
            (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (G.invHazardClock_nonneg hb_nn)).mpr hinv_lt
          rw [← hp₁_k₂ u hu, ← hp₁_k₁ u hu] at hof_lt
          exact lt_irrefl _ hof_lt
      | top =>
        have ht₂ := hpin_top c₂ hc₂_mem hc₂_lim hL₂_lim
        exact (ht₂.1 w₁_pos hw₁_pos ▸ hpos₂).false
    | top =>
      have ht₁ := hpin_top c₁ hc₁_mem hc₁_lim hL₁_lim
      induction L₂ using EReal.rec with
      | bot =>
        have hb₂ := hpin_bot c₂ hc₂_mem hc₂_lim hL₂_lim
        have hpos := hb₂.2 (1 / 2) ⟨by norm_num, by norm_num⟩
        exact (ht₁.1 (1 / 2) ⟨by norm_num, by norm_num⟩ ▸ hpos).false
      | coe k₂ =>
        obtain ⟨_, _, _, _, ⟨w, hw, hpos⟩⟩ := hpin_coe c₂ k₂ hc₂_mem hc₂_lim hL₂_lim
        exact (ht₁.1 w hw ▸ hpos).false
      | top => exact hL₁_ne_L₂ rfl

private lemma pos_measure_shiftedExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hadm : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) :
    0 < F₁.μ {x | 0 < shiftedExtendedStrategy₁ G F₁ F₂ k x} := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  have hu₀ := shiftedLowestRank₁_mem_Ico F₁ F₂ hadm
  let u_mid := (u₀ + 1) / 2
  have hu_mid : u_mid ∈ Ioo u₀ 1 :=
    ⟨by dsimp [u_mid]; linarith [hu₀.2], by dsimp [u_mid]; linarith [hu₀.2]⟩
  have hu_mid_01 : u_mid ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu_mid.1, hu_mid.2⟩
  let x_mid := Q₁ u_mid
  have hx_mid : x_mid ∈ F₁.interiorInterval := F₁.quantileFn_mem_interiorInterval hu_mid_01
  let J : Set ℝ := F₁.interiorInterval ∩ Ioi x_mid
  have hJ_open : IsOpen J := F₁.isOpen_interiorInterval.inter isOpen_Ioi
  let u_hi := (u_mid + 1) / 2
  have hu_hi_01 : u_hi ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [u_hi]; linarith [hu_mid_01.1, hu_mid_01.2],
      by dsimp [u_hi]; linarith [hu_mid_01.2]⟩
  let x_hi := Q₁ u_hi
  have hx_hi_int : x_hi ∈ F₁.interiorInterval := F₁.quantileFn_mem_interiorInterval hu_hi_01
  have hx_hi_gt : x_mid < x_hi :=
    F₁.strictMonoOn_quantileFn ⟨hu_mid_01.1.le, hu_mid_01.2⟩ ⟨hu_hi_01.1.le, hu_hi_01.2⟩
      (by dsimp [u_hi]; linarith [hu_mid_01.2])
  have hx_hi_supp : x_hi ∈ Measure.support F₁.μ := by
    rw [F₁.support_eq]
    exact ⟨hx_hi_int.1.le, hx_hi_int.2.le⟩
  have hJ_pos : 0 < F₁.μ J := by
    rw [Measure.mem_support_iff_forall] at hx_hi_supp
    exact hx_hi_supp J (hJ_open.mem_nhds ⟨hx_hi_int, hx_hi_gt⟩)
  refine lt_of_lt_of_le hJ_pos (measure_mono fun x hx ↦ ?_)
  have hc_lt : u_mid < F₁.cdfFn x := by
    have hlt := F₁.strictMonoOn_cdfFn ⟨hx_mid.1.le, hx_mid.2.le⟩ ⟨hx.1.1.le, hx.1.2.le⟩ hx.2
    rwa [F₁.cdfFn_quantileFn ⟨hu_mid_01.1.le, hu_mid_01.2⟩] at hlt
  have hcx_u₀ : F₁.cdfFn x ∈ Ico u₀ 1 :=
    ⟨(hu_mid.1.trans hc_lt).le, F₁.cdfFn_lt_one hx.1.2⟩
  have hb_pos : 0 < shiftedExposure₁ Q₁ Q₂ k (F₁.cdfFn x) := by
    rw [← shiftedExposure₁_of_le Q₁ Q₂ k le_rfl]
    exact strictMonoOn_shiftedExposure₁ F₁ F₂ hadm ⟨le_rfl, hu₀.2⟩ hcx_u₀ (hu_mid.1.trans hc_lt)
  have hinv_pos : 0 < G.invHazardClock (shiftedExposure₁ Q₁ Q₂ k (F₁.cdfFn x)) := by
    rw [← G.invHazardClock_zero]
    exact G.strictMonoOn_invHazardClock self_mem_Ici hb_pos.le hb_pos
  change 0 < shiftedExtendedStrategy₁ G F₁ F₂ k x
  simp only [shiftedExtendedStrategy₁, toExtendedStrategy, not_lt_of_gt hx.1.1, hx.1.2,
    ↓reduceIte, shiftedPhysicalStrategy₁]
  exact ENNReal.ofReal_pos.mpr hinv_pos

private lemma measure_le_of_eqOn_interior (F : RegularValueDist) {S T : Set ℝ}
    (h : ∀ x ∈ F.interiorInterval, x ∈ S → x ∈ T) :
    F.μ S ≤ F.μ T := by
  calc F.μ S
      ≤ F.μ (S ∩ F.interiorInterval ∪ F.interiorIntervalᶜ) :=
        measure_mono fun x hx ↦ by
          by_cases hxi : x ∈ F.interiorInterval
          · exact Or.inl ⟨hx, hxi⟩
          · exact Or.inr hxi
    _ ≤ F.μ (S ∩ F.interiorInterval) + F.μ F.interiorIntervalᶜ := measure_union_le _ _
    _ = F.μ (S ∩ F.interiorInterval) := by rw [F.measure_compl_interiorInterval, add_zero]
    _ ≤ F.μ T := measure_mono fun x ⟨hxs, hxi⟩ ↦ h x hxi hxs

private lemma strategyPeaceProb_le_of_eqOn_interior (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {p₁ p₂ q₁ q₂ : ℝ → ℝ≥0∞}
    (h₁ : ∀ x ∈ F₁.interiorInterval, p₁ x = q₁ x)
    (h₂ : ∀ y ∈ F₂.interiorInterval, p₂ y = q₂ y) :
    strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ ≤ strategyPeaceProb G F₁.μ F₂.μ q₁ q₂ := by
  let μ := (F₁.μ.prod F₂.μ).prod G.μ
  have : IsProbabilityMeasure μ := inferInstance
  let I : Set ((ℝ × ℝ) × ℝ) := (F₁.interiorInterval ×ˢ F₂.interiorInterval) ×ˢ univ
  let A : Set ((ℝ × ℝ) × ℝ) := {r | min (p₁ r.1.1) (p₂ r.1.2) ≤ ENNReal.ofReal r.2}
  let B : Set ((ℝ × ℝ) × ℝ) := {r | min (q₁ r.1.1) (q₂ r.1.2) ≤ ENNReal.ofReal r.2}
  have hm₁ := F₁.isOpen_interiorInterval.measurableSet
  have hm₂ := F₂.isOpen_interiorInterval.measurableSet
  have hF₁_one : F₁.μ F₁.interiorInterval = 1 := by
    have h := measure_add_measure_compl hm₁ (μ := F₁.μ)
    rw [F₁.measure_compl_interiorInterval, add_zero, measure_univ] at h
    exact h
  have hF₂_one : F₂.μ F₂.interiorInterval = 1 := by
    have h := measure_add_measure_compl hm₂ (μ := F₂.μ)
    rw [F₂.measure_compl_interiorInterval, add_zero, measure_univ] at h
    exact h
  have hI_meas : MeasurableSet I := (hm₁.prod hm₂).prod MeasurableSet.univ
  have hI_one : μ I = 1 := by
    dsimp only [μ, I]
    rw [Measure.prod_prod, Measure.prod_prod, hF₁_one, hF₂_one, measure_univ, mul_one, mul_one]
  have hIc_zero : μ Iᶜ = 0 := by
    rw [measure_compl hI_meas (measure_ne_top _ _), measure_univ, hI_one, tsub_self]
  have hμ_le : μ A ≤ μ B := by
    calc μ A
        ≤ μ (A ∩ I ∪ Iᶜ) :=
          measure_mono fun r hr ↦ by
            by_cases hri : r ∈ I
            · exact Or.inl ⟨hr, hri⟩
            · exact Or.inr hri
      _ ≤ μ (A ∩ I) + μ Iᶜ := measure_union_le _ _
      _ = μ (A ∩ I) := by rw [hIc_zero, add_zero]
      _ ≤ μ B := measure_mono fun r ⟨hra, hri⟩ ↦ by
          change min (q₁ r.1.1) (q₂ r.1.2) ≤ ENNReal.ofReal r.2
          rw [← h₁ r.1.1 hri.1.1, ← h₂ r.1.2 hri.1.2]
          exact hra
  rw [strategyPeaceProb, strategyPeaceProb, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hμ_le

private lemma strategyPeaceProb_eq_of_eqOn_interior (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {p₁ p₂ q₁ q₂ : ℝ → ℝ≥0∞}
    (h₁ : ∀ x ∈ F₁.interiorInterval, p₁ x = q₁ x)
    (h₂ : ∀ y ∈ F₂.interiorInterval, p₂ y = q₂ y) :
    strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = strategyPeaceProb G F₁.μ F₂.μ q₁ q₂ :=
  le_antisymm (strategyPeaceProb_le_of_eqOn_interior G F₁ F₂ h₁ h₂)
    (strategyPeaceProb_le_of_eqOn_interior G F₁ F₂
      (fun x hx ↦ (h₁ x hx).symm) (fun y hy ↦ (h₂ y hy).symm))

/-- **Proposition OA.7** (`\ref{prop:selection}`, alias `\ref{cor:tail-classification}`, Upper tails
and equilibrium selection; `online.tex`, Online Appendix OA), parameterized by Lemma OA.5
(`lemmaLimitMatchingCoreSpec`). -/
theorem propUpperTailSelection_of_limitMatching (hL2 : lemmaLimitMatchingCoreSpec) :
    propUpperTailSelectionSpec := by
  intro F₁ F₂ G Q₁ Q₂ C_c caseA caseB caseC
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  have hex_pert : ∀ c ∈ Ioo (0 : ℝ) 1, ∃ s₁ s₂, IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂ :=
    fun c hc ↦ ⟨_, _, (asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc).1⟩
  have htri : (caseA ∧ ¬ caseB ∧ ¬ caseC) ∨ (¬ caseA ∧ caseB ∧ ¬ caseC) ∨
      (¬ caseA ∧ ¬ caseB ∧ caseC) := by
    by_cases hex : ∃ L : EReal, Tendsto (fun c ↦ (C_c c : EReal)) (𝓝[<] (1 : ℝ)) (𝓝 L)
    · obtain ⟨L, hL⟩ := hex
      have hnb : ¬ caseB := fun hb ↦ hb ⟨L, hL⟩
      induction L using EReal.rec with
      | bot =>
        have ha : caseA := Or.inr (EReal.tendsto_coe_nhds_bot_iff.mp hL)
        have hnc : ¬ caseC := by
          rintro ⟨κ, hκ⟩
          exact EReal.bot_ne_coe κ (tendsto_nhds_unique hL (EReal.tendsto_coe.mpr hκ))
        exact Or.inl ⟨ha, hnb, hnc⟩
      | coe κ =>
        have hc : caseC := ⟨κ, EReal.tendsto_coe.mp hL⟩
        have hna : ¬ caseA := by
          rintro (htop | hbot)
          · exact EReal.coe_ne_top κ
              (tendsto_nhds_unique hL (EReal.tendsto_coe_nhds_top_iff.mpr htop))
          · exact EReal.coe_ne_bot κ
              (tendsto_nhds_unique hL (EReal.tendsto_coe_nhds_bot_iff.mpr hbot))
        exact Or.inr (Or.inr ⟨hna, hnb, hc⟩)
      | top =>
        have ha : caseA := Or.inl (EReal.tendsto_coe_nhds_top_iff.mp hL)
        have hnc : ¬ caseC := by
          rintro ⟨κ, hκ⟩
          exact EReal.top_ne_coe κ (tendsto_nhds_unique hL (EReal.tendsto_coe.mpr hκ))
        exact Or.inl ⟨ha, hnb, hnc⟩
    · have hna : ¬ caseA := by
        rintro (htop | hbot)
        · exact hex ⟨⊤, EReal.tendsto_coe_nhds_top_iff.mpr htop⟩
        · exact hex ⟨⊥, EReal.tendsto_coe_nhds_bot_iff.mpr hbot⟩
      have hnc : ¬ caseC := fun ⟨κ, hκ⟩ ↦ hex ⟨κ, EReal.tendsto_coe.mpr hκ⟩
      exact Or.inr (Or.inl ⟨hna, hex, hnc⟩)
  have hθ_ne : F₁.θMax ≠ F₂.θMax → caseA := by
    intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ((hL2 F₁ F₂).2.2.2.2.2.2.2 hlt)
    · exact Or.inl ((hL2 F₁ F₂).2.2.2.2.2.2.1 hgt)
  have hcomp_tails : HasComparableUpperTails F₁ F₂ → caseC := by
    intro htail
    have hconv := ((hL2 F₁ F₂).2.2.2.1 htail.1).mpr htail
    exact ⟨matchingShift Q₁ Q₂, ((hL2 F₁ F₂).2.2.2.2.1 hconv).1⟩
  refine ⟨hex_pert, htri, hθ_ne, hcomp_tails, fun σ₁ σ₂ hσ ↦ ?_⟩
  let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
  have hcase_top : Tendsto C_c (𝓝[<] (1 : ℝ)) atTop →
      let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₂
      let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
      IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_exit σ₂_exit ∧
        (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
            unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
        (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
            unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
        (∀ p₁ p₂ : ℝ → ℝ≥0∞,
          IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
            F₂.μ {y | p₂ y = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1) ∧
        strategyPeaceProb G F₁.μ F₂.μ σ₁_exit σ₂_exit = 1 ∧
        Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    intro htop
    obtain ⟨hsel, hbr₁, hbr₂, huniq, hpeace, hq_lim, _⟩ :=
      globalPeace_case_atTop hL2 F₁ F₁ F₂ G hσ htop
    exact ⟨hsel, hbr₁, hbr₂, huniq, hpeace, hq_lim⟩
  have hcase_bot : Tendsto C_c (𝓝[<] (1 : ℝ)) atBot →
      let σ₁_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
      let σ₂_exit := instantExitExtendedStrategy₁ G F₂ F₁
      IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_exit σ₂_exit ∧
        (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
            unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
        (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
            unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
        (∀ p₁ p₂ : ℝ → ℝ≥0∞,
          IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
            F₁.μ {x | p₁ x = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1) ∧
        strategyPeaceProb G F₁.μ F₂.μ σ₁_exit σ₂_exit = 1 ∧
        Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    intro hbot σ₁_exit σ₂_exit
    have htop_swap : Tendsto (perturbedMatchingShift Q₂ Q₁) (𝓝[<] (1 : ℝ)) atTop :=
      (tendsto_perturbedMatchingShift_atBot_iff Q₁ Q₂ id).mp hbot
    have hσ_swap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (σ₂ c) (σ₁ c) :=
      fun c hc ↦ isAsymPerturbedEquilibrium_symm.mp (hσ c hc)
    obtain ⟨hsel_sw, hbr₂, hbr₁, _, _, hq_sw, _⟩ :=
      globalPeace_case_atTop hL2 F₁ F₂ F₁ G hσ_swap htop_swap
    have hsel : IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_exit σ₂_exit :=
      isAsymWildTypeSelectedExtendedProfile_symm.mp hsel_sw
    have huniq : ∀ p₁ p₂ : ℝ → ℝ≥0∞,
        IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
          F₁.μ {x | p₁ x = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1 := by
      intro p₁ p₂ hp
      have hcan : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c
          (asymPerturbedExtendedStrategy₁ G F₁ F₂ c) (asymPerturbedExtendedStrategy₂ G F₁ F₂ c) :=
        fun c hc ↦ (asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc).1
      have ht1 := (hsel.2 _ _ hcan).1
      have ht2 := (hp.2 _ _ hcan).1
      exact measure_eq_one_and_peaceProb_eq_one_of_eqOn_zero_left G F₁ F₂ fun x hx ↦
        tendsto_nhds_unique (ht2 x hx) (ht1 x hx)
    have hpeace_exit : strategyPeaceProb G F₁.μ F₂.μ σ₁_exit σ₂_exit = 1 :=
      (measure_eq_one_and_peaceProb_eq_one_of_eqOn_zero_left G F₁ F₂ fun _ _ ↦ rfl).2
    have hq_lim : Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      refine hq_sw.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      exact perturbedStrategyPeaceProb_symm G F₁.μ F₂.μ c (hσ c hc).1 (hσ c hc).2.1
    exact ⟨hsel, hbr₁, hbr₂, huniq, hpeace_exit, hq_lim⟩
  have hcase_osc : caseB →
      (¬ ∃ p₁ p₂ : ℝ → ℝ≥0∞,
        (∀ x ∈ F₁.interiorInterval, Tendsto (fun c ↦ σ₁ c x) (𝓝[<] (1 : ℝ)) (𝓝 (p₁ x))) ∧
          (∀ y ∈ F₂.interiorInterval,
            Tendsto (fun c ↦ σ₂ c y) (𝓝[<] (1 : ℝ)) (𝓝 (p₂ y)))) ∧
        ¬ ∃ p₁ p₂ : ℝ → ℝ≥0∞, IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ := by
    intro hosc
    have hno_conv := not_convergent_of_oscillating hL2 F₁ F₂ G hσ hosc
    exact ⟨hno_conv, fun ⟨p₁, p₂, hsel⟩ ↦ hno_conv ⟨p₁, p₂, hsel.2 σ₁ σ₂ hσ⟩⟩
  have hcase_int : ∀ κ : ℝ, Tendsto C_c (𝓝[<] (1 : ℝ)) (𝓝 κ) →
      let u₀ := shiftedLowestRank₁ Q₁ Q₂ κ
      let v₀ := shiftedLowestRank₂ Q₁ Q₂ κ
      let b₁ := shiftedExposure₁ Q₁ Q₂ κ
      let b₂ := shiftedExposure₂ Q₁ Q₂ κ
      let σ₁_κ := shiftedExtendedStrategy₁ G F₁ F₂ κ
      let σ₂_κ := shiftedExtendedStrategy₂ G F₁ F₂ κ
      IsAdmissibleShift Q₁ Q₂ κ ∧
        IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_κ σ₂_κ ∧
        (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₂ θ₁ a σ₂_κ ≤
            unperturbedInterimPayoff G F₂ θ₁ (σ₁_κ θ₁) σ₂_κ) ∧
        (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₁ θ₂ a σ₁_κ ≤
            unperturbedInterimPayoff G F₁ θ₂ (σ₂_κ θ₂) σ₁_κ) ∧
        0 < F₁.μ {x | 0 < σ₁_κ x} ∧
        0 < F₂.μ {y | 0 < σ₂_κ y} ∧
        (∀ u ∈ Ioo u₀ 1, ∀ w ∈ Ioo v₀ 1,
          b₁ u = b₂ w ↔ matchingIndex Q₂ w = matchingIndex Q₁ u + κ) ∧
        (∀ p₁ p₂ : ℝ → ℝ≥0∞,
          IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
            0 < F₁.μ {x | 0 < p₁ x} ∧
              0 < F₂.μ {y | 0 < p₂ y} ∧
              strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = shiftedPeaceProb G F₁ F₂ κ) ∧
        Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 (shiftedPeaceProb G F₁ F₂ κ)) := by
    intro κ hκ u₀ v₀ b₁ b₂ σ₁_κ σ₂_κ
    obtain ⟨c_seq₀, hc₀_mem, hc₀_lim, hc₀_lt⟩ := canonical_nhdsLT_one_seq
    have hfin₀ := (hL2 F₁ F₂).1 c_seq₀ κ hc₀_mem hc₀_lim (hκ.comp hc₀_lt)
    have hadm : IsAdmissibleShift Q₁ Q₂ κ := hfin₀.1
    have hadm_symm := isAdmissibleShift_symm hadm
    obtain ⟨_, _, _, hbr₁, hbr₂, _⟩ := hfin₀.2 G
    have hsel : IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_κ σ₂_κ := by
      refine ⟨hex_pert, fun s₁ s₂ hs ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
      · refine tendsto_nhdsLT_one_of_seq fun c_seq hc_mem hc_lim ↦ ?_
        have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
        obtain ⟨hu, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₁ hx
        have hconv := (((hL2 F₁ F₂).1 c_seq κ hc_mem hc_lim (hκ.comp hc_lt)).2 G).2.2.2.2.2
          s₁ s₂ hs
        have hval : σ₁_κ x =
            ENNReal.ofReal (G.invHazardClock (shiftedExposure₁ Q₁ Q₂ κ (F₁.cdfFn x))) := by
          simp [σ₁_κ, shiftedExtendedStrategy₁, toExtendedStrategy, not_lt_of_gt hx.1, hx.2,
            shiftedPhysicalStrategy₁, Q₁, Q₂]
        rw [hval]
        exact tendsto_perturbed_strategy_of_hazardClock_nhds G F₁ F₂ hc_mem hs hx
          (shiftedExposure₁_nonneg F₁ F₂ hadm ⟨hu.1.le, hu.2⟩)
          (hconv.2.1 (F₁.cdfFn x) hu)
      · refine tendsto_nhdsLT_one_of_seq fun c_seq hc_mem hc_lim ↦ ?_
        have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
        obtain ⟨hw, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₂ hy
        have hconv := (((hL2 F₁ F₂).1 c_seq κ hc_mem hc_lim (hκ.comp hc_lt)).2 G).2.2.2.2.2
          s₁ s₂ hs
        have hswap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (s₂ c) (s₁ c) :=
          fun c hc ↦ isAsymPerturbedEquilibrium_symm.mp (hs c hc)
        have hval : σ₂_κ y =
            ENNReal.ofReal (G.invHazardClock (shiftedExposure₂ Q₁ Q₂ κ (F₂.cdfFn y))) := by
          simp [σ₂_κ, shiftedExtendedStrategy₂, toExtendedStrategy, not_lt_of_gt hy.1, hy.2,
            shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁, shiftedExposure₂, Q₁, Q₂]
        rw [hval]
        exact tendsto_perturbed_strategy_of_hazardClock_nhds G F₂ F₁ hc_mem hswap hy
          (shiftedExposure₁_nonneg F₂ F₁ hadm_symm ⟨hw.1.le, hw.2⟩)
          (hconv.2.2.1 (F₂.cdfFn y) hw)
    have hpos₁ : 0 < F₁.μ {x | 0 < σ₁_κ x} :=
      pos_measure_shiftedExtendedStrategy₁ G F₁ F₂ hadm
    have hpos₂ : 0 < F₂.μ {y | 0 < σ₂_κ y} :=
      pos_measure_shiftedExtendedStrategy₁ G F₂ F₁ hadm_symm
    have hmatch_iff : ∀ u ∈ Ioo u₀ 1, ∀ w ∈ Ioo v₀ 1,
        b₁ u = b₂ w ↔ matchingIndex Q₂ w = matchingIndex Q₁ u + κ := by
      intro u hu w hw
      have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := shiftedLowestRank₁_mem_Ico F₂ F₁ hadm_symm
      obtain ⟨hv_mem, hv_idx⟩ := shiftedRankMatch_mem_and_index_eq F₁ F₂ hadm hu
      have hb_eq : b₁ u = b₂ (shiftedRankMatch Q₁ Q₂ κ u) := by
        have hm := ((admissibleShift_isRankMatchedPair F₁ F₂ hadm).match_exposure_and_deriv u hu).1
        have hu_gt : shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn κ < u := hu.1
        simpa [b₁, b₂, Q₁, Q₂, clampedRankMatch, not_le_of_gt hu_gt, not_le_of_gt hu.2] using hm
      have hb₂_inj := (strictMonoOn_shiftedExposure₁ F₂ F₁ hadm_symm).injOn
        ⟨hv_mem.1.le, hv_mem.2⟩ ⟨hw.1.le, hw.2⟩
      have hidx_inj := (strictMonoOn_matchingIndex F₂).injOn
        ⟨lt_of_le_of_lt hv₀.1 hv_mem.1, hv_mem.2⟩ ⟨lt_of_le_of_lt hv₀.1 hw.1, hw.2⟩
      rw [hb_eq]
      exact ⟨fun h ↦ by rw [← hb₂_inj h, hv_idx],
        fun h ↦ congrArg b₂ (hidx_inj (hv_idx.trans h.symm))⟩
    have huniq_κ : ∀ p₁ p₂ : ℝ → ℝ≥0∞,
        IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
          0 < F₁.μ {x | 0 < p₁ x} ∧
            0 < F₂.μ {y | 0 < p₂ y} ∧
            strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = shiftedPeaceProb G F₁ F₂ κ := by
      intro p₁ p₂ hp
      have hp₁_eq : ∀ x ∈ F₁.interiorInterval, p₁ x = σ₁_κ x := fun x hx ↦
        tendsto_nhds_unique ((hp.2 σ₁ σ₂ hσ).1 x hx) ((hsel.2 σ₁ σ₂ hσ).1 x hx)
      have hp₂_eq : ∀ y ∈ F₂.interiorInterval, p₂ y = σ₂_κ y := fun y hy ↦
        tendsto_nhds_unique ((hp.2 σ₁ σ₂ hσ).2 y hy) ((hsel.2 σ₁ σ₂ hσ).2 y hy)
      have hpos_p₁ : 0 < F₁.μ {x | 0 < p₁ x} :=
        lt_of_lt_of_le hpos₁ (measure_le_of_eqOn_interior F₁ fun x hx h0 ↦ by
          change 0 < p₁ x
          rw [hp₁_eq x hx]
          exact h0)
      have hpos_p₂ : 0 < F₂.μ {y | 0 < p₂ y} :=
        lt_of_lt_of_le hpos₂ (measure_le_of_eqOn_interior F₂ fun y hy h0 ↦ by
          change 0 < p₂ y
          rw [hp₂_eq y hy]
          exact h0)
      exact ⟨hpos_p₁, hpos_p₂, strategyPeaceProb_eq_of_eqOn_interior G F₁ F₂ hp₁_eq hp₂_eq⟩
    have hq_lim : Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 (shiftedPeaceProb G F₁ F₂ κ)) := by
      refine tendsto_nhdsLT_one_of_seq fun c_seq hc_mem hc_lim ↦ ?_
      have hc_lt : Tendsto c_seq atTop (𝓝[<] (1 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
      exact ((((hL2 F₁ F₂).1 c_seq κ hc_mem hc_lim (hκ.comp hc_lt)).2 G).2.2.2.2.2
        σ₁ σ₂ hσ).2.2.2
    exact ⟨hadm, hsel, hbr₁, hbr₂, hpos₁, hpos₂, hmatch_iff, huniq_κ, hq_lim⟩
  exact ⟨hcase_top, hcase_bot, hcase_osc, hcase_int⟩

/-- **Theorem 2 (core `IsNontrivialComparison` form)** (`\ref{thm:global-peace}`, Unequal
improvements from a common baseline; `main.tex`, Section 2.3, proved in Appendix C), parameterized
by Lemma OA.5 (`lemmaLimitMatchingCoreSpec`). -/
theorem thmGlobalPeace_core_of_limitMatching (hL2 : lemmaLimitMatchingCoreSpec) :
    ∀ (F₀ F₁ F₂ : RegularValueDist) (G : EscalationTech),
      HasConvexBaselineExposure F₀ →
        IsMeanPreservingSpread F₀.μ F₁.μ →
        IsMeanPreservingSpread F₀.μ F₂.μ →
        (∀ c ∈ Ioo (0 : ℝ) 1, ∃ s₁ s₂, IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂) ∧
          ∀ (σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞),
            (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c)) →
            let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
            peaceProb G F₀ ≤ Filter.liminf q_c (𝓝[<] (1 : ℝ)) ∧
              ((peaceProb G F₀ : EReal) ≤
                Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ))) ∧
              ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
                peaceProb G F₀ < Filter.liminf q_c (𝓝[<] (1 : ℝ)) ∧
                  (peaceProb G F₀ : EReal) <
                    Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ))) ∧
              (∀ p₁ p₂ : ℝ → ℝ≥0∞,
                IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
                let q_sel := strategyPeaceProb G F₁.μ F₂.μ p₁ p₂
                Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 q_sel) ∧
                  peaceProb G F₀ ≤ q_sel ∧
                  ((IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
                    peaceProb G F₀ < q_sel)) := by
  intro F₀ F₁ F₂ G hshape hmps₁ hmps₂
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  obtain ⟨hex_pert, htri, _, _, hcases⟩ :=
    propUpperTailSelection_of_limitMatching hL2 F₁ F₂ G
  refine ⟨hex_pert, fun σ₁ σ₂ hσ ↦ ?_⟩
  let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
  obtain ⟨hcl, hereal⟩ := liminf_nhdsLT_one_cluster_and_ereal
    (q_c := q_c) (fun c hc ↦ perturbedStrategyPeaceProb_mem_Icc G F₁.μ F₂.μ hc (σ₁ c) (σ₂ c))
  have hdich := mapClusterPt_peaceProb_dichotomy hL2 F₁ F₂ G hσ hcl
  have hliminf_le : peaceProb G F₀ ≤ Filter.liminf q_c (𝓝[<] (1 : ℝ)) := by
    rcases hdich with h1 | ⟨k, hadm, hqk⟩
    · rw [h1]; exact (peaceProb_lt_one G F₀).le
    · rw [hqk]
      exact (peaceProb_le_and_lt_shiftedPeaceProb G F₀ F₁ F₂ hshape hmps₁ hmps₂ hadm).1
  have hliminf_lt : (IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) →
      peaceProb G F₀ < Filter.liminf q_c (𝓝[<] (1 : ℝ)) ∧
        (peaceProb G F₀ : EReal) <
          Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ)) := by
    intro hnt
    have hlt_r : peaceProb G F₀ < Filter.liminf q_c (𝓝[<] (1 : ℝ)) := by
      rcases hdich with h1 | ⟨k, hadm, hqk⟩
      · rw [h1]; exact peaceProb_lt_one G F₀
      · rw [hqk]
        exact (peaceProb_le_and_lt_shiftedPeaceProb G F₀ F₁ F₂ hshape hmps₁ hmps₂ hadm).2 hnt
    exact ⟨hlt_r, hereal ▸ EReal.coe_lt_coe_iff.mpr hlt_r⟩
  obtain ⟨h_top, h_bot, h_osc, h_int⟩ := hcases σ₁ σ₂ hσ
  have hlt1 : peaceProb G F₀ < 1 := peaceProb_lt_one G F₀
  refine ⟨hliminf_le, hereal ▸ EReal.coe_le_coe_iff.mpr hliminf_le, hliminf_lt,
    fun p₁ p₂ hp ↦ ?_⟩
  rcases htri with ⟨ha, _, _⟩ | ⟨_, hb, _⟩ | ⟨_, _, ⟨κ, hκ⟩⟩
  · rcases ha with htop | hbot
    · obtain ⟨_, _, _, huniq, _, hqlim⟩ := h_top htop
      have hq_one : strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1 := (huniq p₁ p₂ hp).2
      exact ⟨hq_one.symm ▸ hqlim, hq_one.symm ▸ hlt1.le, fun _ ↦ hq_one.symm ▸ hlt1⟩
    · obtain ⟨_, _, _, huniq, _, hqlim⟩ := h_bot hbot
      have hq_one : strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1 := (huniq p₁ p₂ hp).2
      exact ⟨hq_one.symm ▸ hqlim, hq_one.symm ▸ hlt1.le, fun _ ↦ hq_one.symm ▸ hlt1⟩
  · exact ((h_osc hb).2 ⟨p₁, p₂, hp⟩).elim
  · obtain ⟨hadm, _, _, _, _, _, _, huniq_κ, hqlim⟩ := h_int κ hκ
    obtain ⟨hle_κ, hlt_κ⟩ :=
      peaceProb_le_and_lt_shiftedPeaceProb G F₀ F₁ F₂ hshape hmps₁ hmps₂ hadm
    have hq_eq : strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = shiftedPeaceProb G F₁ F₂ κ :=
      (huniq_κ p₁ p₂ hp).2.2
    exact ⟨hq_eq.symm ▸ hqlim, hq_eq.symm ▸ hle_κ, fun hnt ↦ hq_eq.symm ▸ hlt_κ hnt⟩

end

end Escalation
