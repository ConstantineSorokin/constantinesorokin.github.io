/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Extended Expectations and Convex Order

Imported from the `econcs-lean` library (`Persuading the Persuaded`, adapted from
`nikhgarg/AppliedModelingLib`, Apache-2.0). Provides `upperExpectation` in `EReal` and the
unrestricted one-dimensional `ConvexOrder` relation `μ ≤_cx ν`.
-/

namespace Escalation

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Extended expected value of `reward : α → ℝ` under `μ` in `EReal`, assigning `⊤` whenever the
positive part has infinite lower integral (including the indeterminate `∞ - ∞` case). -/
def upperExpectation {α : Type*} [MeasurableSpace α] (reward : α → ℝ) (μ : Measure α) : EReal :=
  if ∫⁻ x, ENNReal.ofReal (reward x) ∂μ = ∞ then ⊤
  else (↑(∫⁻ x, ENNReal.ofReal (reward x) ∂μ) : EReal) -
    ↑(∫⁻ x, ENNReal.ofReal (-reward x) ∂μ)

/-- An infinite positive reward part gives infinite upper expectation. -/
theorem upperExpectation_eq_top_of_lintegral_ofReal_eq_top
    {α : Type*} [MeasurableSpace α] (reward : α → ℝ) (μ : Measure α)
    (hpositive : ∫⁻ x, ENNReal.ofReal (reward x) ∂μ = ∞) :
    upperExpectation reward μ = ⊤ := by
  simp [upperExpectation, hpositive]

/-- When the positive reward part is finite, upper expectation is the extended-real difference of
the positive and negative lower integrals. -/
theorem upperExpectation_eq_lintegral_sub
    {α : Type*} [MeasurableSpace α] (reward : α → ℝ) (μ : Measure α)
    (hpositive : ∫⁻ x, ENNReal.ofReal (reward x) ∂μ ≠ ∞) :
    upperExpectation reward μ =
      (↑(∫⁻ x, ENNReal.ofReal (reward x) ∂μ) : EReal) -
        ↑(∫⁻ x, ENNReal.ofReal (-reward x) ∂μ) := by
  simp [upperExpectation, hpositive]

/-- On ordinary integrable rewards, `upperExpectation` equals the Bochner integral coerced to
`EReal`. -/
theorem upperExpectation_eq_coe_integral_of_integrable
    {α : Type*} [MeasurableSpace α] (reward : α → ℝ) (μ : Measure α)
    (hintegrable : Integrable reward μ) :
    upperExpectation reward μ = ((∫ x, reward x ∂μ : ℝ) : EReal) := by
  have hpositive : (∫⁻ x, ENNReal.ofReal (reward x) ∂μ) ≠ ∞ :=
    hintegrable.lintegral_lt_top.ne
  have hnegative : (∫⁻ x, ENNReal.ofReal (-reward x) ∂μ) ≠ ∞ :=
    hintegrable.neg.lintegral_lt_top.ne
  rw [upperExpectation_eq_lintegral_sub reward μ hpositive]
  rw [← EReal.coe_ennreal_toReal hpositive,
    ← EReal.coe_ennreal_toReal hnegative, ← EReal.coe_sub]
  rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hintegrable]

/-- At a Dirac law, upper expectation recovers the realized reward exactly. -/
theorem upperExpectation_dirac
    {α : Type*} [MeasurableSpace α] (reward : α → ℝ)
    (hreward : Measurable reward) (point : α) :
    upperExpectation reward (Measure.dirac point) = (reward point : EReal) := by
  unfold upperExpectation
  have hpositive : (∫⁻ x, ENNReal.ofReal (reward x) ∂Measure.dirac point) =
      ENNReal.ofReal (reward point) := by
    simpa only [Function.comp_apply] using
      (lintegral_dirac' point (ENNReal.measurable_ofReal.comp hreward))
  have hnegative : (∫⁻ x, ENNReal.ofReal (-reward x) ∂Measure.dirac point) =
      ENNReal.ofReal (-reward point) := by
    simpa only [Function.comp_apply, Pi.neg_apply] using
      (lintegral_dirac' point (ENNReal.measurable_ofReal.comp hreward.neg))
  rw [hpositive, hnegative]
  simp only [ENNReal.ofReal_ne_top, ↓reduceIte, EReal.coe_ennreal_ofReal]
  rw [← EReal.coe_sub]
  exact congrArg (fun value : ℝ ↦ (value : EReal))
    (max_zero_sub_max_neg_zero_eq_self (reward point))

/-- Convex order `τ ≤_cx τ'` (`main.tex`, Section 2.1): `∫ φ dτ ≤ ∫ φ dτ'` in `EReal` for every
convex function `φ : ℝ → ℝ`. -/
def ConvexOrder (τ τ' : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → upperExpectation φ τ ≤ upperExpectation φ τ'

/-- Convex order is reflexive. -/
theorem ConvexOrder.refl (μ : Measure ℝ) : ConvexOrder μ μ :=
  fun _ _ ↦ le_rfl

/-- Convex order is transitive. -/
theorem ConvexOrder.trans {μ₁ μ₂ μ₃ : Measure ℝ}
    (h₁₂ : ConvexOrder μ₁ μ₂) (h₂₃ : ConvexOrder μ₂ μ₃) : ConvexOrder μ₁ μ₃ :=
  fun φ hφ ↦ (h₁₂ φ hφ).trans (h₂₃ φ hφ)

end

end Escalation
