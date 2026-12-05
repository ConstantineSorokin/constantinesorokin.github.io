/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Informational Effects in Conflict Escalation — Lean 4 Smoke Check

Smoke-test module verifying Lean 4 (`v4.33.1`) and Mathlib4 calculus / measure-theory imports.
-/

namespace Escalation

open MeasureTheory ProbabilityTheory

/-- Smoke check: every probability measure on `ℝ` is a finite measure. -/
theorem smoke_prob_is_finite (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsFiniteMeasure μ :=
  inferInstance

end Escalation
