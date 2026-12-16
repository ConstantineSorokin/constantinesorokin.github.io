/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs.Examples

/-!
# Concrete Model Instances & Non-Vacuity Witnesses

Re-exports the concrete distributions and escalation technology from `Escalation.Defs.Examples`
(`uniformZeroOne`, `quadraticZeroOne`, `uniformTwoThree`, `expOneTech`) and records that the
standing Assumption 1(a)–(b) structures are inhabited (`assumptions_nonempty`).
-/

namespace Escalation

/-- Non-vacuity witness: both `RegularValueDist` and `EscalationTech` are inhabited. -/
theorem assumptions_nonempty : Nonempty RegularValueDist ∧ Nonempty EscalationTech :=
  ⟨⟨uniformZeroOne⟩, ⟨expOneTech⟩⟩

end Escalation
