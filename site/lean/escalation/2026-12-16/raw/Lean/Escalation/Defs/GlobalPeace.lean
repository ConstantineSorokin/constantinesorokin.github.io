/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs.AsymmetricEquilibrium
import Escalation.Defs.StochasticComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Baseline Exposure Convexity and Sufficient Parametric Families

Formalizes Section 2.3 (`Assumption \ref{ass:shape}` in `main.tex`) and Online Appendix OC
(`Proposition \ref{prop:sufficient}` in `online.tex`) of *Informational Effects in Conflict
Escalation*:

* `HasConvexBaselineExposure` — Assumption `\ref{ass:shape}`: the generalized failure rate
  $x \lambda_{F_0}(x)$ is nondecreasing on $(\underline\theta_0, \bar\theta_0)$ (equivalently, the
  symmetric baseline planned-exposure function $\beta_{F_0}$ is convex on
  $(\underline\theta_0, \bar\theta_0)$).
* `IsLogConcaveDensity` — Log-concavity of the density $f_0$ on
  $(\underline\theta_0, \bar\theta_0)$.
* Parametric distribution predicates (`IsBetaDist`, `IsUniformDist`, `IsExponentialDist`,
  `IsGammaDist`, `IsWeibullDist`, `IsLognormalDist`, `IsParetoDist`) for
  `Proposition \ref{prop:sufficient}`.
-/

namespace Escalation

noncomputable section

open MeasureTheory Set
open scoped ENNReal

/-- **Assumption 2 (`\ref{ass:shape}`, Convex baseline planned exposure, `main.tex`,
Section 2.3).**
On $(\underline\theta_0, \bar\theta_0)$, the generalized failure rate $x \lambda_{F_0}(x)$ is
nondecreasing (shown in `propSufficientShapeConditionsSpec` to be equivalent to convexity of
`plannedExposure F₀` on $(\underline\theta_0, \bar\theta_0)$). -/
def HasConvexBaselineExposure (F : RegularValueDist) : Prop :=
  MonotoneOn (fun x ↦ x * F.hazardRate x) F.interiorInterval

/-- **Log-concave interior density (`online.tex`, Online Appendix OC, Proposition OC.1):**
$x \mapsto \log f_0(x)$ is concave on $(\underline\theta_0, \bar\theta_0)$. -/
def IsLogConcaveDensity (F : RegularValueDist) : Prop :=
  ConcaveOn ℝ F.interiorInterval (fun x ↦ Real.log (F.f x))

/-- `F` is a $\mathrm{Beta}(a, b)$ distribution rescaled to $[0, \bar\theta_0]$
($a, b > 0$, $0 < \bar\theta_0 < \infty$; `online.tex`, Online Appendix OC, Proposition OC.1). -/
def IsBetaDist (F : RegularValueDist) (a b θMax : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < θMax ∧ F.θMin = 0 ∧ F.θMax = ENNReal.ofReal θMax ∧
    ∃ c > 0, ∀ x ∈ Ioo 0 θMax, F.f x = c * x ^ (a - 1) * (θMax - x) ^ (b - 1)

/-- `F` is the uniform distribution on $[\underline\theta_0, \bar\theta_0]$
($0 \le \underline\theta_0 < \bar\theta_0 < \infty$; `online.tex`, Online Appendix OC,
Proposition OC.1). -/
def IsUniformDist (F : RegularValueDist) (θMin θMax : ℝ) : Prop :=
  0 ≤ θMin ∧ θMin < θMax ∧ F.θMin = θMin ∧ F.θMax = ENNReal.ofReal θMax ∧
    ∃ c > 0, ∀ x ∈ Ioo θMin θMax, F.f x = c

/-- `F` is an exponential distribution with rate $r > 0$ on $[0, \infty)$ (`online.tex`, Online
Appendix OC, Proposition OC.1). -/
def IsExponentialDist (F : RegularValueDist) (r : ℝ) : Prop :=
  0 < r ∧ F.θMin = 0 ∧ F.θMax = ⊤ ∧ ∀ x > 0, F.f x = r * Real.exp (-r * x)

/-- `F` is a $\mathrm{Gamma}(a, \theta)$ distribution on $[0, \infty)$ with shape $a > 0$ and
scale $\theta > 0$ (`online.tex`, Online Appendix OC, Proposition OC.1). -/
def IsGammaDist (F : RegularValueDist) (a θ : ℝ) : Prop :=
  0 < a ∧ 0 < θ ∧ F.θMin = 0 ∧ F.θMax = ⊤ ∧
    ∃ c > 0, ∀ x > 0, F.f x = c * x ^ (a - 1) * Real.exp (-x / θ)

/-- `F` is a $\mathrm{Weibull}(k, s)$ distribution on $[0, \infty)$ with shape $k > 0$ and scale
$s > 0$ (`online.tex`, Online Appendix OC, Proposition OC.1). -/
def IsWeibullDist (F : RegularValueDist) (k s : ℝ) : Prop :=
  0 < k ∧ 0 < s ∧ F.θMin = 0 ∧ F.θMax = ⊤ ∧
    ∀ x > 0, F.f x = (k / s) * (x / s) ^ (k - 1) * Real.exp (-((x / s) ^ k))

/-- `F` is a $\mathrm{Lognormal}(m, \sigma)$ distribution on $[0, \infty)$ with $\sigma > 0$
(`online.tex`, Online Appendix OC, Proposition OC.1). -/
def IsLognormalDist (F : RegularValueDist) (m σ : ℝ) : Prop :=
  0 < σ ∧ F.θMin = 0 ∧ F.θMax = ⊤ ∧
    ∃ c > 0, ∀ x > 0, F.f x = (c / x) * Real.exp (-((Real.log x - m) ^ 2 / (2 * σ ^ 2)))

/-- `F` is a $\mathrm{Pareto}(\alpha, \underline\theta_0)$ distribution on
$[\underline\theta_0, \infty)$ with tail index $\alpha > 1$ (finite mean) and lower bound
$\underline\theta_0 > 0$ (`online.tex`, Online Appendix OC, Proposition OC.1). -/
def IsParetoDist (F : RegularValueDist) (α θMin : ℝ) : Prop :=
  1 < α ∧ 0 < θMin ∧ F.θMin = θMin ∧ F.θMax = ⊤ ∧
    ∀ x > θMin, F.f x = α * θMin ^ α * x ^ (-α - 1)

end

end Escalation
