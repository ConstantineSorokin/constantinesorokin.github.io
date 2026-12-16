/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs.AsymmetricEquilibrium
import Escalation.Defs.StochasticComparison
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Local One-Sided Perturbations and Blackwell Signal Garbling

Formalizes the primitives for Theorem 3 (`main.tex`, Section 2.3 & Appendix D) and Online Appendix
OD (`online.tex`):

* `IsLocalOnesidedDirection` — **Assumption 3** (`\ref{ass:onesided-regularity}`, `main.tex`,
  Section 2.3): $\delta$ is continuous on $(\underline\theta, \bar\theta)$ and satisfies
  $|\delta(x)| \le K f(x)$ on $(\underline\theta, \bar\theta)$ for some $0 \le K < \infty$.
  The paper also requires $\int_{\underline\theta}^{\bar\theta}\delta = 0$. This definition
  omits it because the paper-facing specifications using it also require that
  `perturbedDensityMeasure F δ η` is a probability measure for small $\eta > 0$, which implies
  the zero-integral condition under the relative bound (Online Appendix OF).
* `perturbedDensityMeasure` — Measure on $\mathbb R$ supported on $(\underline\theta, \bar\theta)$
  with perturbed density $f_\eta = f + \eta \delta$ (`main.tex`, Section 2.3).
* `directionCdfShift` — Cumulative density perturbation
  $D(x) = \int_{\underline\theta}^x \delta(z)\,dz$ (`main.tex`, Appendix D; `online.tex`, Online
  Appendix OD).
* `InducesPosteriorValueDist` — A private-signal Markov kernel $\kappa : \mathbb R \rightsquigarrow
  \mathbb R$ on a prior benefit distribution $\mu_{\mathrm{prior}}$ induces posterior-value
  distribution $F$ via conditional expectation $\theta_1 = \mathbb E[\widetilde\theta_1 \mid s_1]$
  (`main.tex`, Sections 2.1 & 2.3).
* `IsBlackwellMoreInformative` — Signal kernel $\kappa_{\mathrm{more}}$ is more informative than
  $\kappa_{\mathrm{less}}$ in Blackwell's sense ($\kappa_{\mathrm{less}} = \gamma \circ_k
  \kappa_{\mathrm{more}}$ $\mu_{\mathrm{prior}}$-a.e. for some Markov garbling kernel $\gamma$;
  `main.tex`, Section 2.3).
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-- **Assumption 3 (`\ref{ass:onesided-regularity}`, Regularity for the local one-sided comparison,
`main.tex`, Section 2.3).**
Given $F$ satisfying Assumption 1(a) (`F : RegularValueDist`), the perturbation direction $\delta$
is continuous on $(\underline\theta, \bar\theta)$ and satisfies $|\delta(x)| \le K f(x)$ for all
$x \in (\underline\theta, \bar\theta)$ and some constant $0 \le K < \infty$.
The paper also requires $\int_{\underline\theta}^{\bar\theta}\delta = 0$. This definition omits
it because the paper-facing specifications also require that `perturbedDensityMeasure F δ η` is a
probability measure for small $\eta > 0$. For $\eta K < 1$, the relative bound makes
$f + \eta\delta$ nonnegative, so unit mass gives $\eta\int\delta = 0$ (Online Appendix OF). -/
def IsLocalOnesidedDirection (F : RegularValueDist) (δ : ℝ → ℝ) : Prop :=
  ContinuousOn δ F.interiorInterval ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x

/-- Borel measure on $\mathbb R$ obtained by replacing $F$'s density $f$ on
$(\underline\theta, \bar\theta)$ with $f_\eta(x) = f(x) + \eta\,\delta(x)$ (`main.tex`,
Section 2.3). -/
def perturbedDensityMeasure (F : RegularValueDist) (δ : ℝ → ℝ) (η : ℝ) : Measure ℝ :=
  (volume.restrict F.interiorInterval).withDensity
    (fun x ↦ ENNReal.ofReal (F.f x + η * δ x))

/-- Cumulative density shift $D(x) = \int_{\underline\theta}^x \delta(z)\,dz$ (`main.tex`,
Appendix D; `online.tex`, Online Appendix OD). -/
def directionCdfShift (F : RegularValueDist) (δ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in F.θMin..x, δ z

/-- A Markov signal kernel $\kappa : \mathbb R \rightsquigarrow \mathbb R$ on a prior benefit
distribution $\mu_{\mathrm{prior}}$ **induces posterior-value distribution** $F$ (`main.tex`,
Section 2.1) if there is a Borel-measurable posterior-expectation map $m : \mathbb R \to \mathbb R$
satisfying the defining conditional-expectation identity $m(s) = \mathbb E[\widetilde\theta \mid s]$
under the joint law $\mu_{\mathrm{prior}} \otimes_m \kappa$ and pushing the marginal signal law
$\kappa \circ_m \mu_{\mathrm{prior}}$ forward to $F.\mu$. -/
def InducesPosteriorValueDist (μ_prior : Measure ℝ) (κ : Kernel ℝ ℝ) (F : RegularValueDist) :
    Prop :=
  IsMarkovKernel κ ∧
    ∃ m : ℝ → ℝ, Measurable m ∧
      Integrable (fun p : ℝ × ℝ ↦ p.1) (μ_prior ⊗ₘ κ) ∧
      Integrable (fun p : ℝ × ℝ ↦ m p.2) (μ_prior ⊗ₘ κ) ∧
      (∀ B : Set ℝ, MeasurableSet B →
        ∫ p in Prod.snd ⁻¹' B, p.1 ∂(μ_prior ⊗ₘ κ) =
          ∫ p in Prod.snd ⁻¹' B, m p.2 ∂(μ_prior ⊗ₘ κ)) ∧
      (κ ∘ₘ μ_prior).map m = F.μ

/-- Signal experiment $\kappa_{\mathrm{more}}$ is **more informative in Blackwell's sense** than
$\kappa_{\mathrm{less}}$ relative to prior $\mu_{\mathrm{prior}}$ (`main.tex`, Section 2.3) if
$\kappa_{\mathrm{less}}$ can be obtained by post-processing $\kappa_{\mathrm{more}}$ through a
state-independent Markov garbling kernel $\gamma : \mathbb R \rightsquigarrow \mathbb R$. -/
def IsBlackwellMoreInformative (μ_prior : Measure ℝ) (κ_more κ_less : Kernel ℝ ℝ) : Prop :=
  IsMarkovKernel κ_more ∧ IsMarkovKernel κ_less ∧
    ∃ γ : Kernel ℝ ℝ, IsMarkovKernel γ ∧ ∀ᵐ θ ∂μ_prior, κ_less θ = (γ ∘ₖ κ_more) θ

end

end Escalation
