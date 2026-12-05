/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs.SymmetricEquilibrium
import Escalation.ExtendedExpectation

/-!
# Stochastic Dominance and Information Accuracy Comparisons

Formalizes the distributional comparisons in Sections 2.1, 2.3, and 4.2 (`main.tex`,
`\ref{sec:environment}`, `\ref{sec:results}`, `\ref{sec:stakes}`):

* `IsNontrivialComparison` — The two quantile functions differ on a set of positive Lebesgue
  measure in $(0, 1)$ (shown in `nontrivialComparisonIffNeSpec` to be equivalent to $\mu_0 \ne
  \mu_1$).
* `FOSD` — First-order stochastic dominance: $F^1$ dominates $F^0$ iff its quantile function is
  weakly higher at every rank $u \in (0, 1)$ (`main.tex`, Sections 2.1 & 4.2).
* `IsMeanPreservingSpread` — $F^1$ is a mean-preserving spread of $F^0$ ($\theta^0 \le_{\mathrm{cx}}
  \theta^1$), defined via `Escalation.ConvexOrder` (`upperExpectation φ F⁰ ≤ upperExpectation φ F¹`
  for all convex $\varphi : \mathbb R \to \mathbb R$, `main.tex`, Sections 2.1 & 2.3).
-/

namespace Escalation

noncomputable section

open MeasureTheory Set

/-- **Nontrivial distributional comparison (`main.tex`, Section 2.3):** the two quantile functions
on $(0, 1)$ differ on a set of strictly positive Lebesgue measure (equivalent to $\mu_0 \ne \mu_1$
for probability measures by `nontrivialComparisonIffNeSpec`). -/
def IsNontrivialComparison (μ₀ μ₁ : Measure ℝ) : Prop :=
  0 < volume {u ∈ Ioo (0 : ℝ) 1 | quantile μ₀ u ≠ quantile μ₁ u}

/-- **First-order stochastic dominance (`main.tex`, Sections 2.1 & 4.2):** `FOSD μ₀ μ₁` means
$\mu_1$ first-order stochastically dominates $\mu_0$, i.e., $\nu_0(u) \le \nu_1(u)$ at every
quantile rank $u \in (0, 1)$ (and across $[0, 1]$ when supports are bounded). -/
def FOSD (μ₀ μ₁ : Measure ℝ) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, quantile μ₀ u ≤ quantile μ₁ u

/-- **Mean-preserving spread / convex order (`main.tex`, Sections 2.1 & 2.3):**
`IsMeanPreservingSpread μ₀ μ₁` means $\mu_1$ is a mean-preserving spread of $\mu_0$
($\mu_0 \le_{\mathrm{cx}} \mu_1$), i.e., $\mathbb E[\varphi(\theta^0)] \le \mathbb
E[\varphi(\theta^1)]$ in `EReal` for every convex function $\varphi : \mathbb R \to \mathbb R$. -/
abbrev IsMeanPreservingSpread (μ₀ μ₁ : Measure ℝ) : Prop :=
  ConvexOrder μ₀ μ₁

end

end Escalation
