# Lean 4 Validation Report — *Informational Effects in Conflict Escalation*

**Manuscript:** *Informational Effects in Conflict Escalation* (`current version/main.tex` and `current version/online.tex`, Constantine Sorokin & Eyal Winter; December 5, 2026)  
**Lean Package:** `current version/Lean/` (root module `Escalation`)  
**Documentation synchronization (5 December 2026, manuscript version 2-9):** Source locations, exclusions, and explanatory notes below have been updated without changing executable Lean code. The build, axiom, proof-completeness, and source-size results in Sections 1–2 record the prior validation; this documentation pass did not rerun those checks or establish a new semantic-audit status.

**Release build (5 December 2026):** After the documentation synchronization, `lake build` completed successfully (3186 jobs). The root module printed all 29 certified endpoints and `assumptions_nonempty`; each reported only `propext`, `Classical.choice`, and `Quot.sound`. Executable Lean code is unchanged by this release. This build check is not a new semantic audit.

**Scope Certified (29 Exported Specifications Covering Main Text, Appendices A–E, and Online Appendices OA, OC, OD, OE):**
- **Section 2 (`main.tex`, `\ref{sec:model}`):** Assumption 1 (`\ref{ass:regularity}`, `0 ≤ θMin < θMax ≤ ∞` with finite mean; `0 < tMax ≤ ∞`), definitional bridges `symmetricPeaceIsLimitSpec` ($q_G[F] = \lim_{c\uparrow 1} q_c[F, F]$ across all perturbed equilibrium families of $(F, F)$) and `nontrivialComparisonIffNeSpec` ($\mu_0 \ne \mu_1 \iff \text{quantile difference on positive measure}$ for all Borel probability measures on $\mathbb R$), **Theorem 1** (`\ref{thm:info}`, aliases `\ref{mps}`, `\ref{welfare}`), Assumption 2 (`\ref{ass:shape}`) & **Theorem 2** (`\ref{thm:global-peace}`), and Assumption 3 (`\ref{ass:onesided-regularity}`) & **Theorem 3** (`\ref{onesided}`).
- **Section 3 (`main.tex`, `\ref{sec:mechanisms}`):** **Proposition 1** (`\ref{prop:equilibrium}`, type-coordinate perturbed equilibrium characterization under the canonical lowest-type-zero convention, symmetric equilibrium class equivalence, and symmetric wild-type selection) and **Observation 1** (`\ref{indie}`).
- **Section 4 (`main.tex`, `\ref{sec:implications}`):** **Proposition 2** (`\ref{prop:asym-welfare}`), **Proposition 3** (`\ref{FOD}`, alias `\ref{fod-welfare}`, exported via `propHigherStakesLowerPeaceSpec`, named `[0, 1]` example `propHigherStakesExampleSpec`, combined `propHigherStakesSpec`, and existential corollary `propHigherStakesCanLowerWelfareSpec`), and **Corollary 1** (`\ref{cor:noinfo}`, equal-means `corAnyInfoBeatsNoneEqualMeansSpec`).
- **Appendices A & B (`main.tex`, `\ref{app:equilibrium}`, `\ref{app:symmetric}`):** **Lemma 1** (`\ref{wild-type-uniqueness}`, rank-coordinate perturbed equilibrium uniqueness and matching), **Lemma 2** (`\ref{FOC}`, selected symmetric equilibrium including continuity, `StrictMonoOn`, `SurjOn` onto $[0, \bar T)$, $\tau(x) \uparrow \bar T$, interior FOC, and global interim optimality), **Lemma 3** (`\ref{limit-matching}`, sequential rank-matching, exposure, and interior physical-strategy convergence across all `IsAsymPerturbedEquilibrium` families, plus both $C_{c_n} \to +\infty$ and $C_{c_n} \to -\infty$), **Lemma 4** (`\ref{disaster-formula}`), and **Lemma 5** (`\ref{lem:integrated-quantile}`, with $\Phi$ typed on $[0, \infty)$).
- **Online Appendices OA, OC, OD, & OE (`online.tex`, `\ref{app:oa}`, `\ref{app:baseline}`, `\ref{app:exposure}`, `\ref{app:oe}`):** **Lemma OA.2** (`\ref{lem:tail-criterion}`, standalone `lemmaComparableTailsSpec`), **Proposition OA.3** (`\ref{prop:selection}`, alias `\ref{cor:tail-classification}`), **Remark OA.4** (`\ref{rem:finite-c}`), **Proposition OC.1** (`\ref{prop:sufficient}`), **Inequality `(OD.1)`** (`\eqref{mps-dcx}`, with $\Phi$ on $[0, \infty)$), **Proposition OD.1** (`\ref{cor:asym-exposure}`, with $\Phi$ on $[0, \infty)$), **Lemma OD.2** (`\ref{onesided-half}`), **Remark OD.3** (`\ref{rem:onesided-reverse}`, general `remOnesidedReverseSpec` and named `Uniform[2, 3]` witness `remOnesidedReverseExampleSpec`), **Proposition OE.1** (`\ref{maxminsp}`), and **Proposition OE.2** (`\ref{cor:noinfo-general}`).
- **Intentional Exclusions:** auxiliary proof-step Lemmas OA.1 (`\ref{lem:regularity}`), OB.1 (`\ref{lem:local-domination}`), and OB.2 (`\ref{lem:path-differentiability}`); the unnumbered mixed-strategy no-information benchmark (`main.tex` §4.3, `online.tex` OE); unnumbered prose claims (including the Section 3.2 welfare decomposition and war-of-attrition correspondence, the exposure identities after `(OD.1)`, the weaker baseline condition in OC, and the unnumbered extensions in OE); and all numerical tables and figures (Tables 1–3, Figure 1 in `main.tex` §3.2, Figure O1 in `online.tex` OF, and the Remark OD.3 decimals).

---

## 1. Verdict & Axiom Summary

- **Toolchain & Mathlib:** `leanprover/lean4:v4.33.1` + `mathlib4` `v4.33.1`
- **Build Status:** `lake build` (`lean_build`) succeeded across `3186/3186` targets (`0` errors, `0` warnings)
- **Proof Completeness:** `0` `sorry`s, `0` `admit`s, `0` `native_decide`s, `0` custom `axiom`s, `0` `opaque`/`unsafe`/`extern`/`implemented_by` shortcuts across all `52` project Lean files (`51,625` lines: `31` `Escalation` core/proof files totaling `46,676` lines + `21` vendored `MathEcon` files totaling `4,949` lines)
- **Non-Vacuity Verified:**
  - `Escalation/Defs/Examples.lean` & `Escalation/Proofs/NonVacuity.lean`: public named witnesses `uniformZeroOne`, `quadraticZeroOne`, `uniformTwoThree`, `onesidedReverseDirection`, and `expOneTech`, with `assumptions_nonempty`.
  - `Escalation/Proofs/SufficientConditions.lean`: constructive existence witnesses (`∃ F₀ : RegularValueDist`) for all seven parametric families (`Beta`, `Uniform`, `Exponential`, `Gamma` for all $a > 0$, `Weibull`, `Lognormal`, and `Pareto` for $\alpha > 1$).
  - `Escalation/Proofs/AsymWelfare.lean`: constructive nontrivial mean-preserving-spread pair (`betaQuarterTwo` $\le_{\mathrm{cx}}$ `spreadDist`) satisfying Assumption 1(a) and Assumption 2.
  - `Escalation/Proofs/LocalOnesided.lean` & `Escalation/Proofs/OnesidedReversal.lean`: verified `uniformTwoThree` + `onesidedReverseDirection` witness for Remark OD.3 (`remOnesidedReverseExampleSpec`) and constructive `Uniform[0, 1]` + polynomial $\mathrm{Beta}(2, 2)$-on-$[1/3, 2/3]$ Markov Blackwell-garbling family for Theorem 3(ii).
- **Axiom Footprint (`#print axioms` in `Escalation.lean`):** `assumptions_nonempty` and all **29** certified theorems in `Escalation/ProofInterface.lean` depend exclusively on Lean's three standard classical axioms:
  `[propext, Classical.choice, Quot.sound]`.

---

## 2. Human-Audit Inspection Boundary & Reproduction

To verify what the Lean theorems state without reading the `~44,000` lines of proof scripts, a human reviewer need only inspect the theorem-interface layer and the underlying model definitions (`2,627` lines total across 10 files):
1. **Theorem & Proof Interfaces (`1,479` lines):**
    - `Escalation/PaperInterface.lean` (`1,288` lines) — Defines all 29 specifications in exact manuscript and online-appendix order as standalone `Prop`s (`<claim>Spec`), importing only `Escalation.Defs`, `Escalation.Defs.Examples`, `Escalation.Defs.LocalOnesided`, and four Mathlib analysis/order modules (zero proof modules, zero hidden typeclass or `variable` binders).
    - `Escalation/ProofInterface.lean` (`191` lines) — Exports `theorem certified_<claim> : <claim>Spec` for all 29 specifications with zero added hypotheses.
2. **Transitive Model, Example, Signal & Order Definitions (`1,148` lines):**
    - `Escalation/Defs/Environment.lean` (`227` lines) — `quantile`, `survival`, `RegularValueDist`, `EscalationTech`, `realizedPayoff`, `actionPayoff`, `escalationBayesianGame`.
    - `Escalation/Defs/SymmetricEquilibrium.lean` (`162` lines) — `perturbedInterimPayoff`, `unperturbedInterimPayoff`, `IsPerturbedEquilibrium`, `IsWildTypeSelectedStrategy`, `plannedExposure`, `strategyPeaceProb`, `perturbedStrategyPeaceProb`, `strategyExAnteUtility`, `peaceProb`, `exAnteUtility`, `quantilePeaceProb`, `firstConcessionExposure`.
    - `Escalation/Defs/StochasticComparison.lean` (`52` lines) & `Escalation/ExtendedExpectation.lean` (`101` lines) — `IsNontrivialComparison`, `FOSD`, `upperExpectation` in `EReal`, and `ConvexOrder` (`IsMeanPreservingSpread`).
    - `Escalation/Defs/AsymmetricEquilibrium.lean` (`266` lines) — `IsAsymPerturbedEquilibrium`, `perturbedMatchingIndex`, `perturbedMatchingShift`, `matchingIndex`, `IsAdmissibleShift`, `HasConvergentMatchingShift`, `HasComparableUpperTails`, `E_k` exposure/strategy/peace objects, `instantExitExtendedStrategy₁`, `IsAsymWildTypeSelectedProfile`, `IsAsymWildTypeSelectedExtendedProfile`.
    - `Escalation/Defs/GlobalPeace.lean` (`93` lines) — `HasConvexBaselineExposure`, `IsLogConcaveDensity`, and the seven parametric family predicates.
    - `Escalation/Defs/LocalOnesided.lean` (`91` lines) — `IsLocalOnesidedDirection`, `perturbedDensityMeasure`, `directionCdfShift`, `InducesPosteriorValueDist` (with explicit `Integrable` guards on $\mu_{\mathrm{prior}} \otimes_m \kappa$), and `IsBlackwellMoreInformative` (`\gamma \circ_k \kappa_{\mathrm{more}}$).
    - `Escalation/Defs/Examples.lean` (`156` lines) — Named distributions and directions `uniformZeroOne`, `quadraticZeroOne`, `uniformTwoThree`, `onesidedReverseDirection`, and `expOneTech`.

To reproduce verification from the command line inside `current version/Lean/`:
```bash
lake build
```

---

## 3. Source-to-Lean Coverage & Domain Qualification Table (All 29 Certified Specifications)

### Section 2 — Model and Main Results (`main.tex`, `\ref{sec:model}`)

| Manuscript Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Assumption 1(a)–(b)** (`\ref{ass:regularity}`) | `main.tex`, §2.1 | `RegularValueDist`, `EscalationTech` | `assumptions_nonempty` (`Proofs/NonVacuity.lean`) | $0 \le \underline\theta < \bar\theta \le \infty$, finite mean, continuous $f > 0$ on $(\underline\theta, \bar\theta)$; $0 < \bar T \le \infty$, continuous $g > 0$ on $(0, \bar T)$. |
| **Symmetric limit-peace bridge** | `main.tex`, §2.2 | `symmetricPeaceIsLimitSpec` | `certified_symmetricPeaceIsLimit` | Proves $q_c[F, F] \to q_G[F]$ as $c \uparrow 1$ for every family of $c$-perturbed equilibria of $(F, F)$ (`IsAsymPerturbedEquilibrium G F F c`). |
| **Distributional nontriviality bridge** | `main.tex`, §2.3 | `nontrivialComparisonIffNeSpec` | `certified_nontrivialComparisonIffNe` | Proves $\mu_0 \ne \mu_1 \iff \mathrm{IsNontrivialComparison}\;\mu_0\;\mu_1$ for all Borel probability measures on $\mathbb R$ (atoms and unbounded supports allowed). |
| **Theorem 1** (`\ref{thm:info}` / `\ref{mps}` / `\ref{welfare}`) | `main.tex`, §2.3 & App. B | `thmInformationPeaceAndWelfareSpec` | `certified_thmInformationPeaceAndWelfare` | Combines (i) peace $q_G[F^0] \le q_G[F^1]$ and (ii) utility $\overline U_G[F^0] \le \overline U_G[F^1]$ across all $G$, with strict inequalities stated directly under $F^0.\mu \ne F^1.\mu$. |
| **Assumption 2 & Theorem 2** (`\ref{ass:shape}`, `\ref{thm:global-peace}`) | `main.tex`, §2.3 & App. C | `HasConvexBaselineExposure`, `thmGlobalPeaceSpec` | `certified_thmGlobalPeace` | Dual `ℝ`/`EReal` `liminf`, plus $q_c \to q_{\mathrm{sel}}$ and $q_G[F_0] \le q_{\mathrm{sel}}$ across every selected profile; strict inequalities stated directly under $F_0.\mu \ne F_1.\mu \vee F_0.\mu \ne F_2.\mu$. |
| **Assumption 3 & Theorem 3** (`\ref{ass:onesided-regularity}`, `\ref{onesided}`) | `main.tex`, §2.3 & App. D | `IsLocalOnesidedDirection`, `thmLocalOnesidedAndReversalSpec` | `certified_thmLocalOnesidedAndReversal` | Part (i): general $0 \le \underline\theta < \bar\theta \le \infty$ without Assumption 2. The paper's Assumption 3 also requires $\int\delta=0$; `IsLocalOnesidedDirection` omits it because the specifications using it also require a probability measure for small positive $\eta$, which implies this condition under $|\delta|\le Kf$ (Online Appendix OF); Part (ii): explicit prior $\mu_{\mathrm{prior}}$, Markov kernels $\kappa_2, \kappa_*, \kappa_h$, Blackwell garbling, $|f_1^h - f_1| \le C h f_1$, uniform CDF convergence, and $q_G[F_1^h, F_2] < q_G[F_1, F_2]$ across all $G$ (witnessed by polynomial Markov garblings). |

### Section 3 — Equilibrium and Economic Mechanisms (`main.tex`, `\ref{sec:mechanisms}`)

| Manuscript Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Proposition 1** (`\ref{prop:equilibrium}`) | `main.tex`, §3.1 & App. A | `propEquilibriumAndSelectionSpec` | `certified_propEquilibriumAndSelection` | Part (a) in type coordinates: unique canonical profile $(\sigma_1, \sigma_2)$ on $[\underline\theta_i, \bar\theta_i] \cap \mathbb R$ with $\sigma_i(\underline\theta_i) = 0$, uniqueness on `posSupportInterval`, boundary normalization preserving equilibrium/peace/payoffs, cutoff $\theta_{0,i}$ (`= \underline\theta_i` on at least one side, null zero-action set on that side), continuity on `supportInterval`, strict monotonicity above $\theta_{0,i}$, and common finite supremum $\bar a_c \in (0, \bar T)$; Part (b): equivalence with full-support `IsPerturbedEquilibrium` when $F_1 = F_2 = F$, plus `IsWildTypeSelectedStrategy` on `halfOpenSupport`, `IsAsymWildTypeSelectedProfile` on `interiorInterval`, continuity, strict monotonicity, `SurjOn` onto $[0, \bar T)$, $\tau(x) \uparrow \bar T$, and global interim best response in the game without wild types. |
| **Observation 1** (`\ref{indie}`) | `main.tex`, §3.1 & App. A | `obsTechnologyNeutralitySpec` | `certified_obsTechnologyNeutrality` | Proves $q_G[F] = q[\mu_F]$ and invariance of $q_G[F]$ and $\overline U_G[F]$ across all $0 < \bar T \le \infty$. |

### Section 4 — Economic Implications and Limits (`main.tex`, `\ref{sec:implications}`)

| Manuscript Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Proposition 2** (`\ref{prop:asym-welfare}`) | `main.tex`, §4.1 & App. E | `propAsymWelfareCanFallSpec` | `certified_propAsymWelfareCanFall` | Constructive `Beta(1/4, 2)` baseline + multiplicative `Uniform[1/2, 3/2]` spread on $[0, 3/2]$ with $F_0.\mu \ne F_1.\mu$; proves $q = 1 > q_G[F_0]$ and strict drops in both party 2 and aggregate utility across all $G$ and all Borel measurable selected profiles. |
| **Proposition 3(i)** (`\ref{FOD}`) | `main.tex`, §4.2 & App. E | `propHigherStakesLowerPeaceSpec` | `certified_propHigherStakesLowerPeace` | `FOSD` peace comparison across all $G$, strict under $F^0.\mu \ne F^1.\mu$. |
| **Proposition 3(ii) (named example)** (`\ref{FOD}` / `\ref{fod-welfare}`) | `main.tex`, §4.2 & App. E | `propHigherStakesExampleSpec` | `certified_propHigherStakesExample` | Certifies `FOSD`, strict inequality $F^0 \ne F^1$, $q_G[F^1] < q_G[F^0]$, and $\overline U_G[F^1] < \overline U_G[F^0]$ across all $G$ for named `uniformZeroOne` ($F^0(x)=x$) and `quadraticZeroOne` ($F^1(x)=x^2$) on $[0, 1]$. |
| **Proposition 3 (combined)** (`\ref{FOD}` / `\ref{fod-welfare}`) | `main.tex`, §4.2 & App. E | `propHigherStakesSpec` | `certified_propHigherStakes` | Conjunction of `propHigherStakesLowerPeaceSpec` and `propHigherStakesExampleSpec`. |
| **Proposition 3(ii) (existential)** (`\ref{FOD}` / `\ref{fod-welfare}`) | `main.tex`, §4.2 & App. E | `propHigherStakesCanLowerWelfareSpec` | `certified_propHigherStakesCanLowerWelfare` | Existential corollary of `propHigherStakesExampleSpec` on $[0, 1]$. |
| **Corollary 1** (`\ref{cor:noinfo}`) | `main.tex`, §4.3 & App. C | `corAnyInfoBeatsNoneEqualMeansSpec` | `certified_corAnyInfoBeatsNoneEqualMeans` | Equal-means hypothesis `F₁.mean = F₂.mean`, proving $2 / (2 + \mu) < \liminf_{c\uparrow 1} q_c$ in both `ℝ` and `EReal`. |

### Appendices A & B — Equilibrium Foundations & Comparison Lemma (`main.tex`, `\ref{app:equilibrium}`, `\ref{app:symmetric}`)

| Manuscript Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Lemma 1** (`\ref{wild-type-uniqueness}`) | `main.tex`, App. A & `online.tex`, Online App. OA | `propPerturbedEquilibriumUniquenessSpec` | `certified_propPerturbedEquilibriumUniqueness` | Rank-coordinate perturbed equilibrium uniqueness on `posSupportInterval`; finite common top exposure $\bar b_c > 0$; rank-matching bijection & ODEs; symmetry when $Q_1 = Q_2$. |
| **Lemma 2** (`\ref{FOC}`) | `main.tex`, App. A | `propSelectedSymmetricEquilibriumSpec` | `certified_propSelectedSymmetricEquilibrium` | Selection uniqueness, $\tau(\underline\theta)=0$, `ContinuousOn` and `StrictMonoOn` on `halfOpenSupport`, `SurjOn` onto $[0, \bar T)$, $\tau(x) \uparrow \bar T$ as $x \uparrow \bar\theta$, interior FOC, and global interim best response. |
| **Lemma 3** (`\ref{limit-matching}`) | `main.tex`, App. A & `online.tex`, Online App. OA | `lemmaLimitMatchingSpec` | `certified_lemmaLimitMatching` | Part (a): sequential convergence of matching, planned exposures, and perturbed physical strategies on `interiorInterval` across all `IsAsymPerturbedEquilibrium` families (plus unperturbed interim optimality of $E_k$, and rank matching `\eqref{limit-matching-eq}` and exposure ODEs `\eqref{limit-strategies}` for $E_\kappa$), and full $c \uparrow 1$ selection under `\eqref{kappa-condition}` ($\iff$ `\eqref{eq:tail}`); Part (b): explicit convergence for both $C_{c_n} \to +\infty$ and $C_{c_n} \to -\infty$. |
| **Lemma 4** (`\ref{disaster-formula}`) | `main.tex`, App. A | `lemmaDisasterFormulaSpec` | `certified_lemmaDisasterFormula` | Covers every `IsAdmissibleShift` $E_k$, technology neutrality, specialization at $\kappa$, and symmetric reduction under `EqOn Q₁ Q₂ (Ioo 0 1)`. |
| **Lemma 5** (`\ref{lem:integrated-quantile}`) | `main.tex`, App. B | `lemmaIntegratedQuantileComparisonSpec` | `certified_lemmaIntegratedQuantileComparison` | Arbitrary Borel probability measures $\mu, \hat\mu$ on $[0, \infty)$ with finite means (atoms allowed); test functions $\Phi$ typed on $[0, \infty)$ (`ContDiffOn ℝ 1 Φ (Ici 0)`, `AntitoneOn`, `ConvexOn`, strict under `derivWithin Φ (Ici 0) z < 0`). |

### Online Appendices OA, OC, OD, & OE (`online.tex`, `\ref{app:oa}`, `\ref{app:baseline}`, `\ref{app:exposure}`, `\ref{app:oe}`)

| Online Appendix Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Lemma OA.2** (`\ref{lem:tail-criterion}`) | `online.tex`, App. OA | `lemmaComparableTailsSpec` | `certified_lemmaComparableTails` | Standalone equivalence `\eqref{kappa-condition} ↔ \eqref{eq:tail}`, plus survival-ratio and density-ratio sufficient conditions. |
| **Proposition OA.3** (`\ref{prop:selection}` / `\ref{cor:tail-classification}`) | `online.tex`, App. OA | `propUpperTailSelectionSpec` | `certified_propUpperTailSelection` | Unconditional `(a)`/`(b)`/`(c)` selection trichotomy across all `F₁, F₂, G`, including non-convergence in `(b)` and interior rank matching in `(c)`. |
| **Remark OA.4** (`\ref{rem:finite-c}`) | `online.tex`, App. OA | `remRareWildTypesSpec` | `certified_remRareWildTypes` | Proves $q_c[F_0, F_0] \to q_G[F_0]$ (across `IsAsymPerturbedEquilibrium G F₀ F₀ c`) and $\exists c_0 \in (0, 1), \forall c \in (c_0, 1), q_c[F_0, F_0] < q_c[F_1, F_2]$ under $F_0.\mu \ne F_1.\mu \vee F_0.\mu \ne F_2.\mu$. |
| **Proposition OC.1** (`\ref{prop:sufficient}`) | `online.tex`, App. OC | `propSufficientShapeConditionsSpec` | `certified_propSufficientShapeConditions` | Convexity of $\beta_{F_0}$ on `interiorInterval` iff IGFR; log-concavity; constructive existence + IGFR for `Beta`, `Uniform`, `Exponential`, `Gamma` ($a > 0$), `Weibull`, `Lognormal`, `Pareto` ($\alpha > 1$). |
| **Inequality `(OD.1)`** (`\eqref{mps-dcx}`) | `online.tex`, App. OD | `propPlannedExposureOrderingSpec` | `certified_propPlannedExposureOrdering` | Quantifies over $\Phi$ on $[0, \infty)$ (`Ici 0`), with strict inequality under $F^0.\mu \ne F^1.\mu$ and `derivWithin Φ (Ici 0) z < 0`. |
| **Proposition OD.1** (`\ref{cor:asym-exposure}`) | `online.tex`, App. OD | `corAsymExposureOrderingSpec` | `certified_corAsymExposureOrdering` | Part (i): shape-free $\mathbb E[Z_{12,k}] \le \mathbb E[Z_{F_0}]$ for all admissible $k$ (and $\kappa$) + $\mathbb E[Z_{F_0}] > 0$; Part (ii): decreasing-convex ordering for $\Phi$ on $[0, \infty)$, stated separately for a finite limit $C_c \to \kappa$ ($Z_{12,\kappa}$) and for immediate concession $C_c \to \pm\infty$ ($\Phi(0)$, where $Z_{12}=0$). |
| **Lemma OD.2** (`\ref{onesided-half}`) | `online.tex`, App. OD | `lemmaOnesidedHalfComparisonSpec` | `certified_lemmaOnesidedHalfComparison` | Integrability of $D(x)/(x^2 S_F(x))$ when $\underline\theta > 0$, positivity of two-sided derivative $d_2 > 0$ under $D \not\equiv 0$, two-sided derivative $d_2 / 2$ when $\underline\theta = 0$, and right-hand derivative $d_2 / 2 + \mathrm{atomTerm} \ge d_2 / 2$ for general $\underline\theta \ge 0$. |
| **Remark OD.3 (general)** (`\ref{rem:onesided-reverse}`) | `online.tex`, App. OD | `remOnesidedReverseSpec` | `certified_remOnesidedReverse` | Proves $F_\eta \le_{\mathrm{cx}} F$ for $\eta < 0$, left-hand derivative $d_2 / 2 - \mathrm{atomTerm}$, strict peace drop when $\underline\theta = 0$ or $\mathrm{atomTerm} < d_2 / 2$, and strict peace increase when $\mathrm{atomTerm} > d_2 / 2$. |
| **Remark OD.3 (named example)** (`\ref{rem:onesided-reverse}`) | `online.tex`, App. OD | `remOnesidedReverseExampleSpec` | `certified_remOnesidedReverseExample` | Certifies the named `uniformTwoThree` ($\mathrm{Uniform}[2, 3]$) and `onesidedReverseDirection` ($\delta(x) = 6(x-2) - 24(x-2)^2 + 20(x-2)^3$ on $(2, 3)$, $0$ outside) witness: small-$\eta > 0$ MPS and small-$\eta < 0$ MPC, comparable upper tails, wild-type peace convergence, and $q_G[F_\eta, F] > q_G[F]$ across all $G$ for small $\eta < 0$ despite $F_\eta \le_{\mathrm{cx}} F$ (proved internally via `d₂ / 2 < atomTerm` in `remOnesidedReverse_uniform23`). |
| **Proposition OE.1** (`\ref{maxminsp}`) | `online.tex`, App. OE | `corPeaceBoundsSpec` | `certified_corPeaceBounds` | Arbitrary Borel probability measures $\mu_F$ supported on $[\underline\theta, \bar\theta]$ ($0 \le \underline\theta < \bar\theta < \infty$). |
| **Proposition OE.2** (`\ref{cor:noinfo-general}`) | `online.tex`, App. OE | `corAnyInfoBeatsNoneSpec` | `certified_corAnyInfoBeatsNone` | Shape-free strict bound $2 / (2 + \sqrt{\mu_1 \mu_2}) < \liminf_{c\uparrow 1} q_c$ in `ℝ` and `EReal` across all `F₁, F₂ : RegularValueDist` and `G : EscalationTech`. |

---

## 4. Intended Clarifications & Proof-Strategy Notes

1. **Equilibrium Classes & Null Lower-Boundary Reconciliation (`Defs/SymmetricEquilibrium.lean`, `Defs/AsymmetricEquilibrium.lean`, `Proofs/PaperBridges.lean`):** `IsPerturbedEquilibrium` and `IsAsymPerturbedEquilibrium` quantify over Borel measurable pure strategies $[0, \infty]$ (`ℝ≥0∞`) without pre-assuming monotonicity or atomlessness. Under fair-coin tie-breaking $1 + \theta_i / 2$, when $\underline\theta_1 > 0$ and party 2 has an equilibrium atom at zero ($v_0 > 0$), the single $F_1$-null boundary point $\theta_1 = \underline\theta_1$ has no pure best response: action $0$ ties with the atom and gives $1 + c v_0 \underline\theta_1 / 2$, whereas its payoff from positive actions tends to $1 + c v_0 \underline\theta_1$ as $a \downarrow 0$. The limiting payoff is strictly larger when both $c v_0 > 0$ and $\underline\theta_1 > 0$, and the equilibrium payoff along positive concession levels is strictly decreasing for this lowest type, so that limit is not attained. There is no $c v_0 = 1/2$ threshold; when $\underline\theta_1=0$, the tie-breaking payoff gap is zero. Accordingly, `IsAsymPerturbedEquilibrium` imposes interim optimality on `posSupportInterval` ($(\underline\theta_i, \bar\theta_i] \cap \mathbb R$, probability $1$). `propEquilibriumAndSelectionSpec` reconciles this explicitly: every `IsAsymPerturbedEquilibrium` agrees on `posSupportInterval` with the canonical profile satisfying $\sigma_i(\underline\theta_i) = 0$; normalizing any equilibrium at $\underline\theta_i$ to $0$ preserves `IsAsymPerturbedEquilibrium`, `perturbedStrategyPeaceProb`, and `strategyExAnteUtility`; and when $F_1 = F_2 = F$ ($u_0 = v_0 = 0$), `IsPerturbedEquilibrium G F c s₁ s₂ ↔ IsAsymPerturbedEquilibrium G F F c s₁ s₂ ∧ s₁ F.θMin = 0 ∧ s₂ F.θMin = 0` because $0$ is strictly uniquely optimal at $\underline\theta$.
2. **Finite Brinkmanship Ceilings $\bar T < \infty$ in Immediate Concession (`Defs/AsymmetricEquilibrium.lean`):** When $C_c \to +\infty$ and $\bar\theta_2 = \infty$, $H_G(s_{1,c}(x)) \to +\infty$ while $s_{1,c}(x) < \bar T$, so $s_{1,c}(x) \to G.\mathrm{tMax}$ in `ℝ≥0∞` ($\bar T$ if $\bar T < \infty$, `⊤` if $\bar T = \infty$), which `instantExitExtendedStrategy₁` records directly.
3. **Extended Expectations & Half-Line Test Functions (`ExtendedExpectation.lean`, `PaperInterface.lean`, `Proofs/PaperBridges.lean`):** `ConvexOrder` uses `EReal`-valued `upperExpectation` over all convex $\varphi : \mathbb R \to \mathbb R$, avoiding Bochner `∫ = 0` totalization. Decreasing convex test functions $\Phi$ in Lemma 5, `(OD.1)`, and Proposition OD.1(ii) are typed directly on $[0, \infty)$ (`ContDiffOn ℝ 1 Φ (Ici 0)`, `AntitoneOn Φ (Ici 0)`, `ConvexOn ℝ (Ici 0) Φ`), extended in `Proofs/PaperBridges.lean` (`exists_contDiff_extension_Ici_zero`) by the affine tangent $\Phi(0) + \Phi'_+(0) z$ for $z < 0$.
4. **Proof-Strategy Deviation in Theorem 3(ii) (`Proofs/OnesidedReversal.lean`):** `thmLocalOnesidedAndReversalSpec.2` states the existential reversal claim with an explicit prior $\mu_{\mathrm{prior}} = \mathrm{Uniform}[0, 1]$, Markov signal kernels (`ProbabilityTheory.Kernel ℝ ℝ`), constructive Blackwell garbling (`\gamma \circ_k \kappa_{\mathrm{more}}`), relative density bound $|f_1^h - f_1| \le C h f_1$, uniform CDF convergence, and selected-equilibrium peace reversal across all $G$. Rather than formalizing the degree-$20$ rational family $H_{20}(x) = x^{20}/[x^{20} + (1 - x)^{20}]$ used in the analytical construction in `main.tex` Appendix D and illustrated in Figure 1 (`main.tex` §3.2) and Figure O1 (`online.tex` OF), `Proofs/OnesidedReversal.lean` witnesses the existential statement using the polynomial $\mathrm{Beta}(2, 2)$-on-$[1/3, 2/3]$ coarse-signal family $F_t(x) = (1 - t)x + t H_{\mathrm{poly}}(x)$ ($t \in [0, 1)$), constructing the exact Markov kernels via `Kernel.piecewise` without invoking Strassen's theorem and proving $q_{\mathrm{fam}}(1 - 3 \cdot 10^{-11}) > 7/8 > 4e - 10 = q_{\mathrm{fam}}(0)$ before applying Leibniz differentiation and the mean value theorem on $(0, 1)$.
5. **Other Key Proof-Engineering Routes:**
   - *Hazard-clock isomorphism (`Proofs/QuantileFoundation.lean`):* Reduces arbitrary `G : EscalationTech` ($0 < \bar T \le \infty$) to unit exponential `expTech` via `G.toHazardAction` / `G.fromHazardAction`.
   - *Type-coordinate two-stage interpolation & integration by parts (`Proofs/LocalOnesided.lean`):* Proves Theorem 3(i), Lemma OD.2, and Remark OD.3 across general supports $0 \le \underline\theta < \bar\theta \le \infty$ via `twoStage_interpolation_limit` and `interior_firstVariation_ibp`: Stage 1 holds $(f_\eta, a_\eta)$ fixed while interpolating the matched type along $y_{(s)}(x) = L_F^{-1}(L_F(x) + s J_\eta(x))$ (where $L_F(x) = \int_{x_m}^x \frac{f(t)}{t S_F(t)}\,dt$); Stage 2 separates the lower-cutoff shift $-\beta_F(x_{0,\eta})$ and compares $(f_\eta, B_0)$ to $(f, \beta_F)$; integration by parts then expresses the interior first variation as $\int_{\underline\theta}^{\bar\theta} \frac{D(x)\,\Theta_F(x)}{S_F(x)}\,dx$ with positive tail kernel $\Theta_F(x) = \int_x^{\bar\theta} S_F(t) f(t) e^{-\beta_F(t)}\,dt > 0$.
   - *Direct constant-quantile comparison (`Proofs/HarmonicBound.lean`):* Proves Corollary 1 and Proposition OE.2 by comparing the harmonic-mean integrated quantile $M_{\widetilde F}(w) \le \sqrt{\mu_1 \mu_2}\,w$ directly against the constant quantile $m = \sqrt{\mu_1 \mu_2}$ in `quantilePath_le_and_lt`.

---

## 5. Module Dependency DAG & Third-Party Attribution

```mermaid
flowchart TD
    EE["Escalation/ExtendedExpectation.lean<br/>(upperExpectation, ConvexOrder)"] --> Defs["Escalation/Defs.lean + Defs/LocalOnesided.lean<br/>(Environment, Symmetric/Asymmetric Equilibrium,<br/>StochasticComparison, GlobalPeace, Markov Signals)"]
    ME["Escalation/MathEcon.lean<br/>(SingleParameter, ValueDistribution, BayesianGame)"] --> Defs
    Defs --> Ex["Escalation/Defs/Examples.lean<br/>(Named Distributions & Directions)"]
    Ex --> NV["Escalation/Proofs/NonVacuity.lean"]
    Defs --> PI["Escalation/PaperInterface.lean<br/>(All 29 *Spec Declarations)"]
    Ex --> PI
    Defs --> QF["Escalation/Proofs/QuantileFoundation.lean<br/>(General Quantiles & expTech Isomorphism)"]
    PI --> SC["Escalation/Proofs/SufficientConditions.lean<br/>(Prop. OC.1: IGFR, Log-Concavity & All 7 Families)"]
    QF --> SC
    QF --> PU["Escalation/Proofs/PerturbedUniqueness.lean"]
    PU --> SE["Escalation/Proofs/SymmetricEquilibrium.lean<br/>(Lemma 2 Core & Obs. 1)"]
    NV --> St["Escalation/Proofs/Stakes.lean<br/>(Prop. 3(i)-(ii))"]
    SE --> St
    SE --> SP["Escalation/Proofs/SymmetricPeace.lean<br/>((OD.1), Thm. 1(i), Prop. OE.1 & quantilePath_le_and_lt)"]
    SP --> SW["Escalation/Proofs/SymmetricWelfare.lean<br/>(Thm. 1(ii))"]
    QF --> APU["Escalation/Proofs/AsymPerturbedUniqueness.lean<br/>(Lemma 1)"]
    APU --> ALM["Escalation/Proofs/AsymLimitMatching.lean<br/>(Lemma 3 Core & Lemma OA.2)"]
    ALM --> APF["Escalation/Proofs/AsymPeaceFormula.lean<br/>(Lemma 4)"]
    SE --> APF
    SC --> HB["Escalation/Proofs/HarmonicBound.lean<br/>(Log-Concave, Mean-Exposure & Harmonic Engines)"]
    SP --> HB
    APF --> GP["Escalation/Proofs/GlobalPeace.lean<br/>(Thm. 2, Prop. OA.3, Prop. OD.1, Prop. OE.2)"]
    HB --> GP
    APF --> LO["Escalation/Proofs/LocalOnesided.lean<br/>(Thm. 3(i), Lemma OD.2, Remark OD.3)"]
    SP --> LO
    PI --> OR["Escalation/Proofs/OnesidedReversal.lean<br/>(Thm. 3(ii): Blackwell Garbling Reversal)"]
    GP --> OR
    St --> OR
    PI --> AW["Escalation/Proofs/AsymWelfare.lean<br/>(Prop. 2: Beta(1/4, 2) Welfare Drop)"]
    SE --> AW
    PI --> PB["Escalation/Proofs/PaperBridges.lean<br/>(v2-7 Bridges, Prop. 1, Lem. 3 & 5, Cor. 1, Named Examples)"]
    SW --> PB
    GP --> PB
    LO --> PB
    OR --> PB
    PI --> PrI["Escalation/ProofInterface.lean<br/>(All 29 Certified Theorems)"]
    NV --> PrI
    PB --> PrI
    AW --> PrI
    SC --> PrI
```

**External Open-Source Code Attribution (Apache-2.0, full details in `NOTICE.md`):**
- `Escalation/ExtendedExpectation.lean`: `upperExpectation` adapted from `nikhgarg/AppliedModelingLib` (`AppliedModelingLib/Foundations/Probability/ExtendedExpectation.lean`, Apache-2.0).
- `Escalation/MathEcon/*`: 21 foundational mathematical-economics modules backported from `matheconlib/matheconlib` (`3b1ed649219d36f3d2a4a0806195240cce0b87b1`, Apache-2.0; authors Bo Cowgill, Jujian Zhang, Ruiz Chen, Daniel Lyng, Ben Eltschig) to Lean `v4.33.1`.
