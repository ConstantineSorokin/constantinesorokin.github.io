/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Defs
import Deterrence.Defs.Recruitment
import Deterrence.Defs.Examples

/-!
# Paper Interface — Manuscript and Online Appendix Specification Surface (`v28`)

Human-readable and semantic-audit specification surface for
*Strategic Fairness in Criminal Networks*
(`Collective punishment/current version/main.tex` and `online_appendix.tex`, v28,
Sorokin, Nesterov & Savvateev, December 2026), organized in manuscript order:

- **Section 1 & Appendix A.1:** Linear-quadratic equilibrium uniqueness, Nash earnings, and
  monotonicity (`propLQEquilibriumSpec`); walk-gain decomposition, connected-part additivity,
  supermodularity, Shapley/potential/departure formulas, and strict slack (`propWalksAndGainsSpec`);
- **Sections 1–2 & Appendices A.2, B.2:** Star network `Example 1` & `Table 1` with full-team
  optimality (`exStarAndTable1Spec`), and the linked-pair ex-post bound (`propPairExPostBoundSpec`);
- **Section 3 & App. B.1–B.2:** Solution-concept hierarchy (`propOSPImpliesWeakAndExPostSpec`),
  sealed-reports contrast (`propSealedReportsSpec`), and reliable OSP invitations for
  population-monotonic rules (`propPopMonotonicInvitationsSpec`);
- **Section 4 & Proofs:** **Lemma 1** (`lemmaFirstDisagreementSpec`), **Lemma A.2**
  (`lemmaFullTeamRecruitmentSpec`), and **Theorem 1** (`thmOptimalRecruitmentSpec`);
- **Section 5 & Appendices A.4, B.3:** Reliable rule-implementation characterization
  (`propReliableRuleImplCharSpec`), **Theorem 2** (`thmEssentialDivisionsSpec`), **Corollary 1**
  (`corConnectedTeamsSpec`), and multi-division examples (`propSeveralDivisionsSpec`);
- **Section 6 & Appendices C–D:** **Theorem C.1** (`thmPopMonotonicOptSpec`),
  **Propositions C.2–C.3** (`propSincereAndOrdersSpec`), `1-4-5` non-PM boundary
  (`propNonPMBoundarySpec`), coordinating recursion + strict-last-choice ex-post impossibility +
  `(79,12,11)` vs. `(79,13,10)` boundary (`propCoordinatingAndStrictLastChoiceSpec`), and
  cost shares and the maximum over exit orders (`propCostSharingEquivSpec`).

Every specification is a standalone transparent `Prop` importing *only* `Deterrence.Defs*` and
Mathlib primitives (zero proof modules, zero `[Fintype]` / `[DecidableEq]` leaks).
-/

namespace Deterrence

open Set

/-! ## 1. Network Technology, Walks, and Gains (`main.tex` §1, Proofs; `App. A.1`) -/

/-- **Linear-quadratic equilibrium, Nash earnings & monotonicity** (`main.tex` §1, `\eqref{eq:lq}`):
on any finite network $G$ with $\eta > 0$ and $\eta \rho(G) < 1$, each team $S$ has unique Nash
equilibrium $x(S)$ with Nash earnings $\pi_i(S) = x_i(S)^2 / 2$, and Nash earnings weakly rise
as partners join. -/
def propLQEquilibriumSpec : Prop :=
  ∀ (V : Type) [Finite V] (G : Network V) (η : ℝ),
    0 < η → η * spectralRadius G < 1 →
      (∀ S : Set V,
        let xS : V → ℝ := open scoped Classical in fun i ↦ if i ∈ S then lqEffort G η S i else 0
        IsLQEquilibrium G η S xS ∧
          (∀ y : V → ℝ, IsLQEquilibrium G η S y → y = xS) ∧
          (∀ i ∈ S, lqEffort G η S i - η * (∑ᶠ j ∈ S, G.g i j * lqEffort G η S j) = 1) ∧
          (∀ i ∈ S, lqPayoff G η S xS i = lqNashEarnings G η S i)) ∧
      (∀ T S : Set V, T ⊆ S → ∀ i ∈ T, lqNashEarnings G η T i ≤ lqNashEarnings G η S i)

/-- **Proposition A.1: Walks, gains, Shapley shares, potential, and strict slack** (`main.tex`
Proofs `\eqref{eq:walks}`–`\eqref{eq:budget}`; App. A.1, `\eqref{eq:strict}`). -/
def propWalksAndGainsSpec : Prop :=
  ∀ (V : Type) [Finite V] (G : Network V) (η : ℝ),
    0 < η → η * spectralRadius G < 1 →
      let v := lqProceeds G η
      let γ := projectValue G η
      (v ∅ = 0) ∧
      -- (a) Walk-gain decomposition & connectedness characterization
      (∀ S : Set V, v S = ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ S}, γ D) ∧
      (∀ D : Set V, 0 ≤ γ D) ∧
      (∀ i : V, γ {i} = 1 / 2 ∧ v {i} = 1 / 2) ∧
      (∀ D : Set V, 0 < γ D ↔ IsConnectedSubnetwork G D) ∧
      -- (b) Supermodularity & additivity across disconnected parts
      IsSupermodular v ∧
      (∀ S T : Set V, Disjoint S T → (∀ i ∈ S, ∀ j ∈ T, G.g i j = 0) →
        v (S ∪ T) = v S + v T) ∧
      -- (c) Eqs. (2)–(3): Shapley shares, potential, symmetric departure drop, budget inequality
      (∀ (A : Set V) (i : V), i ∈ A →
        shapleyShare v A i = ∑ᶠ D ∈ {D : Set V | i ∈ D ∧ D ⊆ A}, γ D / (D.ncard : ℝ)) ∧
      (∀ A : Set V,
        potential v A = ∑ᶠ D ∈ {D : Set V | D.Nonempty ∧ D ⊆ A}, γ D / (D.ncard : ℝ)) ∧
      (∀ (A : Set V) (i j : V), i ∈ A → j ∈ A → i ≠ j →
        shapleyShare v A i - shapleyShare v (A \ {j}) i =
          ∑ᶠ D ∈ {D : Set V | i ∈ D ∧ j ∈ D ∧ D ⊆ A}, γ D / (D.ncard : ℝ) ∧
        shapleyShare v A i - shapleyShare v (A \ {j}) i =
          shapleyShare v A j - shapleyShare v (A \ {i}) j ∧
        (0 < shapleyShare v A i - shapleyShare v (A \ {j}) i ↔
          Relation.ReflTransGen (fun u w ↦ u ∈ A ∧ w ∈ A ∧ 0 < G.g u w) i j)) ∧
      (∀ (T A : Set V), T ⊆ A →
        (∀ i ∈ T, 0 < shapleyShare v T i ∧ shapleyShare v T i ≤ shapleyShare v A i) ∧
        v T ≤ ∑ᶠ j ∈ T, shapleyShare v A j) ∧
      -- Eq. (A.1): exact slack formula and positivity / zero characterization
      (∀ (A U : Set V), U ⊆ A →
        (∑ᶠ i ∈ U, shapleyShare v A i) - v U =
          ∑ᶠ D ∈ {D : Set V | D ⊆ A ∧ (D ∩ U).Nonempty ∧ (D \ U).Nonempty},
            ((D ∩ U).ncard : ℝ) / (D.ncard : ℝ) * γ D ∧
        (0 < (∑ᶠ i ∈ U, shapleyShare v A i) - v U ↔
          ∃ i ∈ U, ∃ j ∈ A \ U, 0 < G.g i j))

/-! ## 2. Star Example, Table 1, and Linked Pair (`main.tex` §§1–2; `App. A.2, B.2`) -/

/-- **Example 1, Figure 1, Table 1, and Appendix A.2** (`main.tex`, §§1–2; `online_appendix.tex`,
App. A.2): efforts $(4, 3, 3)$, Nash earnings $(48, 27, 27)$, key player $h$, Shapley shares
$(40, 31, 31)$, deterrence costs $42, 45, 40, 46$, and strict suboptimality of every other
full-team division when smaller teams keep Nash earnings. -/
def exStarAndTable1Spec : Prop :=
  0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) * spectralRadius starNetwork < 1 ∧
    lqEffort starNetwork (1 / 2) univ .h = 4 ∧
    lqEffort starNetwork (1 / 2) univ .a = 3 ∧
    lqEffort starNetwork (1 / 2) univ .b = 3 ∧
    (∑ᶠ i ∈ (univ : Set StarMember) \ {.h}, lqEffort starNetwork (1 / 2) (univ \ {.h}) i) = 2 ∧
    (∑ᶠ i ∈ (univ : Set StarMember) \ {.a}, lqEffort starNetwork (1 / 2) (univ \ {.a}) i) = 4 ∧
    (∑ᶠ i ∈ (univ : Set StarMember) \ {.b}, lqEffort starNetwork (1 / 2) (univ \ {.b}) i) = 4 ∧
    starScaledNashPay univ .h = 48 ∧
    starScaledNashPay univ .a = 27 ∧
    starScaledNashPay univ .b = 27 ∧
    starScaledProceeds univ = 102 ∧
    (∀ i : StarMember, starScaledProceeds {i} = 3) ∧
    starScaledProceeds {.h, .a} = 24 ∧
    starScaledProceeds {.h, .b} = 24 ∧
    starScaledProceeds {.a, .b} = 6 ∧
    shapleyShare starScaledProceeds univ .h = 40 ∧
    shapleyShare starScaledProceeds univ .a = 31 ∧
    shapleyShare starScaledProceeds univ .b = 31 ∧
    potential starScaledProceeds univ = 46 ∧
    -- Table 1 deterrence costs (Nash 42, modest transfer 45, equal 40, Shapley 46)
    (∀ norm : DivisionNorm starScaledProceeds,
      norm.menu = {S : Set StarMember | S.Nonempty} →
      (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starScaledNashPay S i) →
      resilience norm = 42) ∧
    (∀ norm : DivisionNorm starScaledProceeds,
      norm.menu = {S : Set StarMember | S.Nonempty} →
      (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay 42 30 30 S i) →
      resilience norm = 45) ∧
    (∀ norm : DivisionNorm starScaledProceeds,
      norm.menu = {S : Set StarMember | S.Nonempty} →
      (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay 34 34 34 S i) →
      resilience norm = 40) ∧
    (∀ norm : DivisionNorm starScaledProceeds,
      norm.menu = {S : Set StarMember | S.Nonempty} →
      (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay 40 31 31 S i) →
      resilience norm = 46) ∧
    -- Appendix A.2: no other full-team division attains 46
    (∀ (pH pA pB : ℝ) (norm : DivisionNorm starScaledProceeds),
      norm.menu = {S : Set StarMember | S.Nonempty} →
      (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay pH pA pB S i) →
      (pH ≠ 40 ∨ pA ≠ 31 ∨ pB ≠ 31) →
      resilience norm < 46)

/-- **Linked-pair ex-post bound** (`main.tex`, §2, lines 333–341; `online_appendix.tex`, App. B.2):
in the isolated pair ($v(\{i\}) = 3$, $v(\{h, a\}) = 24$), for every ex-post-equilibrium procedure
with voluntary participation, one of $(12, 3)$ and $(3, 12)$ stops recruitment, so $R(M) \le 15$. -/
def propPairExPostBoundSpec : Prop :=
  ∀ M : Procedure.{0, 0} PairMember pairProceeds,
    IsExPostEquilibrium M → HasVoluntaryParticipation M →
      (prescribedOutcome M (fun i ↦ match i with | .h => 12 | .a => 3) = none ∨
        prescribedOutcome M (fun i ↦ match i with | .h => 3 | .a => 12) = none) ∧
      stoppingCost M ≤ 15

/-! ## 3. Solution Concepts, Sealed Reports, and Invitations (`main.tex` §3; `App. B.1–B.2`) -/

/-- **Solution-concept hierarchy** (`online_appendix.tex`, App. B.1, lines 400–406): obvious
dominance implies weak dominance, and weakly dominant prescribed strategies form an ex post
equilibrium. -/
def propOSPImpliesWeakAndExPostSpec : Prop :=
  (∀ (V : Type) [Finite V] (v : Set V → ℝ) (P : Protocol.{0, 0} V v)
      (i : V) (σi : Strategy P.info i) (t : ℝ),
    IsObviouslyDominant P σi t → IsWeaklyDominant P σi t) ∧
  (∀ (V : Type) [Finite V] (v : Set V → ℝ) (M : Procedure.{0, 0} V v),
    (∀ i t, 0 ≤ t → IsWeaklyDominant M.protocol (M.prescribed i t) t) →
    IsExPostEquilibrium M)

/-- **Sealed reports vs. invitations on the linked pair** (`main.tex`, §3, lines 404–420;
`online_appendix.tex`, App. B.2, Table B.1): there exists a sealed-report procedure with truthful
strategies that is weakly dominant, satisfies voluntary participation, reproduces invitations at
every plan (attaining $R(M) = 15$), yet fails obvious dominance at hub loss $6$. -/
def propSealedReportsSpec : Prop :=
  ∃ (b : DivisionRule pairProceeds)
    (M M_inv : Procedure.{0, 0} PairMember pairProceeds),
    IsFairDivisionRule pairProceeds b ∧
    IsInvitationsProcedure b univ [.h, .a] M_inv ∧
    (∀ i t, 0 ≤ t → IsWeaklyDominant M.protocol (M.prescribed i t) t) ∧
    HasVoluntaryParticipation M ∧
    (∀ e : PairMember → ℝ, IsPlan e → prescribedOutcome M e = prescribedOutcome M_inv e) ∧
    IsLeast (stoppingCosts M) 15 ∧
    ¬ IsObviouslyDominant M.protocol (M.prescribed .h 6) 6

/-- **Reliable OSP implementation of population-monotonic rules** (`main.tex`, §3, lines 448–455):
every population-monotonic division rule $b$ is reliably implemented by sequential invitations in
any duplicate-free order of $N$, which is OSP and reliable. -/
def propPopMonotonicInvitationsSpec : Prop :=
  ∀ (V : Type) [Finite V] (v : Set V → ℝ) (b : DivisionRule v),
    IsRulePopMonotonic b →
      ∀ order : List V, IsOrderOf (univ : Set V) order →
        ∃ M : Procedure.{0, 0} V v,
          IsInvitationsProcedure b univ order M ∧
          IsOSPProcedure M ∧
          IsReliable M ∧
          ReliablyImplements M b

/-! ## 4. Lemma 1, Lemma A.2, and Theorem 1 (`main.tex` §4, Proofs; `App. A.2`) -/

/-- **Lemma 1 (First disagreement)** (`main.tex`, Proofs, `\ref{lem:first}`, lines 733–738):
fix an OSP procedure $M$ and two plans whose prescribed play differs. Let $i$ be the first member
to answer differently. If both plans recruit $i$, they pay her the same; if only one recruits her,
her pay cannot exceed her loss under the other. -/
def lemmaFirstDisagreementSpec : Prop :=
  ∀ (V : Type) [Finite V] (v : Set V → ℝ) (M : Procedure.{0, 0} V v),
    IsOSPProcedure M →
    ∀ (e₁ e₂ : V → ℝ), IsPlan e₁ → IsPlan e₂ →
      ∀ i : V,
        firstDisagreementMover (fun j ↦ M.prescribed j (e₁ j))
          (fun j ↦ M.prescribed j (e₂ j)) M.protocol.tree = some i →
        (∀ c₁ c₂, prescribedOutcome M e₁ = some c₁ → prescribedOutcome M e₂ = some c₂ →
          i ∈ c₁.team → i ∈ c₂.team → c₁.pay i = c₂.pay i) ∧
        (∀ c₁, prescribedOutcome M e₁ = some c₁ → i ∈ c₁.team →
          (∀ c₂, prescribedOutcome M e₂ = some c₂ → i ∉ c₂.team) → c₁.pay i ≤ e₂ i) ∧
        (∀ c₂, prescribedOutcome M e₂ = some c₂ → i ∈ c₂.team →
          (∀ c₁, prescribedOutcome M e₁ = some c₁ → i ∉ c₁.team) → c₂.pay i ≤ e₁ i)

/-- **Lemma A.2 (Viable full-team contract)** (`online_appendix.tex`, `\ref{lem:everyone}`,
lines 182–185): in any OSP procedure for any technology $v$, prescribed play recruits someone
whenever a full-team contract $(N, p) \in \Gamma(M)$ is viable. -/
def lemmaFullTeamRecruitmentSpec : Prop :=
  ∀ (V : Type) [Finite V] (v : Set V → ℝ) (M : Procedure.{0, 0} V v),
    IsOSPProcedure M →
    ∀ (e : V → ℝ), IsPlan e →
      (∃ c ∈ M.menu, c.team = univ ∧ c.IsViable e) →
      (prescribedOutcome M e).isSome

/-- **Theorem 1 (Optimal recruitment)** (`main.tex`, §4, `\ref{thm:main}`, lines 494–503):
in the network of Section 1, $\max_{M \in \mathcal M} R(M) = P(N)$, attained by reliable fair
invitations; every targeting order yields a cheapest stopping plan at Shapley shares in remaining
pools. -/
def thmOptimalRecruitmentSpec : Prop :=
  ∀ (V : Type) [Finite V] (G : Network V) (η : ℝ),
    0 < η → η * spectralRadius G < 1 →
      let v := lqProceeds G η
      -- Upper bound across all OSP procedures (with explicit stopping-plan witness)
      (∀ M : Procedure.{0, 0} V v, IsOSPProcedure M →
        (∃ e : V → ℝ, IsPlan e ∧ prescribedOutcome M e = none ∧
          (∑ᶠ i : V, e i) ≤ potential v univ) ∧
        stoppingCost M ≤ potential v univ) ∧
      -- Attainment by fair invitations in any order of N, with order-invariant cheapest plans
      (∃ b : DivisionRule v, IsFairDivisionRule v b ∧
        ∀ order : List V, IsOrderOf (univ : Set V) order →
          ∃ M : Procedure.{0, 0} V v,
            IsInvitationsProcedure b univ order M ∧
            IsOSPProcedure M ∧
            IsReliable M ∧
            IsLeast (stoppingCosts M) (potential v univ) ∧
            ∀ σ : Fin (univ : Set V).ncard ≃ V,
              IsPlan (shapleyPlan v σ) ∧
              prescribedOutcome M (shapleyPlan v σ) = none ∧
              (∑ᶠ i : V, shapleyPlan v σ i) = potential v univ)

/-! ## 5. Essential Divisions, Connected Teams & Examples (`main.tex` §5; `App. A.4, B.3`) -/

/-- **Characterization of reliable rule implementation** (`main.tex`, §5, lines 596–600): a
reliable procedure with voluntary participation whose menu follows rule $b$ reliably implements
$b$ iff $\Gamma(M)$ contains every contract essential under $b$'s full menu. -/
def propReliableRuleImplCharSpec : Prop :=
  ∀ (V : Type) [Finite V] (v : Set V → ℝ) (b : DivisionRule v) (M : Procedure.{0, 0} V v),
    HasVoluntaryParticipation M → IsReliable M → M.menu ⊆ b.fullMenu →
      (ReliablyImplements M b ↔ ∀ c : Contract v, IsEssential b.fullMenu c → c ∈ M.menu)

/-- **Theorem 2 (Essential divisions)** (`main.tex`, §5, `\ref{thm:essential}`, lines 602–607):
for any technology $v$ and any OSP procedure $M$, the full team has at most one essential division
in $\Gamma(M)$; if $M$ is reliable, every team has at most one essential division in $\Gamma(M)$. -/
def thmEssentialDivisionsSpec : Prop :=
  ∀ (V : Type) [Finite V] (v : Set V → ℝ) (M : Procedure.{0, 0} V v),
    IsOSPProcedure M →
      (∀ c₁ c₂ : Contract v,
        IsEssential M.menu c₁ → IsEssential M.menu c₂ →
        c₁.team = univ → c₂.team = univ → c₁ = c₂) ∧
      (IsReliable M → ∀ (S : Set V) (c₁ c₂ : Contract v),
        IsEssential M.menu c₁ → IsEssential M.menu c₂ →
        c₁.team = S → c₂.team = S → c₁ = c₂)

/-- **Corollary 1 (Connected teams)** (`main.tex`, §5, `\ref{cor:connected}`, lines 631–638;
`online_appendix.tex`, App. A.4):
(a) Every optimal OSP procedure ($R(M) = P(N)$) recruits each connected team $B$ at its Shapley
shares under some plan blocking all proper subteams of $B$ under $\Gamma(M)$.
(b) A reliable OSP procedure is optimal iff its essential contracts are precisely the Shapley
divisions of connected teams. -/
def corConnectedTeamsSpec : Prop :=
  ∀ (V : Type) [Finite V] (G : Network V) (η : ℝ),
    0 < η → η * spectralRadius G < 1 →
      let v := lqProceeds G η
      (∀ M : Procedure.{0, 0} V v, IsOSPProcedure M → stoppingCost M = potential v univ →
        ∀ B : Set V, IsConnectedSubnetwork G B →
          ∃ (e : V → ℝ) (c : Contract v),
            IsPlan e ∧
            (∀ T : Set V, T.Nonempty → T ⊂ B → BlocksTeam M.menu e T) ∧
            prescribedOutcome M e = some c ∧
            c.team = B ∧
            ∀ i ∈ B, c.pay i = shapleyShare v B i) ∧
      (∀ M : Procedure.{0, 0} V v, IsOSPProcedure M → IsReliable M →
        (stoppingCost M = potential v univ ↔
          (∀ c : Contract v, IsEssential M.menu c →
            IsConnectedSubnetwork G c.team ∧ ∀ i ∈ c.team, c.pay i = shapleyShare v c.team i) ∧
          (∀ B : Set V, IsConnectedSubnetwork G B →
            ∃ c : Contract v, IsEssential M.menu c ∧ c.team = B ∧
              ∀ i ∈ B, c.pay i = shapleyShare v B i)))

/-- **Appendix B.3 multi-division examples** (`online_appendix.tex`, App. B.3, lines 443–508):
(a) On `missingLinkProceeds` ($P(N) = 18$), a reliable optimal OSP procedure offers both $(21, 3)$
and $(12, 12)$ for $\{h, a\}$;
(b) an unreliable OSP variant offers $(13, 11)$ and $(11, 13)$ with $R(M) = 17 < 18$;
(c) on `starScaledProceeds` ($P(N) = 46$), an unreliable optimal OSP procedure ($R(M) = 46$) has
two distinct essential divisions, $(12, 12)$ and $(13, 11)$, for the pair $\{h, a\}$. -/
def propSeveralDivisionsSpec : Prop :=
  (potential missingLinkProceeds univ = 18) ∧
  (∃ M : Procedure.{0, 0} StarMember missingLinkProceeds,
    IsOSPProcedure M ∧ IsReliable M ∧ IsLeast (stoppingCosts M) 18 ∧
    ∃ c₁ c₂ : Contract missingLinkProceeds, c₁ ∈ M.menu ∧ c₂ ∈ M.menu ∧
      ¬ IsEssential M.menu c₁ ∧ IsEssential M.menu c₂ ∧
      c₁.team = {.h, .a} ∧ c₂.team = {.h, .a} ∧ c₁.pay .h = 21 ∧ c₂.pay .h = 12) ∧
  (∃ M : Procedure.{0, 0} StarMember missingLinkProceeds,
    IsOSPProcedure M ∧ ¬ IsReliable M ∧ IsLeast (stoppingCosts M) 17 ∧
    IsLeast {s : ℝ | ∃ e : StarMember → ℝ,
      IsPlan e ∧ (∀ c ∈ M.menu, BlocksContract e c) ∧ s = ∑ᶠ i : StarMember, e i} 19 ∧
    ∃ c₁ c₂ : Contract missingLinkProceeds, c₁ ∈ M.menu ∧ c₂ ∈ M.menu ∧
      c₁.team = {.h, .a} ∧ c₂.team = {.h, .a} ∧ c₁.pay .h = 13 ∧ c₂.pay .h = 11) ∧
  (∃ M : Procedure.{0, 0} StarMember starScaledProceeds,
    IsOSPProcedure M ∧ ¬ IsReliable M ∧ IsLeast (stoppingCosts M) 46 ∧
    ∃ c₁ c₂ : Contract starScaledProceeds,
      IsEssential M.menu c₁ ∧ IsEssential M.menu c₂ ∧
      c₁.team = {.h, .a} ∧ c₂.team = {.h, .a} ∧ c₁.pay .h = 12 ∧ c₂.pay .h = 13)

/-! ## 6. Beyond Networks, Boundaries & Cost Sharing (`main.tex` §6; `App. C–D`) -/

/-- **Theorem C.1 (Population monotonic Shapley value)** (`main.tex`, §6; `online_appendix.tex`,
App. C.1, `\ref{thm:pm}`, lines 530–537): for any technology $v$ with $v(\varnothing) = 0$,
positive solo proceeds, and population-monotonic Shapley value, $\max_{M\in\mathcal M} R(M) =
P(N)$, attained by reliable fair invitations, and every targeting order gives a cheapest plan. -/
def thmPopMonotonicOptSpec : Prop :=
  ∀ (V : Type) [Finite V] (v : Set V → ℝ),
    v ∅ = 0 → (∀ i : V, 0 < v {i}) → IsShapleyPopMonotonic v →
      (∀ M : Procedure.{0, 0} V v, IsOSPProcedure M →
        (∃ e : V → ℝ, IsPlan e ∧ prescribedOutcome M e = none ∧
          (∑ᶠ i : V, e i) ≤ potential v univ) ∧
        stoppingCost M ≤ potential v univ) ∧
      (∃ b : DivisionRule v, IsFairDivisionRule v b ∧
        ∀ order : List V, IsOrderOf (univ : Set V) order →
          ∃ M : Procedure.{0, 0} V v,
            IsInvitationsProcedure b univ order M ∧
            IsOSPProcedure M ∧
            IsReliable M ∧
            IsLeast (stoppingCosts M) (potential v univ) ∧
            ∀ σ : Fin (univ : Set V).ncard ≃ V,
              IsPlan (shapleyPlan v σ) ∧
              prescribedOutcome M (shapleyPlan v σ) = none ∧
              (∑ᶠ i : V, shapleyPlan v σ i) = potential v univ)

/-- **Propositions C.2 & C.3 (Sincere invitations and targeting orders)** (`main.tex`, §6;
`online_appendix.tex`, Apps. C.2–C.3, `\ref{prop:sincere}` & `\ref{prop:orders}`):
with $v(\varnothing) = 0$ and positive Shapley shares, population monotonicity of the Shapley value
is necessary and sufficient both for sincere answers to fair invitations to be obviously dominant
in every starting pool and order, and for every Shapley plan to block every fair contract. -/
def propSincereAndOrdersSpec : Prop :=
  ∀ (V : Type) [Finite V] (v : Set V → ℝ),
    v ∅ = 0 → HasPositiveShapleyShares v →
      -- Proposition C.2
      ((∃ b : DivisionRule v, IsFairDivisionRule v b ∧
          ∀ (A₀ : Set V) (order : List V), IsOrderOf A₀ order →
            ∃ M : Procedure.{0, 0} V v,
              IsInvitationsProcedure b A₀ order M ∧
              ∀ (i : V) (t : ℝ), 0 ≤ t →
                IsObviouslyDominant M.protocol (M.prescribed i t) t) ↔
        IsShapleyPopMonotonic v) ∧
      -- Proposition C.3
      ((∀ (σ : Fin (univ : Set V).ncard ≃ V) (T : Set V), T.Nonempty →
          ∃ i ∈ T, shapleyShare v T i ≤ shapleyPlan v σ i) ↔
        IsShapleyPopMonotonic v)

/-- **Appendix C.4 (Fair division without population monotonicity)** (`online_appendix.tex`,
App. C.4, lines 616–631): on `nonPMProceeds` ($1, 4, 5$), the Shapley value is not population
monotonic and $P(N) = 14/3$, yet an OSP procedure reliably implements fair division with
$R(M) = 5 > 14/3$. -/
def propNonPMBoundarySpec : Prop :=
  ¬ IsShapleyPopMonotonic nonPMProceeds ∧
  potential nonPMProceeds univ = 14 / 3 ∧
  ∃ (b : DivisionRule nonPMProceeds) (M : Procedure.{0, 0} StarMember nonPMProceeds),
    IsFairDivisionRule nonPMProceeds b ∧
    IsOSPProcedure M ∧
    ReliablyImplements M b ∧
    IsLeast (stoppingCosts M) 5

/-- **Appendix C.5 (Coordinating menus, strict-last-choice impossibility, and star transfer
boundary)** (`main.tex`, §3, lines 457–465; `online_appendix.tex`, App. C.5, lines 633–700):
(a) Coordinating DP recursion $C(A) = \min_{i \in I(A)} [q_i(A) + C(A \setminus \{i\})]$;
(b) If at some plan $e$ the set of viable teams under a rule $b$ is nonempty and every viable team
is someone's strict last choice, then $b$ admits no reliable implementation even in ex post
equilibrium;
(c) On the star with smaller teams at Nash earnings, $(79, 12, 11)$ admits reliable OSP
implementation (with deterrence cost $26$), while $(79, 13, 10)$ admits no reliable implementation
even in ex post equilibrium. -/
def propCoordinatingAndStrictLastChoiceSpec : Prop :=
  -- (a) Coordinating recursion
  (∀ (V : Type) [Finite V] (v : Set V → ℝ) (norm : DivisionNorm v),
    IsCoordinating norm →
      ∀ A : Set V,
        (permittedInPool norm A = ∅ → deterrenceCost norm A = 0) ∧
        ((permittedInPool norm A).Nonempty →
          IsLeast
            {x : ℝ | ∃ i ∈ activeMembers norm A,
              x = bestOffer norm A i + deterrenceCost norm (A \ {i})}
            (deterrenceCost norm A))) ∧
  -- (b) Strict-last-choice impossibility even in ex post equilibrium
  (∀ (V : Type) [Finite V] (v : Set V → ℝ) (b : DivisionRule v) (e : V → ℝ),
    IsPlan e →
    (∃ (S : Set V) (hS : S.Nonempty), (b.contract S hS).IsViable e) →
    (∀ (S : Set V) (hS : S.Nonempty), (b.contract S hS).IsViable e →
      ∃ i : V, IsStrictLastChoice b e S i) →
    ¬ ∃ M : Procedure.{0, 0} V v, IsExPostEquilibrium M ∧ ReliablyImplements M b) ∧
  -- (c) Star boundary: (79,12,11) reliable OSP (cost 26) vs (79,13,10) impossible in ex post eq.
  (∃ b₁ : DivisionRule starScaledProceeds,
    (∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
      b₁.payOf S hS i = starFullTeamPay 79 12 11 S i) ∧
    (∃ M : Procedure.{0, 0} StarMember starScaledProceeds,
      IsOSPProcedure M ∧ ReliablyImplements M b₁ ∧ IsLeast (stoppingCosts M) 26)) ∧
  (∃ b₂ : DivisionRule starScaledProceeds,
    (∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
      b₂.payOf S hS i = starFullTeamPay 79 13 10 S i) ∧
    ¬ ∃ M : Procedure.{0, 0} StarMember starScaledProceeds,
      IsExPostEquilibrium M ∧ ReliablyImplements M b₂)

/-- **Appendix D (Cost sharing)**. For supermodular $v$ with $v(\varnothing) = 0$, positive solo
proceeds and $B > v(N)$, $K(S) = B|S| - v(S)$ is nondecreasing and submodular. Its Shapley shares
$\xi_i(A) = B - \phi_i(A)$ are cross-monotonic. For a population-monotonic full-menu rule $b$,
the maximum sum of exit charges less $K(N)$ equals $v(N) - C_b(N)$, or $v(N) - P(N)$ under fair
division. The paper invokes Moulin and Shenker (2001) to interpret this maximum as the worst
welfare loss. -/
def propCostSharingEquivSpec : Prop :=
  ∀ (V : Type) [Finite V] (v : Set V → ℝ) (B : ℝ),
    v ∅ = 0 → (∀ i : V, 0 < v {i}) → IsSupermodular v → v univ < B →
      let K : Set V → ℝ := fun S ↦ B * (S.ncard : ℝ) - v S
      K ∅ = 0 ∧
      (∀ S T : Set V, S ⊆ T → K S ≤ K T) ∧
      (∀ S T : Set V, K (S ∪ T) + K (S ∩ T) ≤ K S + K T) ∧
      (∀ (A : Set V) (i : V), i ∈ A → shapleyShare K A i = B - shapleyShare v A i) ∧
      (∀ (T A : Set V), T ⊆ A → ∀ i ∈ T,
        shapleyShare K A i ≤ shapleyShare K T i) ∧
      (∀ (norm : DivisionNorm v),
        norm.menu = {S : Set V | S.Nonempty} →
        IsPopulationMonotonic norm →
        IsGreatest
          {w : ℝ | ∃ σ : Fin (univ : Set V).ncard ≃ V,
            w = (∑ k : Fin (univ : Set V).ncard, (B - norm.pay (remainingPool σ k) (σ k))) -
              K univ}
          (v univ - resilience norm)) ∧
      (potential K univ - K univ = v univ - potential v univ) ∧
      (∀ (norm : DivisionNorm v),
        IsFairDivisionNorm v norm →
        v univ - resilience norm = potential K univ - K univ)

end Deterrence
