# Lean 4 verification of *Strategic Fairness in Criminal Networks* (v28)

Constantine Sorokin, Alexander Nesterov and Alexei Savvateev · December 2026

## 1. What Lean verifies

The package proves 19 formal statements covering the main theoretical results and selected examples in the paper and online appendix. Section 3 maps each statement to the paper. Section 4 separates the formal results from the Python computations and the welfare interpretation in Appendix D.

The additional theorem `assumptions_nonempty` gives a concrete instance. On the three-member star with $\eta = 1/2$, Shapley shares are positive and population monotonic. Offering those shares to $h,a,b$ in that order gives a reliable OSP procedure whose minimum stopping cost is the potential. The theorem uses the original network units. Example 1 and Table 1 multiply monetary amounts by six.

## 2. How to reproduce the checks

With Git and the Lean toolchain manager `elan` installed, run these commands in a POSIX shell from the root of the replication package. Use the supplied `lean-toolchain` and `lake-manifest.json` to reproduce the versions used here. The first run needs internet access to fetch any missing dependencies.

```sh
cd Lean
lake exe cache get
lake build
lake env lean Deterrence.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v Deterrence
```

- `lake exe cache get` downloads precompiled Mathlib dependencies. Skip this step if they are already available. The project uses Lean 4.33.1 and Mathlib v4.33.1 at commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- `lake build` compiles the project. The v28 build completed all 1,790 jobs without errors or warnings. The 15 project modules contain no unfinished proofs, custom axioms or uses of `native_decide`.
- `lake env lean Deterrence.lean` prints the axiom dependencies even on a cached build. Each of the 19 results and the star example uses only `propext`, `Classical.choice` and `Quot.sound`.
- The last command replays the declarations in all 15 project modules through Lean's kernel against their imports. Limiting the replay to two threads reduces memory use. Expect one line per module and a successful exit.

### Reading the formal statements

Start with [PaperInterface.lean](Deterrence/PaperInterface.lean). Each definition ending in `Spec` states one claim or a group of related claims. The file imports only the model definitions. [ProofInterface.lean](Deterrence/ProofInterface.lean) supplies a theorem of exactly that type for each entry and proves the star example. [Deterrence.lean](Deterrence.lean) prints the axioms.

| Definitions | Contents |
| --- | --- |
| [Defs.lean](Deterrence/Defs.lean) | Networks, proceeds, Shapley shares, potential, fixed divisions and coordination |
| [Defs/Recruitment.lean](Deterrence/Defs/Recruitment.lean) | Contracts, extensive forms, solution concepts, reliability, stopping costs and invitations |
| [Defs/Examples.lean](Deterrence/Defs/Examples.lean) | The three-member star, linked pair, one-link network and the technology with proceeds 1, 4 and 5 |

### Module dependencies

Each row lists the other project modules imported directly by the module on the left. The common prefix `Deterrence.` is omitted.

```text
Defs              ← Mathlib only
Defs.Recruitment  ← Defs
Defs.Examples     ← Defs, Defs.Recruitment
PaperInterface    ← Defs, Defs.Recruitment, Defs.Examples
Foundation        ← Defs
Shapley           ← Foundation
Networks          ← Shapley
NetworkExtras     ← Networks
CostSharing       ← Defs.Recruitment, Foundation, Shapley
Recruitment       ← Defs.Examples, Defs.Recruitment, Shapley
Connected         ← NetworkExtras, Recruitment
Technologies      ← Defs.Examples, Recruitment
ExamplesV28       ← CostSharing, Defs.Examples, NetworkExtras, Recruitment
ProofInterface    ← PaperInterface, NetworkExtras, Recruitment, CostSharing,
                    Connected, Technologies, ExamplesV28
Deterrence        ← PaperInterface, ProofInterface
```

## 3. Coverage by result

| Paper Result & v28 Source Locator | `PaperInterface.lean` Spec | Theorem and proof module | Scope |
| :--- | :--- | :--- | :--- |
| **LQ equilibrium uniqueness, Nash earnings & monotonicity** (`main.tex` §1, eq. `\eqref{eq:lq}`) | `propLQEquilibriumSpec` | `certified_propLQEquilibrium` (`Networks`, `NetworkExtras`) | Exact (polarization bound in `Networks`) |
| **Prop. A.1: Walks, gains, Shapley/potential/drop, eq. `\eqref{eq:strict}`** (`main.tex` Proofs; `App. A.1`) | `propWalksAndGainsSpec` | `certified_propWalksAndGains` (`Networks`, `NetworkExtras`) | Exact |
| **Example 1, Figure 1, Table 1 & App. A.2 optimality** (`main.tex` §§1–2; `App. A.2`) | `exStarAndTable1Spec` | `certified_exStarAndTable1` (`ExamplesV28`) | Efforts, proceeds, shares, the four minimum costs and strict optimality of the fair full-team division with smaller teams at Nash earnings. The first-target columns and complete lists of cheapest plans are checked separately in Python. |
| **Linked-pair ex-post bound ($R(M) \le 15$)** (`main.tex` §2; `App. B.2`) | `propPairExPostBoundSpec` | `certified_propPairExPostBound` (`Recruitment`) | Exact |
| **OSP $\implies$ weak dominance $\implies$ ex post** (`App. B.1`) | `propOSPImpliesWeakAndExPostSpec` | `certified_propOSPImpliesWeakAndExPost` (`Recruitment`) | Exact |
| **Sealed reports vs. invitations (Table B.1)** (`main.tex` §3; `App. B.2`) | `propSealedReportsSpec` | `certified_propSealedReports` (`ExamplesV28`) | Existential separation (simultaneous sealed-report witness `sealedProcedure` in `ExamplesV28`) |
| **Population-monotonic rules admit reliable OSP invitations** (`main.tex` §3) | `propPopMonotonicInvitationsSpec` | `certified_propPopMonotonicInvitations` (`Recruitment`) | Exact |
| **Lemma 1 (First disagreement)** (`main.tex` Proofs, `\ref{lem:first}`) | `lemmaFirstDisagreementSpec` | `certified_lemmaFirstDisagreement` (`Recruitment`) | Exact |
| **Lemma A.2 (Viable full-team contract)** (`App. A.2`, `\ref{lem:everyone}`) | `lemmaFullTeamRecruitmentSpec` | `certified_lemmaFullTeamRecruitment` (`Recruitment`) | Exact |
| **Theorem 1 (Optimal recruitment)** (`main.tex` §4, `\ref{thm:main}`) | `thmOptimalRecruitmentSpec` | `certified_thmOptimalRecruitment` (`Connected`, `Recruitment`) | Exact |
| **Reliable rule implementation via essential contracts** (`main.tex` §5) | `propReliableRuleImplCharSpec` | `certified_propReliableRuleImplChar` (`Recruitment`) | Exact |
| **Theorem 2 (Essential divisions)** (`main.tex` §5, `\ref{thm:essential}`) | `thmEssentialDivisionsSpec` | `certified_thmEssentialDivisions` (`Recruitment`) | Exact |
| **Corollary 1 (Connected teams)** (`main.tex` §5, `\ref{cor:connected}`; `App. A.4`) | `corConnectedTeamsSpec` | `certified_corConnectedTeams` (`Connected`) | Exact |
| **App. B.3 multi-division procedures** (`App. B.3`, 3 concrete procedures) | `propSeveralDivisionsSpec` | `certified_propSeveralDivisions` (`ExamplesV28`) | Existence of the three procedures with the stated stopping costs, reliability and specified menu or essentiality properties. Section 4 covers additional checks on their outcomes. |
| **Theorem C.1 (Population monotonic Shapley value)** (`main.tex` §6; `App. C.1`) | `thmPopMonotonicOptSpec` | `certified_thmPopMonotonicOpt` (`Recruitment`) | Exact |
| **Propositions C.2 & C.3 (Sincere invitations & targeting orders)** (`App. C.2–C.3`) | `propSincereAndOrdersSpec` | `certified_propSincereAndOrders` (`Technologies`) | Exact |
| **App. C.4 non-PM `1-4-5` boundary ($R = 5 > 14/3$)** (`App. C.4`) | `propNonPMBoundarySpec` | `certified_propNonPMBoundary` (`Technologies`) | Exact |
| **App. C.5 coordinating recursion, strict-last-choice ex-post impossibility, and `(79,12,11)` vs. `(79,13,10)`** (`main.tex` §3; `App. C.5`) | `propCoordinatingAndStrictLastChoiceSpec` | `certified_propCoordinatingAndStrictLastChoice` (`CostSharing`, `ExamplesV28`) | Exact |
| **Cost sharing** (`App. D`) | `propCostSharingEquivSpec` | `certified_propCostSharingEquiv` (`CostSharing`) | Properties of the cost function, Shapley cost shares, maximum over exit orders and potential identity. See Section 4 for the welfare interpretation. |

## 4. Scope and independent checks

### Appendix D and welfare

Let $v$ be supermodular with $v(\varnothing)=0$ and positive solo proceeds. For $B>v(N)$, set $K(S)=B|S|-v(S)$. For a fixed population-monotonic division $b$ on the full menu, Lean proves

$$
\max_\pi \sum_i [B-b_i(A_i^\pi)]-K(N)=v(N)-C_b(N).
$$

Here $A_i^\pi$ is the remaining pool at member $i$'s exit. Under fair division the expression equals $P_K(N)-K(N)=v(N)-P(N)$. Appendix D invokes Moulin and Shenker (2001) to identify the maximum over exit orders with the supremum of welfare loss over willingness-to-pay profiles. That identification, including service at equality, is external to this formalization.

The last example in Appendix D allows the division to depend on earlier replies. At losses $(1,4,1)$, realized welfare is 2 and the best feasible welfare is 21. The loss at this profile is therefore **19**, exceeding $v(N)-R(M)=9$.

### Python replication

From the root of the replication package, run `python3 scripts/run_checks.py` with Python 3.9 or later and NumPy. The two scripts provide different kinds of evidence.

- **Exact arithmetic.** [v28_checks.py](../scripts/checks/v28_checks.py) runs 367 checks using the Python standard library. It verifies the first-target costs in Table 1 and the complete lists of cheapest plans in Appendix A.2. There are four such plans under Nash earnings, four under the modest transfer, one under equal division and five under Shapley shares. When both Nash earnings and equal division are offered, exactly four plans block all contracts at cost 49. The script also checks the two specific exceptions in Appendix A.3, the realized divisions in Appendix B.3, the 27 versus 26 comparison in Appendix C.5 and the welfare calculation above. Tests on finite grids concern the profiles examined.
- **Numerical comparisons.** [v28_networks.py](../scripts/checks/v28_networks.py) enumerates the 979 connected, nonregular, simple unweighted graphs on four to seven vertices up to isomorphism. At each of the two default strengths, 0.3 and 0.8, it computes equilibrium efforts and targeting costs in floating point with NumPy. It treats $x$ and $y$ as tied when $|x-y| \le 10^{-9}\max(1,|x|,|y|)$. These results are numerical evidence for Appendix A.3.

### Modeling details

- **Private messages and perfect recall.** The protocol is a deterministic game tree of bounded depth. Action sets can be infinite. At a given information set, a member recalls her own earlier information sets and actions.
- **Obvious dominance.** Appendix B.1 compares continuation payoffs at an earliest departure. Perfect recall allows the opponents' earlier actions to be changed to reach a given history without changing their actions thereafter. This preserves the set of possible continuation payoffs even when the full strategy profiles differ. In [Recruitment.lean](Deterrence/Recruitment.lean), `isObviouslyDominant_iff_forall` proves the equivalence between the supremum–infimum inequality and the pointwise payoff comparisons. The relevant payoff sets are nonempty and bounded.
- **Contracts and stopping costs.** Payments to nonmembers are set to zero so each contract has a unique representation. With finitely many members and voluntary participation, assigning everyone the larger of zero and the maximum team proceeds stops recruitment. Stopping costs thus form a nonempty set bounded below by zero. The optimality statements use `IsLeast` to certify attainment.
- **Invitations.** The tree records the history of public replies. A refusal permanently removes one member and restarts invitations. The depth bound $(n+1)^2$ leaves enough steps for all rounds in a pool of $n$ members.
- **Examples.** The sealed-report and multiple-division statements certify the existence of procedures with the properties in Section 3 of this report. [ExamplesV28.lean](Deterrence/ExamplesV28.lean) constructs the procedures. The Python checks also cover the outcomes and blocking cost of the third procedure in Appendix B.3.
- **Earlier code.** The network and cooperative-game foundations reuse modules from v19. Some comments in `Defs.lean` retain earlier section numbers. The mapping above follows v28.
