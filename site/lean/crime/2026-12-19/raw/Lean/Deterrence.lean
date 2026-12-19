/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.PaperInterface
import Deterrence.ProofInterface

/-!
# Root Certificate Module — `Deterrence` (`v28`)

Prints kernel axiom dependencies for all 19 certified manuscript and online-appendix specifications
of *Strategic Fairness in Criminal Networks* (`v28`)
plus the joint non-vacuity witness `assumptions_nonempty`.
-/

open Deterrence

-- Section 1 & Appendix A.1: LQ equilibrium and walk-gain decomposition
#print axioms certified_propLQEquilibrium
#print axioms certified_propWalksAndGains

-- Sections 1–2 & Appendices A.2, B.2: Star example / Table 1 and linked-pair ex-post bound
#print axioms certified_exStarAndTable1
#print axioms certified_propPairExPostBound

-- Section 3 & Appendices B.1–B.2: Solution-concept hierarchy, sealed reports, PM invitations
#print axioms certified_propOSPImpliesWeakAndExPost
#print axioms certified_propSealedReports
#print axioms certified_propPopMonotonicInvitations

-- Section 4 & Proofs: Lemma 1, Lemma A.2, and Theorem 1
#print axioms certified_lemmaFirstDisagreement
#print axioms certified_lemmaFullTeamRecruitment
#print axioms certified_thmOptimalRecruitment

-- Section 5 & Appendices A.4, B.3: Rule implementation, Theorem 2, Corollary 1, multi-division
#print axioms certified_propReliableRuleImplChar
#print axioms certified_thmEssentialDivisions
#print axioms certified_corConnectedTeams
#print axioms certified_propSeveralDivisions

-- Section 6 & Appendices C–D: Theorem C.1, Props. C.2–C.3, C.4 boundary, C.5, Cost sharing
#print axioms certified_thmPopMonotonicOpt
#print axioms certified_propSincereAndOrders
#print axioms certified_propNonPMBoundary
#print axioms certified_propCoordinatingAndStrictLastChoice
#print axioms certified_propCostSharingEquiv

-- Joint non-vacuity witness
#print axioms assumptions_nonempty
