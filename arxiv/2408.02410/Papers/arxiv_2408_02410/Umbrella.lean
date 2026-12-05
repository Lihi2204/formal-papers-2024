module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Papers.arxiv_2408_02410.Asymptotics
public import Papers.arxiv_2408_02410.ClassicalAndZero
public import Papers.arxiv_2408_02410.EquilibriumFormula
public import Papers.arxiv_2408_02410.GeneralESS
public import Papers.arxiv_2408_02410.GeneralProposer
public import Papers.arxiv_2408_02410.Model
public import Papers.arxiv_2408_02410.Replicator
public import Papers.arxiv_2408_02410.ResponderComplementarity
public import Papers.arxiv_2408_02410.SubgamePerfectEquilibrium
public import Papers.arxiv_2408_02410.TwoByTwo

/-!
# Fairness in Multi-Proposer-Multi-Responder Ultimatum Game (`arXiv:2408.02410v1`)

Formalization of Hana Krakovská, Rudolf Hanel, and Mark Broom, *"Fairness in
Multi-Proposer-Multi-Responder Ultimatum Game"* (`arXiv:2408.02410v1`, 2024), carried out under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2408_02410.Model`: two-stage Multi-Proposer-Multi-Responder Ultimatum Game
  strategy spaces $[0, 1]^K$ and $(\Delta_{K+1})^L$, conditional realized payoffs, expected
  payoffs, combinatorial tie-breaking weights, and multilinear stage-game bridges.
- `Papers.arxiv_2408_02410.ClassicalAndZero`: subgame-perfect Nash equilibrium (SPNE) and
  normal-form Nash definitions, classical $(1, 1)$ and $(1, L)$ / $(K, 1)$ specializations,
  responder subgame Nash characterizations, and zero-offer SPNE existence iff $K \le L$.
- `Papers.arxiv_2408_02410.TwoByTwo`: $2 \times 2$ responder payoffs, Scenarios 0/A/B/C/D
  classification, Table 1 payoff matrix, SI Theorem 1 unique pairwise ESS, proposer best
  response, quartic fixed-point roots $\{0, 1/2, -3 \pm \sqrt{7}\}$, unique non-degenerate SPNE
  $(1/2, 1/2)$ with equal payoffs $3/8$, and the responder coordination paradox.
- `Papers.arxiv_2408_02410.Replicator`: 3-type replicator ODEs, complete classification of
  simplex rest points into unstable vertices and the invariant equilibrium line $l^*$, equal
  payoffs along $l^*$, and Fréchet Jacobian eigenvalue stability analysis.
- `Papers.arxiv_2408_02410.ResponderComplementarity`: SI Lemmas 1–2, $K = 3, L = 2$ asymmetric
  responder Nash continuum, and existence and uniqueness of the responder complementarity
  equilibrium $p^*$ via $h(p_K) = 1$.
- `Papers.arxiv_2408_02410.GeneralESS`: SI Theorem 2 unique constrained multiplayer ESS in the
  $L$-player responder subgame (both sorted and arbitrary offer profiles in $[0, 1]^K \setminus
  \{0\}$), `responderESSContingentStrategy`, and sharp exact level-$1$ threshold $s_K \le L s_{K-1}$
  (with strict level-$0$ boundary witness at $K = 2, L = 2, s = (1/4, 1)$).
- `Papers.arxiv_2408_02410.GeneralProposer`: SI Lemmas 3–4, SI Theorem 3 symmetry, existence
  witness, and exact characterization of interior proposer criticality solutions ($p_i = 1/K$,
  $s_i = s^*(K, L)$), exact `HasDerivAt` formulas for $f$, $f_L$, and $f_0^{-1}$, and SI
  Proposition 1 strict second-derivative negativity at equilibrium.
- `Papers.arxiv_2408_02410.SubgamePerfectEquilibrium`: implicit-function `HasDerivAt` bridges for
  first and second proposer payoff derivatives along unilateral deviations, strict global $[0, 1]$
  best-response optimality of $s^*(K, L)$, and general $(K, L)$ extensive-form subgame-perfect Nash
  equilibrium existence and uniqueness (`isSubgamePerfectEquilibrium_equilibriumOffer`,
  `existsUnique_isSubgamePerfectEquilibrium`).
- `Papers.arxiv_2408_02410.EquilibriumFormula`: closed-form symmetric equilibrium offer
  $s^*(K, L)$, equilibrium payoffs $\Pi_P^*, \Pi_R^*$, bounds $s^*(K, L) \in (0, 1)$, explicit
  small-$(K, L)$ tables, and comparative statics in $K$ and $L$.
- `Papers.arxiv_2408_02410.Asymptotics`: balanced large-market limits $K = cL$ as $L \to \infty$,
  monotone competition curves, equal-responder benchmark $s_c^* = e^{-1/c}$ at $c = 1$ ($e^{-1}
  \approx 36.79\%$), unique fair equity ratio $c^* \in (0.871, 0.873)$ with equal payoff
  $e^{-1/c^*} \approx 0.318$, and proposer entry-cost shifts $c(k) < c^*$.

See `Papers/arxiv_2408_02410/README.md` for scope and module mapping, and
`README.md#formalization-notes` for two verified source discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

end Papers.arxiv_2408_02410
