# Hodge Theory for Entanglement Cohomology (`arXiv:2410.12529v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, with
zero additional axioms, megatheorems, or unproved hypotheses) of:

> Christian Ferko, Eashan Iyer, Kasra Mossayebi, and Gregor Sanfey, *"Hodge Theory for
> Entanglement Cohomology"*, `arXiv:2410.12529v4` (2025), *Phys. Rev. A* **111**, 032422 (2025).

## Source & Attribution

- **Title**: *Hodge Theory for Entanglement Cohomology*
- **Author(s)**: Christian Ferko, Eashan Iyer, Kasra Mossayebi, Gregor Sanfey
- **Copyright**: Copyright © 2025 Christian Ferko, Eashan Iyer, Kasra Mossayebi, Gregor Sanfey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12529 (`arXiv:2410.12529v4`); Phys.Rev.A 111 (2025) 3, 032422
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Verification

All definitions, constructions, lemmas, propositions, theorems, corollaries, and concrete examples
across Sections 1–4 and Appendix A of `arXiv:2410.12529v4` are formalized inside
`namespace Papers.arxiv_2410_12529` and verified under standard Lean axioms. Section 5
(*Conclusion*) surveys open directions for future work (infinite-dimensional quantum field theory,
mixed-state canonical purifications, generative effects on preorders, and exploratory machine
learning) without stating mathematical theorems.

## Module Map

- `Papers/arxiv_2410_12529.lean`: Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2410_12529/Basic.lean` (Section 2.1 & Appendix A): Finite-dimensional multipartite
  Hilbert spaces, product and entangled pure states, pure and mixed density matrices, trace-purity
  characterizations, support projections $s_\rho$, partial traces, compatibility of supports
  $(s_A \otimes s_B) s_{AB} = s_{AB} = s_{AB}(s_A \otimes s_B)$, support-sandwich operator
  restrictions $\mathcal{O}|_\rho = s_\rho \mathcal{O} s_\rho$, and entanglement $k$-forms
  $\Omega^k(\rho)$.
- `Papers/arxiv_2410_12529/Defs.lean` (Section 2.1 Eqs. (30)–(31) & Section 2.2): Shuffle signs,
  the shuffled wedge-tensor product $\widehat{\otimes}$, coboundary operators $d^0$ and $d^m$,
  bipartite and tripartite coboundary formulas, nilpotency $d^{k+1} \circ d^k = 0$, closed and
  exact form submodules, and entanglement cohomology $H^k(\rho)$.
- `Papers/arxiv_2410_12529/SchmidtDecomposition.lean` (Section 2.2 Eqs. (39)–(40), Section 2.3 &
  Appendix A): Canonical Schmidt decompositions across arbitrary bipartite subsystem cuts
  $(I, I^c)$, Lemma 2.1 ($\dim \mathrm{im}(\rho_I) = \dim \mathrm{im}(\rho_{I^c})$), Corollary 2.1
  ($\dim \Omega^k(\rho) = \dim \Omega^{n-k}(\rho)$), the bipartite first cohomology dimension
  formula $\dim H^1(\rho_{AB}) = 2(S^2 - 1)$, and entanglement detection ($H^1(\rho_{AB}) = 0 \iff
  S = 1 \iff \ket{\psi_{AB}}$ is a product state).
- `Papers/arxiv_2410_12529/WedgeProduct.lean` (Section 3.2, Part 1): Wedge product $\wedge$ on
  entanglement forms, bipartite $1$-form formula, graded commutativity, associativity, and the
  graded Leibniz rule $d(\omega \wedge \eta) = (d\omega) \wedge \eta + (-1)^p \omega \wedge
  (d\eta)$ endowing $\bigoplus_k \Omega^k(\rho)$ with a differential graded algebra structure.
- `Papers/arxiv_2410_12529/HodgeStar.lean` (Section 3.1): Canonical partial isometries across
  subsystem cuts, uniqueness and phase invariance across orthonormal Schmidt decompositions, the
  conjugate-linear Hodge star $\ast : \Omega^k(\rho) \to \Omega^{n-k}(\rho)$, and the involution
  $\ast\ast = (-1)^{k(n-k)}$.
- `Papers/arxiv_2410_12529/HilbertCochain.lean` (Section 3.2 Eqs. (92)–(93) & Section 3.3, Part 1):
  Abstract Hodge theory for $\mathbb{Z}$-indexed cochain complexes of finite-dimensional complex
  Hilbert spaces: adjoint codifferentials $\delta = d^\dagger$, $\delta \circ \delta = 0$, Lemma 3.1
  (unique norm-minimizing harmonic representatives), Theorem 3.1 (Hodge isomorphism
  $\mathrm{Harm}^i \simeq_{\mathbb{C}} H^i$), Theorem 3.2 (orthogonal Hodge decomposition), and the
  Hodge Laplacian kernel equivalence $\Delta\omega = 0 \iff d\omega = 0 \wedge \delta\omega = 0$.
- `Papers/arxiv_2410_12529/HodgeInnerProduct.lean` (Section 3.2, Part 2): The Hodge inner product
  $\langle \omega, \eta \rangle = \mathrm{tr}((\omega \wedge \ast \eta)|_\rho)$, Schmidt-basis
  component formula, flat entanglement spectrum trace formula, positive-definiteness, Hilbert space
  structure on $\Omega^k(\rho)$, and the explicit codifferential identity
  $\delta = c_{n, k}(-1)^{n(k+1)} \ast d \ast$.
- `Papers/arxiv_2410_12529/GhzCohomology.lean` (Section 1 Eqs. (3)–(4) & Section 3 Eqs. (66)–(67)):
  Poincaré polynomials $P_{n-2}(x)$, tripartite $\ket{\mathrm{GHZ}}$ and $\ket{W}$ states with
  local-unitary, SLOCC, and separable-channel inequivalence, closed-form entanglement cohomology
  dimensions for generalized $n$-qubit $\ket{\mathrm{GHZ}_n}$ states for all $n \ge 2$, and exact
  evaluations of $P_0, P_1, P_2, P_3, P_4$.
- `Papers/arxiv_2410_12529/HodgeTheory.lean` (Section 3.3, Part 2): Specialization of Hilbert
  cochain Hodge theory to entanglement cohomology, generic $\dim \mathrm{im}(d^0) = 1$, endpoint
  vanishing $H^0(\rho) = 0$ and $H^n(\rho) = 0$, Theorem 3.3 (Hodge duality
  $\mathrm{Harm}^k(\rho) \simeq \mathrm{Harm}^{n-k}(\rho)$), Corollary 3.1
  ($\dim H^k(\rho) = \dim H^{n-k}(\rho)$), and palindromic symmetry of `poincarePolynomial`.
- `Papers/arxiv_2410_12529/GnsComparison.lean` (Section 3 Eq. (68) & Section 3.3 Further remarks
  Eqs. (122)–(125)): GNS right-restriction $\mathcal{O}\|_{\rho} = \mathcal{O} s_\rho$, trace
  comparison, failure of left support absorption, GNS cochain complex, and failure of Poincaré
  polynomial symmetry on $\ket{\mathrm{GHZ}_3}$.
- `Papers/arxiv_2410_12529/Examples.lean` (Section 4): Worked two-qubit comparison of the product
  state $\ket{\psi^{(P)}}$ and EPR state $\ket{\psi^{(E)}}$, including $H^1(\rho^{(P)}) = 0$,
  $\dim H^1(\rho^{(E)}) = 6$, the six explicit harmonic basis representatives of $H^1(\rho^{(E)})$,
  and explicit Hodge star and inner-product formulas.
