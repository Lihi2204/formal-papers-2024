# A New Multivariate Primitive from CCZ Equivalence (`arXiv:2405.20968`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, lemmas, propositions, theorems,
remarks, the concrete $\mathbb{F}_5$ toy example, and the Table 1 key-size calculations from
Marco Calderini, Alessio Caminata, and Irene Villa,
*A new multivariate primitive from CCZ equivalence* (`arXiv:2405.20968`), proved under standard
Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *A new multivariate primitive from CCZ equivalence*
- **Author(s)**: Marco Calderini, Alessio Caminata, Irene Villa
- **Copyright**: Copyright © 2024 Marco Calderini, Alessio Caminata, Irene Villa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20968 (`arXiv:2405.20968v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2405_20968` and are re-exported by
[`Papers/arxiv_2405_20968.lean`](Papers/arxiv_2405_20968/):

- [`ANF.lean`](Papers/arxiv_2405_20968/ANF.lean): Algebraic Normal Form (`anf`, `anfEquiv`, `anf_unique`), algebraic degree
  (`algDegScalar`, `algDeg`), affine / EA / CCZ equivalence (Definition 1), linear CCZ
  characterization (Section 2.2), and adjoint-operator component-degree invariance.
- [`Twisting.lean`](Papers/arxiv_2405_20968/Twisting.lean): $t$-twisting (Definition 2), Theorem 1 (invertibility and
  degree bounds), affine and quadratic $T$ specializations (Sections 2.2.1–2.2.2), generic CCZ
  encryption and signature scheme (Section 3.1), and the WLOG identity-linear remark
  (Section 3.2.1).
- [`Pesto.lean`](Papers/arxiv_2405_20968/Pesto.lean): Oil-and-Vinegar polynomials (`ovPolySubmodule`,
  `ovPoly_eval_affine_in_oil`, `finrank_ovPolySubmodule`), Definition 3 (`PestoScheme`),
  polynomial representations (`PestoScheme.twistedPoly`, `PestoScheme.publicPoly`), signing
  reduction to an affine system, Section 4.1 monomial structure and $q^t - 1$ quadratic-component
  lower bound, and the role of `s` (`linearSystem_shape_iff`).
- [`KeySizeCost.lean`](Papers/arxiv_2405_20968/KeySizeCost.lean): Proposition 1 (`finrank_pestoPublicKeySpace`,
  `finrank_pestoSecretKeySpace`), Remark on block-triangular reduced $A_1$
  (`blockLowerAffineSubmodule`, `PestoScheme.publicPoly_head_mem_restrictTotalDegree_two`,
  `finrank_reducedPublicKeySpace`, `finrank_reducedSecretKeySpace`), exact verification of all
  three rows of Table 1 (`table1_keySizes_verified`), and Proposition 2 & decryption cost analysis
  (`directEvalMuls_eq_monomial_cost`, `pestoVerifyMuls_eq`, `pestoSignMulsPaper_eq`,
  `pestoSignMuls_crossTerm_gap`, `pestoDecryptMuls`).
- [`ToyExample.lean`](Papers/arxiv_2405_20968/ToyExample.lean): Section 3.2.4 concrete `Pesto` instance over
  $\mathbb{F}_5$ (`n = 5, m = 4, t = 2, s = 1`), matrix inverses and determinants
  (`toyA₁Mat_mul_inv`, `toyA₂Mat_mul_inv`, `toyA₁_toyA₂_det`), exact polynomial-ring verification
  of all four coordinates of $G(x, y)$ (`toyPestoScheme_twistedPoly_eq`), and unconditional
  joint non-vacuity witness (`toyPestoScheme_nonvacuous`).
- [`Security.lean`](Papers/arxiv_2405_20968/Security.lean): Section 5 security analyses — importance of $A_2$
  (`a2_recovery_inversion`, Section 5.1), isolating quadratic components via $\ker(A^T)$
  (`natCard_deg34Monomials`, `mem_ker_highDegLinMap_iff`, `natCard_ker_highDegLinMap`,
  `pesto_highDegKernel_finrank_ge`, Section 5.2), linear structures (Definition 4
  `IsLinearStructure`, Lemma 1 disproof `linearStructure_not_submodule_general` and sharp repairs,
  Lemma 2 `isLinearStructure_component_affineEquiv_iff` &
  `multiset_card_linearStructures_affineEquiv`, Steps 1–3, Section 5.3), linearization attack for
  $s = 0$ (`linearizationPoly`, `eval_linearizationPoly_publicMap`,
  `linearizationPoly_totalDegree_le_two`, `linearizationPoly_affine_in_input`,
  `linearizationPoly_affine_in_output_of_headDeg_le_one`, Section 5.4), and OV structure of the
  first $t$ coordinates of $G$ (`twistedPoly_head_isOV`, Section 5.5).

## Main Results

| Source section / label (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2.1, Definition 1 (`def:eq`) | `IsAffineEquiv`, `IsEAEquiv`, `IsCCZEquiv`, `IsAffineEquiv.toEA`, `IsEAEquiv.toCCZ`, `isCCZEquiv_refl`, `isCCZEquiv_symm`, `isCCZEquiv_trans` |
| Section 2.2 (linear CCZ) | `linearCCZ_iff_bijective_and_comp`, `linearCCZ_fst_snd_algDeg_le` |
| Section 2.2, Definition 2 (`def:ttwist`) | `twistMatrix`, `twistLinEquiv`, `IsTwistEquiv`, `IsTwistEquiv.toCCZ`, `IsTwistEquiv.symm`, `isTwistOrEq_equivalence` |
| Section 2.2, Theorem 1 (`rem:Tinvertible`, `rem:Tdegree`) | `twistedMapOf`, `twist_graph_eq`, `twist_algDeg_snd_le_max`, `twist_algDeg_snd_le` |
| Section 2.2.1 ($T$ affine) | `affineTwist_bijective`, `twist_of_affine_isEAEquiv` |
| Section 2.2.2 ($T$ quadratic) | `quadTwist_bijective`, `quadTwist_inv_algDeg_le_two`, `quadTwist_algDeg_le_four` |
| Section 3.1 (generic CCZ scheme) | `GenericCCZScheme`, `GenericCCZScheme.publicMap_isCCZEquiv_centralMap`, `GenericCCZScheme.mem_decryptSet_iff`, `GenericCCZScheme.verifySignature_signFromPreimage`, `GenericCCZScheme.surjective_publicMap_iff` |
| Section 3.2.1 Remark (WLOG $L = \mathrm{id}$) | `publicMap_wlog_identity_linear` |
| Section 3.2.2–3.2.3, Eq. (4) & Def. 3 (`eq:OVmaps`, `def:Pesto`) | `ovPolySubmodule`, `ovPoly_eval_affine_in_oil`, `finrank_ovPolySubmodule`, `PestoScheme`, `PestoScheme.signing_reduces_to_affine_system`, `linearSystem_shape_iff` |
| Section 3.2.4 (`toyexample`) | `toyPestoScheme`, `toyA₁_toyA₂_det`, `toyPestoScheme_twistedPoly_eq`, `toyPestoScheme_nonvacuous` |
| Section 4.1 Remark & component degrees | `PestoScheme.twistedPoly_head_monomials`, `twisted_quad_weightedDegree_le_four`, `PestoScheme.card_nonzero_components_deg_le_two_ge` |
| Section 4.2, Proposition 1 (`prop:pestokeysize`) | `finrank_pestoPublicKeySpace`, `finrank_pestoSecretKeySpace` |
| Section 4.3, Proposition 2 & decryption remark | `directEvalMuls_eq_monomial_cost`, `directEvalMuls_one`, `directEvalMuls_two`, `pestoVerifyMuls_eq`, `pestoSignMulsPaper_eq`, `pestoSignMuls_crossTerm_gap`, `pestoDecryptMuls` |
| Section 5.1 (importance of $A_2$) | `a2_recovery_inversion` |
| Section 5.2 (`sec:isolatingquadratic`, `rmk:A1 reduced`, `tab:sizekeys`) | `natCard_deg34Monomials`, `mem_ker_highDegLinMap_iff`, `natCard_ker_highDegLinMap`, `pesto_highDegKernel_finrank_ge`, `PestoScheme.publicPoly_head_mem_restrictTotalDegree_two`, `finrank_reducedPublicKeySpace`, `finrank_reducedSecretKeySpace`, `table1_keySizes_verified` |
| Section 5.3, Def. 4 & Lemma 1 (`def:lin.struct`) | `discreteDeriv`, `IsLinearStructure`, `linearStructureAddSubgroup`, `linearStructurePrimeFieldSubmodule`, `linearStructurePrimeSubfieldSubmodule`, `linearStructureSubmoduleOfAlgDegLeTwo`, `linearStructure_not_submodule_general` |
| Section 5.3, Lemma 2 (`lemma:linearstructures`) & Steps 1–3 | `discreteDeriv_component_affineEquiv`, `isLinearStructure_component_affineEquiv_iff`, `multiset_card_linearStructures_affineEquiv`, `step1_common_linearStructures`, `step2_intersection_linearStructures`, `step3_partial_recovery_A2`, `step3_t_eq_one_first_column` |
| Section 5.4 (linearization attack, $s = 0$) | `linearizationPoly`, `eval_linearizationPoly_publicMap`, `linearizationPoly_totalDegree_le_two`, `linearizationPoly_affine_in_input`, `linearizationPoly_affine_in_output_of_headDeg_le_one` |
| Section 5.5 (`subsec:knownUOVattacks`) | `twistedPoly_head_isOV` |

Note: Section 5.6 and Section 6 (`\label{sec:algebraicattack}`,
Tables 2–3) report empirical Magma Gröbner-basis experiments and heuristic security parameter
selection rather than mathematical theorems, so they lie outside formal proof scope (the
parameter-table key sizes of Table 1 are verified algebraically in `table1_keySizes_verified`).

## Formalization Notes

During formalization of `arXiv:2405.20968` (`main.tex`), we
recorded six mathematical clarifications where the literal compiled text requires minor
sharpening; each case is repairable without affecting any downstream results of the paper:

1. **Lemma 1 (Section 5.3, `main.tex:805–820`) — linear structures over non-prime finite fields**:
   The text states that the linear structures of an arbitrary function
   $f : \mathbb{F}_q^n \to \mathbb{F}_q$ form an $\mathbb{F}_q$-vector subspace, relying at
   `main.tex:814–815` on the implication that $D_{e_1} g$ constant forces
   $g(x_1, \dots, x_n) = \alpha x_1 + h(x_2, \dots, x_n)$. Over non-prime finite fields
   ($q = p^k, k \ge 2$), additive polynomials such as $x_1^p - x_1$ have degree $p < q$ and
   period $1$, so the literal statement fails in general.
   - *Disproof*: `Papers.arxiv_2405_20968.linearStructure_not_submodule_general` constructs
     $f(x_1, x_2) = (x_1^2 + x_1) x_2$ over $\mathbb{F}_4$, where $(1, 0)$ is a linear structure
     ($D_{(1, 0)} f \equiv 0$) while $(\omega, 0) = \omega \cdot (1, 0)$ ($\omega \notin
     \mathbb{F}_2$) is not ($D_{(\omega, 0)} f(x_1, x_2) = x_2$).
   - *Sharp repairs*: linear structures always form an additive subgroup
     (`linearStructureAddSubgroup`) and an $\mathbb{F}_p$-subspace over every finite field
     (`linearStructurePrimeSubfieldSubmodule`), a full $\mathbb{F}_q$-subspace over every prime
     field (`linearStructurePrimeFieldSubmodule`), and a full $\mathbb{F}_q$-subspace over **every**
     finite field (including $\mathbb{F}_{2^6}, \mathbb{F}_{2^8}$) whenever
     $\deg(f) \le 2$ (`linearStructureSubmoduleOfPolyDegLeTwo`,
     `linearStructureSubmoduleOfAlgDegLeTwo`), which is the exact quadratic regime used by
     Section 5.3 Steps 1–3. Lemma 2 and Steps 1–3 hold verbatim over every finite field.

2. **Definition 2 (Section 2.2, `main.tex:259`) — symmetry vs. equivalence relation of $t$-twist**:
   The identity $M_t = M_t^T = M_t^{-1}$ (`twistMatrix_transpose`, `twistMatrix_mul_self`) makes
   the raw $t$-twist relation $\mathcal{G}_G = M_t(\mathcal{G}_F)$ symmetric
   (`IsTwistEquiv.symm`), not reflexive or transitive for $t \ge 1$.
   - *Witness*: `Papers.arxiv_2405_20968.not_isTwistEquiv_refl_and_trans_counterexample` shows
     that $F(x) = x + 1$ over $\mathbb{F}_3$ ($n = m = t = 1$) satisfies
     `IsTwistEquiv F G` and `IsTwistEquiv G F` (for $G(x) = x - 1$) while `¬ IsTwistEquiv F F`.
   - *Repair*: the reflexive closure `F = G ∨ IsTwistEquiv htn htm F G` is an equivalence relation
     (`isTwistOrEq_equivalence`), and `IsTwistEquiv` implies CCZ equivalence (`IsTwistEquiv.toCCZ`).

3. **Theorem 1 (Section 2.2, `main.tex:283–285`) — boundary case $t = 0$**:
   Definition 2 allows $0 \le t \le \min(n, m)$. When $t = 0$, $T_y^{-1} : \mathbb{F}_q^0 \to
   \mathbb{F}_q^0$ has algebraic degree $d = 0$, whereas $U$ can have degree $d' \ge 1$, so
   $\deg(G) = d' > 0 = d \cdot d'$.
   - *Witness*: `Papers.arxiv_2405_20968.twist_algDeg_zero_counterexample` ($n = m = 1, t = 0$,
     $U(y) = y$ over $\mathbb{F}_2$).
   - *Sharp bounds*: `twist_algDeg_snd_le_max` proves $\deg(U \circ (T_y^{-1}, y)) \le
     \max(d, 1) \cdot d'$ for all $0 \le t \le \min(n, m)$, and `twist_algDeg_snd_le` recovers
     the literal bound $d \cdot d'$ whenever $1 \le t$ (since `one_le_algDeg_twistInv` gives
     $1 \le d$).

4. **Section 2.2.1 (`main.tex:304–305`) — affine $T$ yields EA equivalence rather than right-composition**:
   For $T(x, y) = \ell(x) + \phi(y)$ with $A(x, y) = (\ell^{-1}(x) - \ell^{-1}(\phi(y)), y)$, the
   composition $(F \circ A)(x, y) = (x, U(\ell^{-1}(x) - \ell^{-1}(\phi(y)), y))$ differs from
   $G(x, y) = (\ell^{-1}(x) - \ell^{-1}(\phi(y)), U(\ell^{-1}(x) - \ell^{-1}(\phi(y)), y))$ on
   the first $t$ coordinates unless $\ell = \mathrm{id}$ and $\phi = 0$.
   - *Witness*: `Papers.arxiv_2405_20968.twist_of_affine_ne_comp_counterexample`.
   - *Repair*: `twist_of_affine_isEAEquiv` shows $G = F \circ A + B$ with the explicit affine map
     $B(x, y) = (\ell^{-1}(x) - \ell^{-1}(\phi(y)) - x, 0)$, establishing EA equivalence as stated.

5. **Proposition 2 (Section 4.3, `main.tex:664–692`) — cross-term multiplications in OV signing**:
   In Equation `(4)`, substituting $x \in \mathbb{F}_q^t$ and
   $(y_1, \dots, y_s) \in \mathbb{F}_q^s$ into each equation of $U$ also evaluates the $x$–$y$
   cross terms and the vinegar–oil cross terms $\beta_{jk} z_j y_k$, beyond the separated
   quadratic blocks counted by $(m - t)(\mathfrak{m}_2(t) + \mathfrak{m}_2(s))$.
   - *Formal comparison*: `pestoSignMulsPaper_eq` verifies the paper's additive step formula, while
     `pestoSignMuls_crossTerm_gap` proves that exact sequential partial evaluation exceeds it by
     $(m - t)(ts + (n - t - s)(t + s))$ multiplications and simultaneous direct evaluation exceeds
     it by $(m - t)(2ts + (n - t - s)(t + s))$ multiplications (witnessed concretely as `16` and
     `20` extra multiplications on the Toy Example parameters in
     `pestoSignMuls_toyExample_strict_gap`).

6. **Minor typographical notes**:
   - In Section 5.2 (`main.tex:736`), the degree-3/4 coefficient matrix $A$ is described as having
     "$n$ rows and $|\Delta|$ columns", whereas $G_{\mathrm{pub}}$ consists of $m$ equations and
     the kernel vectors lie in $\mathbb{F}_q^m$; `highDegMatrix` and `highDegLinMap` use the
     intended dimensions $m \times |\Delta|$.
   - In Section 3.2.4 (`main.tex:512`), the domain of $\mathfrak{q}$ is printed as $\mathbb{F}_5^4$
     rather than $\mathbb{F}_5^3$ (matching $y = \{y_1, y_2, y_3\}$ on `main.tex:511`); `toyQPoly`
     uses $\mathbb{F}_5^3 \to \mathbb{F}_5^2$.
