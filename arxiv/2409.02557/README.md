# Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity (`arXiv:2409.02557`)

Lean 4 formalization of Viktor Abramov, *Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity* (`arXiv:2409.02557`). All definitions, theorems, and examples in the compiled manuscript (`main.tex`, lines 102–804) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with convention clarifications and sharp amended formulations documented in `## Formalization Notes`.

## Formalization Notes

### 1. Conjugation Relation in the Presentation of $GA(1,5)$ (Section 3, line 369)

- **Source location**: `main.tex`, Section 3, lines 357–376.
- **Note**: For the generators $\sigma = (1\;2\;3\;4\;5)$ and $\tau = (2\;4\;5\;3)$ in $S_5$, `main.tex` consistently uses right-action (left-to-right) permutation composition, under which both the presentation relation $\tau\,\sigma\,\tau^{-1} = \sigma^2$ (line 369) and the orbit-decomposition relations $\sigma\tau = \tau\sigma^3$ and $\sigma\tau^3 = \tau^3\sigma^2$ (lines 373–376) hold identically. In contrast, Mathlib's `Equiv.Perm` uses left-action (right-to-left function) composition `(f * g) x = f (g x)`, under which `gaTau * gaSigma * gaTau⁻¹ = gaSigma ^ 3` and `gaTau⁻¹ * gaSigma * gaTau = gaSigma ^ 2`.
- **Lean declarations** ([`BasicIdentity.lean`](Papers/arxiv_2409_02557/BasicIdentity.lean)):
  - Left-action conjugation relations: `gaTau_conj_gaSigma : gaTau * gaSigma * gaTau⁻¹ = gaSigma ^ 3` and `gaTau_inv_conj_gaSigma : gaTau⁻¹ * gaSigma * gaTau = gaSigma ^ 2` (with `gaTau_conj_gaSigma_ne_sq : gaTau * gaSigma * gaTau⁻¹ ≠ gaSigma ^ 2` noting the left-action convention difference).

### 2. Uniqueness of Two-Dimensional Ternary $\omega$-Lie Algebras (Section 3, lines 501–506)

- **Source location**: `main.tex`, Section 3, lines 501–506.
- **Note**: After noting that $\omega$-symmetry automatically implies the 20-term basic identity in dimension $2$, lines 502–505 state that up to isomorphism there is only one 2-dimensional ternary $\omega$-Lie algebra, namely $\mathcal{L}_2$ defined by $[e_1, e_2, e_1] = e_2$ and $[e_2, e_1, e_2] = e_1$. Without a non-degeneracy condition, this classification omits lower-rank 2-dimensional ternary $\omega$-Lie algebras: both the zero-bracket algebra and the non-trivial algebra $\mathcal{L}_{\mathrm{deg}}$ defined by $[e_1, e_2, e_1] = e_2$, $[e_2, e_1, e_2] = 0$ satisfy all axioms of a 2-dimensional ternary $\omega$-Lie algebra, yet have bracket image of dimension $0$ and $1$ respectively (whereas $[\mathcal{L}_2, \mathcal{L}_2, \mathcal{L}_2]$ has dimension $2$). In addition, the sharp isomorphism criterion in a basis $(e_1, e_2)$ requires the structure-constant invariant $C^1_{121} = C^2_{212}$ (corresponding to the vanishing of the skew trace $\sum_m (C^m_{m12} - C^m_{m21}) = (\omega - 1)(C^1_{121} - C^2_{212})$, whereas the quadratic form $q(y) = \mathrm{tr}(x \mapsto [y, x, y])$ depends on $C^1_{121} + C^2_{212}$ and is non-zero on $\mathcal{L}_2$) together with non-degeneracy $C^2_{121} C^1_{212} - (C^1_{121})^2 \neq 0$.
- **Lean counterexample & sharp statement** ([`StructureConstants.lean`](Papers/arxiv_2409_02557/StructureConstants.lean)):
  - Counterexample: `L2DegBracket ω` satisfies `IsTernaryOmegaLieAlgebra ω` on `Fin 2 → ℂ` with nonzero bracket `L2DegBracket_e0_e1_e0`, and `exists_nontrivial_dim2_not_iso_L2` proves `IsEmpty (TernaryOmegaLieIso ...)` between `L2DegBracket ω` and `L2Bracket ω` ($\mathcal{L}_2$).
  - Sharp classification: `nonempty_ternaryOmegaLieIso_L2` proves that every 2-dimensional ternary $\omega$-Lie algebra with basis $(e_1, e_2)$ satisfying $C^1_{121} = C^2_{212}$ and $C^2_{121} C^1_{212} - (C^1_{121})^2 \neq 0$ (and in particular every non-degenerate anti-diagonal algebra $[e_1, e_2, e_1] = \alpha e_2$, $[e_2, e_1, e_2] = \beta e_1$ with $\alpha, \beta \in \mathbb{C}^\times$, `nonempty_ternaryOmegaLieIso_L2_of_antiDiag`) is isomorphic to $\mathcal{L}_2$.

### 3. Order Assumption and Diagram Families in Theorem 2 (Section 4, lines 593–647)

- **Source location**: `main.tex`, Section 4, lines 593–647 (Theorem 2, `\label{theorem_ternary_multiplications}`).
- **Note**: All four ternary multiplications `cubicMul₁`–`cubicMul₄` are proved associative of the second kind for every order $N \in \mathbb{N}$ (`cubicMul₁_isTernaryAssocSecondKind`–`cubicMul₄_isTernaryAssocSecondKind`). For the classification results (`cubicDiagramLeft₁_not_isTernaryAssocFirstKind`, `cubicDiagramRight₁_not_isTernaryAssocFirstKind`, `cubicDiagramLeft₁_isTernaryAssocSecondKind_iff`, and `cubicDiagramRight₁_isTernaryAssocSecondKind_iff`), the formalization explicitly assumes `2 ≤ N` (since at $N = 1$ all six permutations $\sigma \in S_3$ satisfy second-kind associativity and all four products coincide) and classifies permutations $\sigma : \mathrm{Equiv.Perm}\;(\mathrm{Fin}\;3)$ within the two fixed-free-index contraction families `cubicDiagramLeft₁` and `cubicDiagramRight₁` corresponding to the paper's diagrams (excluding axis-transposed contractions).

## Source & Attribution

- **Title**: *Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity*
- **Author(s)**: Viktor Abramov
- **Copyright**: Copyright © 2024 Viktor Abramov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02557 (`arXiv:2409.02557`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

All declarations live inside `namespace Papers.arxiv_2409_02557` and are re-exported by [`Papers/arxiv-2409.02557.lean`](Papers/arxiv_2409_02557/):

1. **[`Defs.lean`](Papers/arxiv_2409_02557/Defs.lean)** (Sections 1–2 and Section 3 Definition 1, `main.tex` lines 131–341 and 439–452):
   - Primitive 3rd and 6th roots of unity (`omegaStd`, `epsStd`, `epsOfCubeRoot`) and cyclotomic identities (`1 + ω + conj ω = 0`, `conj ω = ω^2`, `ε = -conj ω`).
   - Ternary multiplication (`TernaryMul`), associativity of the first kind (`IsTernaryAssocFirstKind`) and second kind (`IsTernaryAssocSecondKind`, Wagner semi-heaps), complex ternary algebras (`IsComplexTernaryAlgebra`, `IsTernaryAlgebra`), and five-fold cube-root vanishing (`fivefold_cubeRoot_sum_eq_zero_of_firstKind`, `fivefold_cubeRoot_sum_eq_zero_of_secondKind`).
   - $n$-ary and ternary partition commutativity (`IsNaryPartitionCommutative`, `IsTernaryPartitionCommutative`), the 6-term ternary commutator `ternaryBracket` (`[a, b, c]`) and conjugate commutator `ternaryBracketConj` (`[a, b, c]^*`), cyclic $\omega$-symmetries, vanishing on equal triples (`[a, a, a] = 0`) vs. non-vanishing on `[a, a, b]` (`exists_ternaryBracket_aab_ne_zero`), 6th-root `ε` forms, 3-term reduction under symmetry in the first two arguments, and equilateral-triangle dihedral symmetry (`ternaryBracket_eq_triangleRot_sum`).
   - Definition 1 of a ternary $\omega$-Lie algebra (`TernaryBracket`, `cyclicFiveSum`, `basicIdentityExpr`, `IsTernaryOmegaLieAlgebra`).

2. **[`BasicIdentity.lean`](Papers/arxiv_2409_02557/BasicIdentity.lean)** (Section 3, `main.tex` lines 346–452):
   - The general affine group $GA(1,5) \subset S_5$ (`gaSubgroup`) generated by $\sigma = (1\;2\;3\;4\;5)$ (`gaSigma`) and $\tau = (2\;4\;5\;3)$ (`gaTau`), its presentation relations ($\sigma^5 = 1$, $\tau^4 = 1$, $\tau\sigma\tau^{-1} = \sigma^3$), its partition into four 5-element cyclic orbits (`gaOrbit0`–`gaOrbit3`), cardinality $20$ (`gaSubgroup_card`), its dihedral subgroup $D_{10}$ of order $10$ (`dihedralTenSubgroup`), and the identification of the 20-term basic identity with the sum over $GA(1,5)$ (`sum_gaSubgroup_eq_basicIdentityExpr`).
   - **Theorem 1** (`basicIdentityExpr_eq_zero_of_firstKind`, `basicIdentityExpr_eq_zero_of_secondKind`, `ternaryBracket_isTernaryOmegaLieAlgebra`): every complex ternary algebra associative of the first or second kind satisfies the 20-term basic identity and becomes a ternary $\omega$-Lie algebra under `ternaryBracket ω`.

3. **[`StructureConstants.lean`](Papers/arxiv_2409_02557/StructureConstants.lean)** (Section 3, `main.tex` lines 454–506):
   - Structure constants $C^m_{ikl}$ (`structureConst`) and $\tilde{C}^m_{ikl}$ (`conjStructureConst`), $\omega$-symmetry, and the direct-sum decomposition $\mathfrak{T}^3(\mathcal{L}) = \mathfrak{T}^3_\omega(\mathcal{L}) \oplus \mathfrak{T}^3_{\overline{\omega}}(\mathcal{L})$ (`isCompl_omegaEigTensor3_conjOmegaEigTensor3`).
   - The linear representation of $\mathrm{SO}(3)$ on $\mathfrak{T}^3(\mathbb{C}^3)$ (`so3Tensor3Action`), invariance of $\mathfrak{T}^3_\omega(\mathbb{C}^3)$, $\mathfrak{T}^3_{\overline{\omega}}(\mathbb{C}^3)$, and tracelessness (`so3Tensor3Action_isTraceless`), and the dimension count `finrank_tracelessOmegaEigTensor3_eq_five` showing that the traceless $\omega$-eigenspace has complex dimension $5$.
   - The 20-term quadratic structure-constant identity (`structureConst_basicIdentity`).
   - Dimension-2 ternary $\omega$-Lie algebras: automatic satisfaction of the basic identity from $\omega$-symmetry (`dim2_omegaSymm_implies_basicIdentity`), construction of $\mathcal{L}_2$ (`L2Bracket`), the sharp isomorphism criterion (`nonempty_ternaryOmegaLieIso_L2`), and the non-trivial rank-1 algebra $\mathcal{L}_{\mathrm{deg}} \not\cong \mathcal{L}_2$ (`exists_nontrivial_dim2_not_iso_L2`).

4. **[`MatrixExamples.lean`](Papers/arxiv_2409_02557/MatrixExamples.lean)** (Section 4, `main.tex` lines 512–591):
   - Square matrices $M_n(\mathbb{C})$ under $A \cdot B \cdot C = A B C$ (`squareMatrix_isTernaryAssocFirstKind`, `squareMatrix_isTernaryOmegaLieAlgebra`).
   - Symmetric bilinear forms $x \cdot y \cdot z = B(x,y) z$ on arbitrary $\mathbb{C}$-vector spaces (`bilinTernaryMul_isTernaryAssocSecondKind`), the reduced 3-term bracket `reducedBilinBracket`, the 10-term reduced basic identity (`reducedBilinBracket_reduced_basicIdentity`), and $D_{10}$-to-$\mathbb{Z}_5$ halving.
   - Row vectors $\mathbb{C}^n$ with $B(x,y) = x y^T$ (`vecReducedBracket`), structure constants, and isomorphism with $\mathcal{L}_2$ for $n = 2$ (`vecReducedBracket_two_eq_L2Bracket`).
   - Square matrices with trace form $B(\Phi,\Psi) = \mathrm{Tr}(\Phi\Psi)$ (`traceMatrixOmegaBracket`) contrasted with the totally skew-symmetric Nambu–Awata–Minic 3-Lie bracket (`nambuAwataMinicBracket`).
   - Rectangular matrices $M_{m,n}(\mathbb{C})$ under $A \cdot B \cdot C = A B^T C$ (`rectMatrix_isTernaryAssocSecondKind`, `rectMatrix_isTernaryOmegaLieAlgebra`).

5. **[`CubicMatrices.lean`](Papers/arxiv_2409_02557/CubicMatrices.lean)** (Section 4, `main.tex` lines 593–753):
   - Three-dimensional cubic matrices `CubicMatrix N := Fin N → Fin N → Fin N → ℂ`, the four second-kind ternary multiplications `cubicMul₁`–`cubicMul₄`, their induced ternary $\omega$-Lie algebras, and the diagrammatic index-contraction classification (`cubicDiagramLeft₁_isTernaryAssocSecondKind_iff`, `cubicDiagramRight₁_isTernaryAssocSecondKind_iff`).
   - Second-order ($N = 2$) traceless cubic matrices (`IsTracelessCubic2`, `tracelessCubic2Submodule`), cube-vertex generators $F_1, F_2 = -\frac{i}{2\sqrt{2}} E_{1,2}$ satisfying $[F_1, F_2, F_1] = F_2$ and $[F_2, F_1, F_2] = F_1$, and isomorphism with $\mathcal{L}_2$ (`nonempty_ternaryOmegaLieIso_tracelessCubic2_L2`).
