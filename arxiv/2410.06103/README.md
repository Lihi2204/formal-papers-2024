# Fast Matrix Representation for Clifford Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gleb Rumyantsev, *"Fast matrix representation for Clifford algebras"* (`arXiv:2410.06103v1`, submitted 8 October 2024), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Gleb Rumyantsev, *"Fast matrix representation for Clifford algebras"* (`arXiv:2410.06103v1`, `clifft.tex`), five localized sign or index discrepancies were identified in the compiled LaTeX source. In every case, the main structural results of the paper remain valid once the intermediate formulas are corrected as below.

### 1. Negative Projection Display in Section 2.1 (`clifft.tex`, line 168)

- **Compiled source statement**: In Section 2.1 (Equation display at lines 165–170 of `clifft.tex`), the projection $P_- a$ of $a = A_{00} + e A_{01} + \tilde{e} A_{10} + \tilde{e} e A_{11}$ is printed as
  $$P_- a = P_+ A_{00} + P_- e A_{01} - P_- e A_{10} - P_- A_{11}.$$
- **Note**: Because $P_-$ commutes with $A_{00} \in Cl(p, q)$, the leading term is $P_- A_{00}$ rather than $P_+ A_{00}$ (as reflected in the next display $a_0^- = A_{00} - A_{11}$ at line 176).
- **Lean counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_2410_06103.projNeg_bladeQuarter_printed_counterexample` in [`SpinorStructure.lean`](Papers/arxiv_2410_06103/SpinorStructure.lean), showing $P_- \cdot 1 \ne P_+ \cdot 1$ in `SplitClifford R (p + 1) (q + 1)` whenever `Nontrivial R` and `Invertible (2 : R)`.
  - Amended formula: `Papers.arxiv_2410_06103.projNeg_mul_bladeQuarter` in [`SplitAlgebra.lean`](Papers/arxiv_2410_06103/SplitAlgebra.lean).

### 2. Bottom-Right Block Sign in the Proof of Lemma 2.2 (`clifft.tex`, lines 372–395)

- **Compiled source statement**: In the proof of Lemma 2.2 (Section 2.2, lines 372–395 of `clifft.tex`), for $0 \le j < k - 1$, the recursive matrix of $F_k(e_j)$ is written as
  $$F_k(e_j) = \begin{bmatrix} F_{k-1}(e_j) & F_{k-1}(0) \\ F_{k-1}(0) & F_{k-1}(e_j) \end{bmatrix},$$
  and similarly $F_k(\tilde{e}_j)$ is written with $+F_{k-1}(\tilde{e}_j)$ in the $(1, 1)$ block.
- **Note**: By the recursive step formula (lines 212–215), embedding $Cl(k - 1, k - 1)$ into $Cl(k, k)$ places $F_{k-1}(\alpha(x))$ in the bottom-right block. Because the grade involution satisfies $\alpha(e_j) = -e_j$ and $\alpha(\tilde{e}_j) = -\tilde{e}_j$, the bottom-right block is $-F_{k-1}(e_j)$ (respectively $-F_{k-1}(\tilde{e}_j)$). Since negation preserves both symmetry and antisymmetry, Lemma 2.2 itself holds without modification.
- **Lean formalization**: `Papers.arxiv_2410_06103.fastMatrixEquiv_posGen_castSucc`, `Papers.arxiv_2410_06103.fastMatrixEquiv_negGen_castSucc`, `Papers.arxiv_2410_06103.fastMatrixEquiv_posGen_transpose`, and `Papers.arxiv_2410_06103.fastMatrixEquiv_negGen_transpose` in [`FastTransform.lean`](Papers/arxiv_2410_06103/FastTransform.lean).

### 3. Left-Spinor Projections, Recursive Formula, and Inverse in Section 2.4 (`clifft.tex`, lines 451–496)

- **Compiled source statement**: In Section 2.4 (`clifft.tex`, lines 451–496), for $a = \bar{A}_{00} + \bar{A}_{01} e + \bar{A}_{10} \tilde{e} + \bar{A}_{11} \tilde{e} e$, the text states:
  1. $a P_+ = (\bar{A}_{00} + \bar{A}_{11}) P_+ + (\bar{A}_{01} + \bar{A}_{10}) e P_+$ and $a P_- = (\bar{A}_{00} - \bar{A}_{11}) P_- + (\bar{A}_{01} - \bar{A}_{10}) e P_-$ (lines 453–472);
  2. $F_n(\bar{A}_{00} + \bar{A}_{01} e_{n-1} + \bar{A}_{10} \tilde{e}_{n-1} + \bar{A}_{11} \tilde{e}_{n-1} e_{n-1}) = \begin{bmatrix} F_{n-1}(\bar{A}_{00} + \bar{A}_{11}) & F_{n-1}(\bar{A}_{01} - \bar{A}_{10}) \\ F_{n-1}(\alpha(\bar{A}_{01} + \bar{A}_{10})) & F_{n-1}(\alpha(\bar{A}_{00} - \bar{A}_{11})) \end{bmatrix}$ (lines 480–484);
  3. $\bar{A}_{10} = \frac{1}{2}(\bar{a}_1^+ - \bar{a}_1^-)$ (line 493).
- **Note**: From $P_+ e = P_+ \tilde{e}$, $P_- e = -P_- \tilde{e}$, and $e P_\pm = P_\mp e$, multiplying by $e$ and $\tilde{e}$ yields $\tilde{e} P_+ = -e P_+$ and $\tilde{e} P_- = e P_-$ (opposite in sign to $P_\pm \tilde{e} = \pm P_\pm e$). Consequently:
  1. $a P_+ = (\bar{A}_{00} + \bar{A}_{11}) P_+ + (\bar{A}_{01} - \bar{A}_{10}) e P_+$ and $a P_- = (\bar{A}_{00} - \bar{A}_{11}) P_- + (\bar{A}_{01} + \bar{A}_{10}) e P_-$.
  2. The printed recursive left-spinor matrix operator swaps $\bar{A}_{01} + \bar{A}_{10}$ and $\bar{A}_{01} - \bar{A}_{10}$ in the off-diagonal blocks and fails multiplicativity already on $Cl(1, 1)$ (on $e_0 \tilde{e}_0$, its $(0, 0)$ entry is $-1$ instead of $+1$). The repaired matrix has top-right block $F_{n-1}(\bar{A}_{01} + \bar{A}_{10})$ and bottom-left block $F_{n-1}(\alpha(\bar{A}_{01} - \bar{A}_{10}))$.
  3. The inverse relation for $\bar{A}_{10}$ is $\bar{A}_{10} = \frac{1}{2}(\bar{a}_1^- - \bar{a}_1^+)$.
  4. Moreover, for $n \ge 1$, moving $\bar{A}_{01}, \bar{A}_{10} \in Cl(n - 1, n - 1)$ across $e_{n-1}, \tilde{e}_{n-1}$ introduces $\alpha$ (`leftBladeQuarter_eq_bladeQuarter`).
- **Lean counterexamples & amended statements**:
  - Counterexamples: `Papers.arxiv_2410_06103.printedLeftRec_not_mul` and `Papers.arxiv_2410_06103.printedLeftInv_counterexample` in [`SpinorStructure.lean`](Papers/arxiv_2410_06103/SpinorStructure.lean).
  - Amended theorems: `Papers.arxiv_2410_06103.leftBladeQuarter_mul_projPos`, `Papers.arxiv_2410_06103.leftBladeQuarter_mul_projNeg`, `Papers.arxiv_2410_06103.leftSpinor_of_leftBladeQuarter`, `Papers.arxiv_2410_06103.leftBladeQuarter_of_leftSpinor`, `Papers.arxiv_2410_06103.fastMatrixEquiv_leftBladeQuarter`, and `Papers.arxiv_2410_06103.fastMatrixEquiv_bladeQuarter_left` in [`SpinorStructure.lean`](Papers/arxiv_2410_06103/SpinorStructure.lean).

### 4. Row/Column Index Swap in Left-Spinor Basis Prose (`clifft.tex`, line 516)

- **Compiled source statement**: In Section 2.5 (`clifft.tex`, line 516), following the left-spinor expansion $a = \sum_\sigma (\sum_\rho a^\sigma_\rho e^\rho) P_\sigma$ (line 511), the text states: *"Each $a^\sigma_\rho$ corresponds (up to a sign) to the matrix entry at column $\rho$ and row $\sigma \oplus \rho$, where $\oplus$ denotes bitwise xor."*
- **Note**: For $e^\rho P_\sigma$, the matrix image is $\pm E_{\sigma \oplus \rho, \sigma}$, so $a^\sigma_\rho$ sits at **column $\sigma$** and **row $\sigma \oplus \rho$** (matching the $4 \times 4$ matrix display at lines 518–524, where column headers are indexed by $\sigma$, as well as the right-spinor remark at line 531 stating that $\sigma$ becomes the row index and $\rho \oplus \sigma$ enumerates the columns).
- **Lean formalization**: `Papers.arxiv_2410_06103.fastMatrixEquiv_posBlade_mul_minIdealProj`, `Papers.arxiv_2410_06103.fastMatrixEquiv_minIdealProj_mul_posBlade`, `Papers.arxiv_2410_06103.fastMatrixEquiv_leftIdealSum_apply`, and `Papers.arxiv_2410_06103.fastMatrixEquiv_two_leftIdealSum` in [`SpinorStructure.lean`](Papers/arxiv_2410_06103/SpinorStructure.lean).

### 5. Swapped Parity Indices in the Proof of Lemma 2.3 (`clifft.tex`, lines 562–563)

- **Compiled source statement**: In the proof of Lemma 2.3 (Section 2.6, lines 562–563 of `clifft.tex`), the text states: *"For odd $k$, $F_{\mathbb{C}}(e'_k) = F(e_{k/2})$ is symmetric (by Lemma 2.2) and real; for even $k$ $F_{\mathbb{C}}(e'_k) = F(i \tilde{e}_{(k-1)/2})$ is antisymmetric and imaginary."*
- **Note**: Under the isomorphism $c : \mathbb{C}l(2n) \to \mathbb{C}l(n, n)$ defined in lines 540–545 ($e'_{2m} \mapsto e_m$ and $i e'_{2m+1} \mapsto \tilde{e}_m$, so $e'_{2m+1} \mapsto -i \tilde{e}_m$), the roles of even and odd $k$ are swapped (and $e'_{2m+1}$ maps to $-i \tilde{e}_m$): for **even** $k = 2m$, $F_{\mathbb{C}}(e'_{2m}) = F(e_m)$ is real symmetric; for **odd** $k = 2m + 1$, $F_{\mathbb{C}}(e'_{2m+1}) = F(-i \tilde{e}_m)$ is purely imaginary antisymmetric. Since both are Hermitian, Lemma 2.3 itself holds as stated.
- **Lean counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_2410_06103.isHermitian_fastComplexEquiv_gen_proof_erratum` (together with `fastComplexEquiv_one_zero` and `fastComplexEquiv_one_one`) in [`ComplexClifford.lean`](Papers/arxiv_2410_06103/ComplexClifford.lean).
  - Amended theorem: `Papers.arxiv_2410_06103.isHermitian_fastComplexEquiv_gen` in [`ComplexClifford.lean`](Papers/arxiv_2410_06103/ComplexClifford.lean).

## Source & Attribution

- **Title**: *Fast matrix representation for Clifford algebras*
- **Author(s)**: Gleb Rumyantsev
- **Copyright**: Copyright © 2024 Gleb Rumyantsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06103 (`arXiv:2410.06103` / `arXiv:2410.06103v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: All structural decompositions, butterfly transforms, operation counts, minimal-ideal decompositions, grade-parity laws, and matrix (anti)automorphism formulas (Sections 1–2.5 and 3.1–3.2) are formalized over arbitrary commutative rings `R` equipped with `[Invertible (2 : R)]` (generalizing fields of characteristic $\ne 2$). The complex Clifford representation $F_{\mathbb{C}}$, Hermiticity of generators, and embeddings of general real and complex $Cl(p, q)$ algebras into $\mathbb{C}l(2\lceil (p+q)/2 \rceil)$ (Section 2.6) are formalized over `ℂ` and `ℝ`.

## Paper-to-Module Map

| Paper Section (`arXiv:2410.06103v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| **Entrypoint** | [`Papers.arxiv_2410_06103`](Papers/arxiv_2410_06103/) | Exports all five formalization modules |
| **Sec. 1, 2, 2.1, 2.4** (Split algebras, projectors, spinor bases) | [`SplitAlgebra`](Papers/arxiv_2410_06103/SplitAlgebra.lean) | `splitForm`, `SplitClifford`, `parityAut` ($\alpha$), `imagFlipAut` ($\beta$), `reversalOp` ($A^*$), `vector_mul_mem_adjoin_eq_parityAut`, `projPos`/`projNeg`, `stepMatrixEquiv : Cl(p+1,q+1) ≃ₐ[R] M₂(Cl(p,q))`, `bladeQuarter`, `rightSpinor`, `leftSpinor`, `leftSpinor_eq_rightSpinor` |
| **Sec. 2.2–2.3, Figs. 1–2, Lem. 2.2** (Fast transform & complexity) | [`FastTransform`](Papers/arxiv_2410_06103/FastTransform.lean) | `fastMatrixEquiv : Cl(n,n) ≃ₐ[R] M_{2^n}(R)`, `clifftArray`, `iclifftArray`, `iclifftArray_clifftArray`, `clifftArray_eq_fastMatrixEquiv`, `clifftArray_mul`, `fastMatrixEquiv_posGen_transpose`, `fastMatrixEquiv_negGen_transpose`, `clifftOpCount`, `clifftOpCount_eq_mul`, `clifftOpCount_isEquivalent`, `clifftOpCount_isBigO_log`, `iclifftOpCount_eq_clifftOpCount` |
| **Sec. 2.4–2.5** (Left-spinor repair & minimal ideals) | [`SpinorStructure`](Papers/arxiv_2410_06103/SpinorStructure.lean) | Counterexamples (`printedLeftRec_not_mul`, `printedLeftInv_counterexample`, `projNeg_bladeQuarter_printed_counterexample`), repaired left-spinor identities (`leftBladeQuarter`, `fastMatrixEquiv_leftBladeQuarter`, `fastMatrixEquiv_bladeQuarter_left`), `minIdealProj` ($P_\sigma$), `posBlade` ($e^\rho$), `fastMatrixEquiv_posBlade_mul_minIdealProj`, `fastMatrixEquiv_minIdealProj_mul_posBlade`, `eq_leftIdealSum`, `eq_rightIdealSum`, `fastMatrixEquiv_two_leftIdealSum` |
| **Sec. 2.5–2.6, Lem. 2.3** (Grade parity, half-spin, complex case) | [`ComplexClifford`](Papers/arxiv_2410_06103/ComplexClifford.lean) | `xorParity`, `fastMatrixEquiv_even_mul_eq_zero_of_entry_eq_zero`, `halfSpinProdHom`, `halfSpinProdHom_injective`, `ComplexClifford`, `complexToSplitEquiv`, `fastComplexEquiv` ($F_{\mathbb{C}}$), `isHermitian_fastComplexEquiv_gen`, `complexSplitEmbed`, `realSplitEmbed`, `tauCetiRealCliffordEmbed` |
| **Sec. 3.1–3.2** (Matrix (anti)automorphisms & witnesses) | [`Automorphisms`](Papers/arxiv_2410_06103/Automorphisms.lean) | `parityFlipMatrix`, `fastMatrixEquiv_parityAut_apply` ($O(4^n)$), `imagFlipMatrix`, `fastMatrixEquiv_imagFlipAut_eq`, `imagFlipMatrixAlgEquiv` ($O(n \cdot 4^n)$), `fastMatrixEquiv_transpose_eq` ($(F_n a)^T = F_n(\beta(a^*))$), `fastMatrixEquiv_reversalOp_eq` ($F_n(a^*) = \beta((F_n a)^T)$), `reversalOpCount_isBigO`, witnesses `sampleCl22`, `sampleCl33`, `sampleCl22ZMod3` |
