# Formalization of *2D Moore CA with new boundary conditions and its reversibility*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of B. A. Omirov, Sh. B. Redjepov, and J. B. Usmonov, *"2D Moore CA with new boundary conditions and its reversibility"* (`arXiv:2406.06195v1`, dated `2024-06-10`, compiled from `Aritcle.tex`).

## Formalization Notes

The notes below record discrepancies between printed statements or displays in B. A. Omirov, Sh. B. Redjepov, and J. B. Usmonov, *"2D Moore CA with new boundary conditions and its reversibility"* (`arXiv:2406.06195v1`, compiled source `Aritcle.tex`, dated `2024-06-10`) and their exact formalizations in `Papers/arxiv_2406_06195/`.

Each of the five substantive discrepancies below is verified by compiling counterexamples—satisfying all standing assumptions of the paper (`ZMod p` for prime $p \ge 3$, grid dimensions $m, n \ge 3$, and nonzero local rule weights)—in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_06195/ErrataCounterexamples.lean), alongside the amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Transition Matrices $T_R^\lambda$ and $T_R^\sigma$ (Section 3, Theorem 3.2)

- **Source location**: `Aritcle.tex` lines 627, 678, 680, 707, 710.
- **Note**:
  1. For $\lambda$ (`lambdaBC`: top/left reflexive, bottom/right periodic), line 627 prints $T_R^\lambda(e_{1,n}) = \dots + d e_{1,1} + e e_{1,2} + h e_{1,n-1}$, placing weight $e$ on $e_{1,2}$ rather than $e_{2,1}$ (row $1+1=2$, column $n+1 \equiv 1 \pmod n$ under right periodic boundary conditions). Correspondingly, line 680 puts a modified block $F_{rp} = A + h\epsilon_{1,2} + d\epsilon_{n,1} + e\epsilon_{n,2}$ at block $(1, 1)$ instead of $A_{rp} = A + h\epsilon_{1,2} + d\epsilon_{n,1}$, and line 707 copies $E_{ra}$ (ending in $+ e\epsilon_{n,n}$) as $E_{rp}$ instead of $+ e\epsilon_{n,1}$.
  2. For $\sigma$ (`sigmaBC`: top/left reflexive, bottom/right adiabatic), the block matrix display at line 678 places $D_{ra}$ in the bottom-left block $(m, 1)$ and $A_{ra}$ in the bottom-right block $(m, m)$, swapping those two blocks relative to bottom adiabatic evaluation (`0` in $(m, 1)$ and $D_{ra}$ in $(m, m)$).
- **Amended formalization**: `blockArp`, `blockErp`, `ruleMatrix_lambdaBC`, `ruleMatrix_sigmaBC` in [`RuleBlocks.lean`](Papers/arxiv_2406_06195/RuleBlocks.lean) and [`RuleMatrices.lean`](Papers/arxiv_2406_06195/RuleMatrices.lean).
- **Counterexamples (`3 × 3`, `ZMod 5`, `thm20Rule := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩`)**:
  - `lambda_paper_entry_erp` (entry `(0, 2), (1, 0)` is `1` vs `0`), `lambda_paper_entry_frp` (entry `(0, 2), (0, 1)` is `1` vs `2`), `lambda_paper_counterexample`.
  - `sigma_paper_entry` (entry `(2, 0), (0, 0)` is `0` vs `2`), `sigma_paper_counterexample`.

---

### 2. Determinant Specializations When `diag = sub + sup` (Sections 4–5)

- **Source location**: Proposition 4.2 (`Aritcle.tex` lines 978–980) for $A_1 - I$, and Section 5 (`Aritcle.tex` lines 1212–1214) for $B_1$.
- **Note**:
  - For $A_1 - I$ under $d h \neq 0$ and $d + h = -1$, the paper writes $\det(A_1 - I) = \frac{d^n - h^n}{d - h} h$ ($d \neq h$) and $n d^n$ ($d = h$).
  - For $B_1$ under $e g \neq 0$ and $f = e + g$, the paper writes $\det(B_1) = \frac{e^n - g^n}{e - g} g$ ($e \neq g$) and $n e^n$ ($e = g$).
  - Because `reflexRightTridiag sub (sub + sup) sup n` satisfies the telescoping recurrence $\Delta_{k+1} - \mathrm{sup} \cdot \Delta_k = \mathrm{sub}^{k+1}$ (`constTridiagDet_add_succ_sub_mul`), the Laplace expansion at the last row (`det_reflexRightTridiag`) gives:
    $$\det(\mathrm{reflexRightTridiag}(\mathrm{sub}, \mathrm{sub} + \mathrm{sup}, \mathrm{sup}, n)) = (\mathrm{sub} + \mathrm{sup})\,\mathrm{sub}^{n-1} \quad (1 \le n),$$
    independently of whether $\mathrm{sub} = \mathrm{sup}$ and with no division required. Hence $\det(A_1 - I) = -h^{n-1}$ (and $-d^{n-1}$ when $d = h$), and $\det(B_1) = f g^{n-1}$ (and $2 e^n$ when $e = g$).
- **Amended formalization**: `det_reflexRightTridiag_of_diag_eq_add`, `det_A1_sub_one_of_add_eq_neg_one`, `det_A1_sub_one_of_add_eq_neg_one_of_eq`, `det_B1_of_f_eq_add`, `det_B1_of_f_eq_add_of_eq` in [`Dynamics.lean`](Papers/arxiv_2406_06195/Dynamics.lean), and `det_blockB1_of_s_eq_add`, `det_blockB1_of_s_eq_add_of_eq` in [`Reversibility.lean`](Papers/arxiv_2406_06195/Reversibility.lean).
- **Counterexamples (`3 × 3`, `ZMod 5`, fully nonzero Moore rules)**:
  - `detprop_case3_counterexample` (`d = 1, h = 3`, true det `1` vs `4`) and `blockA1_detprop_case3_counterexample` (from `detpropCase3Rule`).
  - `detprop_case4_counterexample` (`d = 2, h = 2`, true det `1` vs `4`) and `blockA1_detprop_case4_counterexample` (from `detpropCase4Rule`).
  - `blockB1_case3_counterexample` (`blockB1Case3Rule` with `e = 1, g = 2, f = 3`, true det `2` vs `4`).
  - `blockB1_case4_counterexample` (`blockB1Case4Rule` with `e = 1, g = 1, f = 2`, true det `2` vs `3`).

---

### 3. Fixed-Point Triviality at $h = 0, d = -1$ (Section 4, Proposition 4.3)

- **Source location**: Proposition 4.3, second bullet (`Aritcle.tex` line 991).
- **Note**: Under $f = 0$ and $h = 0$, the source states that $\mathrm{Fix}(T_R^\phi) = \{0\}$ whenever $d \neq 0, 1$. Because $\det(A_1 - I) = (-1)^{n-1}(d^2 - 1)$ (`det_A1_sub_one_of_h_zero`), in characteristic $\neq 2$ the value $d = -1 = p - 1 \notin \{0, 1\}$ still gives $\det(A_1 - I) = 0$; any grid configuration equal to $(1, d, d^2, \dots, d^{n-1})$ on the bottom row and $0$ elsewhere is a nonzero fixed point (`exists_ne_zero_mem_fixedPoints_phiBC_vonNeumann_of_sq_eq_one`). Conversely, Cases 3 and 4 of the same proposition (`Aritcle.tex` lines 993–995, $dh \neq 0$ and $d + h = -1$) hold unconditionally as stated because the repaired determinant $-h^{n-1}$ is nonzero whenever $h \neq 0$.
- **Amended formalization**: `fixedPoints_phiBC_vonNeumann_h_zero` (requiring $d \neq 1 \land d \neq -1$) and the sharp equivalence `fixedPoints_phiBC_vonNeumann_h_zero_iff` over any integral domain (`fixedPoints = {0} ↔ d ≠ 1 ∧ d ≠ -1`), together with `fixedPoints_phiBC_vonNeumann_add_eq_neg_one` and `fixedPoints_phiBC_vonNeumann_add_eq_neg_one_of_eq`, in [`Dynamics.lean`](Papers/arxiv_2406_06195/Dynamics.lean).
- **Counterexample (`3 × 3`, `ZMod 3`, `b = 1, d = 2 = -1 ≠ 0, 1, f = h = 0`)**:
  - `fixedPointCounterexample_mem_fixedPoints` and `fixedPoints_h_zero_counterexample`, showing `(0, 0, 0; 0, 0, 0; 1, 2, 1)` is a nonzero fixed point.

---

### 4. Schur Elimination Recurrences and Rank of $T_R^{\phi_{90^\circ}}$ (Section 5)

- **Source location**: Lemma 5.1 (`Aritcle.tex` line 1093), Remark 5.2 (`Aritcle.tex` line 1174), and Theorem 5.5 (`Aritcle.tex` lines 1224–1228).
- **Note**:
  1. Lemma 5.1 prints $P_2 = -B_1 - A_1 X^{-1} A_2$ in the statement (line 1093), whereas the proof (line 1112) and Example 5.6 use the true eliminated block $P_2 = B_1 - A_1 X^{-1} A_2$.
  2. Remark 5.2 prints $P_2 = -A_1 X^{-1} B_2$ (line 1174), omitting $B_1$ and substituting $B_2$ for $A_2$; the true eliminated second block is again $P_2 = B_1 - A_1 X^{-1} A_2$.
  3. Theorem 5.5 for $T_R^{\phi_{90^\circ}}$ (lines 1224–1228; also printing `rank(T_R^\phi)` in the display) applies Remark 5.2 with a single constant subdiagonal inverse $C_2^{-1}$. However, in equation (3.10) (Theorem 3.3), the bottom-most subdiagonal block is $D_2$ rather than $C_2$, so the elimination step at the final subdiagonal block must multiply by $D_2^{-1}$ instead of $C_2^{-1}$ (and when $m = 2$, $C_2$ does not appear in $T_R^{\phi_{90^\circ}}$ at all).
- **Amended formalization**: `schurElimSeq`, `rank_upperSuperBlockTridiag`, `rank_lowerSubBlockTridiag_const`, and varying-subdiagonal `rank_lowerSubBlockTridiag` in [`BlockRank.lean`](Papers/arxiv_2406_06195/BlockRank.lean), together with `phi90SubSeq`, `rank_ruleMatrix_phi90BC`, `rank_ruleMatrix_phi90BC_of_isUnit`, and `isReversible_phi90BC_iff_rank_schurElim` in [`Reversibility.lean`](Papers/arxiv_2406_06195/Reversibility.lean).
- **Counterexamples (`3 × 3`, `ZMod 3`)**:
  - `lem1_paper_counterexample`: true rank `6` vs `2 * 3 + (paperLem1Seq ... 2).rank = 9`.
  - `rem2_paper_counterexample`: true rank `9` vs `2 * 3 + (paperRem2Seq ... 2).rank = 6`.
  - `phi90_rank_counterexample`: for `phi90CounterexampleRule := ⟨1, 1, 1, 1, 1, 1, 2, 1⟩`, both `blockC2` and `blockD2` are invertible and the true rank is `9` (reversible), whereas both the constant-$C_2^{-1}$ Schur formula and `paperRem2Seq` yield `8`.

---

### 5. Ternary $4 \times 3$ Reversibility Example (Section 5, Example 5.6)

- **Source location**: `Aritcle.tex` lines 1230–1319.
- **Note**: For $m = 4, n = 3$ over $\mathbb{Z}_3$ with $a = b = c = d = e = f = g = h = 1$, the symbolic formula for $D_1$ on line 1262 prints $(3, 2)$ entry $g + a + e + c$, which equals $4 \equiv 1 \pmod 3$. Line 1284 instead substitutes $0$ in the numerical matrix `D_1` (`paperEx1D1`), yielding a singular matrix `P_4` (`paperEx1P4`, third row `[0, 2, 1]`, determinant `0`, rank `2`) and reporting $\mathrm{rank}(T_R^\phi) = 9 + 2 = 11$ (irreversible, with Garden of Eden configurations).
- **Amended formalization**: `blockD1_ex1` (`(blockD1 ex1Rule 3) 2 1 = 1`), `ex1SchurSeq_one`–`ex1SchurSeq_three` (giving $P_4$ with third row `[2, 2, 0]` and $\det(P_4) = 2 \neq 0$), `rank_ex1` (`rank = 12`), `isReversible_ex1`, and `no_gardenOfEden_ex1` in [`Reversibility.lean`](Papers/arxiv_2406_06195/Reversibility.lean).
- **Counterexamples**: `ex1_blockD1_counterexample` and `ex1_paper_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_06195/ErrataCounterexamples.lean).

---

### Formalization & Display Notes (Non-Substantive)

- **Rotated boundary conditions $\phi_{90^\circ}$ and $\phi_{270^\circ}$ (`Aritcle.tex` Section 3.1, lines 729, 732, 908)**: Prose descriptions in lines 729 and 732 swap edge labels, and line 908 prints a copied equation with $\theta$ in place of $\eta$; the explicit basis equations (lines 735–747) and block rule matrices in equations (3.10) and (3.12) (Theorems 3.3 and 3.5) uniquely determine `phi90BC` (`Top = null`, `Right = null`, `Bottom = reflexive`, `Left = reflexive`) and `phi270BC` (`Top = reflexive`, `Right = reflexive`, `Bottom = null`, `Left = null`) via clockwise $90^\circ$ rotation `BoundaryConfig.rot90` in [`GridCA.lean`](Papers/arxiv_2406_06195/GridCA.lean).
- **Theorem 3.4 display typos (`Aritcle.tex` lines 834, 884, 896–904)**: Line 834 prints `c e_{n,n-1}` for `c \epsilon_{n,n-1}` in $D_3$; line 884 prints `B + a \epsilon_{1,2}` instead of `B + g \epsilon_{1,2}` in the intermediate computation of $\mathrm{rot}^{180^\circ}(C_1)$; and lines 897–903 swap the block symbols $B_3$ and $C_3$ in the final display of the proof relative to equation (3.11) (lines 824–831). The statement in equation (3.11) itself is accurate and proved as `ruleMatrix_phi180BC` in [`RuleMatrices.lean`](Papers/arxiv_2406_06195/RuleMatrices.lean).
- **Theorem 3.1 proof sentence (`Aritcle.tex` line 343)**: The opening sentence of the proof mentions the von Neumann neighborhood and five neighbors before evaluating all eight Moore neighbors in lines 374–580.
- **Example 4.4 (`3 × 3`) matrix display (`Aritcle.tex` lines 1001–1010)**: The $9 \times 9$ transition matrix $T_R^\phi - I'$ is labeled $A_1 - I$ and omits the third row and third column of the first block (printing an $8 \times 9$ array). The determinant claim $\det(A_1 - I) = 0$ and fixed-point space `(x_1, x_1, x_1, x_4, x_4, x_4, x_7, x_7, x_7)` match `det_ruleMatrix_three_phiBC_vonNeumann_one_sub_one` and `mem_fixedPoints_three_phiBC_vonNeumann_one_iff` in [`Dynamics.lean`](Papers/arxiv_2406_06195/Dynamics.lean).
- **Characteristic $\neq 2$ and dimension preconditions**: `det_A1_sub_one_eq_paperDelta` (Proposition 4.2) requires `(2 : K) ≠ 0` because the formula divides by $2^n$ (while the division-free identity `two_pow_mul_constTridiagDet` holds over arbitrary commutative rings). Block-perturbation theorems carry the natural lower bounds `2 ≤ m` and `2 ≤ n` (or `3 ≤ m` for vertical periodic boundaries $\psi, \lambda, \xi$) so corner indices and corner blocks remain distinct.

## Source & Attribution

- **Title**: *2D Moore CA with new boundary conditions and its reversibility*
- **Author(s)**: B. A. Omirov, Sh. B. Redjepov, J. B. Usmonov
- **Copyright**: Copyright © 2024 B. A. Omirov, Sh. B. Redjepov, J. B. Usmonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06195 (`arXiv:2406.06195v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All formalizable compiled definitions, propositions, lemmas, theorems, remarks, and worked examples from Sections 2–5 of `Aritcle.tex` are formalized inside `namespace Papers.arxiv_2406_06195`, under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms.
- **Canonical carriers reused**: States and transition matrices are formalized over general rings/fields (specializing to `ZMod p` with `[Fact p.Prime]` for prime-field examples) using `Mathlib` `Matrix (Fin m) (Fin n) R`, `Matrix.comp`, `finProdFinEquiv`, `LinearMap.toMatrix'`, `Matrix.rank`, `Matrix.det`, `IsNilpotent`, and `PaperLib` block/determinant/nilpotency APIs (`PaperLib.LinearAlgebra.Matrix.SchurComplement`, `PaperLib.LinearAlgebra.Matrix.BlockTriangularRank`, `PaperLib.LinearAlgebra.Determinant.UpperHessenberg`, `PaperLib.RingTheory.Nilpotent.UpperTriangular`).
- **Repaired source statements**: Five groups of statement discrepancies in `Aritcle.tex` (for $T_R^\lambda$/$T_R^\sigma$, Cases 3–4 of `det(A_1 - I)` and `det(B_1)`, Case 2 of fixed points at $h = 0, d = -1$, Lemma 5.1 / Remark 5.2 / Theorem 5.5 rank elimination, and Example 5.6) are stated and proved in amended form, with explicit compiling counterexamples on genuine carriers in `ErrataCounterexamples.lean` and detailed documentation in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| [Papers/arxiv_2406_06195.lean](Papers/arxiv_2406_06195/) | Public umbrella module re-exporting all eight submodules |
| [GridCA.lean](Papers/arxiv_2406_06195/GridCA.lean) | `BoundaryType`, `CornerRule`, `BoundaryConfig`, mixed boundary maps, `MooreRule`, `ghostResolve`, `mooreStep`, `configToVec`, `ruleMatrix`, `shiftSuper`/`shiftSub`, `blockA`/`blockB`/`blockC`, `blockTridiagCorner` |
| [BlockRank.lean](Papers/arxiv_2406_06195/BlockRank.lean) | `upperSuperBlockTridiag`, `lowerSubBlockTridiag`, `schurElimSeq`, Schur elimination rank-reduction theorems (`rank_upperSuperBlockTridiag`, `rank_lowerSubBlockTridiag_const`, `rank_lowerSubBlockTridiag`) |
| [RuleBlocks.lean](Papers/arxiv_2406_06195/RuleBlocks.lean) | Boundary indices (`firstIdx`, `secondIdx`, `penultIdx`, `lastIdx`), perturbed `n × n` subblocks (`blockA1`–`blockF4`), and literal unmodified block definitions (`paperBlockFrp`, `paperBlockErp`, `paperLambdaRuleMatrix`, `paperSigmaRuleMatrix`) |
| [RuleSymmetry.lean](Papers/arxiv_2406_06195/RuleSymmetry.lean) | Interior stencils (`mooreStep_interior`, `ruleRowStencil`), von Neumann specialization (`mooreStep_vonNeumann`, `block*_vonNeumann`), and `90°`/`180°` rotation conjugacy (`rot180Mat_*`, `mooreStep_gridRot90`, `mooreStep_gridRot180`, `ruleMatrix_rot180`) |
| [RuleMatrices.lean](Papers/arxiv_2406_06195/RuleMatrices.lean) | Block-tridiagonal / corner-perturbed transition rule matrix theorems (`ruleMatrix_phiBC`–`ruleMatrix_phi270BC`) |
| [Dynamics.lean](Papers/arxiv_2406_06195/Dynamics.lean) | Nilpotency under `d = f = 0`, `fixedPoints`, `det(T_R^φ - I) = det(A_1 - I)^m`, `reflexRightTridiag`, `twoPowDelta`/`paperDelta`, repaired `det(A_1 - I)` and `det(B_1)` cases, fixed-point classification, and `3 × 3` east-shift example |
| [Reversibility.lean](Papers/arxiv_2406_06195/Reversibility.lean) | `IsReversible`, `IsGardenOfEden`, Schur rank/reversibility criteria for `phiBC`, `phi180BC`, repaired `phi90BC`, and `phi270BC`, `blockB1` invertibility criteria, and repaired `4 × 3` ternary example `ex1` |
| [ErrataCounterexamples.lean](Papers/arxiv_2406_06195/ErrataCounterexamples.lean) | Explicit counterexamples satisfying all standing paper assumptions witnessing the five formalization notes groups |

## Source-to-Lean Correspondence

- **Section 2 (Equation (2.1), Remark 2.1, Tables 1–4)**: `MooreRule`, `mooreStep`, `mooreStep_interior`, `MooreRule.vonNeumann`, `mooreStep_vonNeumann`, `BoundaryType`, `pureBC`, `axisResolve`, `ghostResolve`.
- **Section 3 (Equations (3.1)–(3.7), Theorem 3.1 / Equation (3.9), Theorem 3.2)**: `configToVec`, `ruleLinearMap`, `ruleMatrix`, `mixedPhi`–`mixedXi`, `phiBC`–`xiBC`, `ruleMatrix_phiBC`, `ruleMatrix_psiBC`, `ruleMatrix_tauBC`, `ruleMatrix_sigmaBC`, `ruleMatrix_lambdaBC`, `ruleMatrix_xiBC`.
- **Section 3.1 (Theorem 3.3 / Equation (3.10), Table 5, Theorem 3.4 / Equation (3.11), Theorem 3.5 / Equation (3.12))**: `phi90BC`–`phi270BC`, `BoundaryConfig.rot90`–`rot270`, `MooreRule.rot90`–`rot270`, `rot180Mat`, `ruleMatrix_phi180BC_eq_rot180_phiBC`, `ruleMatrix_phi270BC_eq_rot180_phi90BC`, `ruleMatrix_phi90BC`, `ruleMatrix_phi180BC`, `ruleMatrix_phi270BC`.
- **Section 4 (Proposition 4.1, Equations (4.1)–(4.2), Proposition 4.2, Proposition 4.3, Example 4.4)**: `isNilpotent_ruleMatrix_phiBC_vonNeumann_zero_zero`, `iterate_mooreStep_phiBC_vonNeumann_zero_zero`, `fixedPoints`, `det_ruleMatrix_phiBC_vonNeumann_zero_sub_one`, `two_pow_mul_constTridiagDet`, `det_A1_sub_one_eq_paperDelta`, `det_A1_sub_one_of_*`, `fixedPoints_phiBC_vonNeumann_{d_zero,h_zero,h_zero_iff,add_eq_neg_one,add_eq_neg_one_of_eq}`, `det_ruleMatrix_three_phiBC_vonNeumann_one_sub_one`, `mem_fixedPoints_three_phiBC_vonNeumann_one_iff`.
- **Section 5 (Lemma 5.1, Remark 5.2, Theorem 5.3, $B_1$ Cases, Remark 5.4, Theorem 5.5, Example 5.6)**: `IsReversible`, `IsGardenOfEden`, `isReversible_iff_no_gardenOfEden`, `rank_upperSuperBlockTridiag`, `rank_lowerSubBlockTridiag_const`, `rank_lowerSubBlockTridiag`, `rank_ruleMatrix_phiBC`, `det_blockB1_of_*`, `isUnit_blockB1_of_*`, `rank_ruleMatrix_phi180BC`, `rank_ruleMatrix_phi90BC`, `rank_ruleMatrix_phi270BC_eq_phi90BC`, `ex1Rule`, `rank_ex1`, `isReversible_ex1`, `no_gardenOfEden_ex1`.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_06195
lake exe axioms --module Papers.arxiv_2406_06195
```
