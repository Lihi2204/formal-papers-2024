# Formalization of `arXiv:2406.16237v1`: An accessibility condition for discrete-time linear systems on Lie groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records discrepancies verified in the compiled LaTeX source `main.tex` (`arXiv:2406.16237v1`) during Lean 4 formalization, together with compiling Lean counterexamples and amended statements.

---

### 1. Example 3.21 (`SL(2, ℝ)`): Swapped off-diagonal entries in the general `GL(2, ℝ)` inverse formula

- **Source location**: `main.tex`, Section 3.2, Example 3.21, lines 690–694 (`arXiv:2406.16237v1`).
- **Note**: For $h = \begin{bmatrix} h_{11} & h_{12} \\ h_{21} & h_{22} \end{bmatrix} \in \mathrm{GL}(2, \mathbb{R})$, the displayed formula writes
  $$h^{-1} = \frac{1}{h_{11}h_{22} - h_{21}h_{12}} \begin{bmatrix} h_{22} & -h_{21} \\ -h_{12} & h_{11} \end{bmatrix},$$
  swapping the off-diagonal signs $-h_{21}$ and $-h_{12}$ relative to the true adjugate inverse
  $$h^{-1} = \frac{1}{h_{11}h_{22} - h_{12}h_{21}} \begin{bmatrix} h_{22} & -h_{12} \\ -h_{21} & h_{11} \end{bmatrix}.$$
  (The subsequent conjugation formulas in lines 710–727 are computed using the true inverse.)
- **Lean counterexample**: `Papers.arxiv_2406_16237.erratum_gl2_inverse` in [`ExamplesSL2.lean`](Papers/arxiv_2406_16237/ExamplesSL2.lean) constructs $h = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} \in \mathrm{GL}(2, \mathbb{R})$ and proves `h.val * paperPrintedInv2 h.val ≠ 1` and `((h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ≠ paperPrintedInv2 h.val`.
- **Formalized statement**: `Papers.arxiv_2406_16237.gl2_inv_eq` proves the true $2 \times 2$ inverse formula for all $h \in \mathrm{GL}(2, \mathbb{R})$, and `conjGL_entries` and `fderiv_conjMatR4` confirm the general conjugation formulas in lines 710–727.

---

### 2. Example 3.21 (`SL(2, ℝ)`): Misprinted 3-step trajectory matrix, partial derivatives, and everywhere-full-rank claim

- **Source location**: `main.tex`, Section 3.2, Example 3.21, lines 791–821 (`arXiv:2406.16237v1`).
- **Note**:
  1. The displayed 3-step matrix $f_{u,v,w}(e)$ (lines 791–796) omits $w$ from its second column: at $(u, v, w) = (0, 0, 1)$ it evaluates to $\begin{bmatrix} 2 & 1 \\ 0 & 1 \end{bmatrix}$ (with determinant $2 \neq 1$, not in $\mathrm{SL}(2, \mathbb{R})$, whereas the true trajectory matrix is $\begin{bmatrix} 4 & -9 \\ 1 & -2 \end{bmatrix}$), and at $(0, 0, 0)$ it evaluates to $\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} \neq I$.
  2. The displayed differential tensor $\frac{\partial}{\partial(u,v,w)} f_u \circ f_v \circ f_w(e)$ (lines 799–818) has zero $w$-partial derivatives in its second column at $(0, 0, 0)$, whereas the true entry derivative is $\partial_w (f_u \circ f_v \circ f_w(e))_{01}\big|_{(0,0,0)} = -9$.
  3. Line 821 asserts that the differential of $f_{u,v,w}(e)$ has full rank $3$ everywhere on $(\mathrm{int}\,U)^3$. Even for the true 3-step trajectory map $G_3(w, v, u) = F(u)\,C_h(F(v))\,C_{h^2}(F(w))$, the differential drops rank strictly below $3$ at $(w, v, u) = (0, -2, 0)$ whenever $-2 \in \mathrm{int}\,U$, because $\mathrm{Ad}(C_h(F(-2)))(T^2 X_0) = X_0$ forces every image tangent matrix $M$ to satisfy $3 M_{00} + M_{01} - 2 M_{10} = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_16237.erratum_sl2_traj3` in [`ExamplesSL2.lean`](Papers/arxiv_2406_16237/ExamplesSL2.lean) verifies the determinant, identity-evaluation, and $\partial_w M_{01}$ discrepancies of `paperPrintedSL2Traj3` and `paperPrintedSL2Jac3`.
  - `Papers.arxiv_2406_16237.not_isRegularPair_F_sl2_at_neg_two` proves `¬ IsRegularPair 𝓘(ℝ, SL2Model) (linearStep F_sl2 (conjGL hSL2)) U 3 1 ![0, -2, 0]` for every control set `U`.
- **Formalized statement**: Regularity at a single interior triple suffices to place $e \in \hat{\mathcal{R}}_3 \subseteq \mathrm{int}\,\mathcal{R}$. `Papers.arxiv_2406_16237.isRegularPair_F_sl2_zero` proves regularity at $(0, 0, 0) \in (\mathrm{int}\,U)^3$ for every neighborhood $U$ with $0 \in \mathrm{int}\,U$, and `sl2_system_properties` proves all accessibility, local controllability, openness, and control-set properties unconditionally (the Kalman and ad-rank calculations in lines 850–878 are unaffected).

---

### 3. Example 3.23 (`ℍ`): Right-translation coordinate typo

- **Source location**: `main.tex`, Section 3.2, Example 3.23, line 1004 (`arXiv:2406.16237v1`).
- **Note**: Line 1004 prints the right translation on $\mathbb{H}$ as
  $$R^h_{(y_1, y_2, y_3)}(x_1, x_2, x_3) = (x_1 + y_1 + x_2 y_3,\, x_2 + y_3,\, x_3 + y_3),$$
  with $x_2 + y_3$ in place of $x_2 + y_2$ from the group law $(x_1, x_2, x_3) \cdot (y_1, y_2, y_3) = (x_1 + y_1 + x_2 y_3,\, x_2 + y_2,\, x_3 + y_3)$ (line 970). (The Jacobian matrix with respect to $(x_1, x_2, x_3)$ in lines 1008–1012 is unaffected.)
- **Lean counterexample**: `Papers.arxiv_2406_16237.erratum_nil_right_translation` in [`ExamplesHeisenberg.lean`](Papers/arxiv_2406_16237/ExamplesHeisenberg.lean) evaluates at $x = (0, 0, 0)$ and $y = (0, 1, 0)$, showing `(0, 1, 0) ≠ paperPrintedNilRightTrans (0, 1, 0) (0, 0, 0)`.
- **Formalized statement**: `Papers.arxiv_2406_16237.paperOfNil_mul` and `fderiv_nil_rightTrans_paper` verify the true right-translation formula and its Jacobian.

---

### 4. Example 3.23 (`ℍ`): Rank of `\mathcal{V}` and ad-rank local controllability claim

- **Source location**: `main.tex`, Section 3.2, Example 3.23, lines 1069–1078 (`arXiv:2406.16237v1`).
- **Note**: Lines 1069–1078 form the matrix
  $$\mathcal{V} = \begin{bmatrix} \frac{3}{2} & \frac{1}{2} & -\frac{1}{2} \\ 1 & 1 & 1 \\ \frac{5}{2} & \frac{3}{2} & \frac{1}{2} \end{bmatrix}$$
  whose columns are $(T^2 X_0, T X_0, X_0)$ for $T = d(f_0)_1$ and $X_0 = \hat{d}F_0$, and assert that $\mathrm{rank}(\mathcal{V}) = 3$, concluding local controllability via the ad-rank theorem (Theorem 3.18). However, the columns of $\mathcal{V}$ satisfy $\mathrm{col}_0 - 2\,\mathrm{col}_1 + \mathrm{col}_2 = 0$ (all vectors $T^k X_0$ lie in the $T$-invariant two-dimensional plane $\{v \in \mathbb{R}^3 : v_1 + v_2 - v_3 = 0\}$), so $\det(\mathcal{V}) = 0$, $\mathrm{rank}(\mathcal{V}) = 2 \neq 3$, and the Heisenberg system does not satisfy the ad-rank condition.
- **Lean counterexample**: `Papers.arxiv_2406_16237.nil_kalman_vecs` and `Papers.arxiv_2406_16237.erratum_nil_adRank` in [`ExamplesHeisenberg.lean`](Papers/arxiv_2406_16237/ExamplesHeisenberg.lean) prove that the columns of `paperNilVMat` equal $(T^2 X_0, T X_0, X_0)$ in paper coordinates, `paperNilVMat.mulVec ![1, -2, 1] = 0`, `paperNilVMat.det = 0`, `paperNilVMat.rank = 2 ≠ 3`, and `¬ SatisfiesAdRank 𝓘(ℝ, ℝ × ℝ × ℝ) F_nil nilAut`.
- **Formalized statement**: Accessibility of the Heisenberg system still holds unconditionally for $U = [-1, 1]$ (and any neighborhood $U$ with $0 \in \mathrm{int}\,U$) via the maximal Lie subalgebra criterion (Theorem 3.17), since $\dim W = 2$ and $\mathfrak{h} = \mathfrak{g}$ (`finrank_controlDerivSpan_F_nil`, `accessibilitySubalgebra_F_nil_eq_top`, `isAccessible_F_nil`, and `isAccessible_F_nil_Icc`). Local controllability at the identity (`1 ∈ int R(1)`), however, is not established by the ad-rank criterion (Theorem 3.18) for this example.

## Source & Attribution

- **Title**: *An accessibility condition for discrete-time linear systems on Lie groups*
- **Author(s)**: Thiago Matheus Cavalheiro, Alexandre José Santana, Eduardo Celso Viscovini
- **Copyright**: Copyright © 2024 Thiago Matheus Cavalheiro, Alexandre José Santana, Eduardo Celso Viscovini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16237 (`arXiv:2406.16237`); arXiv math.OC (2024)
- **Formalized Version**: `arXiv:2406.16237v1` (submitted 2024-06-23; compiled source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, and examples in **Sections 2, 3, 3.1, and 3.2 (Examples 3.21–3.23)** of `arXiv:2406.16237v1`, verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2406_16237`.

Explicit scope boundaries and source notes:

1. **Cited Baire stabilization & Lie-group subgroup machinery proved unconditionally**: Both the Baire-category stabilization of nonempty interior for `R_k(1)` on compact control ranges (cited from Colonius–Santana–Cossich `[CCS2]` in Remark 3.3 and Lemma 3.4) and the Frobenius integral-leaf / curve-endpoint / horizontal-map theory for connected Lie subgroups generated by a subalgebra (in `PaperLib.Geometry.Lie.ConnectedSubgroup`) are proved from first principles under standard Lean axioms.
2. **Generated subgroup and convex boundary corollary (`main.tex` lines 409–411, 581–588)**: `subgroupClosure_image_eq_connectedSubgroup` proves under standard Lean axioms that on an open connected `U ∋ 0` with `F` `C¹` and `F 0 = 1`, `Subgroup.closure (F '' U)` equals the connected Lie subgroup generated by `{d̂ F_x(y) : x ∈ U, y ∈ V}` (without needing Yamabe's theorem). Likewise, `subgroupClosure_image_eq_interior` formalizes Corollary 3.16 (`Subgroup.closure (F '' U) = Subgroup.closure (F '' interior U)`) under the paper's standing `C¹`-on-`int U` and continuous-on-`U` regularity (`main.tex` lines 167 and 588), while `image_subset_connectedSubgroup_iff_interior` proves the connected-Lie-subgroup containment equivalence assuming only continuity on `U`.
3. **Global controllability remarks citing unpublished thesis (out of scope)**: The closing remarks of Example 3.22 (`main.tex` line 957, citing Cavalheiro's unpublished 2024 doctoral thesis, Theorem 79, for global controllability on `Aff(2, ℝ)` when `f_0` is inner with `d = 1`) and Example 3.23 (`main.tex` line 1080, citing Theorem 69 of the same unpublished thesis for global controllability on `ℍ`) are external unpublished claims and are not formalized here.
4. **Section 3.2 computational/statement discrepancies (`## Formalization Notes`)**: Four discrepancies between the printed text of Section 3.2 and the mathematical objects constructed in Examples 3.21 and 3.23 are documented with compiling Lean counterexamples and amended statements in [Formalization Notes](#formalization-notes). In particular, the 3-dimensional Heisenberg example in Example 3.23 satisfies accessibility via the maximal Lie subalgebra criterion (`dim W = 2`, `h = g`), while the ad-rank matrix `𝒱` printed at lines 1071–1077 has rank `2 ≠ 3` and the system does not satisfy `SatisfiesAdRank`.

## Section-to-Module Map

| Source section | Lean module | Main results & carriers |
|:--- |:--- |:--- |
| Background Lie theory | [`ConnectedSubgroup.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Lie/ConnectedSubgroup.lean) | `LieSubalgebra.connectedSubgroup`, integral leaf identification, countable flat-chart slices, empty interior for proper subalgebras, curve-endpoint closure, right Maurer–Cartan rigidity |
| Section 2 | [`DiscreteControl.lean`](Papers/arxiv_2406_16237/DiscreteControl.lean) | `shiftControl`, `trajectory`, `trajectory_add`, `exists_trajectory_concat`, `reachableSet`, `controllableSet`, `hatReachableSet`, `isOpen_hatReachableSet`, `IsAccessible`, `IsControllable`, `IsControlSet`, `linearStep`, `trajectory_linearStepPerm` (Proposition 2.6), `reachableSetAt_reversedLinearStep_eq_controllableSetAt` (Lemma 2.7) |
| Section 3 | [`Reachability.lean`](Papers/arxiv_2406_16237/Reachability.lean) | Proposition 3.1 (1)–(6), `nonempty_interior_reachableSetAt_iff_controllableSetAt` (Proposition 3.2), Baire stabilization (Remark 3.3), `isAccessible_linearStep_lieGroup_iff` (Lemma 3.4) |
| Section 3.1 (lines 308–395) | [`RightDeriv.lean`](Papers/arxiv_2406_16237/RightDeriv.lean) | `rightTranslateEquiv`, `hatDeriv`, `addHatDeriv`, `hatDerivToNormed`, `hatDeriv_multiplicative_eq_fderiv`, `addHatDeriv_monoidHom`, `hatDerivToNormed_tangentAd`, `smallestInvariantSubspace`, `SatisfiesAdRank` (Definition 3.6), `controlDerivSpan` (`W`), `controlAdSpan` (`V`), `accessibilitySubalgebra` (`h`) |
| Section 3.1 (lines 397–600) | [`Accessibility.lean`](Papers/arxiv_2406_16237/Accessibility.lean) | `image_subset_connectedSubgroup_accessibilitySubalgebra` (Proposition 3.7), `subgroupClosure_image_eq_connectedSubgroup`, `accessibilitySubalgebra_eq_smallestInvariant_of_subgroupClosure`, `reachableSetAt_subset_connectedSubgroup_accessibilitySubalgebra` (Proposition 3.9), `isAccessible_linearStep_iff_accessibilitySubalgebra_eq_top` (Theorem 3.8), `curve_endpoint_mem_connectedSubgroup_unit` (Lemma 3.15), `image_subset_connectedSubgroup_iff_interior`, `subgroupClosure_image_eq_interior` (Corollary 3.16), `isAccessible_linearStep_iff_of_compact_convex` (Theorem 3.17) |
| Section 3.1 (lines 615–661) | [`AdRank.lean`](Papers/arxiv_2406_16237/AdRank.lean) | `addHatDeriv_trajFin_zero`, `range_addHatDeriv_trajFin_zero_eq_smallestInvariantSubspace`, `satisfiesAdRank_iff_range_mfderiv_eq_top`, `satisfiesAdRank_fin_iff_span`, `one_mem_interior_reachableSetAt_of_satisfiesAdRank` (Theorem 3.18), `isAccessible_linearStep_of_satisfiesAdRank`, `exists_controlSet_of_satisfiesAdRank` (Proposition 3.20) |
| Section 3.2, Example 3.21 (`SL(2, ℝ)`) | [`ExamplesSL2.lean`](Papers/arxiv_2406_16237/ExamplesSL2.lean) | `conjGL`, `sl2TangentToMatrix`, `exp_nilM_eq_hSL2`, `sl2TangentToMatrix_addHatDeriv_F_sl2`, `sl2_kalman_vecs`, `satisfiesAdRank_F_sl2`, `isRegularPair_F_sl2_zero`, `finrank_controlDerivSpan_F_sl2`, `accessibilitySubalgebra_F_sl2_eq_top`, `sl2_system_properties`, counterexamples `erratum_gl2_inverse`, `erratum_sl2_traj3`, `not_isRegularPair_F_sl2_at_neg_two` |
| Section 3.2, Example 3.22 (`Aff(2, ℝ)`) | [`ExamplesAff2.lean`](Papers/arxiv_2406_16237/ExamplesAff2.lean) | `Aff2Pos` (embedded into `(TauCeti.AffineGroup ℝ)ᵐᵒᵖ`), `aff2_lie_bracket`, `aff2Aut`, `aff2_general_addHatDeriv`, `addHatDeriv_F_aff2`, `controlDerivSpan_F_aff2_Icc`, `accessibilitySubalgebra_F_aff2_eq_top`, `isAccessible_F_aff2`, `isAccessible_F_aff2_Icc`, `satisfiesAdRank_F_aff2_iff`, `aff2_system_properties` |
| Section 3.2, Example 3.23 (`ℍ`) | [`ExamplesHeisenberg.lean`](Papers/arxiv_2406_16237/ExamplesHeisenberg.lean) | `TauCeti.Nil` (`TauCeti.HeisenbergGroup ℝ`), `nilLieGroup`, `nil_tangentAd`, `nil_lie_bracket`, `nilAut`, `groupLieAlgebraMap_nilAut_pow`, `addHatDeriv_F_nil`, `finrank_controlDerivSpan_F_nil`, `accessibilitySubalgebra_F_nil_eq_top`, `isAccessible_F_nil`, `isAccessible_F_nil_Icc`, counterexamples `erratum_nil_right_translation`, `erratum_nil_adRank` |
| Umbrella export | [`arxiv_2406_16237.lean`](Papers/arxiv_2406_16237/) | Public re-export of all eight paper modules |
