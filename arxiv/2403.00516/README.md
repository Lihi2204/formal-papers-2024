# Extensions of Braid Group Representations to the Monoid of Singular Braids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2403.00516v1** (*Extensions of braid group representations to the monoid of singular braids*, by Valeriy G. Bardakov, Nafaa Chbili, and Tatyana A. Kozlovskaya), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and formula discrepancies encountered while formalizing Valeriy G. Bardakov, Nafaa Chbili, and Tatyana A. Kozlovskaya, *Extensions of braid group representations to the monoid of singular braids* (`arXiv:2403.00516v1`, `LBKR17.tex`). Each item cites the compiled source location in `arXiv:2403.00516v1`, gives a compiling counterexample on complex carriers with `ℚ`-transcendental (and `ℚ`-algebraically independent) parameters satisfying the paper's standing assumptions, and points to the amended theorem formalized in `Papers/arxiv_2403_00516/`.

---

### 1. Theorem 3.2 (, `LBKR17.tex` lines 367–381, `arXiv:2403.00516v1`) — Three-Parameter Space of Extensions for `n = 3, 4`

- **Source statement**: Under the standing assumption (`LBKR17.tex` line 365) that `R = ℤ[t^{±1}, q^{±1}] ≤ ℂ` with `t, q ∈ ℂ` transcendental over `ℚ` and `V_m` a `ℂ`-vector space of dimension `m = n(n - 1)/2`, Theorem 3.2 constructs the two-parameter family `Φ^{u,v}_{LKB}(\tau_i) = u \varphi_{LKB}(\sigma_i) + v \mathrm{id}` and states: *"Moreover, for `n = 3, 4` any extension of the LKBR to `SM_n` has this form."*
- **Note**: For generic `(q, t)`, the elementary LKB operator `\varphi_{LKB}(\sigma_i)` has cubic minimal polynomial `(X - 1)(X + q)(X - t q^2)` with three distinct eigenvalues `1, -q, t q^2`, so `\varphi_{LKB}(\sigma_i)^{-1}` is linearly independent of `\{\varphi_{LKB}(\sigma_i), \mathrm{id}\}`. By Proposition 4.1, the three-parameter family
  \[
    \Phi_{a,b,c}(\tau_i) = a\,\varphi_{LKB}(\sigma_i) + b\,\varphi_{LKB}(\sigma_i)^{-1} + c\,\mathrm{id}
  \]
  defines an extension of `\varphi_{LKB}` to `SM_n` for all `a, b, c \in \mathbb{C}`. In particular, `\Phi_{0,1,0}(\tau_i) = \varphi_{LKB}(\sigma_i)^{-1}` is an invertible extension to `SM_n` (and `SB_n`) for `n = 3` and `n = 4` that does not lie in `\mathrm{span}\{\varphi_{LKB}(\sigma_i), \mathrm{id}\}`.
- **Counterexamples**:
  - `Papers.arxiv_2403_00516.exists_lkb_extension_not_two_param_three` and `Papers.arxiv_2403_00516.not_two_param_of_algebraicIndependent_three` (`KrammerClassification.lean`)
  - `Papers.arxiv_2403_00516.exists_lkb_extension_not_two_param_four` and `Papers.arxiv_2403_00516.not_two_param_of_algebraicIndependent_four` (`KrammerClassification.lean`)
- **Amended classification**:
  - `Papers.arxiv_2403_00516.lkb_extension_iff_three_param_three` (`KrammerClassification.lean`): over any field `K` with `1, -q, t q^2` pairwise distinct, an `SM_3` matrix homomorphism extends `lkbRep` if and only if it belongs to `lkbSingularExtThreeParam q t a b c`.
  - `Papers.arxiv_2403_00516.lkb_extension_iff_three_param_four` (`KrammerClassification.lean`): over any field `K` with `1, -q, t q^2` pairwise distinct, `q ≠ 1`, and `t q^3 ≠ -1`, an `SM_4` matrix homomorphism extends `lkbRep` if and only if it belongs to `lkbSingularExtThreeParam q t a b c` (with `exists_lkb_extension_not_three_param_four_at_reducibility_locus` showing necessity of `t q^3 ≠ -1`).
  - `Papers.arxiv_2403_00516.lkb_extension_iff_three_param_complex` (`KrammerClassification.lean`): unconditional specialization over `ℂ` for any `t, q : ℂ` with `AlgebraicIndependent ℚ ![t, q]`.

---

### 2. Remark 3.3 (`LBKR17.tex` lines 455–459, `arXiv:2403.00516v1`) — Leading `u^6` Coefficient in the `n = 4` Determinant

- **Source statement**: Remark 3.3 displays the expanded `24`-term polynomial for `\det(\Phi^{u,v}_{LKB}(\tau_i))` in `B_4` starting with `4 t u^6 + v^6 - 2 q u v^5 + \dots`.
- **Note**: Because `\det(\varphi_{LKB}(\sigma_1)) = (t q^2)(1)^3(-q)^2 = q^4 t`, the `u^6` coefficient of `\det(u\,\varphi_{LKB}(\sigma_i) + v\,\mathrm{id}) = (u t q^2 + v)(u + v)^3(v - u q)^2` is `q^4 t u^6` rather than `4 t u^6` (where the exponent `q^4` appears to have been typeset as `4`; the remaining `23` terms match the expansion).
- **Counterexample**: `Papers.arxiv_2403_00516.not_det_lkbSingularExt_four_paper_formula` (`KrammerExtension.lean`)
- **Amended formulas**: `Papers.arxiv_2403_00516.det_lkbSingularExt_four_tau_factored` and `Papers.arxiv_2403_00516.det_lkbSingularExt_four_tau` (`KrammerExtension.lean`).

---

### 3. Subsection 3.1 (`LBKR17.tex` line 518, `arXiv:2403.00516v1`) — Invertibility Condition for the Burau Singular Extension

- **Source statement**: For `t \in \mathbb{C}` transcendental over `\mathbb{Q}` and `a \in \mathbb{C}`, Subsection 3.1 defines `\Phi_B \colon SM_n \to M_n(\mathbb{C})` with `2 \times 2` active block `\bigl(\begin{smallmatrix} 1 - t + a t & t - a t \\ 1 - a & a \end{smallmatrix}\bigr)` on `\tau_i` and states: *"If `a \neq 1/2`, then we get a representation of `SB_n`."*
- **Note**: The determinant of `\Phi_B(\tau_i)` is `(1 - t + a t) a - (t - a t)(1 - a) = a(1 + t) - t`. For transcendental `t \in \mathbb{C}`, `1 + t \neq 0` and `\Phi_B(\tau_i)` fails to be invertible at `a = t / (1 + t) \neq 1/2`, whereas `a \neq 1/2` is the `t = 1` specialization `a(1 + 1) - 1 \neq 0`.
- **Counterexample**: `Papers.arxiv_2403_00516.exists_transcendental_burau_singular_not_invertible` (`KrammerExtension.lean`)
- **Amended criterion**: `Papers.arxiv_2403_00516.det_burauSingularExt_tau`, `Papers.arxiv_2403_00516.forall_isUnit_burauSingularExt_tau_iff`, and `Papers.arxiv_2403_00516.burauSingularGroupExt` (`KrammerExtension.lean`), together with the `t = 1` specialization `Papers.arxiv_2403_00516.forall_isUnit_burauSingularExt_one_tau_iff`.

---

### 4. Section 5, Propositions 5.2 and 5.4 and Examples 5.5–5.6 (`LBKR17.tex` lines 690–979, `arXiv:2403.00516v1`) — Exterior Square of Burau and Defect Formulas

- **Source statements**:
  1. Proposition 5.2 (line 693) lists `u_{i, i+1} \mapsto (1 - q) u_{i, i+1}` for the exterior-square Burau representation `\varphi_{DB}(\sigma_i)(u_{k, l}) = \varphi_B(\sigma_i)(e_k) \wedge \varphi_B(\sigma_i)(e_l)`.
  2. Proposition 5.4 (lines 712–736) and Examples 5.5–5.6 (lines 746–979) propagate `1 - q` into `g_i^{-1}` (`-\frac{1}{q - 1}`), `d_i` (`t q^2 + q - 1`), and `k_i` (`-\frac{t q^2}{q - 1}`); in addition, line 712 reverses the subtraction sign relative to Definition 5.3 (`d_w = \varphi_{DB}(w) - \varphi_{LKB}(w)`), line 728 writes `v_{k, l} \mapsto v_{k, l}` on disjoint pairs `\{k, l\} \cap \{i, i+1\} = \emptyset` in `d_i`, and line 734 writes `w_{k, i+1} \mapsto w_{k, i+1} + (q - 1) w_{k+1, i+1}` for `k < i` in `k_i`.
- **Note**:
  1. Since `\varphi_B(\sigma_i)(e_i) = (1 - q) e_i + q e_{i+1}` and `\varphi_B(\sigma_i)(e_{i+1}) = e_i`, alternating bilinearity yields `((1 - q) e_i + q e_{i+1}) \wedge e_i = -q (e_i \wedge e_{i+1}) = -q u_{i, i+1}`. Replacing `-q` by `1 - q` also violates the braid relation `M_1 M_2 M_1 = M_2 M_1 M_2` on `B_3` whenever `q \notin \{0, 1\}`.
  2. With `\varphi_{DB}(\sigma_i)(u_{i, i+1}) = -q u_{i, i+1}`, the adjacent-pair entries of `\varphi_{DB}(\sigma_i)^{-1}`, `d_{\sigma_i} = \varphi_{DB}(\sigma_i) - \varphi_{LKB}(\sigma_i)`, and `k_{\sigma_i} = \varphi_{DB}(\sigma_i)^{-1}\varphi_{LKB}(\sigma_i)` are `-q^{-1}`, `-(t q^2 + q)`, and `-t q`, respectively; on disjoint pairs `\{k, l\} \cap \{i, i+1\} = \emptyset`, both representations fix the basis vector so `d_{\sigma_i}(v_{k, l}) = 0`; and in the row-matrix product `k_{\sigma_i} = \varphi_{DB}(\sigma_i)^{-1} \varphi_{LKB}(\sigma_i)`, row `(k, i + 1)` (`k < i`) of `\varphi_{DB}(\sigma_i)^{-1}` is `q^{-1} e_{k, i} + \frac{q - 1}{q} e_{k, i+1}`, whose image under `\varphi_{LKB}(\sigma_i)` is `w_{k, i+1} + (q - 1) w_{i, i+1}` (supported on `w_{i, i+1}` rather than `w_{k+1, i+1}`).
- **Counterexamples** (`ExteriorBurauDefect.lean`):
  - `Papers.arxiv_2403_00516.exists_transcendental_doubleBurau_ne_paper` and `Papers.arxiv_2403_00516.exists_transcendental_paperDoubleBurau_not_braid`
  - `Papers.arxiv_2403_00516.exists_transcendental_braidAdditiveDefect_disjoint_zero`
  - `Papers.arxiv_2403_00516.exists_transcendental_braidMultiplicativeDefect_offDiag`
  - `Papers.arxiv_2403_00516.exists_transcendental_defect_adjPair_ne_paper`
- **Amended theorems** (`ExteriorBurauDefect.lean`):
  - Proposition 5.2: `doubleBurau_wedgeStrandBasis_*` and `row_doubleBurauMatrix_*`
  - Proposition 5.4: `row_doubleBurauRep_sigma_inv_*`, `row_braidAdditiveDefect_sigma_*`, and `row_braidMultiplicativeDefect_sigma_*`
  - Examples 5.5 & 5.6: `doubleBurauMatrixThree_*`, `doubleBurauMatrixFour_*`, `coe_doubleBurauRepThree_sigma_*_inv`, `coe_doubleBurauRepFour_sigma_*_inv`, `coe_braidMultiplicativeDefectThree_sigma_*`, `coe_braidMultiplicativeDefectFour_sigma_*`, `braidAdditiveDefectThree_sigma_*`, and `braidAdditiveDefectFour_sigma_*`.

## Source & Attribution

- **Title**: *Extensions of braid group representations to the monoid of singular braids*
- **Author(s)**: Valeriy G. Bardakov, Nafaa Chbili, Tatyana A. Kozlovskaya
- **Copyright**: Copyright © 2024 Valeriy G. Bardakov, Nafaa Chbili, Tatyana A. Kozlovskaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00516 (`arXiv:2403.00516v1`); arXiv math.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every formalizable definition, proposition, theorem, corollary, remark calculation, and explicit matrix or polynomial example in `LBKR17.tex` (`arXiv:2403.00516v1`), proved under standard Lean axioms without external axioms or conditional hypotheses:

- **Singular braid monoids and groups (Section 2 & Section 4)**: the Baez–Birman singular braid monoid `SingularBraidMonoid n` and singular braid group `SingularBraidGroup n` via monoid and group presentations, universal lifting and extensionality principles, injective embeddings of `TauCeti.BraidGroup n`, conjugacy of singular generators `τ_i`, promotion of singular-braid-monoid representations with invertible `Φ(τ_i)` to `SingularBraidGroup n`, classical Artin and Burau representation bridges, the three-parameter associative-algebra and group-algebra extensions `algebraThreeTermExt` and `groupAlgebraExt` (Proposition 4.1), and Birman's representation `birmanRep`.
- **Lawrence–Krammer–Bigelow and Burau extensions (Section 3)**: Bigelow's six-case row-action formulation of the Lawrence–Krammer–Bigelow representation `lkbRep` on ordered strand pairs `TauCeti.BraidGroup.StrandPair n`, its cubic minimal identity and polynomial inverse, explicit `3 × 3` and `6 × 6` generator matrices (Example 3.1), existence of `ℚ`-algebraically independent complex transcendentals `t, q : ℂ` generating the Laurent subring `ℤ[t^{±1}, q^{±1}] ≤ ℂ`, the two-parameter and three-parameter LKB singular extensions `lkbSingularExt` and `lkbSingularExtThreeParam` and their `SB_n` promotion `lkbSingularGroupExt` (Theorem 3.2), the `n = 3` and `n = 4` singular determinants (Remark 3.3), the sharp repaired three-parameter classification of all matrix extensions of `lkbRep` on three and four strands together with complex counterexamples to two-parameter uniqueness, and the Burau singular extension `burauSingularExt` with determinant `a (1 + t) - t` (Proposition 3.5).
- **Exterior square of the Burau representation and representation defects (Section 5)**: additive and multiplicative defects `additiveDefect` and `multiplicativeDefect` of linear group representations (Definition 5.1), the genuine second exterior power `doubleBurauRep` constructed on `⋀[R]^2 (Fin n → R)` via `exteriorPower.map 2` in the ordered wedge basis `u_{k, l} = e_k ∧ e_l`, the repaired six-case formulas for `doubleBurauRep (sigma i)`, its inverse, and the LKB–double-Burau defects `braidAdditiveDefect` and `braidMultiplicativeDefect` (Propositions 5.2 and 5.4), and all explicit `3 × 3` and `6 × 6` matrices on `B_3` and `B_4` (Examples 5.5 and 5.6).
- **Closed-braid link invariants and Temperley–Lieb representations (Section 6)**: the LKB characteristic polynomial `lkbCharPoly`, conjugation invariance, descent of the Markov-equivalence polynomial class `lkbQuotientCharPolyClass` (Proposition 6.1) and Markov-orbit polynomial set `lkbQuotientPolySet` (Corollary 6.3) to `TauCeti.MarkovQuotient`, all seven characteristic polynomial evaluations and Markov closure equivalences for the unknot, Hopf link, and trefoil braids (Example 6.4), and the Temperley–Lieb singular braid representation `tlSingularRep` (Subsection 6.3).

Questions 4.2, 4.3, 6.2, 6.5, and 6.6 in `LBKR17.tex` are open research questions posed by the authors without theorem statements and are not formalized as theorems. Statement and formula discrepancies in `arXiv:2403.00516v1` are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2403.00516v1`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 1 (Notations) & Section 2 | `Papers/arxiv_2403_00516/SingularBraid.lean` | `SingularBraidMonoid`, `SingularBraidGroup`, `ofBraid`, `retractToBraid`, `promoteToGroup`, `promoteMatrixToGL`, `IsBraidRepExtension`, Artin & Burau bridges |
| Section 3 (, Eq. , Example 3.1 ) | `Papers/arxiv_2403_00516/KrammerRep.lean` | `lkbRowVec`, `lkbMatrix`, `lkbMatrix_cubic`, `lkbInvMatrix`, `lkbRep`, `strandPairThreeEquiv`, `strandPairFourEquiv`, `3 × 3` & `6 × 6` generator matrices |
| Section 3 (Theorem 3.2  existence, Remark 3.3, Subsection 3.1, Proposition 3.5) | `Papers/arxiv_2403_00516/KrammerExtension.lean` | `exists_algebraicIndependent_complex`, `laurentSubring`, `lkbSingularExt`, `lkbSingularGroupExt`, `det_lkbSingularExt_three_tau`, `det_lkbSingularExt_four_tau`, `burauSingularExt`, `det_burauSingularExt_tau` |
| Section 3 (Theorem 3.2  classification & uniqueness counterexamples) | `Papers/arxiv_2403_00516/KrammerClassification.lean` | `exists_lkb_extension_not_two_param_three`, `exists_lkb_extension_not_two_param_four`, `lkb_extension_iff_three_param_three`, `lkb_extension_iff_three_param_four`, `lkb_extension_iff_three_param_complex`, `exists_lkb_extension_not_three_param_four_at_reducibility_locus` |
| Section 4 (, Proposition 4.1 , Birman representation) | `Papers/arxiv_2403_00516/SingularBraid.lean` | `algebraThreeTermExt`, `groupAlgebraExt`, `birmanRep`, `birmanRep_tau_ne_zero` |
| Section 5 (, Definitions 5.1 & 5.3, Propositions 5.2 & 5.4, Examples 5.5 & 5.6) | `Papers/arxiv_2403_00516/ExteriorBurauDefect.lean` | `additiveDefect`, `multiplicativeDefect`, `wedgeStrandBasis`, `exteriorSquareMatrix`, `doubleBurauRep`, `braidAdditiveDefect`, `braidMultiplicativeDefect`, `3 × 3` & `6 × 6` defect matrices |
| Section 6 (, Proposition 6.1 , Corollary 6.3, Example 6.4, Subsection 6.3) | `Papers/arxiv_2403_00516/LinkInvariantsAndTL.lean` | `lkbCharPoly`, `lkbCharPoly_conj`, `lkbQuotientCharPolyClass`, `lkbQuotientPolySet`, all 7 Example 6.4 evaluations, `tlSingularRep` |
| Paper Umbrella | `Papers/arxiv_2403_00516.lean` | Re-exports all six modules under `namespace Papers.arxiv_2403_00516` |
