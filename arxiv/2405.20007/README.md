# Formalization of `arXiv:2405.20007`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The note below refers to the arXiv manuscript `S._Gupta-_Restriction_of_mod_p_representations.tex` (`arXiv:2405.20007`, revision dated `2025-07-28`; the source archive does not record an explicit `vN` suffix).

1. **Section 3.2, proof of Proposition 3.11 (line 445): $V_r(k)^* \cong V_r(-r-k)$ fails when $r \ge p$.**
   - **Source text:** In the proof of Proposition 3.11 ($V_{(r,r)}(k)$ is $(G_p, \det^{r+k})$-distinguished), the paper states unconditionally that $V_r(k)^* \cong V_r(-r-k)$ and deduces $\mathrm{Hom}_{G_p}(V_r \otimes V_r(k), \det^{r+k}) \cong \mathrm{Hom}_{G_p}(V_r, V_r) \neq 0$.
   - **Mathematical note:** While $V_r(k)^* \cong V_r(-r-k)$ holds when $0 \le r < p$ (since the binomial coefficients $\binom{r}{i}$ are invertible mod $p$), it fails whenever $r \ge p$ in characteristic $p$ (for example, $V_3(0)$ has a Frobenius-twist subrepresentation $V_1^{(1)} \hookrightarrow V_3$ dual to a quotient of $V_3^*$, whereas $V_3(-3)$ has the dual twist as a subrepresentation and no matching quotient).
   - **Formalization & resolution:**
     - `DualCounterexample.lean` proves `not_nonempty_equiv_dual_symDetRep_three_zero_resGL` and `not_nonempty_equiv_dual_symDetRep_three_zero_GL`: $V_3(0)^* \not\cong V_3(-3)$ over both $G_3 = \mathrm{GL}_2(\mathbb{F}_3)$ and $\mathrm{GL}_2(k)$ for every field $k$ of characteristic $3$.
     - `PrimitiveDetForm.lean` proves Proposition 3.11 (`isDistinguished_tprod_symDetRep_detPow`, `isDistinguished_piSymDetRepFinTwo_diag`) unconditionally for all $r \ge 0$, $m \in \mathbb{Z}$, and all primes $p$, by constructing the primitive integral $\det^r$-invariant bilinear pairing $B_{\mathbb{Z}}(e_i, e_j) = \delta_{i+j,r}(-1)^i \frac{M_r}{\binom{r}{i}}$ with $M_r = \mathrm{lcm}_{0 \le i \le r} \binom{r}{i}$ and reducing it modulo $p$.

## Source & Attribution

- **Title**: *On the restriction of some irreducible mod $p$ representations*
- **Author(s)**: Shubhanshi Gupta
- **Copyright**: Copyright © 2025 Shubhanshi Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20007 (`arXiv:2405.20007v3`, revision dated `2025-07-28`; arXiv math.RT)
- **Compiled TeX Source**: `S._Gupta-_Restriction_of_mod_p_representations.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean Namespace**: `Papers.arxiv_2405_20007`
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`.

## Summary of Formalized Content

Every definition, lemma, proposition, theorem, corollary, and remark in the source manuscript (`S._Gupta-_Restriction_of_mod_p_representations.tex`) is formalized faithfully inside `Papers/arxiv_2405_20007/`:

| Module | Paper Section & Statements | Key Declarations |
| --- | --- | --- |
| `CharacterTheory.lean` | §2.1 (Theorem 2.1) | `brauerNesbitt_modEq_of_character_eq`, `semisimplification` |
| `SemisimpleCancellation.lean` | §2.1 (Corollary 2.2) | `semisimplification_equiv_directSum_iff_finrank_eq`, `nonempty_equiv_of_prod_equiv_prod_left`, `equivProdOfSurjectiveOfSemisimplification` |
| `SymmetricReps.lean` | §2.2 (Remark 1) | `detPowChar`, `symDetRep`, `polySymDetRep`, `symDetEquivPoly`, `piSymDetRep`, `resPiSymDetRepFinTwoEquiv`, `resPiSymDetRepFinThreeEquiv` |
| `SymmetricIrreducibility.lean` | §2.2 | `isIrreducible_polySymRep_resSL`, `isIrreducible_symDetRep_resSL`, `isIrreducible_symDetRep_resGL` |
| `QuadraticSemisimplification.lean` | §3 (Theorem 3.1, Lemma 3.2, Corollary 3.3, Corollary 3.4) | `char_tprod_symDetRep_diagGL`, `char_res_quad_upperTriangular`, `char_res_quad_of_irreducible_charpoly`, `semisimplification_tprod_symDetRep_equiv`, `semisimplification_resPiSymDetRepFinTwo_equiv` |
| `QuadraticDecomposition.lean` | §3 (Lemma 3.5, Remarks 2–4, Theorem 3.6, Corollary 3.7) | `polyMulIntertwining`, `polyDerivIntertwining`, `equiv_tprod_symDetRep_resGL`, `equiv_resPiSymDetRepFinTwo`, `equiv_resPiSymDetRepFinTwo_twist`, `equiv_resSL_piSymDetRepFinTwo` |
| `CharacteristicTwo.lean` | §3.1 (Lemma 3.8, Proposition 3.9) | `charTwoV₁TensorV₁`, `charTwoW`, `not_exists_retraction_charTwo`, `socle_charTwo_eq`, `loewyNat_charTwo` |
| `ModularGelfandDistinction.lean` | §3.2 (Definitions 1–2, Proposition 3.10) | `IsModularGelfandPair`, `IsDistinguished`, `finrank_intertwiningMap_trivial_resPiSymDetRepFinTwo`, `isDistinguished_resPiSymDetRepFinTwo_one_iff` |
| `PrimitiveDetForm.lean` | §3.2 (Proposition 3.11) | `primitiveDetFormZ`, `primitiveDetForm`, `primitiveDetForm_ne_zero`, `isDistinguished_tprod_symDetRep_detPow`, `isDistinguished_piSymDetRepFinTwo_diag` |
| `DualCounterexample.lean` | §3.2 (Proof of Proposition 3.11, self-duality note) | `not_nonempty_equiv_dual_symDetRep_three_zero_resGL`, `not_nonempty_equiv_dual_symDetRep_three_zero_GL` |
| `SocleEmbedding.lean` | §3.2 (Proposition 3.11, socle embedding) | `omegaDetVec`, `omegaDetPowHomog_ne_zero`, `exists_det_subrepresentation_tprod_symDetRep`, `det_subrep_le_socle_piSymDetRepFinTwo` |
| `CubicDecomposition.lean` | §4 (Theorem 4.1, Remark 5, Corollary 4.2) | `cubicMultCase1`, `cubicMultCase2`, `equiv_tprod3_symDetRep`, `equiv_resPiSymDetRepFinThree`, `equiv_resPiSymDetRepFinThree_twist`, `equiv_resSL_piSymDetRepFinThree` |
| `SquareTrace.lean` | §5 (Conclusion, trace helpers) | `trace_symSquare_upperTriangular`, `trace_altSquare_upperTriangular` |
| `SymmetricSquareRemarks.lean` | §5 (Conclusion) | `symDetSquareConjecture`, `tprod_self_equiv_symSquare_prod_altSquare`, `omegaDetPow_mem_symmetricTensors_of_even`, `omegaDetPow_mem_antisymmetricTensors_of_odd`, `finrank_symSquare_charTwist_det_eq_altSquare`, `char_symSquare_charTwist_det_eq_altSquare` |

## Open Conjecture Handling

The Section 5 conjecture ($\mathrm{Sym}^2(V_r) \otimes \det \cong \mathrm{Alt}^2(V_{r+1})$ as $G_p$-representations for $0 \le r < p - 1$) is stated cleanly as a `Prop` predicate `symDetSquareConjecture` in `SymmetricSquareRemarks.lean` without assuming or axiomatizing it; all remaining Section 5 remarks (tensor-square splitting for $p \ne 2$, parity embedding of $\det^r$, dimension equality, and ordinary character equality) are proved unconditionally under standard Lean axioms.
