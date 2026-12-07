# Formalization of `arXiv:2412.08354v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quy Thuong Lê and Hoang Long Nguyen, *The Igusa local zeta function of certain Thom-Sebastiani type functions* (`arXiv:2412.08354v1`).

## Scope

All definitions, lemmas, propositions, theorems, and corollaries compiled in `main.tex` are formalized in `Papers.arxiv_2412_08354` over canonical nonarchimedean local-field, residue-field, Haar-measure, multivariate-polynomial, and polyhedral carriers from `Mathlib`, `TauCeti`, and `PaperLib`, using **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Three source-statement discrepancies in `arXiv:2412.08354v1` (Lemma 4.3, Lemma 4.4, and Corollary 4.7) are refuted by explicit `ℚ_[5]` counterexamples under standard Lean axioms and proved in their sharp repaired forms (together with all downstream results including Theorem 4.5). See [Formalization Notes](#formalization-notes) for details.

## Module Map

| File | Paper Section / Content | Key Declarations |
| --- | --- | --- |
| [Papers/arxiv_2412_08354.lean](Papers/arxiv_2412_08354/) | Export module | Re-exports all paper modules |
| [Papers/arxiv_2412_08354/Defs.lean](Papers/arxiv_2412_08354/Defs.lean) | §§1, 2.1–2.2, 3.1, 4.1 | `localSpaceHaar`, `igusaZeta`, `igusaZetaRegion`, `thomSebastiani`, `preimageResidue`, `iterSingularSet`, `singIndex`, `critIndex`, `newtonPolyhedron`, `faceCone`, `facetNormalSet`, `IsNewtonNonCritical`, `poleFactor` |
| [Papers/arxiv_2412_08354/StationaryPhase.lean](Papers/arxiv_2412_08354/StationaryPhase.lean) | §§2.1, 4.1 | `igusa_stationary_phase`, `igusaZetaRegion_nonnegOrthant_eq_igusaZeta`, `igusaZetaRegion_prodRegion_translate_nat`, `poleFactor_ne_zero` |
| [Papers/arxiv_2412_08354/SingularityBounds.lean](Papers/arxiv_2412_08354/SingularityBounds.lean) | §§2.1–2.2 | `supSingIndex_lt_top` (Prop 2.2), `supCritIndex_lt_top` (Cor 2.3), `iterSingularSet_eq_empty_of_gt` (Lemma 2.4), `perturbation_iter_eq`, `critIndex_thomSebastiani` |
| [Papers/arxiv_2412_08354/ConsecutivePhase.lean](Papers/arxiv_2412_08354/ConsecutivePhase.lean) | §2.2 | `igusaZetaSet_consecutive_stationary_phase`, `igusaZetaSet_preimageResidue_eq_ratPoly_div` (Lemma 2.5), `igusaZetaSet_eq_of_add_pow_mul` (Prop 2.6), `igusaZetaSet_eq_of_add_pow_mul_of_no_critical` (Cor 2.7) |
| [Papers/arxiv_2412_08354/NewtonPolyhedron.lean](Papers/arxiv_2412_08354/NewtonPolyhedron.lean) | §§3.1, 4.2 | `facetNormalSet_finite`, `existsUnique_primitive_normal_of_isFacet`, `faceCone_eq_strictPosCone`, `closedFaceCone_eq_hull`, `finrank_faceCone_add_finrank_face` (Lemma 3.2), `finite_properFaces`, `nonnegOrthant_eq_zero_union_biUnion_faceCone`, `isNewtonNonCritical_monomialScale` |
| [Papers/arxiv_2412_08354/SimplicialCone.lean](Papers/arxiv_2412_08354/SimplicialCone.lean) | §§3.1, 4.2 | `exists_simplicialCone_partition`, `exists_rationalSimplicialCone_partition_nat` (Lemma 3.4), `strictPosCone_inter_nat_eq_biUnion_translate_natCone` |
| [Papers/arxiv_2412_08354/PeriodicSequence.lean](Papers/arxiv_2412_08354/PeriodicSequence.lean) | §3.2 | `hosokawaStep`, `hosokawaSeq`, `hosokawaSeq_periodic`, `sum_hosokawaMu_Icc_one_eq_lcm`, `sum_hosokawaNuNat_Icc_one_eq` (Lemma 3.6) |
| [Papers/arxiv_2412_08354/FaceComputation.lean](Papers/arxiv_2412_08354/FaceComputation.lean) | §4.1 | `faceZeta`, `poleFactorPoly`, `poleFactorProd_ratPoly_add`, `natCone_split_head`, `tsum_natCone_inv_qPow_eq_rat`, `faceComputation_zero_left`, `faceComputation_zero_right` |
| [Papers/arxiv_2412_08354/FaceRecurrence.lean](Papers/arxiv_2412_08354/FaceRecurrence.lean) | §4.1 | `faceZeta_recurrence_one` (repaired Lemma 4.3), `faceZeta_recurrence` (repaired Lemma 4.4), `igusaZetaRegion_natCone_facePoly_thomSebastiani` (Prop 4.2) |
| [Papers/arxiv_2412_08354/ImportantLemma.lean](Papers/arxiv_2412_08354/ImportantLemma.lean) | §4.2 | `facetNormalsOf`, `poleFactorProd_ratPoly_sum`, `important_lemma_zero_left`, `important_lemma_zero_right`, `important_lemma` (Lemma 4.6) |
| [Papers/arxiv_2412_08354/MainTheorem.lean](Papers/arxiv_2412_08354/MainTheorem.lean) | §4.2, §1 | `igusaZetaRegion_faceCone_prod_ratPoly_div` (repaired Cor 4.7), `igusaZeta_thomSebastiani_eq_ratPoly_div` (Theorem 4.5), `cor_main_repaired_witness`, `main_theorem_witness` |
| [Papers/arxiv_2412_08354/ErrataMainCor.lean](Papers/arxiv_2412_08354/ErrataMainCor.lean) | Counterexample for Cor 4.7 | `cor_main_witness_hypotheses`, `cor_main_printed_false` |
| [Papers/arxiv_2412_08354/ErrataCounterexamples.lean](Papers/arxiv_2412_08354/ErrataCounterexamples.lean) | Counterexamples for Lemmas 4.3 and 4.4 | `ez_base_witness_hypotheses`, `ez_base_printed_false`, `ez_induction_witness_hypotheses`, `ez_induction_printed_false` |

## Joint Non-Vacuity Witnesses

Over $\mathbb{Q}_5$, `Papers.arxiv_2412_08354.main_theorem_witness_hypotheses` and `Papers.arxiv_2412_08354.cor_main_repaired_witness_hypotheses` jointly verify all hypotheses of Theorem 4.5 and repaired Corollary 4.7 on the non-monomial two-variable polynomials $f(x_0, x_1) = x_0^2 + x_1^3$ and $g(y_0, y_1) = y_0^3 + y_1^2$ with slant faces $\tau = F_f(3, 2)$ and $\gamma = F_g(2, 3)$, instantiated in `main_theorem_witness` and `cor_main_repaired_witness`.

## Source & Attribution

- **Title**: *The Igusa local zeta function of certain Thom-Sebastiani type functions*
- **Author(s)**: Quy Thuong Lê, Hoang Long Nguyen
- **Copyright**: Copyright © 2024 Quy Thuong Lê, Hoang Long Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08354 (`arXiv:2412.08354v1`); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source paper: Quy Thuong Lê and Hoang Long Nguyen, *The Igusa local zeta function of certain Thom-Sebastiani type functions*, `arXiv:2412.08354v1` (`main.tex`).

Every discrepancy below was discovered while formalizing the compiled source statements under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each printed statement is refuted by an explicit `ℚ_[5]` counterexample verifying all standing and local hypotheses, and every downstream result in `arXiv:2412.08354v1` is proved from the sharp repaired statement.

### 1. Index Shift in Lemma 4.3 (`main.tex:495-501`, `arXiv:2412.08354v1`)

- **Printed statement (`main.tex:498`)**:
  For $u = v = 1$ and all $k \ge 1$,
  $$Z_{c_k, d_k}(s) = \frac{Q_k(q^{-s})}{1 - q^{-1-s}} + q^{-\mu_{k+1} s - \nu_{k+1}} Z_{c_{k+1}, d_{k+1}}(s).$$
- **Discrepancy**:
  The exponent uses $(\mu_{k+1}, \nu_{k+1})$ instead of $(\mu_k, \nu_k)$ (with $(\mu_k, \nu_k)$ extended to $k = 1$ as in `hosokawaMu`, `hosokawaNuNat`, matching $\min(c_1, d_1)$ and the $\tilde{c}, \tilde{d}$ weighting from the $k = 1$ change of variables).
- **Lean disproof (`Papers/arxiv_2412_08354/ErrataCounterexamples.lean`)**:
  - Joint hypothesis witness: `Papers.arxiv_2412_08354.ez_base_witness_hypotheses` over $\mathbb{Q}_5$ with $f(x) = x^2$, $g(y) = y^3$, $\tau = \{2\}$, $\gamma = \{3\}$, $a_0 = (1)$, $b_0 = (1)$.
  - Refutation theorem (standard Lean axioms only): `Papers.arxiv_2412_08354.ez_base_printed_false` (at $k = 1$, where $(c_1, d_1) = (2, 3)$ and $(c_2, d_2) = (2, 1)$, so $(\mu_1, \nu_1) = (2, 1)$ whereas $(\mu_2, \nu_2) = (1, 1)$).
- **Repaired statement & downstream formalization**:
  Proved with $(\mu_k, \nu_k)$ in `Papers.arxiv_2412_08354.faceZeta_recurrence_one` (`Papers/arxiv_2412_08354/FaceRecurrence.lean`), which yields Proposition 4.2 (`Papers.arxiv_2412_08354.igusaZetaRegion_natCone_facePoly_thomSebastiani`).

### 2. Index Shift in Lemma 4.4 (`main.tex:584-590`, `arXiv:2412.08354v1`)

- **Printed statement (`main.tex:587`)**:
  For all $k \ge 1$,
  $$Z_{c_k, d_k}(s) = \frac{Q_k(q^{-s})}{(1 - q^{-1-s})\prod_{(i,j)\ne(1,1)}(1 - q^{c_{a_i,b_j}(s)})} + q^{-\mu_{k+1} s - \nu_{k+1}} Z_{c_{k+1}, d_{k+1}}(s).$$
- **Discrepancy**:
  As in Lemma 4.3, the recurrence term prints $(\mu_{k+1}, \nu_{k+1})$ instead of $(\mu_k, \nu_k)$. (In addition, the surrounding proof text contains minor typographical slips at `main.tex:597` ($l_2, \dots, l_u$ for $l_2, \dots, l_v$) and `main.tex:786,809` ($r_i$ for $r_I$, $c_{a_j b_j}$ for $c_{a_i, b_j}$) that do not affect the statement.)
- **Lean disproof (`Papers/arxiv_2412_08354/ErrataCounterexamples.lean`)**:
  - Joint hypothesis witness: `Papers.arxiv_2412_08354.ez_induction_witness_hypotheses` over $\mathbb{Q}_5$ with $f(x_0, x_1) = x_0^2$, $g(y_0) = y_0^3$, $\tau = \{(2, 0)\}$, $\gamma = \{3\}$, $a = ((1, 0), (0, 1))$, $b = ((1))$.
  - Refutation theorem (standard Lean axioms only): `Papers.arxiv_2412_08354.ez_induction_printed_false` (at $k = 1$).
- **Repaired statement & downstream formalization**:
  Proved with $(\mu_k, \nu_k)$ in `Papers.arxiv_2412_08354.faceZeta_recurrence` (`Papers/arxiv_2412_08354/FaceRecurrence.lean`), yielding Proposition 4.2 (`Papers.arxiv_2412_08354.igusaZetaRegion_natCone_facePoly_thomSebastiani`).

### 3. Sign Typo in Corollary 4.7 (`main.tex:862-868`, `arXiv:2412.08354v1`)

- **Printed statement (`main.tex:865`)**:
  $$Z_{\Delta_\tau \times \Delta_\gamma}(f \oplus g; s) = \frac{Q(q^{-s})}{(1 - q^{-1-s})\prod_{i=1}^r \prod_{j=1}^t (1 - q^{-c_{a_i, b_j}(s)})}.$$
- **Discrepancy**:
  The factor $(1 - q^{-c_{a_i, b_j}(s)})$ has a spurious minus sign in the exponent instead of $(1 - q^{c_{a_i, b_j}(s)})$ (whereas Proposition 4.2, Lemma 4.6, and Theorem 4.5 all correctly print $1 - q^{c_{a_i, b_j}(s)}$). Since $c_{a_i, b_j}(s) = -l s - e|b_j| - e'|a_i|$, $-c_{a_i, b_j}(s)$ diverges as $\mathrm{Re}(s) \to +\infty$, forcing the printed right-hand side to decay too rapidly relative to the true integral.
- **Lean disproof (`Papers/arxiv_2412_08354/ErrataMainCor.lean`)**:
  - Joint hypothesis witness: `Papers.arxiv_2412_08354.cor_main_witness_hypotheses` over $\mathbb{Q}_5$ with $f(x) = x$, $g(y) = y^2$, $\tau = \{1\}$, $\gamma = \{2\}$.
  - Refutation theorem (standard Lean axioms only): `Papers.arxiv_2412_08354.cor_main_printed_false`.
- **Repaired statement & downstream formalization**:
  Proved with $+c_{a_i, b_j}(s)$ in `Papers.arxiv_2412_08354.igusaZetaRegion_faceCone_prod_ratPoly_div` (`Papers/arxiv_2412_08354/MainTheorem.lean`), which combines with Lemma 2.5 to prove Theorem 4.5 (`Papers.arxiv_2412_08354.igusaZeta_thomSebastiani_eq_ratPoly_div`).
