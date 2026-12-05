# Pseudo Generalized Ricci-Recurrent Spacetimes and Modified Gravity (`arXiv:2407.07104v1`)

## Source & Attribution

- **Title**: *Pseudo generalized Ricci-recurrent spacetimes and modified gravity*
- **Author(s)**: Krishnendu De, Uday Chand De
- **Copyright**: Copyright © 2024 Krishnendu De, Uday Chand De (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07104 (`arXiv:2407.07104v1`); DOI: https://doi.org/10.1142/S0217732324500627; Modern Physics Letters A (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes Krishnendu De and Uday Chand De, *Pseudo generalized Ricci-recurrent spacetimes and modified gravity* (`arXiv:2407.07104v1`), on canonical smooth pseudo-Riemannian, Lorentzian, and generalized Robertson–Walker (GRW) warped-product carriers (`ContMDiffNondegenerateMetric`, `IsLorentzianMetric`, `grwWarpedMetric`, `flatDeSitterMetric`, and the general-dimension Weyl divergence identity in `PaperLib.Geometry.PseudoRiemannian.Conformal.WeylDivergence`).

**Important truthfulness disclosure:** Several key compiled claims in `arXiv:2407.07104v1` are mathematically false as stated under the paper's own standing and local hypotheses—specifically the Section 2 existence example (`(2.1)`–`(2.14)`), literal Theorem 1 (Section 3), Corollary parts (2) and (3) (Section 4), literal Theorem 3 (Section 5), Remark 1 (Section 6), and the Strong Energy Condition (SEC) claim for `P(GR_4)` GRW spacetimes in Subsection 6.A. Every sound definition, algebraic/differential derivation, positive theorem (Theorem 2, Corollary parts (1) and (4), Theorem 4, and analytical verification of all four energy conditions on the formal parameter box `[1, 3] × [1, 3]`), and sharp repair is proved in Lean 4, and every false claim is formally refuted by a public theorem proved under standard Lean axioms together with concrete geometric non-vacuity witnesses on 4-dimensional flat-sliced de Sitter spacetime. See [Refuted Key Results](#refuted-key-results) below and [Formalization Notes](#formalization-notes).

## Refuted Key Results

All refutations below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms; full mathematical explanations and exact source citations appear in [Formalization Notes](#formalization-notes):

- **Section 2 example** (`Pseudo_generalized_2.tex:130–220`, eqs `(2.1)`–`(2.14)`, `arXiv:2407.07104v1`): metric `(2.1)` degenerates on `{y¹ = 0} ∪ {y² = 0}` (`Papers.arxiv_2407_07104.metric21Bilin_degenerate_of_coord_zero`); on the open nondegenerate Lorentzian domain `{y¹ ≠ 0, y² ≠ 0}`, `(2.6)` misses a Christoffel term (`Papers.arxiv_2407_07104.derivRicciTensor_example21Metric_coord_zero_one_zero`), line 200 fails because `(∇_{∂_3} Ric)(∂_1, ∂_3) = 1 / (y¹)^3 ≠ 0` (`Papers.arxiv_2407_07104.derivRicciTensor_example21Metric_coord_zero_two_two_ne_zero`), `(2.10)` is asymmetric (`Papers.arxiv_2407_07104.paper21StructureD_not_isStructureTensor`), and no `(u, v, w, D)` makes the metric `P(GR_4)` because `Scal ≡ 0` forces `v = 0` (`Papers.arxiv_2407_07104.example21_not_isPseudoGenRicciRecurrent`, `Papers.arxiv_2407_07104.example21_not_isPseudoGenRicciRecurrentSpacetime`). Positive `P(GR_4)` non-vacuity witness on 4D flat-sliced de Sitter spacetime: `Papers.arxiv_2407_07104.flatDeSitterMetric_isPseudoGenRicciRecurrentSpacetime`.
- **Theorem 1** (`Pseudo_generalized_2.tex:276–279`, with Definition 1 at `223–229`, `arXiv:2407.07104v1`): literal PQE claim refuted on 4D flat-sliced de Sitter spacetime (`W = 0`, `P(GR_4)`, `Ric(·, u♯) = 3 u`), where `α₂ = 0` is forced for every PQE candidate `(u', D', α₁, α₂, α₃)` (`Papers.arxiv_2407_07104.theorem1_refuted_by_flatDeSitter`; non-vacuity witness `Papers.arxiv_2407_07104.theorem1_flatDeSitter_PGR4_witness`). Sharp positive repair under explicit smoothness and nowhere-vanishing of `(α₁, α₂, α₃)`: `Papers.arxiv_2407_07104.isPseudoQuasiEinstein_of_conformallyFlat_repaired` (unconditional algebraic decomposition `Papers.arxiv_2407_07104.hasPQERicciForm_of_conformallyFlat`).
- **Corollary parts (2) and (3)** (`Pseudo_generalized_2.tex:345–353`, `arXiv:2407.07104v1`): contracting `(4.5)` with `u♯` forces `f₁ - f₃ - θ = 0` (`Papers.arxiv_2407_07104.grw_f1_sub_f3_sub_theta_eq_zero`) and `Ric = θ g` (`Papers.arxiv_2407_07104.grw_ricci_eq_theta_smul_g`), making both the dust condition/fluid in part (2) and the radiation condition/fluid in part (3) impossible for `φ ≠ 0, θ ≠ 0` (`Papers.arxiv_2407_07104.corollary2_condition_impossible`, `Papers.arxiv_2407_07104.corollary2_dust_impossible`, `Papers.arxiv_2407_07104.corollary3_condition_impossible`, `Papers.arxiv_2407_07104.corollary3_radiation_impossible`; standing-hypothesis witness `Papers.arxiv_2407_07104.grw_theorem2_flatDeSitter_witness`).
- **Theorem 3** (`Pseudo_generalized_2.tex:416–418`, `arXiv:2407.07104v1`): refuted on the stiff-fluid branch by a non-vacuum stiff fluid (`σ = p = -1/4`) on 4D flat-sliced de Sitter spacetime (`H = 1 / √24`) solving `f(R, T^2) = R + T^2` gravity (`Papers.arxiv_2407_07104.theorem3_stiff_nonvacuum_witness`); refuted on the dark-energy branch even when Einstein's field equations are simultaneously imposed (`σ = 1/4`, `p = -1/4`, `κ = 1/2`, contradicting `p = σ = constant`: `Papers.arxiv_2407_07104.theorem3_refuted_darkEnergy_p_ne_sigma`); algebraic dust exception at `κ = 1`: `Papers.arxiv_2407_07104.frt2_dust_kappa_one_algebraic` (sharp conditional split under `(e9)` in `Papers.arxiv_2407_07104.frt2_with_gr_relation_cases`).
- **Remark 1** (`Pseudo_generalized_2.tex:469–471`, `arXiv:2407.07104v1`): refuted on every preconnected `P(GR_4)` GRW spacetime solving `f(R^*)`-gravity with `κ ≠ 0`, where `θ`, `σ`, and `p` are forced to be constant with `σ + p = 0` (`Papers.arxiv_2407_07104.remark1_not_nonconstant_of_preconnected`, `Papers.arxiv_2407_07104.theorem4_const_darkEnergy_of_preconnected`; witness `Papers.arxiv_2407_07104.theorem4_flatDeSitter_remark1_witness`).
- **Subsection 6.A Strong Energy Condition claim** (`Pseudo_generalized_2.tex:519–520` and Fig. 4, `arXiv:2407.07104v1`): while all four energy conditions (NEC, WEC, DEC, SEC) hold analytically on the unconstrained formal box `(θ, R) ∈ [1, 3] × [1, 3]` (`Papers.arxiv_2407_07104.modelA_energyConditions_on_box`), on any `P(GR_4)` GRW spacetime `R = 4 θ`, so `θ = 1` forces `(θ, R) = (1, 4)` (the negative dip to `≈ -2` in `fig4.eps.png`), where SEC fails strictly (`Papers.arxiv_2407_07104.modelA_violates_SEC_at_one_four`, `Papers.arxiv_2407_07104.modelA_grw_violates_SEC_on_flatDeSitter`).

Downstream results not formalized (depend on refuted claims): None — every compiled definition, equation, theorem, corollary, remark, and Subsection 6.A energy-condition claim in `arXiv:2407.07104v1` is formalized directly as a positive proof, sharp repair, or standard-Lean-axioms disproof. See [Formalization Notes](#formalization-notes).

## Module Map

- **`PaperLib/Geometry/PseudoRiemannian/Conformal/WeylDivergence.lean`** (reusable prerequisite): covariant derivative `∇W` of the indefinite Weyl tensor, Leibniz rule, general-dimension divergence identity `div_g(W) = (n - 3) Cot`, four-dimensional Eisenhart formula, and Weyl-flat implies Cotton-flat for `n ∉ {2, 3}`.
- **`Papers/arxiv_2407_07104.lean`**: root export module importing all six paper modules.
- **`Papers/arxiv_2407_07104/Defs.lean`**: core definitions for `P(GR_n)`, `P(GR_4)`, PFS, PQE, torse-forming/Ricci-eigenvector `1`-forms, `f(R, T^2) = R + T^2`, `f(R^*)`, energy conditions, and Model A.
- **`Papers/arxiv_2407_07104/ExampleDisproof.lean`**: Section 2 coordinate computation, disproofs of `(2.1)`–`(2.14)`, and `flatDeSitterMetric 3 1` positive `P(GR_4)` witness.
- **`Papers/arxiv_2407_07104/ConformallyFlat.lean`**: Section 1 conformal identities (`(1.5)`, `(1.6)`, `(1.9)`), Section 3 derivations (`(3.2)`–`(3.10)`), repaired PQE theorem, Weyl-flatness of `flatDeSitterMetric`, and Theorem 1 refutation.
- **`Papers/arxiv_2407_07104/GRWSpacetime.lean`**: Section 1.4 (`(1.4)`), Theorem A forward direction on `grwWarpedMetric`, Section 4 derivations (`(4.3)`–`(4.13)`), forced Einstein reduction, Theorem 2, Corollary (1) & (4), refutations of Corollary (2) & (3), and non-vacuity witness.
- **`Papers/arxiv_2407_07104/FRT2Gravity.lean`**: Section 5 perfect-fluid tensor identities (`(e2)`–`(e3)`, `(e5)`), field-equation reductions (`(ee5)`–`(eee5)`, `(e6)`–`(e9)`), exact `P(GR_4)` GRW classification, algebraic case split, and Theorem 3 refutations.
- **`Papers/arxiv_2407_07104/FRicSqGravity.lean`**: Section 6 Ricci-squared identities (`(5.8)`–`(5.10)`), field-equation reductions (`(e5.4)`–`(e5.7)`), Theorem 4, Remark 1 refutation, Subsection 6.A analytical proof of energy conditions on `[1, 3] × [1, 3]`, and SEC refutation on `R = 4 θ`.

## Notes on Figures (Subsection 6.A)

Figures 1–4 (`fig1.eps`–`fig4.eps`) plot the Model A expressions `(5.11)`–`(5.12)` for `σ`, `σ + p`, `σ - p`, and `σ + 3 p` at `κ = 1` over `θ ∈ [1, 3]` and `R ∈ [1, 4]` (while the text restricts attention to `[1, 3] × [1, 3]`). Instead of relying on numerical plots, `modelA_energyConditions_on_box` analytically proves NEC, WEC, DEC, and SEC for all `κ > 0` and `(θ, R) ∈ [1, 3] × [1, 3]`, while `modelA_violates_SEC_at_one_four` and `modelA_grw_violates_SEC_on_flatDeSitter` prove that on the actual `P(GR_4)` GRW locus `R = 4 θ` at `(θ, R) = (1, 4)` (the negative dip visible in Fig. 4), SEC fails strictly.

## Formalization Notes

This file logs mathematical errors and typographical discrepancies identified during the Lean 4 formalization of Krishnendu De and Uday Chand De, *Pseudo generalized Ricci-recurrent spacetimes and modified gravity* (`arXiv:2407.07104v1`, source file `Pseudo_generalized_2.tex`). Every refutation below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2407_07104`.

---

### 1. Section 2 Example (`Pseudo_generalized_2.tex:130–220`, eqs `(2.1)`–`(2.14)`)

- **Claim:** The metric `ds² = (dy¹)² + (y¹)²(dy²)² + (y²)²(dy³)² - (dy⁴)²` on `ℝ⁴` with `1`-forms `(2.7)`–`(2.9)` and tensor `(2.10)` defines a `P(GR_4)` spacetime (line 220).
- **Discrepancies:**
  1. **Metric degeneracy on `ℝ⁴` (`Pseudo_generalized_2.tex:130–134`):** The quadratic form `(2.1)` is degenerate whenever `y¹ = 0` or `y² = 0`, so it is not a Lorentzian metric on all of `ℝ⁴` (`Papers.arxiv_2407_07104.metric21Bilin_degenerate_of_coord_zero`).
  2. **Omitted Christoffel term in `(2.6)` (`Pseudo_generalized_2.tex:153–156`):** On the open nondegenerate Lorentzian domain `{y¹ ≠ 0, y² ≠ 0}`, the covariant derivative `(∇_{∂_1} Ric)(∂_1, ∂_2)` omits `-Γ²_{12} R_{12}` and has magnitude `2 / ((y¹)² y²)` rather than `1 / ((y¹)² y²)` (`Papers.arxiv_2407_07104.derivRicciTensor_example21Metric_coord_zero_one_zero`). (Note also the curvature sign convention: under Lee's sign convention used in `TauCeti`, `R_{12} = +1 / (y¹ y²)` rather than `-1 / (y¹ y²)`.)
  3. **Non-vanishing covariant derivative refuting line 200 (`Pseudo_generalized_2.tex:200`):** The paper asserts "The other cases holds trivially", but `(∇_{∂_3} Ric)(∂_1, ∂_3) = 1 / (y¹)³ ≠ 0` everywhere on the open domain (`Papers.arxiv_2407_07104.derivRicciTensor_example21Metric_coord_zero_two_two_ne_zero`).
  4. **Asymmetry of `(2.10)` (`Pseudo_generalized_2.tex:185–191`):** Defining `D_{12} = 1 / ((y¹)² (y²)²)` and `0` otherwise sets `D_{21} = 0 ≠ D_{12}`, violating symmetry `D_{lk} = D_{kl}` in `(1.8)` (`Papers.arxiv_2407_07104.paper21StructureD_not_isStructureTensor`).
  5. **Complete impossibility for any `(u, v, w, D)` (`Pseudo_generalized_2.tex:220`):** The metric `(2.1)` has identically vanishing scalar curvature (`Papers.arxiv_2407_07104.scalarCurvature_example21Metric_eq_zero`). By `(1.9)`, `0 = ∇_i R = R u_i + 4 v_i = 4 v_i`, forcing `v = 0` everywhere and contradicting the requirement that `v` is non-zero (`Papers.arxiv_2407_07104.example21_not_isPseudoGenRicciRecurrent`, `Papers.arxiv_2407_07104.example21_not_isPseudoGenRicciRecurrentSpacetime`).
- **Resolution / Witness:** Existence of `P(GR_4)` spacetimes is genuinely established on 4-dimensional flat-sliced de Sitter spacetime `flatDeSitterMetric 3 1` (`Papers.arxiv_2407_07104.flatDeSitterMetric_isPseudoGenRicciRecurrentSpacetime`).

---

### 2. Section 3, Theorem 1 (`Pseudo_generalized_2.tex:276–279`, Definition 1 at `223–229`)

- **Claim:** Every conformally flat `P(GR_4)` spacetime with `R_{jk} u^k = θ u_j` is a pseudo quasi-Einstein (PQE) spacetime, where Definition 1 (`(3.1)`) requires smooth nowhere-vanishing scalar functions `α₁, α₂, α₃`.
- **Discrepancy:** Equation `(3.10)` derives the algebraic decomposition `Ric = α₁ g + α₂ (u ⊗ u) + α₃ D` with `α₁ = f₁ / 3 + R / 6`, `α₂ = f₁ / 3 + R / 6 - θ`, and `α₃ = f₂`, but does not rule out vanishing (or lack of smoothness) of `α₁, α₂, α₃`. On 4-dimensional flat-sliced de Sitter spacetime `flatDeSitterMetric 3 1`, all hypotheses of Theorem 1 hold (`P(GR_4)`, `W = 0`, `Ric(·, u♯) = 3 u`), yet `Ric = 3 g` forces `3 α₂ = 0` for any candidate `(u', D', α₁, α₂, α₃)`, contradicting `α₂ ≠ 0`.
- **Lean disproof & repair:**
  - Non-vacuity witness: `Papers.arxiv_2407_07104.theorem1_flatDeSitter_PGR4_witness`.
  - Disproof of literal Theorem 1: `Papers.arxiv_2407_07104.theorem1_refuted_by_flatDeSitter`.
  - Unconditional algebraic decomposition `(3.10)`: `Papers.arxiv_2407_07104.hasPQERicciForm_of_conformallyFlat`.
  - Sharp repaired theorem (adding smoothness and nowhere-vanishing of `α₁, α₂, α₃`): `Papers.arxiv_2407_07104.isPseudoQuasiEinstein_of_conformallyFlat_repaired`.

---

### 3. Section 4, Theorem A (`Pseudo_generalized_2.tex:284–292`) and Corollary Parts (2)–(3) (`Pseudo_generalized_2.tex:345–353`)

- **Corollary parts (2) and (3) (`Pseudo_generalized_2.tex:349–350`):**
  - **Claim:** A `P(GR_4)` GRW spacetime represents (2) a dust matter fluid (`p = 0`) for `f₁ = f₃ + θ(1 + 2 φ)` and (3) a radiation era (`σ = 3 p`) for `f₁ = f₃ + θ(1 + 4 φ)`.
  - **Discrepancy:** Contracting equation `(4.5)` with `u^j u^k` yields `-θ φ = -θ φ - f₃ - θ + f₁`, forcing `f₁ - f₃ - θ = 0` identically (`Papers.arxiv_2407_07104.grw_f1_sub_f3_sub_theta_eq_zero`). Consequently, `(4.10)` collapses to the Einstein condition `Ric = θ g` (`Papers.arxiv_2407_07104.grw_ricci_eq_theta_smul_g`) with `R = 4 θ`, and under Einstein's field equations `(1.3)` (`κ ≠ 0`), every `P(GR_4)` GRW spacetime automatically obeys `σ + p = 0` (Corollary part (4)). With `φ ≠ 0` and `θ ≠ 0`, both the hypothesis conditions `f₁ = f₃ + θ(1 + 2 φ)`, `f₁ = f₃ + θ(1 + 4 φ)` and the dust/radiation conclusions `p = 0`, `σ = 3 p` are impossible.
  - **Lean disproofs & witness:** `Papers.arxiv_2407_07104.corollary2_condition_impossible`, `Papers.arxiv_2407_07104.corollary2_dust_impossible`, `Papers.arxiv_2407_07104.corollary3_condition_impossible`, `Papers.arxiv_2407_07104.corollary3_radiation_impossible`; standing-hypothesis witness `Papers.arxiv_2407_07104.grw_theorem2_flatDeSitter_witness`.
- **Theorem A (`Pseudo_generalized_2.tex:284–292`):**
  - **Note:** Theorem A states that a GRW spacetime has non-zero `φ, θ`, whereas a static GRW warped product with constant warping function `f ≡ c > 0` has `φ = f'/f = 0` and `θ = 3 f''/f = 0` (`Papers.arxiv_2407_07104.grwWarpedMetric_torseForming_const_eq_zero`). Non-vanishing holds whenever `f' ≠ 0` and `f'' ≠ 0` (`Papers.arxiv_2407_07104.grwWarpedMetric_torseForming_nonzero_of_deriv_ne`).

---

### 4. Section 5, Theorem 3 (`Pseudo_generalized_2.tex:406–418`)

- **Claim:** A `P(GR_4)` GRW spacetime obeying `f(R, T^2) = R + T^2` gravity cannot admit stiff matter fluid (`σ = p`) or dust matter fluid (`p = 0`), and admits dark matter [sic: dark energy] fluid (`σ = -p`) with `p = σ = constant`.
- **Discrepancies:**
  1. **Inconsistent injection of GR equation `(4.11)` into modified gravity (`Pseudo_generalized_2.tex:409`):** To pass from `(e7)`–`(e8)` (`4 p σ + σ - p - 2 θ = 0`) to `(e9)` (`4 p σ + (1 - κ)(σ - p) = 0`), the paper substitutes the unmodified GR Einstein-equation relation `2 θ = κ(σ - p)`. In pure `f(R, T^2) = R + T^2` gravity without imposing GR simultaneously, the exact `P(GR_4)` GRW equations are `2 θ = -(3 p² + σ² + 2 p)` and `(σ + p)(σ + 3 p + 1) = 0` (`Papers.arxiv_2407_07104.frt2_grw_exact_equations`), which admit a genuine **non-vacuum stiff fluid** (`σ = p = -1/4`, `T ≠ 0`) on `flatDeSitterMetric 3 (1 / √24)` (`Papers.arxiv_2407_07104.theorem3_stiff_nonvacuum_witness`).
  2. **Sign error in the dark energy branch (`Pseudo_generalized_2.tex:413, 417`):** For `σ = -p`, equation `(e9)` gives `p(2 p - (κ - 1)) = 0`, whose non-vacuum solution is `p = (κ - 1)/2`, `σ = (1 - κ)/2 = -p`, **not** `p = σ = constant`. Even imposing both `f(R, T^2) = R + T^2` gravity and Einstein's field equations `(1.3)` simultaneously, `flatDeSitterMetric 3 (1 / √24)` with `κ = 1/2`, `σ = 1/4`, `p = -1/4` satisfies all hypotheses with `T ≠ 0` and `p ≠ σ` everywhere (`Papers.arxiv_2407_07104.theorem3_refuted_darkEnergy_p_ne_sigma`).
  3. **Omitted hypothesis `κ ≠ 1` in the dust branch (`Pseudo_generalized_2.tex:412`):** Even under `(e9)`, setting `p = 0` gives `(1 - κ) σ = 0`, which leaves `σ` unconstrained when `κ = 1` (`Papers.arxiv_2407_07104.frt2_dust_kappa_one_algebraic`, sharp repair for `κ ≠ 1` in `Papers.arxiv_2407_07104.frt2_with_gr_relation_cases`).

---

### 5. Section 6, Remark 1 (`Pseudo_generalized_2.tex:469–471`)

- **Claim:** "Since `σ` and `p` are not constants, this result is consistent with the Cosmos as it exists right now."
- **Discrepancy:** On any preconnected `P(GR_4)` GRW spacetime solving `f(R^*)`-gravity with `κ ≠ 0`, the forced Einstein relation `Ric = θ g` implies (by Einstein's constancy theorem in dimension `4 ≠ 2`) that `θ`, `R = 4 θ`, `R^* = 4 θ²`, `σ`, and `p` are all constant, with `σ + p = 0`.
- **Lean disproof & witness:** `Papers.arxiv_2407_07104.remark1_not_nonconstant_of_preconnected`, `Papers.arxiv_2407_07104.theorem4_const_darkEnergy_of_preconnected`, and `Papers.arxiv_2407_07104.theorem4_flatDeSitter_remark1_witness`.

---

### 6. Subsection 6.A, Energy Conditions Claim (`Pseudo_generalized_2.tex:519–520` and Fig. 4)

- **Claim:** For `f(R^*) = ln(R^*) - exp(-R^*)` in a `P(GR_4)` GRW spacetime, NEC, WEC, DEC, and SEC are all satisfied (citing Figs. 1–4 for `θ, R ∈ [1, 3]`).
- **Discrepancy:** Treating `θ` and `R` as independent variables on `[1, 3] × [1, 3]`, all four energy conditions indeed hold analytically (`Papers.arxiv_2407_07104.modelA_energyConditions_on_box`). However, on any `P(GR_4)` GRW spacetime, `R = 4 θ` (`Papers.arxiv_2407_07104.grw_scalarCurvature_eq_four_mul_theta`), so the constraint curve `(θ, 4 θ)` exits `[1, 3] × [1, 3]` for all `θ ≥ 1`. At `(θ, R) = (1, 4)` (visible as the dip to `≈ -2` in `fig4.eps.png`), `σ + 3 p = -2 σ < 0`, violating SEC strictly (`Papers.arxiv_2407_07104.modelA_violates_SEC_at_one_four`), realized geometrically on `flatDeSitterMetric 3 (1 / √3)` (`Papers.arxiv_2407_07104.modelA_grw_violates_SEC_on_flatDeSitter`).

---

### 7. Minor Typographical Notes

- Line 59 (Abstract): writes "conformally flat generalized Ricci-recurrent spacetime", omitting "pseudo" compared to Section 3.
- Line 290 (`(4.2)`): prints `R_{ij} u^j = θ u_j` instead of `R_{ij} u^j = θ u_i` (free index mismatch; line 248 gives `R_{ik} u^k = θ u_i`).
- Line 369 (`(5.3)`): prints `2 T^l_j T_{jk}` instead of `2 T^l_j T_{lk}`.
- Line 392: cites `(5.3)` instead of `(5.2)` when substituting into the field equation.
- Line 417 (Theorem 3): prints "dark matter fluid" for the `σ = -p` dark energy branch.
- Line 444: cites `(1.3)` instead of `(1.2)` for the perfect-fluid EMT and `(4.1)` instead of `(5.8)` for the Ricci decomposition.
- Line 519: prints `σ - ρ` instead of `σ - p` for the Fig. 3 DEC profile.
