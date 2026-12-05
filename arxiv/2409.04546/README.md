# Formalization of `arXiv:2409.04546`

Formalization in Lean 4 of R. García-Delgado, *"Inductive description of quadratic Hom-Lie algebras with twist maps in the centroid"* (`arXiv:2409.04546`, `main.tex`).

## Source & Attribution

- **Title**: *Inductive description of quadratic Hom-Lie algebras with twist maps in the centroid*
- **Author(s)**: R. García-Delgado
- **Copyright**: Copyright © 2024 R. García-Delgado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04546 (`arXiv:2409.04546`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2409_04546/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Two key compiled propositions in `arXiv:2409.04546` — Proposition 1.2 (`main.tex:264-282`) and Proposition 1.3(ii) (`main.tex:288-297`) — are false as stated and formally disproved under standard Lean axioms (`Papers.arxiv_2409_04546.prop_g_es_perfecta_disproof` and `Papers.arxiv_2409_04546.prop_ideal_maximal_ii_disproof`), while all sound definitions, Fitting and double-extension constructions (Theorem 2.8), Levi splitting (`[Figueroa, Prop. A.1]`), repaired dichotomy forms of Section 1–2 (`T ≠ 0` and simple or 1-dimensional abelian quotient `g / I`), Section 3 `sl₃ ⊕ sl₃*` and `sl₂ ⊕ sl₂*` examples, and standing-hypothesis non-vacuity witnesses are formalized in full.

## Refuted Key Results

- **Proposition 1.2 (`main.tex:264`, `arXiv:2409.04546`)**: Formally disproved under standard Lean axioms by `Papers.arxiv_2409_04546.prop_g_es_perfecta_disproof` (and under additional `Q.twist ≠ 0` and `IsIndecomposable Q` hypotheses by `Papers.arxiv_2409_04546.prop_g_es_perfecta_disproof_strong`) via the 6-dimensional indecomposable non-Lie quadratic Hom-Lie algebra `Papers.arxiv_2409_04546.Q₆` (`Papers.arxiv_2409_04546.q6_derivedSubmodule_ne_top`, `Papers.arxiv_2409_04546.q6_centerSubmodule_ne_bot`, and joint non-vacuity `Papers.arxiv_2409_04546.standing_hypotheses_nonvacuous`). See [Formalization Notes](#formalization-notes).
- **Proposition 1.3(ii) (`main.tex:288`, `arXiv:2409.04546`)**: Formally disproved under standard Lean axioms (for both universal and existential readings of `I`, and even assuming `Q.twist ≠ 0` and `IsIndecomposable Q`) by `Papers.arxiv_2409_04546.prop_ideal_maximal_ii_disproof` and `Papers.arxiv_2409_04546.prop_ideal_maximal_ii_disproof_strong`, since every proper ideal containing `Ker(Q.twist)` in `Q₆` equals `Ideal.kerTwist` and has a 1-dimensional abelian quotient (`Papers.arxiv_2409_04546.q6_quotientLie_finrank_eq_one_and_not_isSimple`). See [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted Proposition 1.2 and Proposition 1.3(ii)): the literal simple-quotient statement of Lemma 1.4 (`main.tex:344-346`) for an arbitrary complement `S₀` (counterexample at `Papers.arxiv_2409_04546.lemma_T_y_Lambda_arbitrary_compl_counterexample`), and the proof assertion in Corollary 2.9 (`main.tex:781-786`) that every indecomposable non-Lie quadratic Hom-Lie algebra with nilpotent centroid twist admits a double extension over a *simple* Lie algebra `s` (refuted for `T ≠ 0` by `Papers.arxiv_2409_04546.q6_not_doubleExt_of_isSimple`, and for `T = 0` by `Papers.arxiv_2409_04546.imagOctonionHomLie_not_doubleExt_of_nontrivial`). Repaired constructive counterparts are formalized under standard Lean axioms in `Papers.arxiv_2409_04546.exists_compl_twist_lambda_eq_zero`, `Papers.arxiv_2409_04546.corolario_of_twist_ne_zero` (simple or 1-dimensional abelian `S'` when `T ≠ 0`), and `Papers.arxiv_2409_04546.corolario_doubleExt_literal` (with the `S = 0` fallback when `T = 0`).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2409_04546` | Umbrella export | Public re-export of all 10 leaf modules |
| [`Defs.lean`](Papers/arxiv_2409_04546/Defs.lean) | §1, `[Central]` Props. 1.1, 1.3(1) (`main.tex:166-282`) | `Ideal`, `IsLieJacobi`, `centerSubmodule`, `derivedSubmodule`, `IsIndecomposable`, `derSubmodule`, `skewEndSubmodule`, `IsometricEquiv`, `centroidLieAlgebra`, `centroidLie_isQuadraticLie` |
| [`LeviSplitting.lean`](Papers/arxiv_2409_04546/LeviSplitting.lean) | `[Figueroa, Prop. A.1]` & dichotomy | `isSimple_or_finrank_eq_one_of_forall_lieIdeal_eq_bot_or_top`, `exists_lieHom_section_of_isKilling`, `exists_lieHom_section_of_isSimple` |
| [`Section1.lean`](Papers/arxiv_2409_04546/Section1.lean) | Proposition 1.1, repaired Proposition 1.3(i), Witt shift (`main.tex:241-303, 413`) | `fitting_isCompl`, `fittingRange_isLieJacobi`, `fittingKer_twist_isNilpotent`, `fittingHomLieEquiv`, `fittingIsometricEquiv`, `exists_maximal_ideal_ge_ker_sup_range`, `quotient_ideal_dichotomy`, `exists_isotropic_compl_of_compl_ideal_orthogonal` |
| [`QuotientAndLambda.lean`](Papers/arxiv_2409_04546/QuotientAndLambda.lean) | Repaired Lemma 1.4 (`main.tex:344-381`) | `pSub`, `pMap`, `pLie`, `quotientLieOfPLie`, `exists_compl_twist_lambda_eq_zero`, `exists_isotropic_compl_twist_lambda_eq_zero` |
| [`Decomposition.lean`](Papers/arxiv_2409_04546/Decomposition.lean) | §2 decompositions & Lemma 2.1 (`main.tex:413-502`) | `HomLieDerivation`, `Decomp.sBracket`, `Decomp.SLie`, `Decomp.xiEquiv`, `Decomp.metric_decomp`, `Decomp.muXi_cyclic`, `Decomp.tauXi_apply`, `Decomp.gammaXi_apply` |
| [`DecompositionIdentities.lean`](Papers/arxiv_2409_04546/DecompositionIdentities.lean) | Lemma 2.2, Claims 2.3/2.4, Lemmas 2.5/2.6/2.7 (`main.tex:505-708`) | `Decomp.hQuadraticAlgebra`, `Decomp.varphiXi_symm`, `Decomp.claim_tau_theta`, `Decomp.claim_tau_phi`, `Decomp.ciclica1_iff`, `Decomp.ciclica2_iff`, `Decomp.rhoRangeThetaLieHom` |
| [`DoubleExtension.lean`](Papers/arxiv_2409_04546/DoubleExtension.lean) | Theorem 2.8 (`main.tex:709-779`) | `coadjoint`, `doubleExtLMap`, `doubleExtLambda`, `doubleExtGamma`, `doubleExtAlgebra`, `doubleExt_isCentroidTwist`, `doubleExt_isNilpotent_iff` |
| [`Classification.lean`](Papers/arxiv_2409_04546/Classification.lean) | Repaired Corollary 2.9 (`main.tex:781-786`) | `corolario_of_twist_ne_zero`, `corolario_doubleExt_literal` |
| [`Section3Example.lean`](Papers/arxiv_2409_04546/Section3Example.lean) | §3 `sl₃ ⊕ sl₃*` example & Remark (`main.tex:789-825`) | `sl3Basis`, `sl3DoubleExt`, `sl3DoubleExt_jacobi_x4`, `sl3DoubleExt_jacobi_term1`, `sl3DoubleExt_jacobi_term2`, `sl3DoubleExt_jacobi_term3`, `sl3DoubleExt_literal_hypotheses_counterexample`, `sl3ExampleAlgebra`, `derSubmodule_sl3_ne_skewEndSubmodule`, `derSubmodule_sl_fin_two_eq_skewEndSubmodule`, `sl2DoubleExt_isLieJacobi`, `sl2DoubleExt_exists_shifted_lieSubalgebra_equiv` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2409_04546/ErrataCounterexamples.lean) | Non-vacuity, statement refutations, and repaired counterexamples | `Q₆`, `standing_hypotheses_nonvacuous`, `prop_g_es_perfecta_disproof`, `prop_ideal_maximal_ii_disproof`, `q6_not_doubleExt_of_isSimple`, `imagOctonionHomLie`, `prop_ideal_maximal_i_counterexample_twist_zero`, `imagOctonionHomLie_not_doubleExt_of_nontrivial`, `lemma_T_y_Lambda_arbitrary_compl_counterexample` |

## Formalization Notes

This note documents mathematical statement discrepancies encountered while formalizing R. García-Delgado, *"Inductive description of quadratic Hom-Lie algebras with twist maps in the centroid"* (`arXiv:2409.04546`, `main.tex`). All counterexamples, disproofs, and repaired formulations below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Refuted Statements

### 1.1 Proposition 1.2 (`main.tex:264-282`)

- **Compiled statement**: Assumes `(g, [·, ·], T, B)` is a quadratic Hom-Lie algebra with nilpotent twist map `T` in the centroid whose bracket `[·, ·]` does not satisfy the classical Jacobi identity, and concludes `g = [g, g]` (via trivial center `Z(g) = {0}`).
- **Discrepancy**: The proof invokes `[Central, Prop. 1.3]` to obtain `x_i ∈ g` with `⋂_i ker(D_i + ad_Lie(x_i)) = {0}` and infers `Z(g) = {0}`. However, the stated hypotheses of Proposition 1.2 do not prevent nontrivial center or non-perfect `[g, g]`, even when `T ≠ 0` and `g` is indecomposable.
- **Counterexample (`Q₆ K`)**: Defined in `Papers.arxiv_2409_04546.Q₆` (`ErrataCounterexamples.lean`) on `K × Diamond K × Dual K K` as the double extension of the 4-dimensional diamond Lie algebra with zero twist by the 1-dimensional abelian Lie algebra `K`, with `ϕ = 0`, `φ(x)(y) = x y`, `ρ(x) = x • diamondSkewMap`, `τ = 0`, and `μ = 0`. Over any characteristic-zero field `K`:
  - `T² = 0` and `T ≠ 0` (`q6_twist_isNilpotent`, `q6_twist_ne_zero`);
  - `Q₆ K` is indecomposable (`q6_isIndecomposable`) and fails the Jacobi identity (`q6_not_isLieJacobi`);
  - `Q₆ K` has nontrivial center (`q6_centerSubmodule_ne_bot`) and `[Q₆, Q₆] ≠ Q₆` (`q6_derivedSubmodule_ne_top`).
- **Formalized disproofs & non-vacuity**:
  - `Papers.arxiv_2409_04546.prop_g_es_perfecta_disproof` (exact literal negation);
  - `Papers.arxiv_2409_04546.prop_g_es_perfecta_disproof_strong` (shows the negation persists even under the additional standing hypotheses `Q.twist ≠ 0` and `IsIndecomposable Q`);
  - `Papers.arxiv_2409_04546.standing_hypotheses_nonvacuous` (verifies joint satisfiability of all §1–§2 standing hypotheses on `Q₆ K`).

### 1.2 Proposition 1.3(ii) (`main.tex:288-297, 306-337`)

- **Compiled statement**: For a quadratic Hom-Lie algebra `(g, [·, ·], T, B)` with nilpotent centroid twist `T` failing the classical Jacobi identity, claims that for a maximal proper ideal `I` containing `Ker(T) + Im(T)`, the induced Lie algebra on `g / I` is simple.
- **Discrepancy**: The proof (`main.tex:306-313`) uses Proposition 1.2 (`g = [g, g]`) to rule out `dim(g / I) = 1`.
- **Counterexample (`Q₆ K`)**: Every proper ideal `I < ⊤` of `Q₆ K` containing `Ker(T)` equals `Ideal.kerTwist` (`q6_ideal_ge_ker_eq_kerTwist`), so its quotient Lie algebra `Ideal.QuotientLie` is 1-dimensional abelian and therefore not simple (`q6_quotientLie_finrank_eq_one_and_not_isSimple`).
- **Formalized disproofs & repair**:
  - `Papers.arxiv_2409_04546.prop_ideal_maximal_ii_disproof` and `Papers.arxiv_2409_04546.prop_ideal_maximal_ii_disproof_strong` refute both the `∀ I` and `∃ I` readings, even assuming `Q.twist ≠ 0` and `IsIndecomposable Q`.
  - `Papers.arxiv_2409_04546.quotient_ideal_dichotomy` and `Papers.arxiv_2409_04546.isSimple_or_finrank_eq_one_of_forall_lieIdeal_eq_bot_or_top` prove the sharp dichotomy: `g / I` is either a simple Lie algebra or 1-dimensional abelian.

### 1.3 Simple-Quotient Claim in Corollary 2.9 (`main.tex:781-786`)

- **Discrepancy**: The proof at `main.tex:785` invokes Proposition 1.3(ii) to take `s` simple in the double-extension representation of `g`.
- **Counterexamples**:
  - `Papers.arxiv_2409_04546.q6_not_doubleExt_of_isSimple`: `Q₆ K` (where `T ≠ 0`) has vanishing 4th derived submodule (`homDerivedSeq_q6_four_eq_bot`), whereas any double extension over a simple Lie algebra `S` projects surjectively onto `S` at every derived step; hence `Q₆ K` is not Hom-Lie isomorphic (or isometrically equivalent) to any `doubleExtAlgebra` over a simple Lie algebra `S`.
  - `Papers.arxiv_2409_04546.imagOctonionHomLie_not_doubleExt_of_nontrivial`: at `T = 0`, the 7-dimensional imaginary split octonion algebra is not Hom-Lie isomorphic to any `doubleExtAlgebra` with nontrivial `S`.
- **Repaired formalization**:
  - `Papers.arxiv_2409_04546.corolario_of_twist_ne_zero` proves that when `Q.twist ≠ 0`, `Q` is isometrically equivalent to a double extension of a strictly lower-dimensional `Qh` by `S'`, where `S'` is either simple or 1-dimensional abelian.
  - `Papers.arxiv_2409_04546.corolario_doubleExt_literal` gives the unconditional double-extension realization (using `S = 0`, `H = L` when `Q.twist = 0`).

---

### 2. Repaired Statements

### 2.1 Proposition 1.3(i) (`main.tex:288-293, 301`)

- **Discrepancy**: Claims `Ker(T) + Im(T) ≠ g` from nilpotency of `T` alone (`main.tex:301`). When `T = 0`, `Ker(T) = g`, so `Ker(T) + Im(T) = g` and no proper ideal contains `Ker(T) + Im(T)` (`Papers.arxiv_2409_04546.ker_sup_range_eq_top_of_twist_eq_zero`).
- **Counterexample**: The 7-dimensional imaginary split octonion Hom-Lie algebra `Papers.arxiv_2409_04546.imagOctonionHomLie K` (with commutator bracket, `T = 0`, and trace bilinear form) is simple (`imagOctonionHomLie_ideal_eq_bot_or_top`), indecomposable (`imagOctonionHomLie_isIndecomposable`), and non-Lie (`imagOctonionHomLie_not_isLieJacobi`), giving `Papers.arxiv_2409_04546.prop_ideal_maximal_i_counterexample_twist_zero`.
- **Repair**: Adding `H.twist ≠ 0` ensures `Ker(T) ⊔ Im(T) < ⊤` (`ker_sup_range_lt_top_of_isNilpotent_of_ne_zero`) and yields a maximal proper ideal containing `Ker(T) ⊔ Im(T)` (`exists_maximal_ideal_ge_ker_sup_range`).

### 2.2 Lemma 1.4 (`main.tex:316, 340-381`)

- **Discrepancies**:
  1. The statement in `main.tex:344-346` (with setup at `main.tex:316, 340`) takes an *arbitrary* linear complement `s` of `I` in `g` and writes `T ∘ Λ = 0`, and the compiled proof (`main.tex:381`) applies `[Figueroa, Prop. A.1]` directly to `Υ : p → s` as if the fixed linear complement `s` itself were a subalgebra of `p` (rather than passing to a Levi section `χ : g / I → p` and replacing `s` by a complement inside `Ψ⁻¹(Im(χ))`). For an arbitrary complement `S₀`, `T ∘ Λ = 0` can fail even when `g / I ≃ sl₂(ℚ)` is simple: `Papers.arxiv_2409_04546.lemma_T_y_Lambda_arbitrary_compl_counterexample` constructs `sl₂[ε]/(ε³) × Q₆(ℚ)` with an explicit complement `S₀` where `T ∘ Λ ≠ 0`.
  2. `main.tex:316` writes `[x, y]_s` in `h` instead of in `s`, and `main.tex:381` assumes `g / I` is simple.
- **Repair**: `Papers.arxiv_2409_04546.exists_compl_twist_lambda_eq_zero` proves the existence of an adapted complement `S₁` satisfying `T ∘ Λ₁ = 0` in both branches of the quotient dichotomy (via `exists_lieHom_section_of_isSimple` when `g / I` is simple, and directly when `finrank K (g / I) = 1`), and `Papers.arxiv_2409_04546.exists_isotropic_compl_twist_lambda_eq_zero` preserves `T ∘ Λ = 0` after Witt-shift isotropization.

### 2.3 Section 3 Example (`main.tex:804, 812-819`)

- **Discrepancies**:
  1. `main.tex:804` writes `μ(x_j, x_k) = μ_{1jk} α_i + ... + μ_{8jk} α_i` instead of `μ_{1jk} α_1 + ... + μ_{8jk} α_8`.
  2. `main.tex:812` sets `μ_{123} = 0` and `μ_{ℓ,1,3} = μ_{ℓ,2,3} = 0` for `5 ≤ ℓ ≤ 8`, omitting `μ_{1,3,4} = 0` (needed for `[x₁, [x₂, x₃]]` and `[x₂, [x₃, x₁]]` in `main.tex:815-816`) as well as `μ_{1,2,4} = μ_{1,2,8} = 0` (needed for `[x₃, [x₁, x₂]] = 0` in `main.tex:816` and for the full Jacobiator sum in `main.tex:819`). Note that the `α₄`-coefficient `-3 μ₂₃₄` of the Jacobiator (`sl3DoubleExt_jacobi_x4`) holds unconditionally whenever `μ` is cyclic and skew-symmetric.
  3. `main.tex:816` omits the dual basis vector `α₄` in `[x₂, [x₃, x₁]] = 2 x₃ - 2 μ₂₃₄ α₄`, and `main.tex:819` has the bracket typo `x_3,[x_1,x_2]`.
- **Counterexample & necessity theorems**: `Papers.arxiv_2409_04546.sl3DoubleExt_literal_hypotheses_counterexample` constructs an explicit cyclic skew-symmetric `μ₃` satisfying all literal conditions of `main.tex:812` for which all four formulas (`sl3DoubleExt_jacobi_term1`, `_term2`, `_term3`, and `_sum`) fail; furthermore, `sl3DoubleExt_jacobi_term1_imp_mu023`, `sl3DoubleExt_jacobi_term2_imp_mu023`, `sl3DoubleExt_jacobi_term3_imp_mu013_mu017`, and `sl3DoubleExt_jacobi_sum_imp_mu013_mu017` prove that each omitted vanishing hypothesis (`μ_{1,3,4} = 0`, `μ_{1,2,4} = 0`, `μ_{1,2,8} = 0`) is strictly necessary.
- **Repaired formalization**: `sl3DoubleExt_jacobi_x4`, `sl3DoubleExt_jacobi_term1`, `sl3DoubleExt_jacobi_term2`, `sl3DoubleExt_jacobi_term3`, `sl3DoubleExt_jacobi_sum`, and explicit non-vacuous witness `sl3ExampleAlgebra` (`Section3Example.lean`).

### 2.4 Minor Typos in Section 2 Prose

- `main.tex:491` writes `γ_ξ = ξ ∘ γ : s × s → s*` for `h × h → s*`.
- `main.tex:566, 592` refer to "Prop. 1.4" (labeled as a Lemma at `main.tex:344`), and `main.tex:708` writes "Claims (2.3)" (referencing Claim 2.3 with `\eqref` instead of `\ref`).
- `main.tex:646` omits `(u)` in `[ad_h(φ(x))(u), v]_h`.
