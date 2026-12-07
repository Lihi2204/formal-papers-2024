# $K$-biframes in Hilbert spaces (`arXiv:2402.08997`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Abdelilah Karara and Mohamed Rossafi, *$K$-biframes in Hilbert spaces*
(`arXiv:2402.08997v1`, 2024-02-14 preprint), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2402_08997`.

## Formalization Notes

All items below concern the compiled LaTeX text of Abdelilah Karara and Mohamed Rossafi,
*$K$-biframes in Hilbert spaces* (`arXiv:2402.08997v1`, 2024-02-14 preprint,
`main.tex`, prior to `\end{document}` on line 685). Compiling
counterexamples on genuine separable complex Hilbert spaces (`EuclideanSpace ℂ (Fin 4)` and
`EuclideanSpace ℂ (Fin 2)`) satisfying every standing and local assumption of the paper, together
with sharp amended theorems, are formalized in `Papers/arxiv_2402_08997/Errata.lean` (and
complementary forms in `Section3.lean` and `Section4.lean`).

---

### 1. Example 3.3: Claimed Lower Bound `A = 1` (`main.tex` lines 166–189)

- **Compiled source statement**: On `ℂ⁴` with orthonormal basis `{e₁, e₂, e₃, e₄}`,
  `K e₁ = e₁`, `K e₂ = e₁`, `K e₃ = 2 e₂`, `K e₄ = 3 e₃`, `X = {e₁, e₁, 2 e₂, 3 e₃}`, and
  `Y = {e₁, e₁, e₂, e₃}`, Example 3.3 computes `∑_{i=1}^4 ⟨x, x_i⟩⟨y_i, x⟩ = 2|⟨x, e₁⟩|² +
  2|⟨x, e₂⟩|² + 3|⟨x, e₃⟩|²` and concludes (lines 184–188, writing `‖K* x‖` without square) that
  `(X, Y)_K` is a `K`-biframe with bounds `A = 1` and `B = 3`.
- **Note**: Because `X = {K e₁, K e₂, K e₃, K e₄}` and `Y = {K e₁, K e₂, e₂, e₃}` (not
  `{K e₁, K e₂, 2 K e₂, 3 K e₃}`; moreover `K e₃ = 2 e₂` and `K e₄ = 3 e₃` already contribute
  factors `2` and `3`), the identity in line 185 mixes `K eᵢ` with missing coefficients, so `A = 1`
  fails: for `x = e₃` (0-indexed `e 2`), the biframe sum is `3` whereas `‖K* e₃‖² = ‖3 e₄‖² = 9`.
- **Lean counterexample**: `ex33_bounds_necessary` proves `A ≤ 1 / 3 ∧ 3 ≤ B` for any valid
  bounds `(A, B)` of `(ex33X, ex33Y)`, and `ex33_not_isKBiframeWith_1_3` proves
  `¬ IsKBiframeWith ex33K ex33X ex33Y 1 3`.
- **Formalization**: `ex33_isKBiframeWith_sharp` (and `isKBiframeWith_fourDimExample` /
  `isKBiframeWith_euclideanFourExample` in `Section3.lean`) proves `IsKBiframeWith ex33K ex33X
  ex33Y (1 / 3) 3`.

---

### 2. Proof of Theorem 3.8(1) and Corollary 3.9(1): Missing Factor `1 / 2` in Lower Bound (`main.tex` lines 288–309, 348–364)

- **Compiled source proof**: In the proof of Theorem 3.8(1) (lines 291–308), the authors write
  `‖(α₁ K₁ + α₂ K₂)* x‖² ≤ |α₁|² ‖K₁* x‖² + |α₂|² ‖K₂* x‖²` and derive the lower bound
  `A C / (C |α₁|² + A |α₂|²)` (analogously `‖(∑_{j=1}^n α_j K_j)* x‖² ≤ ∑_{j=1}^n |α_j|² ‖K_j* x‖²`
  and `(∑_{j=1}^n |α_j|² / A_j)⁻¹` in Corollary 3.9(1), lines 349–364; also requiring `(α₁, α₂) ≠
  (0, 0)` to avoid division by `0`).
- **Note**: The qualitative statements of Theorem 3.8(1) and Corollary 3.9(1) hold and are
  proved unconditionally in `Section3.lean` (`isKBiframe_smul_add_smul`, `isKBiframe_finset_sum`).
  However, the norm-squared triangle inequality lacks the cross-term factor `2` (or `n` for `n`
  terms), so the claimed formula `A C / (C |α₁|² + A |α₂|²)` is not a valid lower `K`-biframe
  bound in general (for `K₁ = K₂ = I`, `α₁ = α₂ = 1`, and a Parseval biframe with `A = C = 1`, the
  formula gives `1 / 2`, whereas `‖(K₁ + K₂)* x‖² = 4 ‖x‖²` requires `A' ≤ 1 / 4`).
- **Lean counterexample**: `thm3_8_proof_bound_counterexample` constructs `K₁ = K₂ = 1`, Parseval
  biframe `(finTwoBasisNat, finTwoBasisNat)` (`A = B = C = D = 1`), `α₁ = α₂ = 1`, and
  `x = finTwoBasis 0` on `EuclideanSpace ℂ (Fin 2)` violating both the intermediate inequality
  (`1 + 1 < 4`) and `IsKBiframeWith (α₁ • K₁ + α₂ • K₂) X Y (A * C / (C * ‖α₁‖² + A * ‖α₂‖²))
  (min B D)`.
- **Formalization**: `thm3_8_repaired_isKBiframeWith` proves valid bounds `(min (min B D) (A * C /
  (2 * (C * ‖α₁‖² + A * ‖α₂‖²))), min B D)` for `(α₁, α₂) ≠ (0, 0)` (and `(min B D, min B D)`
  when `α₁ = α₂ = 0`).

---

### 3. Theorem 3.15: Missing Commutativity Hypothesis for Positive Perturbations (`main.tex` lines 464–488)

- **Compiled source statement**: Theorem 3.15 asserts that if `(X, Y)_K` is a `K`-biframe and `T` is
  a positive operator, then `(X + T X, Y + T Y)_K` and `(X + Tⁿ X, Y + Tⁿ Y)_K` for any natural
  number `n` are `K`-biframes; the proof (line 482) asserts
  `(I + T) S_{X,Y} (I + T)* = S_{X,Y} + S_{X,Y} T* + T S_{X,Y} + T S_{X,Y} T* ≥ S_{X,Y}`.
- **Note**: For non-commuting positive operators `S_{X,Y}` and `T`, `S_{X,Y} T + T S_{X,Y}`
  need not be positive, so the Loewner inequality `(I + T) S_{X,Y} (I + T)* ≥ S_{X,Y}` and the
  `K`-biframe property for `(X + Tⁿ X, Y + Tⁿ Y)` can fail for all `n ≥ 1`, even when `(X, Y)` is
  a Parseval `K`-biframe with nonzero closed-range `K` and strictly positive `T`.
- **Lean counterexample**: `thm3_15_counterexample` exhibits `K = finTwoProj0 ≠ 0` (closed-range
  orthogonal projection onto `span{e₀}`), the Parseval `K`-biframe `(finTwoE0Nat, finTwoE0Nat)` on
  `EuclideanSpace ℂ (Fin 2)` (with `biframeCLM X X = K`), and the strictly positive operator
  `T = I + w ⊗ w*` (`w = (1, 2)ᵀ`), showing that `(X + Tⁿ X, X + Tⁿ X)` fails to be a
  `K`-biframe for every `n ≥ 1` and `biframeCLM X X ≤ (1 + T) ∘L biframeCLM X X ∘L (1 + T)†` fails.
- **Adjusted formulations**: Adding a compatibility condition restores the theorem:
  - Under `Commute (biframeCLM X Y) T`, `Section3.lean` proves
    `isKBiframe_add_pow_comp_of_isPositive_of_commute` (and
    `isKBiframe_add_comp_of_isPositive_of_commute`) for all `n : ℕ`.
  - Under `Commute T K`, `Errata.lean` proves `thm3_15_repaired_of_commute` with explicit bounds
    `(A, max B (B * ‖1 + T ^ n‖ ^ 2))` for all `n : ℕ`.

---

### 4. Theorem 4.2: Range Invariance and Codomain of Restricted Biframe Operator (`main.tex` lines 496–531)

- **Compiled source statement & proof**: Theorem 4.2 states that for closed-range `K`, the biframe
  operator `S_{X,Y}` of a `K`-biframe is "invertible on the subspace `R(K)` of `H`", and line 530
  concludes "`S_{X,Y}|_{R(K)} : R(K) → R(S)` is a bounded linear operator and invertible on `R(K)`."
- **Note**: In general, `R(K)` need not be `S_{X,Y}`-invariant (so `S_{X,Y}|_{R(K)}` does
  not define an endomorphism `R(K) → R(K)`), and even when `R(K)` is `S_{X,Y}`-invariant,
  `S_{X,Y}(R(K))` can be a proper subspace of `R(S_{X,Y})` (so `S_{X,Y}|_{R(K)} : R(K) → R(S)` is
  not surjective).
- **Lean counterexamples**:
  - `thm4_2_not_range_invariant`: on `EuclideanSpace ℂ (Fin 2)` with `K = finTwoProj0` and
    `X = (e₀ + e₁, e₁, 0, ...)`, `(X, X)` is both a biframe and a `K`-biframe, yet
    `biframeCLM X X e₀ = e₀ + e₁ ∉ K.range`.
  - `thm4_2_not_surjective_onto_range_biframe`: with `K = finTwoProj0` and standard orthonormal
    basis `X = (e₀, e₁, 0, ...)`, `biframeCLM X X = 1` preserves `K.range`, yet
    `e₁ ∈ (biframeCLM X X).range` while `e₁ ∉ biframeCLM X X '' K.range`.
- **Adjusted formulations**: Both `Errata.lean` and `Section4.lean` prove the true unconditional
  conclusions for closed-range `K`: `biframeCLM X Y` is coercive and bounded below on `K.range`,
  inducing a continuous linear equivalence `K.range ≃L[ℂ] S(K.range)` onto its closed image
  (`thm4_2_repaired_equiv_image`, `biframeCLM_domRestrict_equiv_range`), and its orthogonal
  compression `P_{K.range} ∘L S|_{K.range} : K.range →L[ℂ] K.range` is strictly positive and
  invertible (`thm4_2_repaired_compression_isUnit`, `biframeCLM_compression_isUnit`).

---

### 5. Proof of Theorem 4.4: Projected Adjoint Identity on `R(T)` (`main.tex` lines 546–570)

- **Compiled source proof**: For closed-range `T` commuting with `K` (`T K = K T`) and `x ∈ R(T)`,
  the proof of Theorem 4.4 writes `K* x = (T⁺)* T* K* x` (line 550) to deduce the ambient lower
  bound `A ‖(T⁺)*‖⁻² ‖K* x‖² ≤ ∑_{i=1}^∞ ⟨x, T x_i⟩⟨T y_i, x⟩` for `x ∈ R(T)` (line 568).
- **Note**: Although the theorem statement ("`(T X, T Y)` is a `K`-biframe for `R(T)`") is
  true because `K|_{R(T)} : R(T) → R(T)` has Hilbert-space adjoint `(K|_{R(T)})* x = P_{R(T)}(K* x)
  = (T⁺)* T* K* x`, the unprojected identity `K* x = (T⁺)* T* K* x` and the ambient bound with
  `‖K* x‖` can fail when `T` is not self-adjoint and `K*` does not preserve `R(T)`.
- **Lean counterexample**: `thm4_4_proof_step_counterexample` constructs on `EuclideanSpace ℂ (Fin 2)`
  the closed-range operator `T(z₀, z₁) = (z₀ + z₁, 0)`, commuting operator `K(z₀, z₁) = (z₁, -z₁)`,
  `K`-biframe `(X, X)` generated by `e₀ - e₁`, and `x = e₀ ∈ T.range`: then `K* e₀ = e₁ ∉ T.range`,
  `(T⁺)* T* K* e₀ = 0 ≠ e₁`, `‖(T⁺)*‖ ≠ 0`, while the series for `(T X, T X)` vanishes identically.
- **Formalization**: `thm4_4_repaired_restricted_biframe` (together with `isKBiframe_restrict_range`
  and `forall_mem_range_biframe_bounds` in `Section4.lean`) proves `(K_res* x : H) = (T⁺)* T* K* x`
  for the restricted operator `K_res := K|_{T.range}` and establishes the restricted `K_res`-biframe
  bounds on `T.range` (and `forall_mem_range_biframe_bounds_of_commute_adjoint` proves the ambient
  `‖K* x‖` lower bound when `T*` also commutes with `K`).

## Source & Attribution

- **Title**: *K-biframes in Hilbert spaces*
- **Author(s)**: Abdelilah Karara, Mohamed Rossafi
- **Copyright**: Copyright © 2024 Abdelilah Karara, Mohamed Rossafi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08997 (`arXiv:2402.08997v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

Every definition, remark, example, proposition, corollary, and theorem across Sections 2–4 of
`arXiv:2402.08997` is formalized on complex Hilbert spaces `H` (`[NormedAddCommGroup H]
[InnerProductSpace ℂ H] [CompleteSpace H]`) and canonical index types `ι: Type*` without
unproven axioms or conditional theorem-callback hypotheses:

- **Complex scalar setting and Orlicz–Pettis synthesis series**: Complex Hilbert spaces `H` over `ℂ`
  follow the paper's finite-dimensional `ℂ⁴` examples and spectral theory; the biframe quadratic-form
  bounds are stated in `ComplexOrder` (`0 ≤ ... ≤ ...` in `ℂ`), and unconditional norm summability
  of `i ↦ ⟪X i, x⟫_ℂ • Y i` is established via complex polarization and Orlicz's theorem whenever
  an upper quadratic-form bound `IsUpperBiframeWith X Y B` holds (`biframeCLM`).
- **Scope note on Theorem 3.15**: Without a compatibility/commutativity hypothesis, positive
  perturbations `(X + T X, Y + T Y)` and `(X + T^n X, Y + T^n Y)` (`n ≥ 1`) need not remain
  `K`-biframes (`thm3_15_counterexample`). The theorem is formalized under two complementary
  hypotheses: `Commute (biframeCLM X Y) T` in `Section3.lean`
  (`isKBiframe_add_pow_comp_of_isPositive_of_commute`, `isKBiframe_add_comp_of_isPositive_of_commute`)
  and `Commute T K` in `Errata.lean` (`thm3_15_repaired_of_commute`).
- **Scope note on Theorem 4.2 and Example 3.3**: For closed-range `K`, `biframeCLM X Y` need not
  preserve `K.range` or surject onto `(biframeCLM X Y).range`; `Section4.lean` and `Errata.lean`
  prove coercivity/boundedness below on `K.range`, continuous linear equivalence onto the closed
  image `S(K.range)`, and invertibility (`IsUnit`) of the orthogonal compression
  `P_{K.range} ∘L S|_{K.range}`. For Example 3.3, the sharp bounds `(1 / 3, 3)` are proved in place
  of the claimed `(1, 3)`.
- **Strict generalizations**:
  - **Theorem 3.12** (`isKBiframe_iff_exists_eq_cfcSqrt_biframeCLM_comp`): omits the redundant
    hypothesis `(S^{1/2})^* = S^{1/2}`, which holds unconditionally for `CFC.sqrt (biframeCLM X Y)`
    (`adjoint_cfcSqrt_biframeCLM`).
  - **Theorem 4.3** (`surjective_of_isKBiframe_comp`): omits the unused hypothesis
    `IsKBiframe K X Y`.
  - **Theorem 4.5** (`isUnit_of_isKBiframe_comp_of_adjoint`): omits the unused hypothesis
    `IsKBiframe K X Y`.
  - **Theorem 4.6** (`isKBiframeWith_comp_of_isometry_adjoint`,
    `isKBiframe_comp_of_isometry_adjoint`, `isKBiframe_comp_of_comp_adjoint_eq_one`): omits the
    unused hypothesis `Dense (K.range : Set H)`.
- **Statement discrepancies documented in `## Formalization Notes`**: Five statement/proof discrepancies (Example
  3.3 bound `A = 1`, Proof of Theorem 3.8(1)/Corollary 3.9(1) missing factor `1/2`, Theorem 3.15
  missing commutativity, Theorem 4.2 range invariance/codomain, Proof of Theorem 4.4 unprojected
  adjoint identity) are paired with compiling counterexamples on genuine Hilbert spaces and sharp
  repairs in `Errata.lean`. See `## Formalization Notes`.

## Module Overview

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_08997.lean` | Umbrella export (`Sections 2–4`) | Re-exports `Defs`, `Preliminaries`, `Section3`, `Section4`, `Errata` |
| `Papers/arxiv_2402_08997/Defs.lean` | Definitions 2.1, 2.2, 2.6, 3.1, 3.4; Remark 3.2 | `IsFrame`, `IsKFrameWith`, `IsKFrame`, `IsControlledKFrame`, `IsBiControlledKFrame`, `IsUpperBiframeWith`, `IsKBiframeWith`, `IsKBiframe`, `IsBiframe`, `IsTightKBiframe`, `IsParsevalKBiframe`, `biframeCLM` |
| `Papers/arxiv_2402_08997/Preliminaries.lean` | Section 2: Theorem 2.3, Definition 2.4, Theorem 2.5 | `injective_and_isClosed_range_iff_exists_norm_sq_le`, `existsUnique_pseudoInverse_of_isClosed_range`, `moorePenrose_eq_ringInverse_of_isUnit`, `douglas_three_way_tfae` |
| `Papers/arxiv_2402_08997/Section3.lean` | Section 3: Remark 3.2; Examples 3.3, 3.5, 3.13; Propositions 3.7, 3.14; Theorems 3.6, 3.8, 3.10–3.12, 3.15; Corollary 3.9 | `isKFrame_of_isKBiframe_self`, `isControlledKFrame_of_isKBiframe`, `isBiControlledKFrame_of_isKBiframe`, `fourDimExampleOp`, `isKBiframeWith_fourDimExample`, `isParsevalKBiframe_reciprocalWeighted_l2`, `isKBiframe_comm`, `isKBiframe_add_of_isKFrame`, `isKBiframe_linearComb_and_comp`, `isKBiframe_sum_and_listProd`, `IsBiframe.isKBiframe`, `isKBiframe_iff_exists_smul_comp_adjoint_le_biframeCLM`, `isKBiframe_iff_exists_eq_cfcSqrt_biframeCLM_comp`, `isParsevalKBiframe_shiftBiframe`, `not_isKBiframe_leftShiftL2_shiftBiframe`, `isKBiframe_of_range_le`, `isKBiframe_add_pow_comp_of_isPositive_of_commute` |
| `Papers/arxiv_2402_08997/Section4.lean` | Section 4: Example 4.1; Theorems 4.2–4.6 | `ex41K`, `isParsevalKBiframe_ex41`, `det_toMatrix_biframeCLM_ex41`, `not_isUnit_biframeCLM_ex41`, `biframeCLM_range_bounds_of_ne_zero`, `biframeCLM_domRestrict_equiv_range`, `biframeCLM_compression_isUnit`, `surjective_of_isKBiframe_comp`, `isKBiframe_restrict_range`, `forall_mem_range_biframe_bounds`, `isUnit_of_isKBiframe_comp_of_adjoint`, `isKBiframeWith_comp_of_isometry_adjoint`, `isKBiframe_comp_of_comp_adjoint_eq_one` |
| `Papers/arxiv_2402_08997/Errata.lean` | Counterexamples & adjusted formulations for Ex. 3.3, Thm. 3.8(1), Thm. 3.15, Thm. 4.2, Thm. 4.4 | `ex33_not_isKBiframeWith_1_3`, `ex33_bounds_necessary`, `ex33_isKBiframeWith_sharp`, `thm3_8_proof_bound_counterexample`, `thm3_8_repaired_isKBiframeWith`, `thm3_15_counterexample`, `thm3_15_repaired_of_commute`, `thm4_2_not_range_invariant`, `thm4_2_not_surjective_onto_range_biframe`, `thm4_2_repaired_equiv_image`, `thm4_2_repaired_compression_isUnit`, `thm4_4_proof_step_counterexample`, `thm4_4_repaired_restricted_biframe` |
