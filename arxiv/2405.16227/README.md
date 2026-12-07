# SIGNLINE: Digital signature scheme based on linear equations cryptosystem (`arXiv:2405.16227`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization and formal security audit of the SIGNLINE digital signature
scheme (`arXiv:2405.16227`), verified entirely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero `megatheorem` axioms.

## Source & Attribution

- **Title**: *SIGNLINE: Digital signature scheme based on linear equations cryptosystem*
- **Author(s)**: Gennady Khalimov, Yevgen Kotukh, Maksym Kolisnyk, Svitlana Khalimova, Oleksandr Sievierinov
- **Copyright**: Copyright © 2024 Gennady Khalimov, Yevgen Kotukh, Maksym Kolisnyk, Svitlana Khalimova, Oleksandr Sievierinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16227 (`arXiv:2405.16227v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Outcome Summary

All sound algebraic constructions, parameter-space cardinalities, binary linear-system rank and
solution-count results, and signing/verification correctness proofs (`Cslib.Crypto.Signature.Scheme.Correct`)
of `arXiv:2405.16227` are formalized and verified under standard Lean axioms, together with
unconditional concrete non-degenerate joint witnesses on `GaloisField 2 8` (`m = 8`) and the
paper's `4 × 4` grid (`k = 4, L = 8, K = 16`).

At the same time, four core security claims of `arXiv:2405.16227` (Step 1 homomorphic-equation
complexity, Step 1 nonlinearity and `2^{n_{LS}}` inversion hardness, §3.3 coupled `2^{Lm}` search
complexity, and EUF-CMA unforgeability of SIGNLINE) are formally **refuted** under all standing
and local hypotheses of the paper via unconditional Lean 4 disproof theorems and explicit
zero-query universal public-key forgery algorithms (`forgeType2`, `forgeType4`). Downstream
post-quantum and Grover-resistance claims that depend on those refuted security assertions are
accordingly not formalized (see [Refuted Security Claims](#refuted-security-claims) below).

## Refuted Security Claims

- **Step 1 Homomorphic-Equation Complexity (§3.2 Step 1)**: Disproved by `Papers.arxiv_2405_16227.homomorphic_linear_and_shift_unique`, `Papers.arxiv_2405_16227.card_homomorphicSol_eq`, `Papers.arxiv_2405_16227.card_homomorphicSolNoShift_eq`, and `Papers.arxiv_2405_16227.card_homomorphicSol_lt_claimed` (standing-hypothesis witnesses: `Papers.arxiv_2405_16227.exists_validSecretKey_grid4_type2`, `Papers.arxiv_2405_16227.exists_validSecretKey_grid4_type4`). The paper (`arXiv:2405.16227` §3.2 Step 1) claims `2^(m² - 2m - 2)` solutions without shifts and `2^(1.5 m² - 2)` solutions with shifts; in fact the composite `𝔽₂`-linear map `σ ∘ (γ · -)` and shifts `t` are uniquely determined, leaving exactly `2^m - 1` solutions (strictly smaller than both claimed bounds for all `m ≥ 4`). Downstream results not formalized (depend on refuted Step 1 Homomorphic-Equation Complexity): the `2^{n_{LS}}` total key-recovery attack bound (§3.2 Step 1) and associated logarithmic-signature secrecy conclusions (Abstract, §4).
- **Step 1 Nonlinearity and Inversion Hardness (§3.2 Step 1)**: Disproved by `Papers.arxiv_2405_16227.eval_type2_eq_affine`, `Papers.arxiv_2405_16227.type2LinMap_bijective_of_isLogSignature`, `Papers.arxiv_2405_16227.factor_type2_eq_affine_inv`, `Papers.arxiv_2405_16227.step1Type4_blockSumZero`, `Papers.arxiv_2405_16227.eval_type4_eq_affine`, `Papers.arxiv_2405_16227.type4LinMap_bijective_of_isLogSignature`, and `Papers.arxiv_2405_16227.factor_type4_eq_affine_inv`. Every type `(2, …, 2)` block array and every Step-1 merged type `(4, …, 4)` array (`step1Type4`, even after all `(4!)^{m/2}` intra-block `S₄` permutations, since `S₄ = AGL₂(𝔽₂)` preserves `q₀ + q₁ + q₂ + q₃ = 0`) evaluates as an exact invertible affine `𝔽₂`-linear map directly readable and invertible from the array entries alone (§3.2 Step 1). Downstream results not formalized (depend on refuted Step 1 Nonlinearity and Inversion Hardness): key-dependent factorability / one-wayness of Step-1 arrays and resistance to input-output inversion (Abstract, §3.1, §3.2 Step 1, §4).
- **Section 3.3 Coupled Search Complexity `N₁ = 2^{Lm}` (§3.3)**: Disproved by `Papers.arxiv_2405_16227.verifyD_eq_linApply_publicSum`, `Papers.arxiv_2405_16227.verifyD_eq_iff_publicSum_eq_publicTarget`, and `Papers.arxiv_2405_16227.decoupled_search_cost_lt_claimed`. Defining `P_p := γ_p + λ_p` and `Y := A_L⁻¹ (v + A_{K-L} P_{K-L}(h(x, v)))` solely from `(γ, λ)` decouples verification into `L` independent single-array equations `P_p(R_p) = Y_p` (`p ∈ I_L`), reducing even black-box search to `L · 2^m < 2^{Lm}` for all `L ≥ 2, m ≥ 2`. Downstream results not formalized (depend on refuted Section 3.3 Coupled Search Complexity): the `L · m`-bit brute-force security ratings in Table 2 (§3.4), Table 3 (§3.4), Abstract, and §4.
- **Section 3.3 EUF-CMA Unforgeability of SIGNLINE (§3.3)**: Disproved by `Papers.arxiv_2405_16227.forgeType2_eq_signDet`, `Papers.arxiv_2405_16227.verify_forgeType2`, `Papers.arxiv_2405_16227.type2Forger_isQueryBounded`, `Papers.arxiv_2405_16227.eval_eufCma_type2Forger`, `Papers.arxiv_2405_16227.succProbability_eufCma_type2Forger`, `Papers.arxiv_2405_16227.forgeType4_eq_signDet`, `Papers.arxiv_2405_16227.verify_forgeType4`, `Papers.arxiv_2405_16227.type4Forger_isQueryBounded`, `Papers.arxiv_2405_16227.eval_eufCma_type4Forger`, `Papers.arxiv_2405_16227.succProbability_eufCma_type4Forger`, `Papers.arxiv_2405_16227.exists_concrete_eufCma_break_grid4_type2`, and `Papers.arxiv_2405_16227.exists_concrete_eufCma_break_grid4_type4`. For both type `(2, …, 2)` SIGNLINE (§3.4 Tables 3–6) and Step-1 merged type `(4, …, 4)` SIGNLINE (`step1Type4`), explicit public-key-only deterministic algorithms reproduce the exact honest signature `signDet` on every message `x` and session key `v`, winning `Cslib.Crypto.Signature.Scheme.eufCmaExperiment` with `0` signing queries and exact success probability `1`. Downstream results not formalized (depend on refuted Section 3.3 EUF-CMA Unforgeability): Grover-attack resistance and post-quantum NIST security-level claims (Abstract, §3.3, §4).

## Formalization Notes

During formalization of `arXiv:2405.16227`, the following mathematical and numerical discrepancies
in the source preprint were identified and verified with compiling Lean 4 theorems:

1. **Step 1 homomorphic-system solution count (§3.2 Step 1):** The paper estimates
   `2^{m² - 2m - 2}` solutions (without shifts) and `2^{1.5 m² - 2}` solutions (with shifts) by
   counting equations and parameters. In fact, because `β₅` is bijective over `𝔽_{2^m}`, the
   affine map `v ↦ σ(γ · v) + t_j` is uniquely fixed by its values, leaving only the `2^m - 1`
   rescalings `(γ, σ) ↦ (c γ, σ ∘ (c⁻¹ · -))` (`card_homomorphicSol_eq`,
   `card_homomorphicSolNoShift_eq`, `card_homomorphicSol_lt_claimed`).
2. **Affine `𝔽₂`-linearity of Step-1 arrays (§3.2 Step 1):** Every type `(2, …, 2)`
   array evaluates as an affine `𝔽₂`-linear map (`eval_type2_eq_affine`). Likewise, merging two
   2-entry blocks produces blocks satisfying `q₀ + q₁ + q₂ + q₃ = 0` (`mergePairs_blockSumZero`),
   and this invariant is preserved by all `S₄` intra-block permutations, field scalings, invertible
   `𝔽₂`-linear maps, and block shifts (`step1Type4_blockSumZero`), so every Step-1 type `(4, …, 4)`
   array also evaluates as an invertible affine `𝔽₂`-linear map (`eval_type4_eq_affine`,
   `factor_type4_eq_affine_inv`).
3. **Public-key equation decoupling and universal forgery (§3.3):** Although the
   individual shifts `τ_p` are hidden inside `P_p = γ_p + λ_p = G_p + τ_p`, the verification
   constraint `∑_{p ∈ S_l} τ_p = 0` causes the `τ` terms to cancel in every linear equation
   (`verifyD_eq_linApply_publicSum`). Hence `P_p(R_p) = Y_p` is publicly decoupled for each
   dependent coordinate (`verifyD_eq_iff_publicSum_eq_publicTarget`), reducing even black-box search
   from `2^{Lm}` to `L · 2^m` (`decoupled_search_cost_lt_claimed`), and enabling exact zero-query
   universal forgery via linear algebra over `𝔽₂` (`forgeType2_eq_signDet`, `forgeType4_eq_signDet`,
   `succProbability_eufCma_type2Forger`, `succProbability_eufCma_type4Forger`).
4. **Sharp rank of the `4k`-equation grid (§3.4):** The paper asserts that `L = 2k`
   linearly independent equations exist in the `4k`-equation family of rows, columns, and wrapped
   diagonals, and notes `L ≤ 11` for `k = 4`. We prove `L = 2k` unconditionally for all `k ≥ 3`
   (`grid_two_k_linearIndependent`), note the boundary value `k = 2` where the maximum rank is `3`
   rather than `4` (`grid2_rank_eq_three`), and prove that for `k = 4` the exact `𝔽₂`-rank of all
   `16` equations is `9` (`grid4_rank_eq_nine`, consistent with `L ≤ 11` and sharply refining it).
5. **Cardinality of the `τ`-kernel (§3.2 Step 5):** §3.2 Step 5 states that the homogeneous system
   `∑ τ = 0` of `L` equations in `K` `m`-bit unknowns has `2^{K - L}` solutions; the exact count
   over `𝔽_{2^m}` is `2^{(K - L) m}` (`card_tau_kernel_solutions`), matching §3.2 Step 3
   (`card_linearSystem_solutions`).
6. **Step 4 formula display (§3.2 Step 4 item 6):** The middle expression of Step 4 item 6 writes
   `∑_{γ ∈ γ_L} G` inside `β⁻¹(…)`, whereas Step 4 item 6 prose and the explicit
   `k = 4, L = 8` solution (§3.2 Step 3) solve for each single dependent coordinate
   `G_{k₁, k₂}` via `A_L⁻¹(v + A_{K-L} G_{free})` and apply `β_{k₁, k₂}⁻¹(G_{k₁, k₂} + t_{k₁, k₂})`.
   `signDet` formalizes this exact system solution, verified against all eight explicit formulas in
   `grid4_system8_solution_iff`.
7. **Section 3.4 Tables 1–5 arithmetic (§3.2 Table 1, §3.4 Tables 2–5):**
   - Table 1 (§3.2 Step 1, `m = 32`): prints `n₆ = 256` instead of `0.5 · 32² = 512`, and row
     sum `1882` instead of `1982` (with `256`) or `2238` (with `512`) (`table1_row32_discrepancy`).
   - Table 2 (§3.4): lists `K = 16, 24, 32` for `k = 4, 6, 8` (`= 4k`) whereas Step 2
     (§3.2 Step 2) defines `K = k × k` (`16, 36, 64`), coinciding only at `k = 4`
     (`table2_grid_size_discrepancy`).
   - Tables 3–4 (§3.4): formula `|β_K| = 2 K m` bytes matches `m = 8` (1 byte per
     word) but omits the factor `m / 8` bytes per `m`-bit word for `m ∈ {16, 32, 64}`
     (`type2_key_storage_bytes`, `type2_key_storage_bytes_gt_table3`).
   - Table 5 (§3.4): lists digital signature size `L · m` bits, whereas Steps 4–5
     (§3.2) transmit all `K` entries (`K · m > L · m` bits for `L < K`,
     `signature_bits_gt_table5`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2405_16227` and are re-exported by
`Papers/arxiv_2405_16227.lean`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2405_16227/Defs.lean` | `BlockArray`, `eval`, `IsLogSignature`, `factor`, `mixedRadixEncode`, Step 1 maps `ρ₁`–`ρ₇` (`step1Type2`, `step1Type4`), `linApply`, `LinearSystemSpec`, `SecretKey`, `PublicKey`, `SecretKey.IsValid`, `signDet`, `verify`, `signlineScheme` (`Cslib.Crypto.Signature.Scheme`). |
| `Papers/arxiv_2405_16227/LogarithmicSignature.lean` | `mixedRadixEquiv`, bijectivity of `ρ₁`–`ρ₇`, exact cardinalities `N₁, N₂, N₃, N₅ = \|GL_m(𝔽₂)\|` and bounds `2^(m²-2) < \|GL_m(𝔽₂)\| < 2^(m²-1)`, Refutation 1 (`card_homomorphicSol_lt_claimed`), Refutation 2 (`eval_type2_eq_affine`, `step1Type4_blockSumZero`, `eval_type4_eq_affine`). |
| `Papers/arxiv_2405_16227/LinearSystem.lean` | `card_linearSystem_solutions`, `card_tau_kernel_solutions`, `gridEquationMatrix`, `grid_two_k_linearIndependent` (`k ≥ 3`), `grid2_rank_eq_three`, `grid4_rank_eq_nine`, `grid4System8`, `grid4_system8_solution_iff`. |
| `Papers/arxiv_2405_16227/SchemeCorrectness.lean` | `eval_gamma_add_lambda`, `verifyD_eq_linApply_evalG`, `verify_signDet`, `signlineScheme_correct`, unconditional non-degenerate joint witnesses `exists_validSecretKey_grid4_type2` and `exists_validSecretKey_grid4_type4`. |
| `Papers/arxiv_2405_16227/Cryptanalysis.lean` | `verifyD_eq_iff_publicSum_eq_publicTarget`, `decoupled_search_cost_lt_claimed`, zero-query forgers `forgeType2`/`type2Forger` and `forgeType4`/`type4Forger`, EUF-CMA breaks (`succProbability_eufCma_type2Forger`, `succProbability_eufCma_type4Forger`, concrete `grid4System8` witnesses), and §3.4 table accounting. |

## Source-to-Lean Correspondence

| Source location (`arXiv:2405.16227`) | Mathematical content | Lean 4 declaration (`Papers.arxiv_2405_16227.*`) | Status |
| --- | --- | --- | --- |
| §3.2 Step 1 (Transformations `ρ₁`–`ρ₇`) | Transformations `ρ₁`–`ρ₇` preserve logarithmic signature bijectivity | `step1Type2_isLogSignature`, `step1Type4_isLogSignature` | Verified |
| §3.2 Step 1 (Table 1 / Counts `N₁`–`N₅`, `n₆`) | Exact counts `N₁ = m(m-1)/2`, `N₂ = ((m/2)!)²`, `N₃ = (4!)^{m/2}`, `N₅ = \|GL_m(𝔽₂)\|`, `2^{m²-2} < N₅ < 2^{m²-1}` | `card_triangularNoise_bits`, `card_splitHalfPerm`, `card_recordPerm_type4`, `card_galoisField_units`, `card_GL_zmod2`, `card_GL_zmod2_bounds`, `card_blockShifts` | Verified |
| §3.2 Step 1 (Mixed-radix decomposition) | Mixed-radix decomposition & evaluation bijection | `mixedRadixEquiv`, `BlockArray.eval` | Verified |
| §3.2 Step 1 (Homomorphic equations) | Homomorphic-equation multiplicity (`2^{m²-2m-2}` / `2^{1.5 m²-2}` vs exact `2^m - 1`) | `homomorphic_linear_and_shift_unique`, `card_homomorphicSol_eq`, `card_homomorphicSolNoShift_eq`, `card_homomorphicSol_lt_claimed` | Refuted |
| §3.2 Step 1 (Array nonlinearity / inversion) | Nonlinearity & `2^{n_{LS}}` inversion resistance of Step-1 arrays | `eval_type2_eq_affine`, `factor_type2_eq_affine_inv`, `step1Type4_blockSumZero`, `eval_type4_eq_affine`, `factor_type4_eq_affine_inv` | Refuted |
| §3.2 Step 3 (Grid equations & solution count) | `4k` grid equations & `2^{(K-L)m}` solution multiplicity | `gridEquationMatrix`, `card_linearSystem_solutions` | Verified |
| §3.2 Step 3 (`k = 4, L = 8` explicit system) | Explicit `k = 4, L = 8` system & all 8 closed-form solution formulas | `grid4System8`, `grid4_system8_solution_iff` | Verified |
| §3.4 (Independent equations & rank) | `L = 2k` independent equations (`k ≥ 3`), `k = 2` rank `3`, `k = 4` exact rank `9 ≤ 11` | `grid_two_k_linearIndependent`, `grid2_rank_eq_three`, `grid4_rank_eq_nine` | Verified |
| §3.2 Steps 2, 4, 5 (Scheme construction & correctness) | Masking cancellation, Step 5 identity, signing completeness (`Scheme.Correct`), joint witnesses | `eval_gamma_add_lambda`, `verifyD_eq_linApply_evalG`, `verify_signDet`, `signlineScheme_correct`, `exists_validSecretKey_grid4_type2`, `exists_validSecretKey_grid4_type4` | Verified |
| §3.2 Step 5 (`τ`-kernel cardinality) | `τ`-kernel size (`2^{(K-L)m}` vs `2^{K-L}`) | `card_tau_kernel_solutions` | Refined |
| §3.3 (Coupled search complexity) | Public-key decoupling (`L · 2^m` vs `2^{Lm}`) | `verifyD_eq_iff_publicSum_eq_publicTarget`, `decoupled_search_cost_lt_claimed` | Refuted |
| Abstract, §3.3, §4 (EUF-CMA unforgeability) | Zero-query EUF-CMA universal forgeries (type `(2, …, 2)` and Step-1 type `(4, …, 4)`) | `forgeType2_eq_signDet`, `eval_eufCma_type2Forger`, `succProbability_eufCma_type2Forger`, `forgeType4_eq_signDet`, `eval_eufCma_type4Forger`, `succProbability_eufCma_type4Forger`, `exists_concrete_eufCma_break_grid4_type2`, `exists_concrete_eufCma_break_grid4_type4` | Refuted |
| §3.2 Table 1 & §3.4 Tables 2–5 | Table 1 `m = 32`, Table 2 `K` vs `k²`, Tables 3–4 byte factor `m/8`, Table 5 `Km` vs `Lm` | `table1_row32_discrepancy`, `table2_grid_size_discrepancy`, `type2_key_storage_bytes_gt_table3`, `signature_bits_gt_table5` | Verified / Noted |

## Upstream Libraries Reused

- **Mathlib:** `GaloisField`, `ZMod 2`, `Matrix.card_GL_field`, `Matrix.rank`, `Module.finBasisOfFinrankEq`, `Equiv.Perm`, `Fintype`.
- **CslibFrontier:** `Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.Signature.Scheme.Correct`, `Cslib.Crypto.Signature.Scheme.eufCmaExperiment`, `Cslib.Crypto.Signature.Forger`, `Cslib.Crypto.Experiment.succProbability`, `Cslib.ProbComp`, `Cslib.OracleComp.IsCostBounded`.
