# Finite-Dimensional Algebras with Trivial Derivations/Automorphisms and Simple Algebras (`arXiv:2403.15104`)

Formalization in Lean 4 of U. Bekbaev, *"On finite dimensional algebras with only trivial derivations(automorphisms) and simple algebras"* (`arXiv:2403.15104`, `main.tex`).

All definitions, positive theorems, sharp inductive repairs, and explicit counterexample refutations live strictly inside `namespace Papers.arxiv_2403_15104` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or megatheorems.

## Source & Attribution

- **Title**: *On finite dimensional algebras with only trivial derivations(automorphisms) and simple algebras*
- **Author(s)**: U. Bekbaev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.15104 (`arXiv:2403.15104`); arXiv math.RA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 2–7 of `main.tex` built on canonical shared carriers (`PaperLib.Algebra.AlgebraVariety.{Basic,DerivationBound}`, `TauCeti.Algebra.Lie.Derivation.Basic`, `TauCeti.RingTheory.MvPolynomial.ZariskiClosure`, `PaperLib.Algebra.NonAssociative.Ideal`, and `PaperLib.Algebra.TwoDimAlgebra.{Basic,Ideals,CanonicalForms,ClassificationCharNe}`).

- **Verified positive results (Sections 2–6)**:
  - Section 2 matrix characterizations of `Der(A)` (`mem_derivationLieAlgebra_iff_mscMatrix`, `hasTrivDer_iff_forall_matrix_eq_zero`) and `Aut(A)` (`autMatrixEquiv`, `hasTrivAut_iff_forall_matrix_eq_one`, `leftMulTrace_transpose_mulVec_of_aut`, `rightMulTrace_transpose_mulVec_of_aut`).
  - Section 3 Theorem 3.1 (`thm_3_1_nonempty`, `thm_3_1_isOpen`, `thm_3_1_dense`) and Theorem 3.2 (`thm_3_2`, `mscPaperA1_hasTrivDer`, `trivDerConstrSet_subset_trivDerSet`, `trivDerConstrSet_nonempty`).
  - Section 4 Theorem 4.1 (`thm_4_1`, `trivAutConstrSet_eq_trivDerConstrSet`, `trivAutConstrSet_subset_trivAutSet`, `trivAutConstrSet_nonempty`), Theorem 4.2(1) (`thm_4_2_1`), and Theorem 4.2(3) (`thm_4_2_3` for `2 ≤ n`, together with `trivDerSet_subset_trivAutSet_dim_one` showing the inclusion reverses at `n = 1`).
  - **Unconditional Theorem 4.2(2) and Corollary 6.3**: Although the paper's proof of Theorem 4.2(2) (`main.tex:196`) relied on the false higher-dimensional density statement Proposition 3.3, Theorem 4.2(2) (`thm_4_2_2`, `thm_4_2_2_of_infinite`) and compiled Corollary 6.3 (`cor_6_2`, `cor_6_2_zariskiClosure_eq_univ` via `localDerEqDer_of_hasTrivDer` and `localAutEqAut_of_hasTrivAut`; the identifier `cor_6_2` corresponds to compiled Corollary 6.3 in `main.tex` after Definition 6.2) hold unconditionally in every dimension `n` and are proved directly using the trace-Gram Krylov-frame polynomial `rigidPoly` evaluated at `diagShiftStruct`.
  - Section 5 matrix-system invariance simplicity criterion (`isSimple_alg_iff_matrixSystem`) and Theorem 5.1 (`thm_5_1`), together with `simpleConstrSet_subset_simpleSet`, `simpleConstrSet_inter_nonempty`, and the sharp repair `extendStructMatrix_mem_inter_of_trace_ne_zero` adding `A₁.trace ≠ 0` to `main.tex:239`.
  - Propositions 3.3 and 6.1 in dimension `n = 2` (`prop_3_3_dim_two`, `prop_6_1_dim_two`).
- **Verified Section 7 positive classifications**:
  - `Char ≠ 2, 3`: full classification equivalences (without uniqueness) for derivations (`thm_7_1_iff`) and automorphisms (`thm_7_4_iff`), and Theorem 7.11 Part 1 (`thm_7_11_charNe_inclusion`, `thm_7_11_charNe_ssubset`, `thm_7_11_charNe_diff_iff`).
  - `Char = 2`: unconditional soundness of the trivial-automorphism list (`thm_7_5_sound`), and full iff classification over square-closed fields (`thm_7_5_iff`) and `𝔽₂` (`thm_7_5_iff_f2`).
  - `Char = 3`: full classification equivalences (without uniqueness) for derivations (`thm_7_3_iff`) and automorphisms (`thm_7_6_iff`), and Theorem 7.11 Parts 4 and 5 (`thm_7_11_char3_der_diff_aut_iff`, `thm_7_11_char3_aut_diff_der_iff`).
- **Discrepancies and refuted claims**: Several compiled statements in the preprint (Proposition 3.3 for `n ≥ 3`, Proposition 6.1 for `n ≥ 3`, the definition of `𝒜^*_n` omitting `tr(A₁) ≠ 0`, and several Section 7 uniqueness, soundness, and completeness claims) do not hold as stated; see `## Refuted Key Results` below and [Formalization Notes](#formalization-notes). Strictly dependent claims whose literal statements fail are refuted rather than formalized under artificial workarounds.

## Module Inventory

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2403_15104.lean`](Papers/arxiv_2403_15104/) | Public umbrella re-exporting all formalization submodules |
| [`Defs.lean`](Papers/arxiv_2403_15104/Defs.lean) | Core predicates (`HasTrivDer`, `HasTrivAut`, `IsKLocal*`), variety subsets, block extensions, and Section 7 MSC representatives |
| [`Derivations.lean`](Papers/arxiv_2403_15104/Derivations.lean) | Matrix derivation criteria, Theorem 3.1 (openness/density), Theorem 3.2 (inductive step and nonemptiness) |
| [`Automorphisms.lean`](Papers/arxiv_2403_15104/Automorphisms.lean) | Automorphism matrix equivalence, trace invariance, Theorem 4.1, Theorem 4.2(1), `n = 1` boundary |
| [`SimpleAndApps.lean`](Papers/arxiv_2403_15104/SimpleAndApps.lean) | Matrix-system invariance, Theorem 5.1, `mscPaperA1` simplicity, `k`-local maps coinciding with global maps |
| [`ZariskiDensity.lean`](Papers/arxiv_2403_15104/ZariskiDensity.lean) | Unconditional Theorem 4.2(2) and Corollary 6.3 (`cor_6_2`, `rigidPoly`, `diagShiftStruct`), Theorem 4.2(3), `𝒜^*_n` repair, `Prop 3.3`/`6.1` (`n = 2` and `n ≥ 3` refutations) |
| [`TwoDimCharNe.lean`](Papers/arxiv_2403_15104/TwoDimCharNe.lean) | Section 7 (`Char ≠ 2, 3`) classifications (`Thm 7.1`, `Thm 7.4`, `Thm 7.11(1)`) and refutations (`Thm 7.1`/`7.4` uniqueness, `Thm 7.7`, `Cor 7.10`) |
| [`TwoDimStrata.lean`](Papers/arxiv_2403_15104/TwoDimStrata.lean) | Shared `GL₂` basis-change and trace-stratum lemmas for Sections 7 (`Char = 2` and `Char = 3`) |
| [`TwoDimCharTwo.lean`](Papers/arxiv_2403_15104/TwoDimCharTwo.lean) | Section 7 (`Char = 2`) `Thm 7.5` soundness / square-closed completeness and refutations (`Thm 7.2`, `Thm 7.5` uniqueness/completeness, `Thm 7.8`, `Thm 7.11(2–3)`) |
| [`TwoDimCharThree.lean`](Papers/arxiv_2403_15104/TwoDimCharThree.lean) | Section 7 (`Char = 3`) classifications (`Thm 7.3`, `Thm 7.6`, `Thm 7.11(4–5)`) and refutations (`Thm 7.3`/`7.6` uniqueness, `Thm 7.9`) |

## Refuted Key Results

Each refuted claim below is disproved under all standing and local hypotheses of the preprint under standard Lean axioms; full counterexample details and inductive discrepancies are recorded in [Formalization Notes](#formalization-notes).

- **Proposition 3.3 (`main.tex:156`, `arXiv:2403.15104`)** — While valid for `n = 2` (`Papers.arxiv_2403_15104.prop_3_3_dim_two`), the general claim for `n ≥ 3` is disproved over every field `K` and dimension `n ≥ 3` by `Papers.arxiv_2403_15104.prop_3_3_refuted` and `Papers.arxiv_2403_15104.prop_3_3_refuted_zariskiClosure` (with standing-hypothesis non-vacuity over `AlgebraicClosure ℚ` in `Papers.arxiv_2403_15104.zariski_dim_three_algClosed_witness`; see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Proposition 3.3): The `n ≥ 3` Zariski-density claim of Proposition 3.3 itself. Note that Theorem 4.2(2) (`Papers.arxiv_2403_15104.thm_4_2_2`) and compiled Corollary 6.3 (`Papers.arxiv_2403_15104.cor_6_2`, corresponding to Corollary 6.3 after Definition 6.2), whose paper proof invoked Proposition 3.3 at `main.tex:196`, are true and are proved unconditionally in `ZariskiDensity.lean`.
- **Proposition 6.1 (`main.tex:239–240`, `arXiv:2403.15104`)** — While valid for `n = 2` (`Papers.arxiv_2403_15104.prop_6_1_dim_two`), the general claim for `n ≥ 3` is disproved over every field `K` and dimension `n ≥ 3` by `Papers.arxiv_2403_15104.prop_6_1_refuted` and `Papers.arxiv_2403_15104.prop_6_1_refuted_zariskiClosure` (paired with `Papers.arxiv_2403_15104.zariski_dim_three_algClosed_witness`; see also `Papers.arxiv_2403_15104.simpleConstrSet_three_not_subset_trivDerSet` and `Papers.arxiv_2403_15104.simpleConstrSet_three_not_subset_trivAutSet` refuting `𝒜^*_3 ⊆ trivDerSet ∩ trivAutSet` without `tr(A₁) ≠ 0`, and its sharp repair `Papers.arxiv_2403_15104.extendStructMatrix_mem_inter_of_trace_ne_zero` in [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Proposition 6.1): The `n ≥ 3` Zariski-density claim of Proposition 6.1 itself.
- **Theorem 7.1 uniqueness (`main.tex:257–312`, `arXiv:2403.15104`)** — While setwise classification holds (`Papers.arxiv_2403_15104.thm_7_1_iff`), uniqueness (`"isomorphic to only one"`) is disproved over `ℚ` by `Papers.arxiv_2403_15104.thm_7_1_uniqueness_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted uniqueness in Theorem 7.1): The uniqueness-up-to-isomorphism clause of Theorem 7.1.
- **Theorem 7.2 (`main.tex:313–369`, `arXiv:2403.15104`)** — Literal soundness over `ZMod 2` and uniqueness over `RatFunc (ZMod 2)` are disproved by `Papers.arxiv_2403_15104.thm_7_2_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 7.2): The literal `Char = 2` trivial-derivation iff-and-uniqueness claim of Theorem 7.2, and the literal soundness/completeness of Theorem 7.11 Part 2 (independently disproved below).
- **Theorem 7.3 uniqueness (`main.tex:377–416`, `arXiv:2403.15104`)** — While setwise classification holds (`Papers.arxiv_2403_15104.thm_7_3_iff`), uniqueness (`"isomorphic to only one"`) is disproved over `𝔽₉` by `Papers.arxiv_2403_15104.thm_7_3_uniqueness_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted uniqueness in Theorem 7.3): The uniqueness-up-to-isomorphism clause of Theorem 7.3.
- **Theorem 7.4 uniqueness (`main.tex:418–458`, `arXiv:2403.15104`)** — While setwise classification holds (`Papers.arxiv_2403_15104.thm_7_4_iff`), uniqueness (`"isomorphic to only one"`) is disproved over `ℚ` by `Papers.arxiv_2403_15104.thm_7_4_uniqueness_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted uniqueness in Theorem 7.4): The uniqueness-up-to-isomorphism clause of Theorem 7.4.
- **Theorem 7.5 uniqueness and general-field completeness (`main.tex:460–519`, `arXiv:2403.15104`)** — Soundness holds unconditionally (`Papers.arxiv_2403_15104.thm_7_5_sound`), and completeness holds over square-closed char-2 fields (`Papers.arxiv_2403_15104.thm_7_5_iff`) and `𝔽₂` (`Papers.arxiv_2403_15104.thm_7_5_iff_f2`), while uniqueness over `ZMod 2` is disproved by `Papers.arxiv_2403_15104.thm_7_5_uniqueness_refuted` and general-field completeness over `RatFunc (ZMod 2)` is disproved by `Papers.arxiv_2403_15104.thm_7_5_completeness_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 7.5): Unconditional completeness over imperfect char-2 fields, uniqueness up to isomorphism, and the literal completeness of Theorem 7.11 Part 3 (independently disproved below).
- **Theorem 7.6 uniqueness (`main.tex:527–569`, `arXiv:2403.15104`)** — While setwise classification holds (`Papers.arxiv_2403_15104.thm_7_6_iff`), uniqueness (`"isomorphic to only one"`) is disproved over `RatFunc (ZMod 3)` by `Papers.arxiv_2403_15104.thm_7_6_uniqueness_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted uniqueness in Theorem 7.6): The uniqueness-up-to-isomorphism clause of Theorem 7.6.
- **Theorem 7.7 (`main.tex:573–629`, `arXiv:2403.15104`)** — Both soundness and completeness of the literal `Char ≠ 2, 3` simple-algebra classification are disproved over `ℚ` by `Papers.arxiv_2403_15104.thm_7_7_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 7.7): The literal `Char ≠ 2, 3` simple-algebra iff classification of Theorem 7.7, and Corollary 7.10 (independently disproved below).
- **Theorem 7.8 (`main.tex:631–686`, `arXiv:2403.15104`)** — Both soundness and completeness of the literal `Char = 2` simple-algebra classification are disproved over `ZMod 2` by `Papers.arxiv_2403_15104.thm_7_8_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 7.8): The literal `Char = 2` simple-algebra iff classification of Theorem 7.8.
- **Theorem 7.9 (`main.tex:688–748`, `arXiv:2403.15104`)** — Soundness of the literal `Char = 3` simple-algebra classification is disproved over `ZMod 3` by `Papers.arxiv_2403_15104.thm_7_9_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 7.9): The literal `Char = 3` simple-algebra iff classification of Theorem 7.9.
- **Corollary 7.10 (`main.tex:752–791`, `arXiv:2403.15104`)** — Soundness and uniqueness of the literal `Char ≠ 2, 3` classification of simple two-dimensional algebras with only trivial derivations and automorphisms are disproved over `ℚ` by `Papers.arxiv_2403_15104.cor_7_10_refuted` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Corollary 7.10): The literal `𝒜^*_2` iff-and-uniqueness claim of Corollary 7.10.
- **Theorem 7.11 Parts 2 and 3 (`main.tex:830–856`, `arXiv:2403.15104`)** — The literal `Char = 2` difference characterizations are disproved over `ZMod 2` by `Papers.arxiv_2403_15104.thm_7_11_char2_der_diff_aut_refuted` (Part 2) and `Papers.arxiv_2403_15104.thm_7_11_char2_aut_diff_der_refuted` (Part 3; see [Formalization Notes](#formalization-notes)). Parts 1, 4, and 5 of Theorem 7.11 hold and are formalized in full.
  Downstream results not formalized (depend on refuted Theorem 7.11 Parts 2–3): The literal `Char = 2` difference iff claims in Theorem 7.11 Parts 2 and 3.

## Formalization Notes

This section records mathematical discrepancies and convention clarifications identified during the Lean 4 formalization of U. Bekbaev, *"On finite dimensional algebras with only trivial derivations(automorphisms) and simple algebras"* (`arXiv:2403.15104`, compiled source `main.tex`). All counterexamples, repairs, and refutation theorems below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2403_15104`.

### 1. Repairable Discrepancies & Implicit Conventions

#### Theorem 4.2(3) Implicit `2 ≤ n` Restriction and `n = 1` Reversal (`main.tex:191–199`)

- **Compiled statement**: Theorem 4.2(3) asserts `𝒜_{n, triv.der} \ 𝒜_{n, triv.aut} ≠ ∅` without an explicit dimension bound, using the basis-swap automorphism `g(e₁) = e₂, g(e₂) = e₁` on the diagonal idempotent algebra.
- **Clarification**: The basis-swap construction requires `2 ≤ n`, which is made explicit in `Papers.arxiv_2403_15104.thm_4_2_3` (`ZariskiDensity.lean`). At `n = 1`, the inclusion reverses: `Papers.arxiv_2403_15104.trivDerSet_subset_trivAutSet_dim_one` (`Automorphisms.lean`) proves `trivDerSet K 1 ⊆ trivAutSet K 1` over every field `K`, so `trivDerSet K 1 \ trivAutSet K 1 = ∅`.

#### `𝒜^*_n` Inductive Construction Missing `tr(A₁) ≠ 0` (`main.tex:235–240`)

- **Compiled statement**: Lines 235–240 define `𝒜^*_n` for `n ≥ 3` by iteratively applying Theorem 5.1 (`main.tex:211–215`) to `𝒜^*_{n-1}` and assert that by Theorems 3.2 and 4.1 every element of `𝒜^*_n` also has only trivial derivations and automorphisms (`𝒜^*_n ⊆ simpleSet ∩ trivDerSet ∩ trivAutSet`).
- **Discrepancy**: Theorem 5.1 requires `(a^1_{12}, …, a^1_{1n}) ≠ 0` and augmented block rank `n`, but does **not** require `tr(A₁) ≠ 0`, whereas Theorems 3.2 and 4.1 explicitly require `tr(A₁) ≠ 0`. When `tr(A₁) = 0`, an algebra in `𝒜^*_3` can admit both nontrivial derivations (`D = E_{02}`) and nontrivial automorphisms (`g = I + E_{02}`).
- **Counterexamples & sharp repair (`ZariskiDensity.lean`)**:
  - `Papers.arxiv_2403_15104.simpleConstrSet_three_not_subset_trivDerSet` and `Papers.arxiv_2403_15104.simpleConstrSet_three_not_subset_trivAutSet` (and `simpleConstrSet_three_not_subset_inter`) refute the inclusion over every field `K` using a rank-full `badSimpleThree K ∈ simpleConstrSet K 3` extension of `mscPaperA1 0 1 0 0` with `tr(A₁) = 0`.
  - `Papers.arxiv_2403_15104.extendStructMatrix_mem_inter_of_trace_ne_zero` proves the sharp repair: adding `A₁.trace ≠ 0` alongside Theorem 5.1's hypotheses guarantees membership in `simpleSet ∩ trivDerSet ∩ trivAutSet`.
  - `Papers.arxiv_2403_15104.simpleConstrSet_inter_nonempty` proves `simpleConstrSet K n ∩ simpleSet K n ∩ trivDerSet K n ∩ trivAutSet K n` is nonempty for every field `K` and every `n ≥ 2`.

### 2. Refuted Claims in Higher Dimensions (`n ≥ 3`)

#### Proposition 3.3 and Proposition 6.1 for `n ≥ 3` (`main.tex:156–161`, `239–240`)

- **Compiled statements**: Over an algebraically closed field `𝔽`, Proposition 3.3 asserts that the `GL_n(𝔽)`-orbit saturation of `𝒜_{n, constr.der}` is Zariski-dense in `AlgStruct 𝔽 n`, and Proposition 6.1 asserts that the `GL_n(𝔽)`-orbit saturation of `𝒜^*_n` is Zariski-dense in `AlgStruct 𝔽 n`.
- **Discrepancy**: Both propositions hold for `n = 2` (`Papers.arxiv_2403_15104.prop_3_3_dim_two`, `Papers.arxiv_2403_15104.prop_6_1_dim_two`), but both fail for **every** `n ≥ 3` over **every** field `K` (including algebraically closed fields). In any inductive extension `extendStructMatrix c' A₁ colVec` (`m = n - 1 ≥ 2`), the left-trace covector annihilates `span{e₂, …, e_n}`, and `span{e₂, …, e_n}` is closed under multiplication; equivalently, `ker(τ)` forms an `(n - 1)`-dimensional subalgebra. For `n ≥ 3`, the nonzero `GL_n`-invariant degree-4 polynomial
  `traceSubalgDefectPoly K n := ∑ k, τ_k (τ₁² X_{00}^k - τ₁ τ₀ X_{01}^k - τ₀ τ₁ X_{10}^k + τ₀² X_{11}^k)`
  vanishes identically on the entire `GL_n`-orbit saturation of `trivDerConstrSet K n` and `simpleConstrSet K n` (`aeval_traceSubalgDefectPoly_conjAction_eq_zero`), while evaluating to `1` on `traceSubalgDefectWitness K n` (`aeval_traceSubalgDefectPoly_witness`). (The proof at `main.tex:160–161` overlooks that swapping `e₁` and `e₂` moves an algebra within its `GL_n`-orbit rather than into `𝒜_{n, constr.der}`.)
- **Refutation theorems (`ZariskiDensity.lean`)**:
  - `Papers.arxiv_2403_15104.prop_3_3_refuted` and `Papers.arxiv_2403_15104.prop_3_3_refuted_zariskiClosure`.
  - `Papers.arxiv_2403_15104.prop_6_1_refuted` and `Papers.arxiv_2403_15104.prop_6_1_refuted_zariskiClosure`.
  - Non-vacuity under all standing hypotheses (`Field`, `IsAlgClosed`, `3 ≤ n`): `Papers.arxiv_2403_15104.zariski_dim_three_algClosed_witness` over `AlgebraicClosure ℚ`.
- **Impact on Theorem 4.2(2) and Corollary 6.3**: Although `main.tex:196` derives Theorem 4.2(2) from Proposition 3.3, Theorem 4.2(2) and compiled Corollary 6.3 themselves are true in all dimensions and are proved unconditionally in `ZariskiDensity.lean` (`Papers.arxiv_2403_15104.thm_4_2_2`, `Papers.arxiv_2403_15104.cor_6_2`, where `cor_6_2` corresponds to compiled Corollary 6.3 after Definition 6.2) via `rigidPoly` and `diagShiftStruct`.

### 3. Refuted Claims in Section 7 (Two-Dimensional Classifications)

#### Uniqueness (`"isomorphic to only one"`) in Theorems 7.1, 7.3, 7.4, 7.5, and 7.6

Several parameter families in Section 7 still have residual scalar or quadratic `GL₂` equivalences between distinct listed parameter tuples, so distinct representatives in the same or listed families are isomorphic:

- **Theorem 7.1 (`main.tex:257–312`, `Char ≠ 2, 3`, `HasTrivDer`)**: `Papers.arxiv_2403_15104.thm_7_1_uniqueness_refuted` exhibits three pairs over `ℚ`: `A₃(0, 1, 0) ≅ A₃(0, 4, 0)` (via `diag(1, 2)`), `A₁₁(2) ≅ A₁₁(4)` (via `[[0, 1], [2, 0]]`, with `2, 4` non-cubes in `ℚ`), and `A₁₂(1) ≅ A₁₂(4)` (via `diag(2, 1)`). Setwise membership equivalence holds (`thm_7_1_iff`).
- **Theorem 7.3 (`main.tex:377–416`, `Char = 3`, `HasTrivDer`)**: `Papers.arxiv_2403_15104.thm_7_3_uniqueness_refuted` exhibits `A₃,₃(0, 1, 0) ≅ A₃,₃(0, 2, 0)` over `𝔽₉ = (ZMod 3)[X]/(X² + 1)` via `diag(1, i)` where `i² = 2`. Setwise membership equivalence holds (`thm_7_3_iff`).
- **Theorem 7.4 (`main.tex:418–458`, `Char ≠ 2, 3`, `HasTrivAut`)**: `Papers.arxiv_2403_15104.thm_7_4_uniqueness_refuted` exhibits `A₁₁(2) ≅ A₁₁(4)` over `ℚ`, where both parameters satisfy `β₁ ≠ 0`, `¬ ∃ t, β₁ - t³ = 0`, and `∀ d, d³ = 1 → d = 1`. Setwise membership equivalence holds (`thm_7_4_iff`).
- **Theorem 7.5 (`main.tex:460–519`, `Char = 2`, `HasTrivAut`)**: `Papers.arxiv_2403_15104.thm_7_5_uniqueness_refuted` exhibits `A₄,₂(0, 0, 1) ≅ A₄,₂(0, 1, 1)` and `A₇,₂(1, 0) ≅ A₇,₂(1, 1)` over `ZMod 2` via `[[1, 0], [1, 1]]`.
- **Theorem 7.6 (`main.tex:527–569`, `Char = 3`, `HasTrivAut`)**: `Papers.arxiv_2403_15104.thm_7_6_uniqueness_refuted` exhibits `A₁₀,₃(X) ≅ A₁₀,₃(X²)` over `RatFunc (ZMod 3)` via `[[0, 1], [X, 0]]`, where both `X` and `X²` are non-cubes and `d³ = 1 → d = 1` in `RatFunc (ZMod 3)`. Setwise membership equivalence holds (`thm_7_6_iff`).

#### Theorem 7.2 (`main.tex:313–369`, `Char = 2`, `HasTrivDer`)

- **Discrepancy**: Soundness fails for several listed representatives (over `ZMod 2`, `A₅,₂(1, 0)`, `A₆,₂(0, 0)`, and `A₂,₂(1, 0, 0)` all satisfy the literal side conditions yet admit nontrivial derivations), and uniqueness fails over `RatFunc (ZMod 2)` via `A₄,₂(0, 0, 0) ≅ A₄,₂(0, X² + X, 0)` (conjugation by `[[1, 0], [X, 1]]`).
- **Refutation (`TwoDimCharTwo.lean`)**: `Papers.arxiv_2403_15104.thm_7_2_refuted`.

#### Theorem 7.5 Completeness over Imperfect Char-2 Fields (`main.tex:460–519`)

- **Discrepancy**: While soundness holds over every char-2 field (`thm_7_5_sound`) and completeness holds over every square-closed char-2 field (`thm_7_5_iff`) and `𝔽₂` (`thm_7_5_iff_f2`), completeness fails over imperfect fields of characteristic `2`. Over `K = RatFunc (ZMod 2)`, `X` is not a square, so `A₁₁,₂(X)` has only trivial automorphisms (`hasTrivAut_mscPaperA11Char2_iff`), yet is omitted from `InThm7_5List` (which only includes `A₁₁,₂(0)` when `𝔽 = 𝔽₂`).
- **Refutation (`TwoDimCharTwo.lean`)**: `Papers.arxiv_2403_15104.thm_7_5_completeness_refuted`.

#### Theorems 7.7, 7.8, 7.9, and Corollary 7.10 (Simple Algebra Classifications)

- **Theorem 7.7 (`main.tex:573–629`, `Char ≠ 2, 3`)**: Over `ℚ`, `A₂(0, 1, 1)` satisfies `α₄ = 1 ≠ 0` so lies in `InThm7_7List`, yet admits a nontrivial two-sided ideal of slope `-1` (`¬ IsSimple`); conversely, `A₃(1/2, -1, 1/2)` satisfies `β₂ = 1 - α₁` and `α₁ = 1/2` so is excluded from `InThm7_7List`, yet is simple over `ℚ` since `y² + (1/2)y + 1 > 0` has no rational root. Refuted by `Papers.arxiv_2403_15104.thm_7_7_refuted` (`TwoDimCharNe.lean`).
- **Theorem 7.8 (`main.tex:631–686`, `Char = 2`)**: Over `ZMod 2`, `A₂,₂(0, 1, 1)` satisfies `α₄ = 1 ≠ 0` and `β₂ = 1 = 1 + α₁ = α₄`, lying in `InThm7_8List` despite having a nontrivial two-sided ideal of slope `1`; conversely, `A₉,₂(1)` is simple over `ZMod 2` yet excluded from `InThm7_8List` since `1 + t³` has root `t = 1` in `ZMod 2`. Refuted by `Papers.arxiv_2403_15104.thm_7_8_refuted` (`TwoDimCharTwo.lean`).
- **Theorem 7.9 (`main.tex:688–748`, `Char = 3`)**: Over `ZMod 3`, `A₁₂,₃` (where `α₂ = α₃ = α₄ = 0`, making `span{e₂}` a nontrivial two-sided ideal), `A₂,₃(0, 1, 1)` (nontrivial ideal of slope `-1`), and `A₇,₃(0, 0)` (missing `α₄ ≠ 0`, nontrivial ideal `span{e₂}`) all belong to `InThm7_9List` yet are not simple. Refuted by `Papers.arxiv_2403_15104.thm_7_9_refuted` (`TwoDimCharThree.lean`).
- **Corollary 7.10 (`main.tex:752–791`, `Char ≠ 2, 3`, `𝒜^*_2`)**: Over `ℚ`, `A₂(0, 1, 1)` belongs to `InCor7_10List` and has trivial derivations and automorphisms yet is not simple; moreover, `A₁₁(2) ≅ A₁₁(4)` are both simple with trivial derivations and automorphisms, refuting uniqueness. Refuted by `Papers.arxiv_2403_15104.cor_7_10_refuted` (`TwoDimCharNe.lean`).

#### Theorem 7.11 Parts 2 and 3 (`main.tex:830–856`, `Char = 2`)

- **Part 2 (`main.tex:830–844`, `𝒜_{2,triv.der} \ 𝒜_{2,triv.aut}`)**: Over `ZMod 2`, `A₅,₂(1, 0)` and `A₆,₂(0, 0)` are listed in `InThm7_11Char2DerDiffAutList` yet fail to have trivial derivations (`Papers.arxiv_2403_15104.thm_7_11_char2_der_diff_aut_refuted`).
- **Part 3 (`main.tex:846–856`, `𝒜_{2,triv.aut} \ 𝒜_{2,triv.der}`)**: Over `ZMod 2`, `A₆,₂(0, 0)` has only trivial automorphisms and nontrivial derivations, yet is excluded from `InThm7_11Char2AutDiffDerList` (note `%$A_{6,2}(\alpha_1, 0)$` is commented out at `main.tex:853`) (`Papers.arxiv_2403_15104.thm_7_11_char2_aut_diff_der_refuted`).

### 4. Minor Source Notation Notes

- `main.tex:245`: Definition 6.2 (`k`-local map) prints `for all k = 1, 2, ..., k` (meaning `i = 1, 2, ..., k`). Because `definition` and `corollary` share the `theorem` counter, the ensuing corollary is compiled Corollary 6.3 (formalized under the identifiers `cor_6_2` and `cor_6_2_zariskiClosure_eq_univ`).
- `main.tex:384`: Missing opening parenthesis in `\mathbf{c}=\alpha_1,\alpha_2,\alpha_4,\beta_1)`.
- `main.tex:679`: `A_{11,2}` omits its argument `(\mathbf{c})` while defining `β₁ = a²` in the same item.
- `main.tex:838`: `A_{4,2}(\beta_1, \beta_2)` omits the first parameter `α₁` present in Theorem 7.2 (`main.tex:329`).
- `main.tex:853`: `%$A_{6,2}(\alpha_1, 0)$` is commented out in the TeX source.
