# Rota-Type Operators on 2-Dimensional Dendriform Algebras (`arXiv:2411.15358`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Imed Basdouri and Bouzid Mosbahi, *"Rota-type operators on 2-dimensional dendriform algebras"* (`arXiv:2411.15358v2`), built on the canonical dendriform algebra and Rota-type operator APIs in [`PaperLib.RingTheory.RotaBaxter.Dendriform`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/RotaBaxter/Dendriform.lean) and [`PaperLib.RingTheory.RotaBaxter.DendriformOperators`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/RotaBaxter/DendriformOperators.lean).

## Formalization Notes

All references below cite `main.tex` (`arXiv:2411.15358v2`). Every statement discrepancy noted below has a corresponding counterexample theorem proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2411_15358/ErrataCounterexamples.lean), and every affected classification theorem or table entry is replaced by an exact necessary-and-sufficient characterization (`iff`) verified under standard Lean axioms.

### 1. Defining Equation (5) and Weight-`0` vs. Weight-`1` Remark (`main.tex:150, 152, 426`)

- **Equation (5) typographical slip (`main.tex:150, 426`)**: Both eq. (5) (`main.tex:150`) and its instantiation on `Dend_2^1` (`main.tex:426`) print `P(u) ≻ P(v) = P(P(u) ≻ v + u ≻ P(v) + λ u ≺ v)` with `u ≺ v` in the final term instead of `u ≻ v`. The formalization uses the standard dendriform Rota–Baxter operator definition (`DendriformAlgebra.IsRotaBaxter` in `PaperLib.RingTheory.RotaBaxter.DendriformOperators`, requiring `u ≻ v` in the second identity).
  - **Counterexample**: `Papers.arxiv_2411_15358.erratum_eq5_literal_prec_fails` verifies that `linOpOfMat (-1) 0 0 (-1)` satisfies `DendriformAlgebra.IsRotaBaxter (dend2_1 ℂ) 1`, yet violates the literal `u ≺ v` form of eq. (5) at `(e₁ ℂ, e₁ ℂ)`. Notice also that even under literal eq. (5), the Table 2 entry for `Dend_2^2(0)` (`main.tex:560-564`) remains false via the first Rota–Baxter identity at `(e₁, e₁)`.
- **Weight-`0` vs. weight-`1` reduction (`main.tex:152`)**: `main.tex:152` states that *"If `P` is a Rota–Baxter operator of weight `0`, it is also a Rota–Baxter operator of weight `1`, so it suffices to consider these two cases."* Rescaling reduces any nonzero weight `λ ≠ 0` to `λ = 1`, whereas a weight-`0` Rota–Baxter operator need not have weight `1`.
  - **Counterexample**: `Papers.arxiv_2411_15358.erratum_line152_rb0_not_rb1` shows that `linOpOfMat 0 1 0 0` is a Rota–Baxter operator of weight `0` on `dend2_1 ℂ`, yet is not a Rota–Baxter operator of weight `1`.

### 2. Theorem 1.1 Exhaustiveness (`main.tex:178-179`)

- Theorem 1.1 (`main.tex:178-291`, citing Rikhsiboev–Rakhimov–Basri 2010) states that every two-dimensional complex dendriform algebra is isomorphic to one of the twelve pairwise non-isomorphic families `Dend_2^1`, `Dend_2^2(α)` (`α ∈ ℂ`), and `Dend_2^3 .. Dend_2^{12}`.
- All twelve families satisfy Loday's axioms (`Algebras.lean`) and are pairwise non-isomorphic over `ℂ` (`Papers.arxiv_2411_15358.theorem_1_1_pairwise_nonisomorphic`). However, the list omits algebras such as the trivial zero dendriform algebra (`u ≺ v = 0`, `u ≻ v = 0`).
  - **Counterexample**: `Papers.arxiv_2411_15358.erratum_thm1_1_not_exhaustive` proves that `Papers.arxiv_2411_15358.zeroDend2` is a `DendriformAlgebra ℂ (Vec2 ℂ)` not isomorphic to `dend2OfFamily f` for any `f : Dend2Family ℂ`. Section 2 only concerns the twelve listed families.

### 3. Theorem 2.2 (`Dend_2^1`, Rota–Baxter Weight `1`, `main.tex:373-380, 409-437`)

- Theorem 2.2 (`main.tex:373-380`) states that `P = 0` is the unique Rota–Baxter operator of weight `1` on `Dend_2^1`. In its proof (`main.tex:411-416`), `P(P(e₁) ≺ e₁ + e₁ ≺ P(e₁) + e₁ ≺ e₁)` is evaluated as `P((a₁₁ + 1)e₁)` rather than `P((2a₁₁ + 1)e₁)`.
- In fact, `linOpOfMat a₁₁ 0 0 a₂₂` with `a₁₁, a₂₂ ∈ {0, -1}` gives all four solutions (including `-id = linOpOfMat (-1) 0 0 (-1)`).
  - **Counterexample**: `Papers.arxiv_2411_15358.erratum_thm2_2_nonzero_rbOne`.
  - **Formalized statement**: `Papers.arxiv_2411_15358.theorem_2_2_rotaBaxter_weight_one` (over any commutative integral domain `K`).

### 4. Table 1 (Rota–Baxter Operators of Weight `0`, `main.tex:455-553`)

The entry for `Dend_2^2(α)` (`main.tex:460-470`) is exact. All remaining ten entries (`main.tex:472-551`) contain statement discrepancies, countered in [`ErrataCounterexamples.lean`](Papers/arxiv_2411_15358/ErrataCounterexamples.lean) and repaired exactly in [`RotaBaxterWeightZero.lean`](Papers/arxiv_2411_15358/RotaBaxterWeightZero.lean):

- `Dend_2^3` (`main.tex:472-476`): Lists `linOpOfMat 0 a₁₂ 0 0` with an inapplicable restriction `a₂₂ ≠ 0` (witnessed with `a₂₂ = 0` by `linOpOfMat 0 1 0 0`) and omits the family `linOpOfMat (-a₂₂) a₁₂ a₂₁ a₂₂` (`a₂₁ ≠ 0`, `a₂₁ * a₁₂ = -a₂₂²`). Witness: `erratum_table1_dend2_3_extra`; exact: `rotaBaxterZero_dend2_3`.
- `Dend_2^4` (`main.tex:478-487`): `linOpOfMat a₁₁ 0 0 0` (`a₁₁ ≠ 0`) fails `e₁ ≻ e₁ = e₁`, and `a₁₂ ≠ 0` omits `0`. Witness: `erratum_table1_dend2_4_spurious`; exact: `rotaBaxterZero_dend2_4` (`linOpOfMat 0 a₁₂ 0 0`).
- `Dend_2^5` (`main.tex:489-493`): `linOpOfMat a₁₁ a₁₂ 0 0` fails when `a₁₁ ≠ 0`, and the `a₂₁ ≠ 0` family (`a₂₁ * a₁₂ = -a₂₂²`, `a₁₁ = -a₂₂`) is omitted. Witness: `erratum_table1_dend2_5_spurious_and_extra`; exact: `rotaBaxterZero_dend2_5`.
- `Dend_2^6 .. Dend_2^{10}` (`main.tex:495-528`): Every listed nonzero operator fails; only `P = 0` is a weight-`0` Rota–Baxter operator on each of these five algebras. Witnesses: `erratum_table1_dend2_6_spurious .. erratum_table1_dend2_10_spurious`; exact: `rotaBaxterZero_dend2_6 .. rotaBaxterZero_dend2_10`.
- `Dend_2^{11}` (`main.tex:530-539`) and `Dend_2^{12}` (`main.tex:541-550`): Both include spurious nonzero families (`linOpOfMat a₁₁ 0 0 0` on `Dend_2^{11}`, `linOpOfMat 0 0 a₂₁ 0` on `Dend_2^{12}`) and restrict `a₁₂ ≠ 0`; the exact set on both is `linOpOfMat 0 a₁₂ 0 0` for all `a₁₂ : ℂ`. Witnesses: `erratum_table1_dend2_11_spurious`, `erratum_table1_dend2_12_spurious`; exact: `rotaBaxterZero_dend2_11`, `rotaBaxterZero_dend2_12`.

### 5. Table 2 (Rota–Baxter Operators of Weight `1`, `main.tex:555-627`)

- `Dend_2^2(α)` (`main.tex:560-564`): Lists `linOpOfMat 0 (-a₂₂) 0 a₂₂` (`a₂₂ ≠ 0`), which fails at `u = v = e₁`, and omits the actual solutions `a₁₁² = (2a₁₁ + 1)a₂₂, a₂₁ = 0`. Witness: `erratum_table2_dend2_2`; exact: `rotaBaxterOne_dend2_2`.
- `Dend_2^3` (`main.tex:566-570`) and `Dend_2^5` (`main.tex:578-582`): List `linOpOfMat (-a₂₁) (-a₂₁) a₂₁ a₂₁` (`a₂₁ ≠ 0`), which fails (`-a₂₁² ≠ -a₂₁(a₂₁+1)`), while omitting the four diagonal/triangular branches and the true `a₂₁ ≠ 0` family (`a₂₁ * a₁₂ = -a₂₂(a₂₂ + 1)`, `a₁₁ = -a₂₂ - 1`). Witnesses: `erratum_table2_dend2_3`, `erratum_table2_dend2_5`; exact: `rotaBaxterOne_dend2_3`, `rotaBaxterOne_dend2_5`.
- `Dend_2^4`, `Dend_2^6 .. Dend_2^{12}` (`main.tex:572-625`): Claim only `P = 0`, whereas `-id = linOpOfMat (-1) 0 0 (-1)` is a nonzero weight-`1` Rota–Baxter operator on all eight algebras (`erratum_table2_neg_id_nonzero`). Specifically, `Dend_2^4, Dend_2^6, Dend_2^{11}, Dend_2^{12}` admit all four diagonal matrices `linOpOfMat a₁₁ 0 0 a₂₂` with `a₁₁, a₂₂ ∈ {0, -1}`; `Dend_2^7, Dend_2^9` admit those four diagonal matrices plus four extra non-diagonal matrices; and `Dend_2^8, Dend_2^{10}` admit only `0` and `-id` among diagonal matrices (`linOpOfMat (-1) 0 0 0` and `linOpOfMat 0 0 0 (-1)` fail, witnessed by `erratum_table2_dend2_8_10_diag_fail`), together with four upper-triangular matrices (six solutions in total). Exact: `rotaBaxterOne_dend2_4`, `rotaBaxterOne_dend2_6 .. rotaBaxterOne_dend2_12`.

### 6. Theorem 2.3 and Table 3 (Reynolds Operators, `main.tex:630-653, 664, 738-983`)

- **Convention slip in proof (`main.tex:664`)**: `main.tex:294-307` and `main.tex:632-652` use row convention `P(e₁) = a₁₁ e₁ + a₁₂ e₂`, `P(e₂) = a₂₁ e₁ + a₂₂ e₂`, whereas `main.tex:664` transposes `a₁₂` and `a₂₁` in prose.
- **Theorem 2.3 (`main.tex:630-653`)**: Overclaims `P₂ = linOpOfMat a₁₁ 0 0 0` and `P₃ = linOpOfMat a₂₂ 0 0 a₂₂` for arbitrary scalars (for instance `linOpOfMat 2 0 0 0` and `linOpOfMat 2 0 0 2` fail), while omitting `linOpOfMat 1 0 0 a₂₂` for general `a₂₂`.
  - **Counterexample**: `erratum_thm2_3_reynolds_dend2_1`.
  - **Formalized statement**: `theorem_2_3_reynolds` (`linOpOfMat 0 a₁₂ 0 0` or `linOpOfMat 1 0 0 a₂₂`).
- **Table 3 (`main.tex:738-983`)**: Lists spurious arbitrary-diagonal and scalar families on `Dend_2^3 .. Dend_2^{12}` (`linOpOfMat 2 0 0 0`, `linOpOfMat 2 0 0 2`, or `linOpOfMat 2 2 0 0` fail). Specifically, both diagonal entries `a₁₁, a₂₂` are forced into `{0, 1}` on `Dend_2^6 .. Dend_2^{10}`, whereas on `Dend_2^4, Dend_2^{11}, Dend_2^{12}` only `a₁₁ ∈ {0, 1}` is forced and `linOpOfMat 1 0 0 a₂₂` holds for every `a₂₂ : ℂ` (missed by Table 3 whenever `a₂₂ ∉ {0, 1}`, e.g. `linOpOfMat 1 0 0 2`). In addition, Table 3 omits the `a₁₁² = (2a₁₁ - a₁₁²)a₂₂` constraint on `Dend_2^2(α)` while admitting invalid `P₂` with `a₂₂ ∉ {0, 1}`, and misses both `linOpOfMat 1 a₁₂ 0 a₂₂` and the `a₂₁ ≠ 0` (`a₂₁ * a₁₂ = -a₂₂²`, `a₁₁ = -a₂₂`) solutions on `Dend_2^3` and `Dend_2^5`.
  - **Counterexample**: `erratum_table3_reynolds_spurious`.
  - **Amended theorems**: `reynolds_dend2_2 .. reynolds_dend2_12` in [`ReynoldsOperators.lean`](Papers/arxiv_2411_15358/ReynoldsOperators.lean).

### 7. Theorem 2.4 Proof and Table 4 (Nijenhuis Operators, `main.tex:1039-1066, 1072-1256`)

- **Theorem 2.4 (`main.tex:987-1009`)**: The theorem statement is exact (`theorem_2_4_nijenhuis`), while the proof (`main.tex:1039-1045`) writes `P(e₁) ≺ P(e₁) = P(e₁)` without deriving the diagonal/upper-triangular cases in full.
- **Table 4 (`main.tex:1072-1256`)**: All listed matrix families match the exact classifications (`nijenhuis_dend2_2 .. nijenhuis_dend2_12`), with two presentation discrepancies:
  - For `Dend_2^4, Dend_2^7, Dend_2^9, Dend_2^{11}, Dend_2^{12}`, the Restrictions column states `a₁₂ ≠ 0`, which contradicts the zero off-diagonal entry in the accompanying diagonal and `P₃` families (`linOpOfMat 1 0 0 0` is a Nijenhuis operator on `Dend_2^7` and `Dend_2^9`; witness: `erratum_table4_nijenhuis_a12_zero`).
  - Both matrices in `Dend_2^7` (`main.tex:1143, 1151`) and `Dend_2^{11}` (`main.tex:1219, 1227`) are labeled `P₂`.

### 8. Theorem 2.5 Proof and Table 5 (Averaging Operators, `main.tex:1290-1614`)

- **Theorem 2.5 (`main.tex:1259-1287`)**: The theorem statement is exact (`theorem_2_5_averaging`), though the proof (`main.tex:1290-1393`) checks only the pair `(e₁, e₂)` on the three proposed families (rather than proving necessity) and contains arithmetic slips at `main.tex:1322, 1326, 1370, 1378`.
- **Table 5 (`main.tex:1398-1614`)**: The entry for `Dend_2^6` is exact; `Dend_2^2(α), Dend_2^3, Dend_2^5, Dend_2^7, Dend_2^{11}` have overly narrow Restrictions (`a₂₂ ≠ 0` or `a₁₂ ≠ 0`, e.g. `linOpOfMat 0 1 0 0` is averaging on `Dend_2^2(0)`); and `Dend_2^4, Dend_2^8, Dend_2^9, Dend_2^{10}, Dend_2^{12}` list spurious matrix entries (`linOpOfMat a₁₁ 0 0 a₂₂` on `Dend_2^4, Dend_2^9`, `linOpOfMat 0 a₁₂ 0 a₂₂` on `Dend_2^4`, `a₂₂` in row 2 of `P₁` on `Dend_2^8, Dend_2^9`, `linOpOfMat 0 0 0 a₂₂` on `Dend_2^{10}`, and both matrices on `Dend_2^{12}`).
  - **Counterexample**: `erratum_table5_averaging_spurious`.
  - **Amended theorems**: `averaging_dend2_2 .. averaging_dend2_12` in [`AveragingOperators.lean`](Papers/arxiv_2411_15358/AveragingOperators.lean).

## Source & Attribution

- **Title**: *Rota-type operators on 2-dimensional dendriform algebras*
- **Author(s)**: Imed Basdouri, Bouzid Mosbahi
- **Copyright**: Copyright © 2025 Imed Basdouri, Bouzid Mosbahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15358 (`arXiv:2411.15358v2`, initial submission November 2024, revised April 2025); arXiv math.RA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems. All paper declarations reside inside `namespace Papers.arxiv_2411_15358`.

- **Dendriform algebra classification (`Theorem 1.1`)**: All twelve explicit two-dimensional families `Dend_2^1`, `Dend_2^2(α)` (`α ∈ ℂ`), and `Dend_2^3 .. Dend_2^{12}` are constructed as `DendriformAlgebra` instances on `Vec2 K = Fin 2 → K` (`Algebras.lean`), with Loday's three dendriform axioms proved over any commutative ring `K` and pairwise non-isomorphism over `ℂ` (`theorem_1_1_pairwise_nonisomorphic`). The exhaustiveness claim of Theorem 1.1 omits trivial algebras such as `zeroDend2`, documented by an explicit counterexample (`erratum_thm1_1_not_exhaustive`).
- **Operators on `Dend_2^1` (`Theorems 2.1–2.5`)**: Complete `iff` characterizations over any commutative integral domain `K` and over `ℂ` for weight-`0` Rota–Baxter, weight-`1` Rota–Baxter, Reynolds, Nijenhuis, and averaging operators (`Dend1Operators.lean`), supplying exact sharp characterizations where Theorems 2.2 and 2.3 in the preprint omit solutions or admit non-solutions.
- **Operators on `Dend_2^2(α) .. Dend_2^{12}` (`Tables 1–5`)**: Exact `iff` characterizations over `ℂ` for all eleven remaining algebra families across all five operator types (55 classification theorems in total across `RotaBaxterWeightZero.lean`, `RotaBaxterWeightOne.lean`, `ReynoldsOperators.lean`, `NijenhuisOperators.lean`, and `AveragingOperators.lean`), providing adjusted formulations wherever Tables 1–5 list spurious matrices, over-restrict parameters, or omit solution families.
- **Source discrepancies & counterexamples**: Explicit counterexamples on canonical `DendriformAlgebra ℂ (Vec2 ℂ)` carriers for each statement discrepancy in `main.tex` are proved in `ErrataCounterexamples.lean` and cataloged in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| [`Papers/arxiv_2411_15358.lean`](Papers/arxiv_2411_15358/) | Public umbrella module re-exporting all submodules |
| [`Algebras.lean`](Papers/arxiv_2411_15358/Algebras.lean) | `Vec2 K`, `stdBasis2`, row-convention `linOpOfMat`, `dend2_1 .. dend2_12`, `theorem_1_1_pairwise_nonisomorphic` |
| [`Dend1Operators.lean`](Papers/arxiv_2411_15358/Dend1Operators.lean) | Exact `Dend_2^1` classifications (`theorem_2_1_* .. theorem_2_5_*`) over integral domains `K` and `ℂ` |
| [`RotaBaxterWeightZero.lean`](Papers/arxiv_2411_15358/RotaBaxterWeightZero.lean) | Exact weight-`0` Rota–Baxter classifications `rotaBaxterZero_dend2_2 .. rotaBaxterZero_dend2_12` |
| [`RotaBaxterWeightOne.lean`](Papers/arxiv_2411_15358/RotaBaxterWeightOne.lean) | Exact weight-`1` Rota–Baxter classifications `rotaBaxterOne_dend2_2 .. rotaBaxterOne_dend2_12` |
| [`ReynoldsOperators.lean`](Papers/arxiv_2411_15358/ReynoldsOperators.lean) | Exact Reynolds operator classifications `reynolds_dend2_2 .. reynolds_dend2_12` |
| [`NijenhuisOperators.lean`](Papers/arxiv_2411_15358/NijenhuisOperators.lean) | Exact Nijenhuis operator classifications `nijenhuis_dend2_2 .. nijenhuis_dend2_12` |
| [`AveragingOperators.lean`](Papers/arxiv_2411_15358/AveragingOperators.lean) | Exact averaging operator classifications `averaging_dend2_2 .. averaging_dend2_12` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2411_15358/ErrataCounterexamples.lean) | Explicit counterexamples for source statement discrepancies |
