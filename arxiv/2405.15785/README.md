# Cosymplectic Jacobi-Jordan Algebras (`arXiv:2405.15785v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of S. El bourkadi and M. W. Mansouri, *Cosymplectic Jacobi-Jordan
Algebras* (`arXiv:2405.15785v1`), compiled from `main.tex`.

## Source & Attribution

- **Title**: *Cosymplectic Jacobi-Jordan Algebras*
- **Author(s)**: S. El bourkadi, M. W. Mansouri
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2405.15785v1 (`arXiv:2405.15785v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness & Discrepancies**: All definitions, lemmas, propositions, theorems, corollaries,
  and examples in `main.tex` are formalized faithfully on shared
  `Mathlib`, `TauCeti`, and `PaperLib` carriers. Minor statement discrepancies, characteristic
  restrictions, and index/sign typos in the preprint are repaired with sharp statements and explicit
  counterexamples recorded in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2405_15785.lean`](Papers/arxiv_2405_15785/): top-level umbrella re-exporting all
  paper modules.
- [`Defs.lean`](Papers/arxiv_2405_15785/Defs.lean): anti-associative and admissible Jacobi–Jordan algebras (`Symmetrized`),
  derivations and antiderivations, central extensions (`CentralExt`), double extensions (`DoubleExt`),
  almost cosymplectic and cosymplectic structures, the flat isomorphism `Ψ`, the Reeb vector `ξ`,
  and `CosymplecticEquiv`.
- [`Cosymplectic.lean`](Papers/arxiv_2405_15785/Cosymplectic.lean): `Example 1` literal form disproof, characteristic-free
  divided-power characterizations and `ZMod 5` counterexamples, `Remark 4`, `Lemmas 3.1–3.2`,
  `Propositions 3.1–3.3`, and `Theorem 3.1` (`CosymplecticExtension`).
- [`DoubleExtension.lean`](Papers/arxiv_2405_15785/DoubleExtension.lean): Section 4 systems Eq. (16) and Eq. (17),
  repaired `Theorems 4.1–4.3` with counterexamples (`1`-dimensional and `5`-dimensional `J_{5,1}`
  witnesses), and the odd-dimensional (`2n + 3 ≥ 5`) family with `n = 1` literal-table disproof.
- [`FiveDimDefs.lean`](Papers/arxiv_2405_15785/FiveDimDefs.lean): concrete `5`-dimensional models `J51`, `J52`, `J53`,
  `J50`, annihilator-dimension non-isomorphisms, corrected `J50 ≃ J52` vs. literal `Φ` disproof,
  cosymplectic non-isomorphism `J50 ≄ J52`, `H4` admissible endomorphisms, and `K⁴` `D² = 0` normal
  forms.
- [`Classification5D.lean`](Papers/arxiv_2405_15785/Classification5D.lean): `Example 1` `TrivialH4` non-uniqueness witness,
  model-extension identifications, literal `T₁`/`T₂` scaling lemmas, `ℚ` cube-root obstruction
  counterexample, and `Theorem 5.1` (`classification_5d_jacobiJordan`,
  `classification_5d_cosymplectic_general`, `classification_5d_cosymplectic_of_hasCubeRoot`,
  `classification_5d_cosymplectic_real`) plus `Remark 7`.

Supporting reusable foundations in `PaperLib.Algebra.NonAssociative.JacobiJordan.*`:
- `Symplectic`: Engel's theorem for Jacobi–Jordan representations, `IsSymplectic`, `SymplecticEquiv`,
  and `symplecticProduct`.
- `SymplecticClassification`: `IsAdmissiblePair`, `SymplecticDoubleExt`, and Baklouti–Benayadi's
  symplectic double-extension decomposition theorem.
- `LowDimSymplectic`: `2`-dimensional abelianity, `H4`, and the non-abelian `4`-dimensional
  symplectic classification.

## Source Correspondence

| Preprint Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2405_15785` | Notes |
| :--- | :--- | :--- |
| Definition 2.1 (`103–111`) | `antiAssociator`, `IsAntiAssociative` | `Defs.lean` |
| Definition 2.2 (`112–117`) | `Symmetrized`, `IsAdmissibleJJ`, `IsAntiAssociative.isAdmissibleJJ` | `Defs.lean` |
| Lemma 2.1 (`119–125`) | `isAdmissibleJJ_iff_cyclic_antiAssociator` | `Defs.lean` |
| Definition 2.3 & Corollary 2.1 (`126–140`) | `IsRightSkewSymmetric`, `IsLeftSkewSymmetric`, `*.isAdmissibleJJ` | `Defs.lean` |
| Definition 2.4 & Remark 1 (`141–152`) | `IsDerivation`, `mulLeft_eq_mulRight`, `mulLeft_isAntiderivation` | `Defs.lean` |
| Central Extension (`157–165`) | `IsCentralCocycle`, `CentralExt`, `CentralExt.isJacobiJordan_iff` | `Defs.lean` |
| Prop 2.1 & Rmk 2 (`174–198`) | `DoubleExt.isJacobiJordan_iff_antideriv`, `DoubleExt.isJacobiJordan_iff` | [Formalization Notes](#formalization-notes) §1 |
| Symplectic JJ & Rmk 3 (`203–228`) | `JacobiJordan.IsSymplectic`, `isNondegenerate_iff_dividedPow_ne_zero`, `exists_symplectic_wedgePow_eq_zero_zmod5` | [Formalization Notes](#formalization-notes) §2 |
| Example 1 (`229–235`) | `H4.isSymplectic_symplecticForm`, `exists_symplecticEquiv_H4_of_finrank_eq_four`, `not_isSymplectic_h4LiteralForm`, `example1_trivialH4_witness` | [Formalization Notes](#formalization-notes) §3 |
| Def 3.1 (`242–252`) | `IsAlmostCosymplectic`, `IsCosymplectic`, `isAlmostCosymplectic_iff_dividedPow`, `exists_cosymplectic_not_almostCosymplecticLiteral_zmod5` | [Formalization Notes](#formalization-notes) §2 |
| `Ψ` & Reeb vector `ξ` (`253–263`) | `cosymplecticFlatPsi`, `bijective_cosymplecticFlatPsi`, `reebVector`, `exists_reebVector` | `Defs.lean` |
| Remark 4 (`264–275, 288`) | `IsCosymplectic.omega_mul_reeb`, `reebVector_mul_self`, `reebVector_mul_mul`, `IsAlmostCosymplectic.odd_finrank` | `Cosymplectic.lean` |
| Lemma 3.1 (`276–285`) | `kerAlphaIdeal`, `KerAlpha.isSymplectic_omegaKer` | `Cosymplectic.lean` |
| Lemma 3.2 (`289–305`) | `KerAlpha.reebEnd_isAntiderivation_symplecticProduct` | `Cosymplectic.lean` |
| Prop 3.1 & Rmk 5 (`307–392`) | `cosymplecticProduct`, `cosymplecticProduct_ker_apply`, `cosymplecticProduct_reeb_right`, `cosymplecticProduct_reeb_left`, `CosymplecticSkew.isRightSkewSymmetric`, `isAdmissibleJJ` | `Cosymplectic.lean` |
| Theorem 3.1 (`394–420`) | `CosymplecticExtension.isJacobiJordan_iff`, `isCosymplectic_extAlpha_extOmega`, `equivCosymplecticExtension`, `kerAlphaEquivOfExtension` | `Cosymplectic.lean` |
| Def 3.2 & Rmk 6 (`421–430`) | `CosymplecticEquiv`, `CosymplecticEquiv.map_reeb` | `Defs.lean`, `Cosymplectic.lean` |
| Prop 3.2 (`432–443`) | `cosymplecticEquiv_iff_symplecticEquiv` | `Cosymplectic.lean` |
| Prop 3.3 (`445–465`) | `directSumOmega`, `isCosymplectic_iff_isSymplectic_centralExtZero` | `Cosymplectic.lean` |
| Eqs. (16)–(17) (`475–496`) | `DoubleExt.alpha_mul_eq_zero_iff`, `DoubleExt.omega_cyclic_iff`, `doubleExt_c2_third_equation_false` | [Formalization Notes](#formalization-notes) §4 |
| Theorem 4.1 (`503–524`) | `DoubleExt.isCosymplectic_case1`, `theorem41_counterexample_without_alpha_a` | [Formalization Notes](#formalization-notes) §4 |
| Theorem 4.2 (`538–562`) | `DoubleExt.isCosymplectic_case2`, `theorem42_counterexample_without_alpha_a` | [Formalization Notes](#formalization-notes) §5 |
| Theorem 4.3 (`566–597`) | `exists_cosymplecticDoubleExt_of_three_le_finrank`, `not_exists_doubleExt_finrank_eq_one`, `exists_cosymplectic_omega_phi_reeb_apply_ne_zero` | [Formalization Notes](#formalization-notes) §6 |
| Odd-dim examples (`601–638`) | `oddDimExample_isCosymplectic`, `oddDimExample_mul_table`, `not_isJacobiJordan_literalOddDimN1` | [Formalization Notes](#formalization-notes) §7 |
| Theorem 5.1 & `Φ` (`641–744`) | `classification_5d_jacobiJordan`, `classification_5d_cosymplectic_general`, `classification_5d_cosymplectic_of_hasCubeRoot`, `classification_5d_cosymplectic_real`, `pairwise_not_nonempty_cosymplecticEquiv`, `ratCounterexample_not_cosymplecticEquiv_models`, `j50EquivJ52`, `not_isMulHom_literalPhi_J50_J52`, `not_nonempty_cosymplecticEquiv_J50_J52` | [Formalization Notes](#formalization-notes) §8 |
| Remark 7 (`746–757`) | `j53EquivCentralExtZeroH4` | `Classification5D.lean` |

## Formalization Notes

Notes comparing the Lean 4 formalization in `Papers.arxiv_2405_15785` against the compiled
preprint `main.tex` (`arXiv:2405.15785v1`, by S. El bourkadi and M. W. Mansouri). Every literal
discrepancy below is paired with a formal counterexample/witness and a sharp repaired theorem proved
under standard Lean axioms.

### 1. Double-Extension Ambient Algebra Notation (`Proposition 2.1`, `main.tex:167-181`)

In `main.tex:167`, `D` is introduced as a linear map `J_{(θ, e)} → J_{(θ, e)}`, while
`main.tex:177` writes `D ∈ Ader(J)` and `D^2 = -1/2 L_a`. Since `D(x) = φ(x) + λ(x) e` takes values
in `J_{(θ, e)}` rather than `J`, the antiderivation and square conditions hold for the endomorphism
`D` of the central extension `J_{(θ, e)}` (with `D(e) = 0`), which by `Remark 2(2)`
(`main.tex:186-196`) is equivalent to `(φ, a)` being an admissible pair of `J` together with the
unnumbered system in Remark 2(2). Both formulations are proved equivalent in
`DoubleExt.isJacobiJordan_iff_antideriv` and `DoubleExt.isJacobiJordan_iff` (`Defs.lean`).

### 2. Exterior Powers vs. Divided Powers in Prime Characteristic (`main.tex:209-212, 242`)

`Remark 3` (`main.tex:209-212`) states that nondegeneracy of an alternating `2`-form `ω` on a
`2n`-dimensional space is equivalent to `ω^n ≠ 0`, and `Definition 3.1` (`main.tex:242`) defines
almost cosymplecticity by `α ∧ ω^n ≠ 0`. Because `ω^n = n! γ_n(ω)` vanishes identically whenever
`char K = p ≤ n` (with `p ≠ 2, 3`), literal exterior powers vanish on nondegenerate symplectic and
cosymplectic structures in dimension `≥ 2p` over finite fields:

- `Papers.arxiv_2405_15785.exists_symplectic_wedgePow_eq_zero_zmod5` (`Cosymplectic.lean`):
  constructs a `10`-dimensional symplectic Jacobi–Jordan algebra over `ZMod 5` with `γ_5(ω) ≠ 0`
  and `ω^5 = 0`.
- `Papers.arxiv_2405_15785.exists_cosymplectic_not_almostCosymplecticLiteral_zmod5`
  (`Cosymplectic.lean`): constructs an `11`-dimensional cosymplectic Jacobi–Jordan algebra over
  `ZMod 5` satisfying `IsAlmostCosymplecticDivided α ω` while failing `IsAlmostCosymplecticLiteral α ω`.

The divided-power equivalences `isNondegenerate_iff_dividedPow_ne_zero` and
`isAlmostCosymplectic_iff_dividedPow` hold in every characteristic, while the literal exterior-power
criteria hold whenever `(n! : K) ≠ 0` (`isNondegenerate_iff_wedgePow_ne_zero_of_factorial_ne_zero`,
`isAlmostCosymplectic_iff_literal_of_factorial_ne_zero` in `Cosymplectic.lean`).

### 3. Four-Dimensional Symplectic Example `H_4` (`Example 1`, `main.tex:229-235`)

1. **Symplectic form coefficients (`main.tex:234`)**: `Example 1` prints `ω = e^{12} + 2 e^{23}`
   on `H_4` (while Section 5 at `main.tex:649` uses `e^{14} + 2 e^{23}`). Over every field `K`,
   `h4LiteralForm K = e^{12} + 2 e^{23}` is degenerate (`e_4` lies in its radical) and has cyclic
   cocycle sum `2 ≠ 0` on `(e_1, e_1, e_3)`:
   - `Papers.arxiv_2405_15785.not_isSymplectic_h4LiteralForm`,
     `Papers.arxiv_2405_15785.h4LiteralForm_cyclic_witness` (`Cosymplectic.lean`).
   The repaired form `JacobiJordan.H4.symplecticForm K = e^{14} + 2 e^{23}` is proved symplectic
   whenever `char K ≠ 2` in `JacobiJordan.H4.isSymplectic_symplecticForm`.
2. **Non-triviality hypothesis (`main.tex:234-235`)**: `Example 1` states that any
   `4`-dimensional symplectic Jacobi–Jordan algebra is isomorphic to `(H_4, ω)` without assuming
   non-abelianity. Over every field `K`, the `4`-dimensional abelian symplectic Jacobi–Jordan algebra
   `(TrivialH4 K, TrivialH4.stdOmega4 K)` is not symplectically isomorphic to `H_4 K`:
   - `Papers.arxiv_2405_15785.not_nonempty_symplecticEquiv_trivialH4_H4`,
     `Papers.arxiv_2405_15785.example1_trivialH4_witness` (`Classification5D.lean`).
   With explicit non-abelianity (`∃ x y, x * y ≠ 0`) and `char K ≠ 2, 3`, `4`-dimensional uniqueness
   is proved in `JacobiJordan.exists_symplecticEquiv_H4_of_finrank_eq_four`.

### 4. Eq. (17) and `Theorem 4.1` (`main.tex:484-524`)

1. **Superfluous condition `ω(φ(x), a) = 0` (`main.tex:490, 511`)**: Eq. (17) includes
   `ω(φ(x), a) = 0` as a consequence of Eq. (6) for `ω̃`, and `Theorem 4.1` lists
   `ω(φ(x), a) = 0` as a hypothesis. In fact, `DoubleExt.omega_cyclic_iff` (`DoubleExtension.lean`)
   proves that `ω̃` satisfies Eq. (6) if and only if `θ = omegaPhi ω φ` and
   `2 λ = ω(a, ·)`, without requiring `ω(φ(x), a) = 0`. A concrete `5`-dimensional cosymplectic
   double extension violating `ω(φ(x), a) = 0` is given in
   `Papers.arxiv_2405_15785.doubleExt_c2_third_equation_false` (`DoubleExtension.lean`).
2. **Omitted hypothesis `α(a) = 0` (`main.tex:511`)**: `Theorem 4.1` omits `α(a) = 0` (from
   Eq. (16), `main.tex:480`), without which `α̃(d • d) = α(a) ≠ 0`. Counterexample and repair in
   `DoubleExtension.lean`:
   - `Papers.arxiv_2405_15785.theorem41_counterexample_without_alpha_a` (`1`-dimensional
     counterexample over any field `K`),
   - `Papers.arxiv_2405_15785.DoubleExt.isCosymplectic_case1` (repaired theorem with `α(a) = 0`
     and without `ω(φ(x), a) = 0`).
   (Also `main.tex:510` prints `t ∈ ℝ` instead of `t ∈ K` and writes `α̃|_J` for `α̃` on `J̃`.)

### 5. `Theorem 4.2` (`main.tex:538-550`)

Although `α(a) = 0` is stated at `main.tex:532`, it is omitted from the statement of `Theorem 4.2`
(`main.tex:548-549`). Without `α(a) = 0`, `α̃(d • d) = α(a) ≠ 0` violates `α̃(x • y) = 0` for
every `t : K`:
- `Papers.arxiv_2405_15785.theorem42_counterexample_without_alpha_a` (`DoubleExtension.lean`),
- `Papers.arxiv_2405_15785.DoubleExt.isCosymplectic_case2` (`DoubleExtension.lean`, repaired
  statement with `α(a) = 0`).

### 6. `Theorem 4.3` (`main.tex:566-597`)

1. **Dimension `1` counterexample (`main.tex:567`)**: `Theorem 4.3` assumes only `J̃ ≠ {0}`, which
   fails when `dim_K J̃ = 1`, since any double extension `⟨d⟩ ⊕ J ⊕ ⟨e⟩` has dimension
   `dim_K J + 2 ≥ 2`:
   - `Papers.arxiv_2405_15785.not_exists_doubleExt_finrank_eq_one` (`DoubleExtension.lean`).
2. **Proof claim `ω̃_J(φ(ξ), a) = 0` (`main.tex:596`)**: the proof invokes `Theorem 4.1` and
   claims `∮ ω(ξ • d, a) = 0` implies `ω̃_J(φ(ξ), a) = 0`. In fact, the cyclic terms cancel
   (`ω(φ(ξ), a) - ω(φ(ξ), a) = 0`), and on `J_{5,1}` over any field of characteristic `≠ 2`, every
   double-extension decomposition `(e, d)` gives `ω(φ(ξ), a) ≠ 0`:
   - `Papers.arxiv_2405_15785.exists_cosymplectic_omega_phi_reeb_apply_ne_zero`
     (`DoubleExtension.lean`).
3. **Repaired decomposition**: under `3 ≤ finrank K Jtilde` and `char K ≠ 2, 3`, every cosymplectic
   Jacobi–Jordan algebra is cosymplectically isomorphic to a Case-1 double extension without
   `ω(φ(x), a) = 0`:
   - `Papers.arxiv_2405_15785.exists_cosymplecticDoubleExt_of_three_le_finrank`
     (`DoubleExtension.lean`).

### 7. Odd-Dimensional Example Family (`main.tex:601-638`)

1. **Dimension range**: for `n = 0` (`dim = 3`), `φ` and `a` vanish identically, so nontrivial
   examples arise for `n ≥ 1` (`dim = 2n + 3 ≥ 5`).
2. **Index and sign discrepancies (`main.tex:617, 623, 629-635`)**: for `n + 1 ≤ i ≤ 2n`, the
   form `ω = ∑_{k=1}^n e^k ∧ e^{k+n}` pairs `e_i` with `e_{i-n}`, giving `λ(e_i) = (1/2) a_{i-n}`
   (printed `a_i`), `θ(e_{2n+1}, e_i) = φ_{i-n}` (printed `φ_i`),
   `e_{2n+1} · e_i = +φ_{i-n} e_{2n+2}` (printed `-φ_i e_{2n+2}`), and
   `e_{2n+3} · e_i = (1/2) a_{i-n} e_{2n+2}` (printed `(1/2) a_i e_{2n+2}`); moreover the product
   `e_{2n+3} · e_{2n+1} = ∑_{i=1}^{2n} φ_i e_i` was omitted. For `n = 1` with `φ = (1, 1)` and
   `a = (1, 1)`, the literally printed product table fails both the Jacobi–Jordan identity and the
   cyclic cocycle identity (for both `e^{12} + e^{45}` and `e^{12} + e^{54}`):
   - `Papers.arxiv_2405_15785.not_isJacobiJordan_literalOddDimN1` (`DoubleExtension.lean`),
   - `Papers.arxiv_2405_15785.oddDimExample_mul_table` (`DoubleExtension.lean`, repaired table).

### 8. Five-Dimensional Classification (`Theorem 5.1`, `main.tex:641-744`)

1. **Omission of `(J_{5,0}, e^5, e^{14} + e^{23})` and literal `Φ` (`main.tex:641-650, 742-743`)**:
   `Theorem 5.1` lists `J_{5,1}, J_{5,2}, J_{5,3}` with `α = e^5, ω = e^{14} + 2 e^{23}`. Its proof
   also obtains `(J_{5,0}, e^5, e^{14} + e^{23})` and states that `(J_{5,0}, ω_0, α_0)` and
   `(J_{5,2}, ω, α)` are cosymplectically isomorphic via `Φ` (`main.tex:743`). In fact:
   - Literal `Φ` fails multiplicativity whenever `char K ≠ 2`:
     `Papers.arxiv_2405_15785.not_isMulHom_literalPhi_J50_J52` (`FiveDimDefs.lean`).
   - A corrected Jacobi–Jordan isomorphism `J_{5,0} ≃ J_{5,2}` exists when `char K ≠ 2`:
     `Papers.arxiv_2405_15785.j50EquivJ52` (`FiveDimDefs.lean`).
   - However, `(J_{5,0}, α_0, ω_0)` and `(J_{5,2}, α, ω)` are **not** cosymplectically isomorphic
     over any field `K`: `Papers.arxiv_2405_15785.not_nonempty_cosymplecticEquiv_J50_J52`
     (`FiveDimDefs.lean`). Thus the Jacobi–Jordan classification has `3` classes (`J_{5,1}, J_{5,2},
     J_{5,3}`), whereas the cosymplectic classification has at least `4` pairwise non-isomorphic
     classes (`pairwise_not_nonempty_cosymplecticEquiv` in `Classification5D.lean`).
2. **Cube-root obstruction over general fields (`main.tex:686-698`)**: over `ℚ` (and any field of
   characteristic `≠ 2, 3` not closed under cube roots), the `5`-dimensional nontrivial cosymplectic
   Jacobi–Jordan algebra `CosymplecticExtension ℚ (H4 ℚ) (h4AdmissibleEnd 0 2)` is not
   cosymplectically isomorphic to any of `J_{5,1}, J_{5,2}, J_{5,3}, J_{5,0}`:
   - `Papers.arxiv_2405_15785.ratCounterexample_not_cosymplecticEquiv_models`
     (`Classification5D.lean`).
   Over an arbitrary field `K` (`char K ≠ 2, 3`), the full parameterized family
   `CosymplecticExtension K (H4 K) (h4AdmissibleEnd 0 c)` (`c ≠ 0`) occurs
   (`classification_5d_cosymplectic_general`), collapsing to `{J_{5,1}, J_{5,2}, J_{5,3}, J_{5,0}}`
   whenever `K` has all cube roots (`classification_5d_cosymplectic_of_hasCubeRoot`), and in
   particular over `ℝ` (`classification_5d_cosymplectic_real`). The underlying Jacobi–Jordan
   classification `{J_{5,1}, J_{5,2}, J_{5,3}}` holds over every field of characteristic `≠ 2, 3`
   (`classification_5d_jacobiJordan`).
3. **Normalization matrices `T` (`main.tex:687-710, 734-738`)**:
   - Case 1 (`main.tex:687-697`, `t = a_{3,1}`): `T₁` pulls `a_{3,1} ω_H` back to `ω_H` and
     pushes `a_{3,1} ω_H` forward to `a_{3,1}^2 ω_H` (`h4LiteralT1Equiv_intertwines_and_pullback`,
     `h4LiteralT1Equiv_pushforward`). Preserving `ω_H` uses `r^3 = a_{3,1}`.
   - Case 2 (`main.tex:700-710`, `t = a_{2,1}`): `T₂` scales `a_{2,1} ω_H` by `a_{2,1}⁻¹` under
     pullback and `a_{2,1}^3` under pushforward (`h4LiteralT2_scaling`).
   - Trivial `4`-dimensional `D_2` case (`main.tex:734-738`): `T` pulls `ω` back to
     `-(e^{14} + e^{23})` (`trivialD2_literal_pullback`); flipping the sign of rows 1–2 yields
     `trivialD2_normalize` (`FiveDimDefs.lean`).
