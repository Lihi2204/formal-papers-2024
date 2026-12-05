# Equality of Elementary Symplectic Group and Symplectic Group

Lean 4 formalization of the sound definitions, lemmas, and main absolute equality theorem (`Theorem 4.4`) of Ruddarraju Amrutha and Pratyusha Chattopadhyay, *"Equality of elementary symplectic group and symplectic group"* (`arXiv:2412.10696`), together with formal disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of two false relative statements in the source paper (`Corollary 3.6` and `Theorem 4.5`) and a characteristic-2 counterexample and repair for `Definition 2.6`.

## Formalization Notes

This document records mathematical discrepancies identified while formalizing Ruddarraju Amrutha and Pratyusha Chattopadhyay, *"Equality of elementary symplectic group and symplectic group"* (`arXiv:2412.10696`), together with the corresponding Lean 4 counterexamples and repairs verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Definition 2.6: Skew-symmetric vs. alternating `φ` in characteristic 2

- **Location**: `main.tex:216–236` (`arXiv:2412.10696`).
- **Note**: Definition 2.6 defines Vaserstein's generators `C_φ(v)` and `R_φ(v)` and asserts `C_φ(v), R_φ(v) ∈ Sp_φ(R)` assuming only that `φ` is an invertible skew-symmetric matrix (`φᵀ = -φ`) whose top-left `(0, 0)` block entry vanishes (`φ = [[0, -cᵀ], [c, ν]]`, `φ⁻¹ = [[0, dᵀ], [-d, μ]]`). Over a ring of characteristic 2 (or where `2` is a zero-divisor), a skew-symmetric matrix need not have zero diagonal entries (`ν` need not be alternating, so `vᵀ ν v = 0` can fail), and `C_φ(v)` can fail to preserve `φ` even when `φ 0 0 = 0`, `φ⁻¹ 0 0 = 0`, and `C_φ(v)` is invertible.
- **Counterexample**: Verified under standard Lean axioms in `Papers.arxiv_2412_10696.def_2_6_skew_not_alternating_counterexample` (`Papers/arxiv_2412_10696/Defs.lean`), using the `4 × 4` matrix `counterexampleSkewCharTwo` over `ZMod 2` (`φ 2 2 = 1`) and `v = ![0, 1, 0]`, where `C_φ(v) ∈ GL_4(ZMod 2)` satisfies `(C_φ(v))ᵀ * φ * C_φ(v) ≠ φ`.
- **Formalization**: Throughout the formalization, `φ` is required to be alternating (`φ.IsAlternating`, i.e., `φᵀ = -φ` and `∀ i, φ i i = 0`). Over any ring satisfying `TwoMulSurjective R` (as assumed in `Theorem 4.4`), `φᵀ = -φ` automatically implies `φ.IsAlternating` (`Papers.arxiv_2412_10696.isAlternating_of_transpose_eq_neg`).

---

### 2. Corollary 3.6: Relative intersection equality fails for general principal ideals

- **Location**: `main.tex:351–361` (`arXiv:2412.10696`).
- **Note**: Corollary 3.6 claims that for any commutative ring `R` and any principal ideal `I = (a)` of `R`, `ESp_{2n}(R, I) = ESp_{2n}(R) ∩ Sp_{2n}(R, I)`, deduced by "substituting `X = a`" into `Lemma 3.5`. However, `Lemma 3.5` depends on the retraction `R[X] → R` (`X ↦ 0`), which preserves `ESp_{2n}(R[X])` while killing `(X)`. Under evaluation `R[X] → R/(a)`, a general factorization `∏_k se_{i_k, j_k}(u_k) = I_{2n}` holds only modulo `(a)` (`ESp_{2n}(R/(a))`), not in `GL_{2n}(R)`, so an element of `ESp_{2n}(R) ∩ Sp_{2n}(R, (a))` can fail to lie in the normal closure `ESp_{2n}(R, (a))`.
- **Counterexample**: Verified under standard Lean axioms in `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_counterexample` (for every `n ≥ 1`), `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_false`, and `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_euclidean_two_mul_false` (`Papers/arxiv_2412_10696/Counterexamples.lean`). Explicitly, over the Euclidean domain `R = ℚ[X]` (where `2` is invertible) and the principal ideal `I = (X^2 - 1)`, the matrix
  `A(X) = !![2X^2 - 1, 8X(X^2 - 1); X(1 - X^2), -4X^4 + 6X^2 - 1] ∈ GL_2(ℚ[X])`
  factorizes into ten elementary symplectic matrices in `ESp_2(ℚ[X])` and is congruent to `I_2` modulo `(X^2 - 1)`, so its stabilization `counterexampleLift hn ∈ GL_{2n}(ℚ[X])` belongs to `ESp_{2n}(ℚ[X]) ∩ Sp_{2n}(ℚ[X], I)` for all `n ≥ 1`. Passing to `ℝ[X]`, any factorization in `ESp_{2n}(ℝ[X], I)` would induce a smooth null-homotopy in `Sp_{2n}(ℝ)` over `t ∈ [-1, 1]` whose complexified winding integral vanishes (`HomotopyObstruction.lean`), whereas the complexified determinant of `counterexampleLift hn` has nonzero logarithmic winding `-2π` over `[-1, 1]`. Hence `counterexampleLift hn ∉ ESp_{2n}(ℚ[X], I)`.
- **Downstream impact**: Conditional proofs of `Theorem 4.5` (which relies on Corollary 3.6) are omitted.

---

### 3. Theorem 4.5: Relative equality `Sp_φ(R, I) = ESp_φ(R, I)` fails over `ℚ[X]`

- **Location**: `main.tex:426–444` (`arXiv:2412.10696`).
- **Note**: Theorem 4.5 claims that for every Euclidean domain `R` with `R = 2R`, every `n ≥ 2`, every skew-symmetric matrix `φ` of size `2n` of Pfaffian `1` over `R`, and every ideal `I` of `R`, `Sp_φ(R, I) = ESp_φ(R, I)`. Its proof relies directly on the false `Corollary 3.6` (`ESp_{2n}(R, I) = ESp_{2n}(R) ∩ Sp_{2n}(R, I)`).
- **Counterexample**: Verified under standard Lean axioms in `Papers.arxiv_2412_10696.thm_rel_equality_counterexample` (for every `n ≥ 2`) and `Papers.arxiv_2412_10696.thm_rel_equality_false` (`Papers/arxiv_2412_10696/Counterexamples.lean`). Taking the Euclidean domain `R = ℚ[X]` (with `TwoMulSurjective (ℚ[X])`), any `n ≥ 2`, the standard alternating form `φ = ψ_n` (`φᵀ = -φ`, `Pf(φ) = 1`), and the principal ideal `I = (X^2 - 1)`, `Lemma 3.4` (`lemma_rel_psi_2n`) gives `ESp_{ψ_n}(ℚ[X], I) = ESp_{2n}(ℚ[X], I)`, while `Sp_{ψ_n}(ℚ[X], I) = Sp_{2n}(ℚ[X], I)`. Since `counterexampleLift hn ∈ Sp_{2n}(ℚ[X], I)` and `counterexampleLift hn ∉ ESp_{2n}(ℚ[X], I)`, we obtain `Sp_{ψ_n}(ℚ[X], I) ≠ ESp_{ψ_n}(ℚ[X], I)`. The standing hypotheses of Theorem 4.5 are also verified jointly non-vacuous in `Papers.arxiv_2412_10696.rel_equality_standing_hypotheses_nonvacuous`.
- **Downstream impact**: None (`Theorem 4.5` is the final numbered theorem in the paper).

## Source & Attribution

- **Title**: *Equality of elementary symplectic group and symplectic group*
- **Author(s)**: Ruddarraju Amrutha, Pratyusha Chattopadhyay
- **Copyright**: Copyright © 2024 Ruddarraju Amrutha, Pratyusha Chattopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10696 (`arXiv:2412.10696`); arXiv math.AC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Refuted Claims (not formalized as positive theorems)**: Both `Corollary 3.6` and `Theorem 4.5` do not hold as stated even over the Euclidean domain `ℚ[X]` (where `2` is invertible) for the principal ideal `I = (X² - 1)` and rank `n ≥ 2`. Conditional proofs of `Theorem 4.5` are therefore omitted, and both claims are formally refuted under standard Lean axioms (see `## Refuted Key Results` below and `## Formalization Notes`).
- **Characteristic-2 Repair**: `Definition 2.6` assumes only skew-symmetry (`φᵀ = -φ`), which does not ensure `C_φ(v) ∈ Sp_φ(R)` in characteristic 2; the Lean formalization strengthens this hypothesis to `φ.IsAlternating` (`φᵀ = -φ ∧ ∀ i, φ i i = 0`) and supplies an explicit `ZMod 2` counterexample (`Papers.arxiv_2412_10696.def_2_6_skew_not_alternating_counterexample`).

## Refuted Key Results

- **Corollary 3.6** (`\label{ESp cap Sp}`, `main.tex:351–361`, `arXiv:2412.10696`):
  Claims `ESp_{2n}(R, I) = ESp_{2n}(R) ∩ Sp_{2n}(R, I)` for every commutative ring `R` and principal ideal `I = (a)`.
  Formally disproved under standard Lean axioms by `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_counterexample`, `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_false`, and `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_euclidean_two_mul_false`, using the explicit `2 × 2` polynomial matrix `counterexampleBlockMatrix` stabilized to `GL (Fin (2n)) (ℚ[X])` for `n ≥ 1` and `I = Ideal.span {X^2 - 1}` via the complexified winding-integral homotopy obstruction in `HomotopyObstruction.lean` (see `## Formalization Notes`, Note 2).
  Downstream results not formalized (depend on refuted Corollary 3.6): `Theorem 4.5` (`\label{rel equality}`, `main.tex:426–444`).

- **Theorem 4.5** (`\label{rel equality}`, `main.tex:426–444`, `arXiv:2412.10696`):
  Claims `Sp_φ(R, I) = ESp_φ(R, I)` for every Euclidean domain `R` with `R = 2R`, every `n ≥ 2`, every skew-symmetric matrix `φ` of size `2n` and Pfaffian `1`, and every ideal `I` of `R`.
  Formally disproved under standard Lean axioms under all standing and local hypotheses by `Papers.arxiv_2412_10696.thm_rel_equality_counterexample` (for every `n ≥ 2`, `R = ℚ[X]`, `φ = ψ_n`, `I = (X^2 - 1)`, combining `counterexampleLift_mem_SpStdRel`, `counterexampleLift_not_mem_ESpStdRel`, and Lemma 3.4 `lemma_rel_psi_2n`) and `Papers.arxiv_2412_10696.thm_rel_equality_false`, paired with the standing-hypothesis non-vacuity witness `Papers.arxiv_2412_10696.rel_equality_standing_hypotheses_nonvacuous` (with non-standard alternating `φ ≠ ψ_2` of Pfaffian `1` and nontrivial proper ideal `I ≠ ⊥`, `I ≠ ⊤`) (see `## Formalization Notes`, Note 3).
  Downstream results not formalized (depend on refuted Theorem 4.5): None (`Theorem 4.5` is the final numbered result of the paper).

## Module Structure

### Paper Modules (`Papers/arxiv_2412_10696/`)

- `Papers/arxiv_2412_10696.lean`: Root umbrella module exporting the six modules below.
- `Papers.arxiv_2412_10696.Defs`: Section 2 definitions (`Um`, `E`, `EIdeal`, `ERel`, `psiMatrix`, `SpStd`, `SpPhi`, `SpPhiRel`, `SpStdRel`, `seUnit`, `ESpStd`, `ESpStdIdeal`, `ESpStdRel`, `TwoMulSurjective`, `onePerp`, `onePerpGL`, `phiCol`, `phiSub`, `invPhiCol`, `invPhiSub`, `vasersteinAlpha`, `vasersteinBeta`, `vasersteinC`, `vasersteinR`, `ESpPhi`, `ESpPhiIdeal`, `ESpPhiRel`), `Remark 2.1`, and the `ZMod 2` counterexample `def_2_6_skew_not_alternating_counterexample`.
- `Papers.arxiv_2412_10696.ElementarySymplectic`: Section 3 conjugation invariance (`Lemma 3.1` and `Lemma 3.2`), Vaserstein cocycle multiplication laws (`vasersteinC_mul`, `vasersteinR_mul`), and the identifications `ESp_{ψ_n}(R) = ESp_{2n}(R)` (`Lemma 3.3`) and `ESp_{ψ_n}(R, I) = ESp_{2n}(R, I)` (`Lemma 3.4`).
- `Papers.arxiv_2412_10696.PolynomialIntersection`: Base-change notation (`phiBaseChange`, `SpPhiPoly`, `ESpPhiPoly`) and `Lemma 3.5` (`lemma_ESp_cap_Sp_X`: `ESp_{2n}(R[X], (X)) = ESp_{2n}(R[X]) ∩ Sp_{2n}(R[X], (X))`).
- `Papers.arxiv_2412_10696.MainEquality`: Section 4 (`Lemma 4.1`–`Lemma 4.3`, `Theorem 4.4`, skew-symmetric variant `thm_equality_of_transpose_eq_neg`, and standing-hypothesis non-vacuity witness `main_equality_standing_hypotheses_nonvacuous`).
- `Papers.arxiv_2412_10696.HomotopyObstruction`: Winding-number homotopy obstruction via complexification `A ↦ det ((B₁₁ + B₂₂) + i (B₁₂ - B₂₁))` (`det_symplecticComplexMatrix_ne_zero`, `intervalIntegral_deriv_div_eq_zero_of_homotopy`, and `integral_deriv_div_two_pow_mul_counterexampleDetCurve_ne_zero`).
- `Papers.arxiv_2412_10696.Counterexamples`: Explicit `ℚ[X]` counterexample over `I = (X^2 - 1)` refuting `Corollary 3.6` and `Theorem 4.5`, plus non-vacuity witness `rel_equality_standing_hypotheses_nonvacuous`.

### Supporting Shared Foundations Reused (`PaperLib/`)

- `PaperLib.LinearAlgebra.Determinant.Pfaffian` (`Matrix.IsAlternating`, Pfaffian recursive expansion, congruence identity `pfaffian_congr`, `pfaffian_sq_eq_det`, `symplecticBlockDiag`).
- `PaperLib.LinearAlgebra.GeneralLinearGroup.RelativeElementary` (`Subgroup.normalClosureIn`, `elementaryIdealSubgroup`, `relElementarySubgroup`).
- `PaperLib.LinearAlgebra.GeneralLinearGroup.EuclideanRowReduction` (`blockOneLeft`, `blockOneLeftGL`, `exists_elementary_vecMul_eq_single_of_euclideanDomain`, `isRightUnimodularRow_iff_isUnimodular`).
- `PaperLib.LinearAlgebra.GeneralLinearGroup.SuslinElementary` (`unimodularOrthUnit` membership in `elementarySubgroup` / `relElementarySubgroup`).
- `PaperLib.LinearAlgebra.SymplecticGroup.FormPreserving` (`formPreservingSubgroup`, `formCongruenceSubgroup`, `stdSymplecticSubgroup`, `symplecticInterleaveEquiv`).
- `PaperLib.LinearAlgebra.SymplecticGroup.ElementaryTransvection` (`symplecticElemUnit`, Steinberg commutator identities, `symplecticElemSubgroup`).
- `PaperLib.LinearAlgebra.SymplecticGroup.RelativeElementary` (`symplecticElemIdealSubgroup`, `relSymplecticElemSubgroup`, `relSymplecticElemSubgroup_eq_normalClosureIn_single`, `exists_list_prod_conj_eq_of_mem_relSymplecticElemSubgroup`, `blockTwoLeftGL`).
- `PaperLib.LinearAlgebra.SymplecticGroup.EuclideanGeneration` (`stdSymplecticSubgroup_eq_symplecticElemSubgroup_of_euclideanDomain`).

## Statement Correspondence & Formalization Notes

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2412_10696` | Status |
|:--- |:--- |:--- |
| Definition 2.1 (`Unimodular`, lines 173–175) | `Um`, `Um_def`, `mem_Um_iff` | Formalized |
| Definition 2.2 (`E_n`, `E_n(I)`, `E_n(R,I)`, lines 177–179) | `E`, `EIdeal`, `ERel` | Formalized |
| Definition 2.3 (`ψ_n`, `Sp_{2n}`, `Sp_φ`, lines 182–192) | `psiMatrix`, `SpStd`, `SpPhi` | Formalized |
| Definition 2.4 (`Sp_φ(R, I)`, lines 195–197) | `SpPhiRel`, `SpStdRel` | Formalized |
| Definition 2.5 (`se_{ij}`, `ESp_{2n}`, `ESp_{2n}(I)`, `ESp_{2n}(R,I)`, lines 200–208) | `seUnit`, `ESpStd`, `ESpStdIdeal`, `ESpStdRel` | Formalized |
| Remark 2.1 (lines 211–213) | `remark_2_1_relSymplecticElemSubgroup_single` | Formalized (holds unconditionally without `R = 2R`) |
| Definition 2.6 (Vaserstein matrices & `ESp_φ`, lines 216–236) | `vasersteinAlpha`, `vasersteinBeta`, `vasersteinC`, `vasersteinR`, `ESpPhi`, `ESpPhiIdeal`, `ESpPhiRel`, `def_2_6_skew_not_alternating_counterexample` | Repaired (`φ.IsAlternating`) + char-2 counterexample |
| Lemma 3.1 (`\label{phi phi star}`, lines 261–270) | `lemma_phi_phi_star_SpPhi`, `lemma_phi_phi_star_ESpPhi` (+ `_map`) | Formalized (generalized to all `ε : GL (Fin (2n - 1)) R`) |
| Lemma 3.2 (`\label{lemma:3.6}`, lines 274–280) | `lemma_rel_phi_phi_star_ESpPhiRel` (+ `_map`) | Formalized (generalized to all `ε : GL (Fin (2n - 1)) R`) |
| Lemma 3.3 (`\label{psi 2n}`, lines 286–309) | `lemma_psi_2n` | Formalized (proof uses exact cocycle `se_{1,0}` / `se_{0,1}` terms + Steinberg commutators) |
| Lemma 3.4 (`\label{lemma:3.8}`, lines 315–318) | `lemma_rel_psi_2n` | Formalized |
| Notation (`φ ⊗ R[X]`, lines 320–327) | `phiBaseChange`, `SpPhiPoly`, `ESpPhiPoly` | Formalized |
| Lemma 3.5 (`\label{ESp cap Sp X}`, lines 331–349) | `lemma_ESp_cap_Sp_X` | Formalized |
| Corollary 3.6 (`\label{ESp cap Sp}`, lines 351–361) | `cor_ESp_cap_Sp_counterexample`, `cor_ESp_cap_Sp_false`, `cor_ESp_cap_Sp_euclidean_two_mul_false` | **Refuted** (Case 2; see `## Formalization Notes`) |
| Lemma 4.1 (`\label{Kopeiko equality}`, lines 373–376) | `lemma_kopeiko_equality` | Formalized |
| Lemma 4.2 (`\label{um e1}`, lines 378–381) | `lemma_um_e1` | Formalized |
| Lemma 4.3 (`\label{phi psi}`, lines 385–410) | `lemma_phi_psi` | Formalized (uses `-phiCol` to align `(0,1)` sign `+1` with `ψ_n`) |
| Theorem 4.4 (`\label{equality}`, lines 412–424) | `thm_equality`, `thm_equality_of_transpose_eq_neg`, `main_equality_standing_hypotheses_nonvacuous` | Formalized |
| Theorem 4.5 (`\label{rel equality}`, lines 426–444) | `thm_rel_equality_counterexample`, `thm_rel_equality_false`, `rel_equality_standing_hypotheses_nonvacuous` | **Refuted** (Case 2; see `## Formalization Notes`) |

### Presentation Notes on Verified Proofs

- In `Lemma 3.3` (`main.tex:294–295`), the displayed product `C_{ψ_n}(v) = ∏_{i=2}^{2n} se_{i1}(a_{i-1})` omits an extra `se_{21}` (`se_{1,0}` in 0-based indexing) factor arising from the non-commutativity of generators in the same symplectic pair `(2r, 2r+1)`. The statement `ESp_{ψ_n}(R) = ESp_{2n}(R)` remains true and is proved directly via basis-vector identities (`vasersteinC_psiMatrix_smul_single`, `vasersteinR_psiMatrix_smul_single`) and the cocycle formulas (`vasersteinC_mul`, `vasersteinR_mul`).
- In `Lemma 4.3` (`main.tex:394–403`), the upper-right sign of `φ` is reversed compared with `Definition 2.6`, and the clearing step writes an upper-triangular block matrix instead of the lower-triangular elementary transvection matrix clearing row/column `1` without disturbing row/column `0`. Applying `Lemma 4.2` to `-c` (`-phiCol hn φ`) and conjugating by the lower-triangular transvection product `σ` gives a direct, sign-consistent proof of `Lemma 4.3`.
