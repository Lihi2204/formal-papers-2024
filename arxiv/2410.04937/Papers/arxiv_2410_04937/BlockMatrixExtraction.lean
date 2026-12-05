module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Afham, Chris Ferrie,
   "Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance",
   arXiv:2410.04937, https://arxiv.org/abs/2410.04937, DOI: https://doi.org/10.1063/5.0252803.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04937.BlockMatrixSDP

import Papers.arxiv_2410_04937.PolarIdentities

/-!
# Block-Matrix Extraction of Generalized Fidelity and Generalized Bures Distance

This module formalizes Theorem 6.2 of A. Afham and Chris Ferrie, *"Riemannian-geometric
generalizations of quantum fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937`
(*Journal of Mathematical Physics*, 2025, DOI: `10.1063/5.0252803`), extracting the generalized
fidelity $\mathrm{F}_R(P, Q)$, its real part, and the squared generalized Bures distance
$\mathrm{B}_R(P, Q)$ as linear inner-product pairings against the unique optimal primal solution
$X_\star$ of the total-fidelity SDP $(\Phi, A, B)$, under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Block extraction matrices**: `sdpExtractK`, `sdpExtractJ`.
- **Generalized-fidelity and generalized-Bures extraction identities**:
  `inner_sdpExtractK_sdpOptimalX`, `inner_sdpExtractK_sdpOptimalX_eq_swap`,
  `inner_conjTranspose_sdpExtractK_sdpOptimalX`, `trace_sdpExtractK_mul_sdpOptimalX`,
  `thm_6_2_extractK_conjugate_counterexample`, `inner_symm_sdpExtractK_sdpOptimalX`,
  `re_inner_symm_sdpExtractK_sdpOptimalX`, `inner_sdpExtractJ_sdpOptimalX`,
  `re_inner_sdpExtractJ_sdpOptimalX`, `inner_sdpExtractK_of_optimal`,
  `inner_conjTranspose_sdpExtractK_of_optimal`, `inner_symm_sdpExtractK_of_optimal`,
  `inner_sdpExtractJ_of_optimal`.

## Source correspondence

- `main.tex`, Section 6 (`\label{Sec:BlockMatrix}`,
  lines 1244–1305): Theorem 6.2 and Equation 108.

## Formalization Notes

- In Theorem 6.2(1) (`main.tex`, line 1253), with $K$ having
  $\mathbb{I}$ in block $(0, 1)$ (line 1259) and $\langle K, X_\star \rangle =
  \mathrm{Tr}[K^* X_\star]$ (line 1286), the inner product $\langle K, X_\star \rangle$ extracts
  the $(0, 1)$ block $P^{1/2} U_P U_Q^* Q^{1/2}$, yielding
  $\overline{\mathrm{F}_R(P, Q)} = \mathrm{F}_R(Q, P)$ (`inner_sdpExtractK_sdpOptimalX`) rather
  than $\mathrm{F}_R(P, Q)$ whenever $\mathrm{F}_R(P, Q) \notin \mathbb{R}$
  (`thm_6_2_extractK_conjugate_counterexample`). Replacing $K$ by $K^*$ (equivalently
  $\mathrm{Tr}[K X_\star]$) recovers $\mathrm{F}_R(P, Q)$
  (`inner_conjTranspose_sdpExtractK_sdpOptimalX`, `trace_sdpExtractK_mul_sdpOptimalX`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius
open scoped MatrixOrder ComplexOrder

local instance instMatrixNonUnitalCFCBlockExt {n : Type*} [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℂ) IsSelfAdjoint := by
  classical infer_instance

private lemma isHermitian_cfcSqrt {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (CFC.sqrt A).IsHermitian := by
  classical exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private lemma mulVec_injective_of_isUnit_local {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : Function.Injective M.mulVec := fun x y hxy ↦ by
  let _ : Invertible M := hM.invertible
  calc x = (M⁻¹ * M) *ᵥ x := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
    _ = y := by rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]

/-- The block extraction matrix $K$ having $I$ in block $(0, 1)$ and $0$ elsewhere. -/
def sdpExtractK (n : Type*) [DecidableEq n] : Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  fun p q ↦ if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then 1 else 0

theorem sdpExtractK_def (n : Type*) [DecidableEq n] :
    sdpExtractK n = fun p q ↦ if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then 1 else 0 := by rfl

@[simp, grind =]
theorem sdpExtractK_apply (n : Type*) [DecidableEq n] (p q : Fin 3 × n) :
    sdpExtractK n p q = if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then 1 else 0 := by rfl

/-- The Hermitian block extraction matrix $J$ having $I$ in blocks $(0, 0)$ and $(1, 1)$,
$-I$ in blocks $(0, 1)$ and $(1, 0)$, and $0$ elsewhere. -/
def sdpExtractJ (n : Type*) [DecidableEq n] : Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  fun p q ↦
    if p.2 = q.2 then
      if (p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = 1 ∧ q.1 = 1) then 1
      else if (p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0) then -1 else 0
    else 0

theorem sdpExtractJ_def (n : Type*) [DecidableEq n] :
    sdpExtractJ n = fun p q ↦
      if p.2 = q.2 then
        if (p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = 1 ∧ q.1 = 1) then 1
        else if (p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0) then -1 else 0
      else 0 := by rfl

@[simp, grind =]
theorem sdpExtractJ_apply (n : Type*) [DecidableEq n] (p q : Fin 3 × n) :
    sdpExtractJ n p q =
      if p.2 = q.2 then
        if (p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = 1 ∧ q.1 = 1) then 1
        else if (p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0) then -1 else 0
      else 0 := by rfl

section ExtractionIdentities

private lemma sdpBlock_sdpExtractK_01 {n : Type*} [DecidableEq n] :
    sdpBlock 0 1 (sdpExtractK n) = 1 := by
  ext i j; simp [sdpBlock_apply, sdpExtractK_apply, Matrix.one_apply]

private lemma sdpBlock_sdpExtractK_zero {n : Type*} [DecidableEq n] (a b : Fin 3)
    (h : ¬ (a = 0 ∧ b = 1)) :
    sdpBlock a b (sdpExtractK n) = 0 := by
  ext i j; simp [sdpBlock_apply, sdpExtractK_apply,
    show ¬ (a = 0 ∧ b = 1 ∧ i = j) from fun h' ↦ h ⟨h'.1, h'.2.1⟩]

private lemma sdpBlock_conjTranspose {n : Type*} {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hX : X.IsHermitian) (a b : Fin 3) : sdpBlock b a X = (sdpBlock a b X)ᴴ := by
  ext i j; simpa [conjTranspose_apply] using (hX.apply (b, i) (a, j)).symm

private lemma inner_eq_sum_sdpBlock {n : Type*} [Fintype n]
    (M X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    ⟪M, X⟫_ℂ = ∑ a : Fin 3, ∑ b : Fin 3, ((sdpBlock a b M)ᴴ * sdpBlock a b X).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, sdpBlock_apply]
  simp only [Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma generalizedFidelity_conj_swap_local {R : Matrix n n ℂ} (hR : R.PosDef)
    (P Q : Matrix n n ℂ) :
    generalizedFidelity R P Q = star (generalizedFidelity R Q P) := by
  rw [generalizedFidelity_def, generalizedFidelity_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, (isHermitian_cfcSqrt _).eq, (isHermitian_cfcSqrt _).eq,
    hR.inv.isHermitian.eq, Matrix.mul_assoc]

private lemma inner_sdpExtractK_eq (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    ⟪sdpExtractK n, X⟫_ℂ = (sdpBlock 0 1 X).trace := by
  rw [inner_eq_sum_sdpBlock, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, sdpBlock_sdpExtractK_01,
    sdpBlock_sdpExtractK_zero 0 0 (by decide), sdpBlock_sdpExtractK_zero 0 2 (by decide),
    sdpBlock_sdpExtractK_zero 1 0 (by decide), sdpBlock_sdpExtractK_zero 1 1 (by decide),
    sdpBlock_sdpExtractK_zero 1 2 (by decide), sdpBlock_sdpExtractK_zero 2 0 (by decide),
    sdpBlock_sdpExtractK_zero 2 1 (by decide), sdpBlock_sdpExtractK_zero 2 2 (by decide),
    conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul, trace_zero,
    add_zero, zero_add]

private lemma inner_conjTranspose_sdpExtractK_eq (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    ⟪(sdpExtractK n)ᴴ, X⟫_ℂ = (sdpBlock 1 0 X).trace := by
  have hK : ∀ a b : Fin 3, (sdpBlock a b (sdpExtractK n)ᴴ)ᴴ = sdpBlock b a (sdpExtractK n) := by
    intro a b; ext i j; simp [sdpBlock_apply, conjTranspose_apply]
  rw [inner_eq_sum_sdpBlock, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, hK, sdpBlock_sdpExtractK_01,
    sdpBlock_sdpExtractK_zero 0 0 (by decide), sdpBlock_sdpExtractK_zero 0 2 (by decide),
    sdpBlock_sdpExtractK_zero 1 0 (by decide), sdpBlock_sdpExtractK_zero 1 1 (by decide),
    sdpBlock_sdpExtractK_zero 1 2 (by decide), sdpBlock_sdpExtractK_zero 2 0 (by decide),
    sdpBlock_sdpExtractK_zero 2 1 (by decide), sdpBlock_sdpExtractK_zero 2 2 (by decide),
    Matrix.one_mul, Matrix.zero_mul, trace_zero, add_zero, zero_add]

private lemma inner_sdpExtractJ_eq (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    ⟪sdpExtractJ n, X⟫_ℂ =
      (sdpBlock 0 0 X).trace + (sdpBlock 1 1 X).trace -
        (sdpBlock 0 1 X).trace - (sdpBlock 1 0 X).trace := by
  have hJ1 : sdpBlock 0 0 (sdpExtractJ n) = 1 ∧ sdpBlock 1 1 (sdpExtractJ n) = 1 := by
    constructor <;> (ext i j; simp [sdpBlock_apply, sdpExtractJ_apply, Matrix.one_apply])
  have hJn : sdpBlock 0 1 (sdpExtractJ n) = -1 ∧ sdpBlock 1 0 (sdpExtractJ n) = -1 := by
    constructor <;>
      (ext i j; by_cases hij : i = j <;> simp [sdpBlock_apply, sdpExtractJ_apply, hij])
  have hJ0 : ∀ a b : Fin 3, (a = 2 ∨ b = 2) → sdpBlock a b (sdpExtractJ n) = 0 := fun a b h ↦ by
    ext i j; fin_cases a <;> fin_cases b <;> simp_all [sdpBlock_apply, sdpExtractJ_apply]
  rw [inner_eq_sum_sdpBlock, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, hJ1.1, hJ1.2, hJn.1, hJn.2,
    hJ0 0 2 (.inr rfl), hJ0 1 2 (.inr rfl), hJ0 2 0 (.inl rfl), hJ0 2 1 (.inl rfl),
    hJ0 2 2 (.inl rfl), conjTranspose_one, conjTranspose_neg, conjTranspose_zero,
    Matrix.one_mul, Matrix.neg_mul, Matrix.zero_mul, trace_neg, trace_zero]
  ring

/-- Exact evaluation of $\langle K, X_\star \rangle$: because $\langle K, X_\star \rangle =
\mathrm{Tr}[K^* X_\star]$ extracts block $(0, 1)$, it equals $\overline{\mathrm{F}_R(P, Q)}$. -/
theorem inner_sdpExtractK_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    ⟪sdpExtractK n, sdpOptimalX P Q R⟫_ℂ = star (generalizedFidelity R P Q) := by
  rw [inner_sdpExtractK_eq, sdpOptimalX_block_01,
    ← generalizedFidelity_swap_eq_trace_polarFactor hR hP hQ,
    generalizedFidelity_conj_swap_local hR P Q, star_star]

/-- Equivalent form $\langle K, X_\star \rangle = \mathrm{F}_R(Q, P)$ for the $(0, 1)$-block
extractor $K$. -/
theorem inner_sdpExtractK_sdpOptimalX_eq_swap {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    ⟪sdpExtractK n, sdpOptimalX P Q R⟫_ℂ = generalizedFidelity R Q P := by
  rw [inner_sdpExtractK_sdpOptimalX hP hQ hR, generalizedFidelity_conj_swap_local hR P Q, star_star]

/-- Repaired extraction identity $\langle K^*, X_\star \rangle = \mathrm{F}_R(P, Q)$ recovering
the generalized fidelity directly from the optimal SDP solution $X_\star$. -/
theorem inner_conjTranspose_sdpExtractK_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    ⟪(sdpExtractK n)ᴴ, sdpOptimalX P Q R⟫_ℂ = generalizedFidelity R P Q := by
  rcases isSdpPrimalFeasible_iff.mp (isSdpPrimalFeasible_sdpOptimalX hP hQ hR) with ⟨hpsd, _⟩
  rw [inner_conjTranspose_sdpExtractK_eq, sdpBlock_conjTranspose hpsd.isHermitian 0 1,
    trace_conjTranspose, ← inner_sdpExtractK_eq, inner_sdpExtractK_sdpOptimalX hP hQ hR, star_star]

/-- Equivalent trace extraction $\mathrm{Tr}[K X_\star] = \mathrm{F}_R(P, Q)$ without adjoint on
$K$. -/
theorem trace_sdpExtractK_mul_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (sdpExtractK n * sdpOptimalX P Q R).trace = generalizedFidelity R P Q := by
  rw [← conjTranspose_conjTranspose (sdpExtractK n),
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    inner_conjTranspose_sdpExtractK_sdpOptimalX hP hQ hR]

private lemma posDef_fin_two_of_re {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    {t d s : ℝ} (ht : RCLike.re M.trace = t) (hd : RCLike.re M.det = d)
    (hs : 0 ≤ s) (hsq : t ^ 2 - 4 * d = s ^ 2) (hlt : s < t) : M.PosDef := by
  rw [hM.posDef_iff_minEigenvalue_pos, hM.minEigenvalue_fin_two, ht, hd, hsq, Real.sqrt_sq hs]
  linarith

/-- Concrete $2 \times 2$ counterexample of positive definite density matrices $P, Q, R$ for
which $\mathrm{F}_R(P, Q) \notin \mathbb{R}$ and therefore $\langle K, X_\star \rangle \ne
\mathrm{F}_R(P, Q)$. -/
theorem thm_6_2_extractK_conjugate_counterexample :
    ∃ P Q R : Matrix (Fin 2) (Fin 2) ℂ,
      P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      P.IsDensityMatrix ∧ Q.IsDensityMatrix ∧ R.IsDensityMatrix ∧
      ⟪sdpExtractK (Fin 2), sdpOptimalX P Q R⟫_ℂ ≠ generalizedFidelity R P Q := by
  let SR : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(4 / 5 : ℂ), 0], ![0, (3 / 5 : ℂ)]]
  let SRi : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(5 / 4 : ℂ), 0], ![0, (5 / 3 : ℂ)]]
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(144 / 325 : ℂ), (12 / 65 : ℂ)], ![(12 / 65 : ℂ), (144 / 325 : ℂ)]]
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(144 / 325 : ℂ), (12 / 65 : ℂ) * Complex.I],
      ![-(12 / 65 : ℂ) * Complex.I, (144 / 325 : ℂ)]]
  let R : Matrix (Fin 2) (Fin 2) ℂ := SR * SR
  let P : Matrix (Fin 2) (Fin 2) ℂ := SRi * (A * A) * SRi
  let Q : Matrix (Fin 2) (Fin 2) ℂ := SRi * (B * B) * SRi
  have hSRh : SR.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [SR]
  have hSRih : SRi.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [SRi]
  have hAh : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hBh : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  have hSR_pos : SR.PosDef := posDef_fin_two_of_re hSRh (t := 7 / 5) (d := 12 / 25) (s := 1 / 5)
    (by norm_num [SR, trace_fin_two]) (by norm_num [SR, det_fin_two]) (by norm_num) (by ring)
    (by norm_num)
  have hA_pos : A.PosDef := posDef_fin_two_of_re hAh (t := 288 / 325) (d := 17136 / 105625)
    (s := 24 / 65) (by norm_num [A, trace_fin_two]) (by norm_num [A, det_fin_two]) (by norm_num)
    (by ring) (by norm_num)
  have hB_pos : B.PosDef := posDef_fin_two_of_re hBh (t := 288 / 325) (d := 17136 / 105625)
    (s := 24 / 65) (by norm_num [B, trace_fin_two]) (by norm_num [B, det_fin_two]) (by norm_num)
    (by ring) (by norm_num)
  have hSR_mul : SR * SRi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [SR, SRi]
  have hSRi_mul : SRi * SR = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [SR, SRi]
  have hSRi_unit : IsUnit SRi := isUnit_iff_exists_inv.mpr ⟨SR, hSRi_mul⟩
  have hR_pos : R.PosDef := by
    simpa [R, hSRh.eq] using
      Matrix.PosDef.one.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit_local hSR_pos.isUnit)
  have hAA_pos : (A * A).PosDef := by
    simpa [hAh.eq] using
      Matrix.PosDef.one.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit_local hA_pos.isUnit)
  have hBB_pos : (B * B).PosDef := by
    simpa [hBh.eq] using
      Matrix.PosDef.one.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit_local hB_pos.isUnit)
  have hP_pos : P.PosDef := by
    simpa [P, hSRih.eq] using
      hAA_pos.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit_local hSRi_unit)
  have hQ_pos : Q.PosDef := by
    simpa [Q, hSRih.eq] using
      hBB_pos.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit_local hSRi_unit)
  have hP_dens : P.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hP_pos.posSemidef, by
    (apply Complex.ext <;> simp [P, SRi, A, trace_fin_two]); norm_num⟩
  have hQ_dens : Q.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hQ_pos.posSemidef, by
    (apply Complex.ext <;> simp [Q, SRi, B, trace_fin_two]); norm_num⟩
  have hR_dens : R.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hR_pos.posSemidef, by
    norm_num [R, SR, trace_fin_two]⟩
  have hsqrtR : CFC.sqrt R = SR := CFC.sqrt_mul_self SR hSR_pos.posSemidef.nonneg
  have hRinv : R⁻¹ = SRi * SRi := inv_eq_right_inv (by
    calc (SR * SR) * (SRi * SRi) = SR * (SR * SRi) * SRi := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSR_mul, Matrix.mul_one, hSR_mul])
  have hRP : CFC.sqrt R * P * CFC.sqrt R = A * A := by
    dsimp only [P]; rw [hsqrtR]
    calc SR * (SRi * (A * A) * SRi) * SR = (SR * SRi) * (A * A) * (SRi * SR) := by
          simp only [Matrix.mul_assoc]
      _ = A * A := by rw [hSR_mul, hSRi_mul, Matrix.one_mul, Matrix.mul_one]
  have hRQ : CFC.sqrt R * Q * CFC.sqrt R = B * B := by
    dsimp only [Q]; rw [hsqrtR]
    calc SR * (SRi * (B * B) * SRi) * SR = (SR * SRi) * (B * B) * (SRi * SR) := by
          simp only [Matrix.mul_assoc]
      _ = B * B := by rw [hSR_mul, hSRi_mul, Matrix.one_mul, Matrix.mul_one]
  have hfid : generalizedFidelity R P Q = (A * (SRi * SRi) * B).trace := by
    rw [generalizedFidelity_def, hRP, hRQ, hRinv,
      CFC.sqrt_mul_self A hA_pos.posSemidef.nonneg, CFC.sqrt_mul_self B hB_pos.posSemidef.nonneg]
  have him_ne : (generalizedFidelity R P Q).im ≠ 0 := by
    rw [hfid]; simp [A, B, SRi, trace_fin_two]; norm_num
  have hne : ⟪sdpExtractK (Fin 2), sdpOptimalX P Q R⟫_ℂ ≠ generalizedFidelity R P Q := by
    rw [inner_sdpExtractK_sdpOptimalX hP_pos hQ_pos hR_pos]
    exact fun heq ↦ him_ne (Complex.conj_eq_iff_im.mp heq)
  exact ⟨P, Q, R, hP_pos, hQ_pos, hR_pos, hP_dens, hQ_dens, hR_dens, hne⟩

/-- Symmetrized extraction identity $\langle \frac{1}{2}(K + K^*), X_\star \rangle =
\mathrm{Re}\,\mathrm{F}_R(P, Q)$ (coerced to $\mathbb{C}$). -/
theorem inner_symm_sdpExtractK_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    ⟪(2 : ℂ)⁻¹ • (sdpExtractK n + (sdpExtractK n)ᴴ), sdpOptimalX P Q R⟫_ℂ =
      ((generalizedFidelity R P Q).re : ℂ) := by
  rw [Matrix.frobenius_inner_smul_left, inner_add_left, inner_sdpExtractK_sdpOptimalX hP hQ hR,
    inner_conjTranspose_sdpExtractK_sdpOptimalX hP hQ hR]
  (apply Complex.ext <;> simp); ring

/-- Real-part symmetrized extraction identity $\mathrm{Re}\langle \frac{1}{2}(K + K^*),
X_\star \rangle = \mathrm{Re}\,\mathrm{F}_R(P, Q)$. -/
theorem re_inner_symm_sdpExtractK_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (⟪(2 : ℂ)⁻¹ • (sdpExtractK n + (sdpExtractK n)ᴴ), sdpOptimalX P Q R⟫_ℂ).re =
      (generalizedFidelity R P Q).re := by
  rw [inner_symm_sdpExtractK_sdpOptimalX hP hQ hR, Complex.ofReal_re]

/-- Extraction identity $\langle J, X_\star \rangle = \mathrm{B}_R(P, Q)$ recovering the squared
generalized Bures distance from the optimal SDP solution $X_\star$. -/
theorem inner_sdpExtractJ_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    ⟪sdpExtractJ n, sdpOptimalX P Q R⟫_ℂ = (generalizedBuresDistSq R P Q : ℂ) := by
  rcases isSdpPrimalFeasible_iff.mp (isSdpPrimalFeasible_sdpOptimalX hP hQ hR) with ⟨_, hdiag⟩
  have hP_0 : sdpBlock 0 0 (sdpOptimalX P Q R) = P := by
    ext i j; simpa using congrFun (congrFun hdiag (0, i)) (0, j)
  have hQ_0 : sdpBlock 1 1 (sdpOptimalX P Q R) = Q := by
    ext i j; simpa using congrFun (congrFun hdiag (1, i)) (1, j)
  have hPtr : P.trace = (P.trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp
      (by rw [← Complex.star_def, ← trace_conjTranspose, hP.isHermitian.eq])).symm
  have hQtr : Q.trace = (Q.trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp
      (by rw [← Complex.star_def, ← trace_conjTranspose, hQ.isHermitian.eq])).symm
  rw [inner_sdpExtractJ_eq, hP_0, hQ_0, ← inner_sdpExtractK_eq,
    ← inner_conjTranspose_sdpExtractK_eq, inner_sdpExtractK_sdpOptimalX hP hQ hR,
    inner_conjTranspose_sdpExtractK_sdpOptimalX hP hQ hR, hPtr, hQtr, generalizedBuresDistSq_def,
    Matrix.trace_add]
  (apply Complex.ext <;> simp); ring

/-- Real-part extraction identity $\mathrm{Re}\langle J, X_\star \rangle = \mathrm{B}_R(P, Q)$. -/
theorem re_inner_sdpExtractJ_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (⟪sdpExtractJ n, sdpOptimalX P Q R⟫_ℂ).re = generalizedBuresDistSq R P Q := by
  rw [inner_sdpExtractJ_sdpOptimalX hP hQ hR, Complex.ofReal_re]

/-- For any optimal primal feasible matrix $X$ satisfying $\langle X, A \rangle =
\mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$, $\langle K, X \rangle =
\overline{\mathrm{F}_R(P, Q)}$. -/
theorem inner_sdpExtractK_of_optimal {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsSdpPrimalFeasible P Q R X)
    (hopt : ⟪X, sdpObjectiveA n⟫_ℂ = ((uhlmannFidelity P R + uhlmannFidelity Q R : ℝ) : ℂ)) :
    ⟪sdpExtractK n, X⟫_ℂ = star (generalizedFidelity R P Q) := by
  rw [eq_sdpOptimalX_of_isSdpPrimalFeasible_of_inner_eq hP hQ hR hX hopt,
    inner_sdpExtractK_sdpOptimalX hP hQ hR]

/-- For any optimal primal feasible matrix $X$ satisfying $\langle X, A \rangle =
\mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$, $\langle K^*, X \rangle =
\mathrm{F}_R(P, Q)$. -/
theorem inner_conjTranspose_sdpExtractK_of_optimal {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsSdpPrimalFeasible P Q R X)
    (hopt : ⟪X, sdpObjectiveA n⟫_ℂ = ((uhlmannFidelity P R + uhlmannFidelity Q R : ℝ) : ℂ)) :
    ⟪(sdpExtractK n)ᴴ, X⟫_ℂ = generalizedFidelity R P Q := by
  rw [eq_sdpOptimalX_of_isSdpPrimalFeasible_of_inner_eq hP hQ hR hX hopt,
    inner_conjTranspose_sdpExtractK_sdpOptimalX hP hQ hR]

/-- For any optimal primal feasible matrix $X$ satisfying $\langle X, A \rangle =
\mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$,
$\langle \frac{1}{2}(K + K^*), X \rangle = \mathrm{Re}\,\mathrm{F}_R(P, Q)$. -/
theorem inner_symm_sdpExtractK_of_optimal {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsSdpPrimalFeasible P Q R X)
    (hopt : ⟪X, sdpObjectiveA n⟫_ℂ = ((uhlmannFidelity P R + uhlmannFidelity Q R : ℝ) : ℂ)) :
    ⟪(2 : ℂ)⁻¹ • (sdpExtractK n + (sdpExtractK n)ᴴ), X⟫_ℂ =
      ((generalizedFidelity R P Q).re : ℂ) := by
  rw [eq_sdpOptimalX_of_isSdpPrimalFeasible_of_inner_eq hP hQ hR hX hopt,
    inner_symm_sdpExtractK_sdpOptimalX hP hQ hR]

/-- For any optimal primal feasible matrix $X$ satisfying $\langle X, A \rangle =
\mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$, $\langle J, X \rangle =
\mathrm{B}_R(P, Q)$. -/
theorem inner_sdpExtractJ_of_optimal {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsSdpPrimalFeasible P Q R X)
    (hopt : ⟪X, sdpObjectiveA n⟫_ℂ = ((uhlmannFidelity P R + uhlmannFidelity Q R : ℝ) : ℂ)) :
    ⟪sdpExtractJ n, X⟫_ℂ = (generalizedBuresDistSq R P Q : ℂ) := by
  rw [eq_sdpOptimalX_of_isSdpPrimalFeasible_of_inner_eq hP hQ hR hX hopt,
    inner_sdpExtractJ_sdpOptimalX hP hQ hR]

end ExtractionIdentities

end Papers.arxiv_2410_04937
