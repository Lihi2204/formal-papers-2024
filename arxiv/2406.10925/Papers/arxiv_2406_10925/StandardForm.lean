module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Ru Lee, "Determination of the
   Hamiltonian from the Equations of Motion with Illustration from Examples", arXiv:2406.10925
   (v1), https://arxiv.org/abs/2406.10925. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_10925/README.md.
-/

public import Papers.arxiv_2406_10925.EvolutionDefs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Standard Companion Form, `P`-Conjugacy Quotient, and Canonical Surgery

Formalization of Theorem 2.2 (`thm:form`), Lemma 3.1 (`lem:surgery`), Remark 3.1
(`rmk:quotient`), and Theorem 2.3 (`thm:surgery`) of Chung-Ru Lee (`arXiv:2406.10925v1`) under
standard Lean axioms:

- Theorem 2.2 (`thm:form`): `isPConj_stdEvolutionMatrix`, `isAdmissible_stdEvolutionMatrix_iff`,
  `satisfiesSecondOrderMotion_stdEvolutionMatrix_iff`, and proof-typo counterexamples
  `not_isUnit_diag_block12_example` and `diag_block12_conj_ne_one_example`.
- Lemma 3.1 (`lem:surgery`): `P`-conjugacy invariance (`motionB1_of_isPConj`,
  `motionB2_of_isPConj`) and trajectory equivalence (`sameAdmissibleMotion_iff_isPConj`,
  `sameSecondOrderMotion_iff_isPConj`).
- Remark 3.1 (`rmk:quotient`): `stabilizer_stdEvolutionMatrix_inter_upperBlockSubgroup`,
  `admissibleQuotientEquiv` onto $M_n(\mathbb{R}) \times \mathrm{GL}_n(\mathbb{R})$,
  `not_in_range_admissibleMotion_zero`, and `invBlock21QuotientEquiv` onto
  $M_n(\mathbb{R}) \times M_n(\mathbb{R})$.
- Theorem 2.3 (`thm:surgery`): `stdEvolutionMatrix_eq_semiCanonical`, `surgeryHamiltonianMatrix`,
  `surgeryEvolutionMatrix`, `allowsCanonicalHamiltonian_of_surgery`, and
  `secondOrderMotion_canonicalHamiltonian_of_surgery`.

## Formalization Notes

- `main.tex` line 353 writes $\mathrm{diag}(M_{12}, \mathbbm{1}_n)$ in place of
  $\mathrm{diag}(M_{21}^{-1}, \mathbbm{1}_n)$ (`not_isUnit_diag_block12_example`,
  `diag_block12_conj_ne_one_example`).
- `main.tex` lines 384–389 writes the codomain of $\mathcal{A}/P$ as $\mathbb{R}^{n \times 2n}$;
  admissibility forces $B_2 \in \mathrm{GL}_n(\mathbb{R})$ (`not_in_range_admissibleMotion_zero`),
  giving `admissibleQuotientEquiv` onto $M_n(\mathbb{R}) \times \mathrm{GL}_n(\mathbb{R})$ (while
  `invBlock21QuotientEquiv` maps onto $M_n(\mathbb{R}) \times M_n(\mathbb{R})$ without
  $M \in \mathrm{GL}_{2n}(\mathbb{R})$).
-/

public section

namespace Papers.arxiv_2406_10925

open Matrix

/-! ### Private block-matrix and invertibility helpers -/

private theorem mul_inv_eq_one_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A (isUnit_iff_isUnit_det A |>.mp hA)

private theorem inv_mul_eq_one_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : A⁻¹ * A = 1 :=
  nonsing_inv_mul A (isUnit_iff_isUnit_det A |>.mp hA)

private theorem isUnit_of_isConj {α : Type*} [Monoid α] {a b : α}
    (h : IsConj a b) (ha : IsUnit a) : IsUnit b := by
  rcases h with ⟨c, hc⟩
  have hbc : b = (c : α) * a * (↑c⁻¹ : α) := by
    calc b = b * ((c : α) * (↑c⁻¹ : α)) := by rw [Units.mul_inv, mul_one]
      _ = (b * (c : α)) * (↑c⁻¹ : α) := (mul_assoc _ _ _).symm
      _ = ((c : α) * a) * (↑c⁻¹ : α) := by rw [hc.eq]
  rw [hbc]; exact (c.isUnit.mul ha).mul (c⁻¹).isUnit

private theorem isUnit_iff_of_isConj {α : Type*} [Monoid α] {a b : α}
    (h : IsConj a b) : IsUnit a ↔ IsUnit b :=
  ⟨isUnit_of_isConj h, isUnit_of_isConj h.symm⟩

private theorem isSymm_inv_of_isUnit {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (hU : IsUnit S) : S⁻¹.IsSymm := by
  have hright : S * (S⁻¹)ᵀ = 1 := by
    calc S * (S⁻¹)ᵀ = Sᵀ * (S⁻¹)ᵀ := by rw [hS.eq]
      _ = (S⁻¹ * S)ᵀ := (transpose_mul S⁻¹ S).symm
      _ = 1 := by rw [inv_mul_eq_one_of_isUnit hU, transpose_one]
  exact (inv_eq_right_inv hright).symm

private theorem conj_upperBlockGL_blocks {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    let Tv : Matrix (Fin n) (Fin n) ℝ := T; let Ti : Matrix (Fin n) (Fin n) ℝ := ↑T⁻¹
    ((↑(upperBlockGL T X)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M *
      ((upperBlockGL T X : GL (Fin n ⊕ Fin n) ℝ) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
    fromBlocks ((Ti * block11 M - Ti * X * block21 M) * Tv)
      ((Ti * block11 M - Ti * X * block21 M) * X + (Ti * block12 M - Ti * X * block22 M))
      (block21 M * Tv) (block21 M * X + block22 M) := by
  intro Tv Ti; rw [coe_upperBlockGL_inv, coe_upperBlockGL]
  conv_lhs => rw [← fromBlocks_blocks M]
  change fromBlocks Ti (-Ti * X) 0 1 *
      fromBlocks (block11 M) (block12 M) (block21 M) (block22 M) * fromBlocks Tv X 0 1 = _
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [neg_mul, zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add, sub_eq_add_neg]

private theorem inv_mul_GL_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (T : GL (Fin n) ℝ) :
    (A * (T : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (↑T⁻¹ : Matrix (Fin n) (Fin n) ℝ) * A⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (T : Matrix (Fin n) (Fin n) ℝ),
    Units.mul_inv T, one_mul, mul_inv_eq_one_of_isUnit hA]

private theorem conj_upperBlockGL_B1_term {n : ℕ}
    (M₁₁ M₂₁ : Matrix (Fin n) (Fin n) ℝ) (h21 : IsUnit M₂₁)
    (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    let Tv : Matrix (Fin n) (Fin n) ℝ := T; let Ti : Matrix (Fin n) (Fin n) ℝ := ↑T⁻¹
    (M₂₁ * Tv) * ((Ti * M₁₁ - Ti * X * M₂₁) * Tv) * (Ti * M₂₁⁻¹) =
      M₂₁ * M₁₁ * M₂₁⁻¹ - M₂₁ * X := by
  intro Tv Ti
  have hc : ∀ C : Matrix (Fin n) (Fin n) ℝ, Tv * (Ti * C) = C := fun C ↦ by
    rw [← Matrix.mul_assoc, Units.mul_inv T, one_mul]
  simp only [sub_mul, mul_sub, Matrix.mul_assoc, hc]
  rw [mul_inv_eq_one_of_isUnit h21, mul_one, ← Matrix.mul_assoc]

/-! ### Theorem 2.2: Standard companion evolution form -/

/-- Theorem 2.2 (`main.tex` lines 238–251): every evolution matrix $M$ with $M_{21} \in
\mathrm{GL}_n(\mathbb{R})$ is $P$-conjugate to `stdEvolutionMatrix (motionB1 M) (motionB2 M)`. -/
theorem isPConj_stdEvolutionMatrix {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h21 : IsUnit (block21 M)) :
    IsPConj M (stdEvolutionMatrix (motionB1 M) (motionB2 M)) := by
  have hmul_inv := mul_inv_eq_one_of_isUnit h21
  obtain ⟨u₂₁, hu₂₁⟩ := h21
  have hinv_eq : (block21 M)⁻¹ = (↑u₂₁⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← hu₂₁]; exact inv_eq_right_inv (Units.mul_inv u₂₁)
  refine isPConj_iff.mpr ⟨u₂₁⁻¹, -(↑u₂₁⁻¹ : Matrix (Fin n) (Fin n) ℝ) * block22 M, ?_⟩
  rw [conj_upperBlockGL_blocks]
  have hinv_u : (↑(u₂₁⁻¹)⁻¹ : Matrix (Fin n) (Fin n) ℝ) = block21 M := by rw [inv_inv, hu₂₁]
  have hl : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      block21 M * B - block21 M * (-(block21 M)⁻¹ * block22 M) * block21 M =
        block21 M * B + block22 M * block21 M := fun B ↦ by
    simp only [mul_neg, neg_mul, sub_neg_eq_add, ← Matrix.mul_assoc, hmul_inv, one_mul]
  have hl2 : block21 M * block12 M - block21 M * (-(block21 M)⁻¹ * block22 M) * block22 M =
      block21 M * block12 M + block22 M * block22 M := by
    simp only [mul_neg, neg_mul, sub_neg_eq_add, ← Matrix.mul_assoc, hmul_inv, one_mul]
  have h11 : (block21 M * block11 M + block22 M * block21 M) * (block21 M)⁻¹ = motionB1 M := by
    rw [motionB1_def, add_mul, Matrix.mul_assoc (block22 M), hmul_inv, mul_one]
  have h12 : (block21 M * block11 M + block22 M * block21 M) * (-(block21 M)⁻¹ * block22 M) +
      (block21 M * block12 M + block22 M * block22 M) = motionB2 M := by
    rw [motionB2_def, add_mul]; simp only [neg_mul, mul_neg]
    have ht : block22 M * block21 M * ((block21 M)⁻¹ * block22 M) = block22 M * block22 M := by
      rw [← Matrix.mul_assoc (block22 M * block21 M), Matrix.mul_assoc (block22 M),
        hmul_inv, mul_one]
    simp only [← Matrix.mul_assoc] at ht ⊢; rw [ht]; abel
  have h22 : block21 M * (-(block21 M)⁻¹ * block22 M) + block22 M = 0 := by
    rw [neg_mul, mul_neg, ← Matrix.mul_assoc, hmul_inv, one_mul, neg_add_cancel]
  rw [stdEvolutionMatrix_def, hinv_u, ← hinv_eq, hl, hl2, h11, h12, hmul_inv, h22]

/-- `M` is $\mathrm{GL}_{2n}(\mathbb{R})$-conjugate to its standard companion matrix. -/
theorem isConj_stdEvolutionMatrix {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h21 : IsUnit (block21 M)) :
    IsConj M (stdEvolutionMatrix (motionB1 M) (motionB2 M)) :=
  (isPConj_stdEvolutionMatrix h21).isConj

/-- Passing from `M` to `stdEvolutionMatrix (motionB1 M) (motionB2 M)` preserves admissibility. -/
theorem isAdmissible_stdEvolutionMatrix_iff {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h21 : IsUnit (block21 M)) :
    IsAdmissible (stdEvolutionMatrix (motionB1 M) (motionB2 M)) ↔ IsAdmissible M := by
  have hconj := isConj_stdEvolutionMatrix h21
  rw [isAdmissible_iff, isAdmissible_iff, block21_stdEvolutionMatrix]
  exact ⟨fun ⟨hu, _⟩ ↦ ⟨(isUnit_iff_of_isConj hconj).mpr hu, h21⟩,
    fun ⟨hu, _⟩ ↦ ⟨(isUnit_iff_of_isConj hconj).mp hu, isUnit_one⟩⟩

/-- For an admissible matrix `M`, `motionB2 M` is invertible. -/
theorem isUnit_motionB2_of_isAdmissible {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsAdmissible M) :
    IsUnit (motionB2 M) := by
  rw [← isUnit_stdEvolutionMatrix_iff (motionB1 M) (motionB2 M)]
  exact (isAdmissible_iff.mp ((isAdmissible_stdEvolutionMatrix_iff
    (isAdmissible_iff.mp hM).2).mpr hM)).1

/-- `phaseVec (p t) (x t)` solves $\dot{\xi} = M_{\mathrm{std}}(B_1, B_2)\,\xi$ iff $\mathbf{x}$
solves $\ddot{\mathbf{x}} - B_1 \dot{\mathbf{x}} - B_2 \mathbf{x} = 0$ and
$\mathbf{p} = \dot{\mathbf{x}}$. -/
theorem satisfiesFirstOrderEvolution_stdEvolutionMatrix_iff {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (p x : ℝ → Fin n → ℝ) :
    SatisfiesFirstOrderEvolution (stdEvolutionMatrix B₁ B₂) (fun t ↦ phaseVec (p t) (x t)) ↔
      SatisfiesSecondOrderMotion B₁ B₂ x ∧ ∀ t, p t = deriv x t := by
  constructor
  · intro h1
    have h2 : SatisfiesSecondOrderMotion B₁ B₂ x := by
      simpa using satisfiesSecondOrderMotion_of_firstOrder
        (M := stdEvolutionMatrix B₁ B₂) (by simp) h1
    obtain ⟨ξ', hderiv, heq⟩ := satisfiesFirstOrderEvolution_iff.mp h1
    refine ⟨h2, fun t ↦ ?_⟩
    have hx_d : HasDerivAt x (positionCoord (ξ' t)) t := by
      simpa [positionCoord_phaseVec] using hasDerivAt_positionCoord (hderiv t)
    have hpos : positionCoord (ξ' t) = p t := by
      rw [heq t, positionCoord_mulVec, block21_stdEvolutionMatrix, block22_stdEvolutionMatrix,
        one_mulVec, zero_mulVec, add_zero]
    rw [hpos] at hx_d; exact hx_d.deriv.symm
  · rintro ⟨hx, hp⟩
    have hp_fn : p = deriv x := funext hp; subst hp_fn
    obtain ⟨x', x'', hx_d, hx'_d, hode⟩ := satisfiesSecondOrderMotion_iff.mp hx
    have hx'_eq : x' = deriv x := funext fun t ↦ (hx_d t).deriv.symm; subst hx'_eq
    refine satisfiesFirstOrderEvolution_iff.mpr
      ⟨fun t ↦ phaseVec (x'' t) (deriv x t),
        fun t ↦ hasDerivAt_phaseVec (hx'_d t) (hx_d t), fun t ↦ ?_⟩
    rw [stdEvolutionMatrix_def, fromBlocks_mulVec_phaseVec, one_mulVec, zero_mulVec, add_zero]
    have hx'' : x'' t = B₁ *ᵥ deriv x t + B₂ *ᵥ x t := by
      ext i; have hi := congrFun (hode t) i
      simp only [Pi.sub_apply, Pi.zero_apply] at hi; simp only [Pi.add_apply]; linarith
    dsimp only; rw [hx'']

/-- Equivalence between second-order solutions of $\ddot{\mathbf{x}} - B_1 \dot{\mathbf{x}} -
B_2 \mathbf{x} = 0$ and first-order solutions of $\dot{\xi} = M_{\mathrm{std}}(B_1, B_2)\,\xi$
(`main.tex` Theorem 2.2, lines 242–249). -/
theorem satisfiesSecondOrderMotion_stdEvolutionMatrix_iff {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ) :
    SatisfiesSecondOrderMotion B₁ B₂ x ↔
      ∃ p : ℝ → Fin n → ℝ,
        SatisfiesFirstOrderEvolution (stdEvolutionMatrix B₁ B₂)
          (fun t ↦ phaseVec (p t) (x t)) :=
  ⟨fun hx ↦ ⟨deriv x, (satisfiesFirstOrderEvolution_stdEvolutionMatrix_iff B₁ B₂ (deriv x) x).mpr
      ⟨hx, fun _ ↦ rfl⟩⟩,
    fun ⟨p, hp⟩ ↦ ((satisfiesFirstOrderEvolution_stdEvolutionMatrix_iff B₁ B₂ p x).mp hp).1⟩

/-- Proof-typo counterexample (`main.tex` line 353): $M = \begin{pmatrix} 1 & 0 \\ 1 & 1
\end{pmatrix}$ ($n = 1$) is admissible, yet $\mathrm{diag}(M_{12}, \mathbbm{1}_1)$ is singular. -/
theorem not_isUnit_diag_block12_example :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 1 0 1 1
    IsAdmissible M ∧ ¬ IsUnit (fromBlocks (block12 M)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro M
  refine ⟨isAdmissible_iff.mpr ⟨⟨⟨M, fromBlocks 1 0 (-1) 1,
    by simp [M, fromBlocks_multiply, fromBlocks_one],
    by simp [M, fromBlocks_multiply, fromBlocks_one]⟩, rfl⟩,
    by rw [block21_fromBlocks]; exact isUnit_one⟩, fun ⟨U, hU⟩ ↦ ?_⟩
  have hmul : fromBlocks (block12 M) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (↑U⁻¹ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 1 := by
    rw [← hU]; exact Units.mul_inv U
  have h00 := congrFun (congrFun hmul (Sum.inl 0)) (Sum.inl 0)
  simp [M, Matrix.mul_apply, Fintype.sum_sum_type] at h00

/-- Second proof-typo counterexample (`main.tex` line 353): $M = \begin{pmatrix} 1 & 1 \\ 2 & 1
\end{pmatrix}$ ($n = 1$) is admissible with $M_{12}$ invertible, yet conjugating $M$ by
$\mathrm{diag}(M_{12}, \mathbbm{1}_1)$ preserves $M_{21} = 2 \neq 1$. -/
theorem diag_block12_conj_ne_one_example :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 1 1 2 1
    let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks (block12 M) 0 0 1
    IsAdmissible M ∧ IsUnit (block12 M) ∧ IsUnit C ∧
      block21 (C * M * C⁻¹) = 2 ∧ block21 (C⁻¹ * M * C) = 2 ∧
      (2 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 1 := by
  intro M C
  have hC1 : C = 1 := by simp [C, M, fromBlocks_one]
  have h2_eq : (2 : Matrix (Fin 1) (Fin 1) ℝ) = 1 + 1 := (one_add_one_eq_two).symm
  have hMu : IsUnit M := by
    refine ⟨⟨M, fromBlocks (-1) 1 2 (-1), ?_, ?_⟩, rfl⟩ <;>
      · simp only [M, fromBlocks_multiply, h2_eq]; rw [← fromBlocks_one]
        congr 1 <;> ext i j <;> simp [Matrix.one_apply, Subsingleton.elim i j]
  have h2u : IsUnit (2 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine ⟨⟨(2 : Matrix (Fin 1) (Fin 1) ℝ), (1 / 2 : ℝ) • 1, ?_, ?_⟩, rfl⟩ <;>
      · ext i j; simp [h2_eq, Matrix.one_apply, Subsingleton.elim i j]; norm_num
  refine ⟨isAdmissible_iff.mpr ⟨hMu, by simpa [M] using h2u⟩,
    by simp [M], by rw [hC1]; exact isUnit_one,
    by rw [hC1, inv_one, one_mul, mul_one]; simp [M],
    by rw [hC1, inv_one, one_mul, mul_one]; simp [M], fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  rw [h2_eq, Matrix.add_apply, Matrix.one_apply] at h00; norm_num at h00

/-! ### Lemma 3.1: `P`-conjugacy invariance and equivalence -/

/-- $P$-conjugacy preserves invertibility of $M_{21}$. -/
theorem isUnit_block21_of_isPConj {n : ℕ}
    {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hP : IsPConj M W) (hM : IsUnit (block21 M)) : IsUnit (block21 W) := by
  obtain ⟨T, X, rfl⟩ := isPConj_iff.mp hP
  rw [conj_upperBlockGL_blocks, block21_fromBlocks]; exact hM.mul T.isUnit

/-- $P$-conjugacy preserves admissibility (`IsAdmissible`). -/
theorem isAdmissible_of_isPConj {n : ℕ}
    {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hP : IsPConj M W) (hM : IsAdmissible M) : IsAdmissible W :=
  isAdmissible_iff.mpr ⟨(isUnit_iff_of_isConj hP.isConj).mp (isAdmissible_iff.mp hM).1,
    isUnit_block21_of_isPConj hP (isAdmissible_iff.mp hM).2⟩

/-- $P$-conjugacy preserves `motionB1`. -/
theorem motionB1_of_isPConj {n : ℕ}
    {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hP : IsPConj M W) (hM : IsUnit (block21 M)) : motionB1 W = motionB1 M := by
  obtain ⟨T, X, rfl⟩ := isPConj_iff.mp hP
  rw [conj_upperBlockGL_blocks, motionB1_def, motionB1_def]
  simp only [block11_fromBlocks, block21_fromBlocks, block22_fromBlocks]
  rw [inv_mul_GL_eq hM T, conj_upperBlockGL_B1_term (block11 M) (block21 M) hM T X]; abel

/-- $P$-conjugacy preserves `motionB2`. -/
theorem motionB2_of_isPConj {n : ℕ}
    {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hP : IsPConj M W) (hM : IsUnit (block21 M)) : motionB2 W = motionB2 M := by
  obtain ⟨T, X, rfl⟩ := isPConj_iff.mp hP
  have hinv_mul := inv_mul_eq_one_of_isUnit hM
  let Tv : Matrix (Fin n) (Fin n) ℝ := T; let Ti : Matrix (Fin n) (Fin n) ℝ := ↑T⁻¹
  have hc : ∀ C : Matrix (Fin n) (Fin n) ℝ, Tv * (Ti * C) = C := fun C ↦ by
    rw [← Matrix.mul_assoc, Units.mul_inv T, one_mul]
  rw [conj_upperBlockGL_blocks, motionB2_def, motionB2_def]
  simp only [block11_fromBlocks, block12_fromBlocks, block21_fromBlocks, block22_fromBlocks]
  rw [inv_mul_GL_eq hM T, conj_upperBlockGL_B1_term (block11 M) (block21 M) hM T X]
  have hA : (block21 M * Tv) * ((Ti * block11 M - Ti * X * block21 M) * X +
      (Ti * block12 M - Ti * X * block22 M)) =
      block21 M * block11 M * X - block21 M * X * block21 M * X +
        block21 M * block12 M - block21 M * X * block22 M := by
    simp only [mul_add, mul_sub, sub_mul, Matrix.mul_assoc, hc]
    simp only [← Matrix.mul_assoc]; abel
  have hB : (block21 M * block11 M * (block21 M)⁻¹ - block21 M * X) *
      (block21 M * X + block22 M) =
      block21 M * block11 M * X + block21 M * block11 M * (block21 M)⁻¹ * block22 M -
        block21 M * X * block21 M * X - block21 M * X * block22 M := by
    simp only [sub_mul, mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (block21 M)⁻¹ (block21 M) X, hinv_mul, one_mul]
    simp only [← Matrix.mul_assoc]; abel
  rw [hA, hB]; abel

/-- Equal $(B_1, B_2)$ is equivalent to $P$-conjugacy whenever $M_{21}, W_{21}$ are invertible. -/
theorem eq_motionB_iff_isPConj {n : ℕ}
    {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : IsUnit (block21 M)) (hW : IsUnit (block21 W)) :
    (motionB1 M = motionB1 W ∧ motionB2 M = motionB2 W) ↔ IsPConj M W := by
  constructor
  · rintro ⟨h1, h2⟩
    have hMP := isPConj_stdEvolutionMatrix hM; have hWP := isPConj_stdEvolutionMatrix hW
    rw [← h1, ← h2] at hWP; exact hMP.trans hWP.symm
  · intro hP; exact ⟨(motionB1_of_isPConj hP hM).symm, (motionB2_of_isPConj hP hM).symm⟩

/-- $P$-conjugate admissible systems share identical second-order solution trajectories. -/
theorem sameSecondOrderMotion_of_isPConj {n : ℕ}
    {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : IsAdmissible M) (_hW : IsAdmissible W) (hP : IsPConj M W) (x : ℝ → Fin n → ℝ) :
    SatisfiesSecondOrderMotion (motionB1 M) (motionB2 M) x ↔
      SatisfiesSecondOrderMotion (motionB1 W) (motionB2 W) x := by
  rw [motionB1_of_isPConj hP (isAdmissible_iff.mp hM).2,
    motionB2_of_isPConj hP (isAdmissible_iff.mp hM).2]

/-- Two admissible evolution systems have equal $(B_1, B_2)$ iff they are $P$-conjugate
(`main.tex` Lemma 3.1, lines 360–380). -/
theorem sameAdmissibleMotion_iff_isPConj {n : ℕ}
    {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : IsAdmissible M) (hW : IsAdmissible W) :
    (motionB1 M = motionB1 W ∧ motionB2 M = motionB2 W) ↔ IsPConj M W :=
  eq_motionB_iff_isPConj (isAdmissible_iff.mp hM).2 (isAdmissible_iff.mp hW).2

private theorem exists_secondOrderMotion_init {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (v₀ x₀ : Fin n → ℝ) :
    ∃ x : ℝ → Fin n → ℝ, SatisfiesSecondOrderMotion B₁ B₂ x ∧ x 0 = x₀ ∧
      ∃ x' x'' : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧
        (∀ t, HasDerivAt x' (x'' t) t) ∧ x' 0 = v₀ ∧ x'' 0 = B₁ *ᵥ v₀ + B₂ *ᵥ x₀ := by
  let _ := Matrix.linftyOpNormedRing (n := Fin n ⊕ Fin n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n ⊕ Fin n) (α := ℝ)
  let _ := Matrix.linftyOpCompleteSpace (R := ℝ) (p := Fin n ⊕ Fin n) (q := Fin n ⊕ Fin n)
  let A := stdEvolutionMatrix B₁ B₂; let ξ₀ : PhaseSpace n := phaseVec v₀ x₀
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →L[ℝ] PhaseSpace n :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M *ᵥ ξ₀, map_add' := fun M N ↦ add_mulVec M N ξ₀,
        map_smul' := fun c M ↦ smul_mulVec c M ξ₀ }
      ‖ξ₀‖ (fun M ↦ by rw [mul_comm]; exact Matrix.linfty_opNorm_mulVec M ξ₀)
  let ξ : ℝ → PhaseSpace n := fun t ↦ NormedSpace.exp (t • A) *ᵥ ξ₀
  have hξ_d : ∀ t : ℝ, HasDerivAt ξ (A *ᵥ ξ t) t := fun t ↦
    (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)).congr_deriv
      (by dsimp [L, ξ]; rw [mulVec_mulVec]; rfl)
  have hξ0 : ξ 0 = ξ₀ := by simp [ξ, zero_smul, NormedSpace.exp_zero, one_mulVec]
  let x : ℝ → Fin n → ℝ := fun t ↦ positionCoord (ξ t)
  let x' : ℝ → Fin n → ℝ := fun t ↦ momentumCoord (ξ t)
  let x'' : ℝ → Fin n → ℝ := fun t ↦ momentumCoord (A *ᵥ ξ t)
  have hx_d : ∀ t, HasDerivAt x (x' t) t := fun t ↦ by
    have hpos : positionCoord (A *ᵥ ξ t) = x' t := by
      rw [← phaseVec_momentum_position (ξ t), positionCoord_mulVec,
        block21_stdEvolutionMatrix, block22_stdEvolutionMatrix, one_mulVec, zero_mulVec, add_zero]
    simpa [hpos] using hasDerivAt_positionCoord (hξ_d t)
  have hx'_d : ∀ t, HasDerivAt x' (x'' t) t := fun t ↦ hasDerivAt_momentumCoord (hξ_d t)
  have hode : ∀ t, x'' t - B₁ *ᵥ x' t - B₂ *ᵥ x t = 0 := fun t ↦ by
    have hm : x'' t = B₁ *ᵥ x' t + B₂ *ᵥ x t := by
      dsimp [x'', x', x]
      conv_lhs => rw [← phaseVec_momentum_position (ξ t), momentumCoord_mulVec,
        block11_stdEvolutionMatrix, block12_stdEvolutionMatrix]
    rw [hm]; abel
  refine ⟨x, satisfiesSecondOrderMotion_iff.mpr ⟨x', x'', hx_d, hx'_d, hode⟩,
    by dsimp [x]; rw [hξ0]; exact positionCoord_phaseVec v₀ x₀, x', x'', hx_d, hx'_d,
    by dsimp [x']; rw [hξ0]; exact momentumCoord_phaseVec v₀ x₀,
    by dsimp [x'']; rw [hξ0, momentumCoord_mulVec, block11_stdEvolutionMatrix,
      block12_stdEvolutionMatrix]⟩

/-- Two second-order equations share the same solution trajectories iff $(B_1, B_2) =
(B_1', B_2')$. -/
theorem eq_motionB_iff_forall_satisfiesSecondOrderMotion {n : ℕ}
    (B₁ B₂ B₁' B₂' : Matrix (Fin n) (Fin n) ℝ) :
    (B₁ = B₁' ∧ B₂ = B₂') ↔
      ∀ x : ℝ → Fin n → ℝ,
        SatisfiesSecondOrderMotion B₁ B₂ x ↔ SatisfiesSecondOrderMotion B₁' B₂' x := by
  refine ⟨by rintro ⟨rfl, rfl⟩ x; exact Iff.rfl, fun hall ↦ ?_⟩
  have heval : ∀ v₀ x₀ : Fin n → ℝ, B₁ *ᵥ v₀ + B₂ *ᵥ x₀ = B₁' *ᵥ v₀ + B₂' *ᵥ x₀ := by
    intro v₀ x₀
    obtain ⟨x, hx, hx0, x', x'', hx_d, hx'_d, hx'0, hx''0⟩ :=
      exists_secondOrderMotion_init B₁ B₂ v₀ x₀
    obtain ⟨y', y'', hy_d, hy'_d, hyode⟩ := satisfiesSecondOrderMotion_iff.mp ((hall x).mp hx)
    have hy'eq : y' = x' := funext fun t ↦ (hy_d t).unique (hx_d t)
    rw [hy'eq] at hy'_d hyode
    have hy''0 : y'' 0 = x'' 0 := (hy'_d 0).unique (hx'_d 0)
    have hode0 : y'' 0 = B₁' *ᵥ x' 0 + B₂' *ᵥ x 0 := by
      ext i; have hi := congrFun (hyode 0) i
      simp only [Pi.sub_apply, Pi.zero_apply] at hi; simp only [Pi.add_apply]; linarith
    rw [← hx''0, ← hy''0, hode0, hx'0, hx0]
  exact ⟨by ext i j; simpa [mulVec_single] using congrFun (heval (Pi.single j 1) 0) i,
    by ext i j; simpa [mulVec_single] using congrFun (heval 0 (Pi.single j 1)) i⟩

/-- Full ODE-trajectory equivalence form of Lemma 3.1: two admissible systems share the same
second-order solution trajectories iff they are $P$-conjugate. -/
theorem sameSecondOrderMotion_iff_isPConj {n : ℕ}
    {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : IsAdmissible M) (hW : IsAdmissible W) :
    (∀ x : ℝ → Fin n → ℝ,
        SatisfiesSecondOrderMotion (motionB1 M) (motionB2 M) x ↔
          SatisfiesSecondOrderMotion (motionB1 W) (motionB2 W) x) ↔
      IsPConj M W := by
  rw [← eq_motionB_iff_forall_satisfiesSecondOrderMotion, sameAdmissibleMotion_iff_isPConj hM hW]

/-! ### Remark 3.1: Stabilizer triviality and the `A / P` quotient bijection -/

/-- Type of admissible $2n \times 2n$ evolution matrices $\mathcal{A}$ (`main.tex` line 382). -/
abbrev AdmissibleMatrix (n : ℕ) : Type :=
  {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ // IsAdmissible M}

/-- Setoid of $P$-conjugacy on `AdmissibleMatrix n`. -/
def admissiblePSetoid (n : ℕ) : Setoid (AdmissibleMatrix n) where
  r M W := IsPConj M.1 W.1
  iseqv := ⟨fun M ↦ IsPConj.refl M.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] theorem admissiblePSetoid_r_iff {n : ℕ} (M W : AdmissibleMatrix n) :
    (admissiblePSetoid n).r M W ↔ IsPConj M.1 W.1 := by rfl

theorem admissibleQuotient_mk_eq_iff {n : ℕ} (M W : AdmissibleMatrix n) :
    Quotient.mk (admissiblePSetoid n) M = Quotient.mk (admissiblePSetoid n) W ↔
      IsPConj M.1 W.1 := Quotient.eq

/-- Remark 3.1 (`main.tex` line 389): the stabilizer of `stdEvolutionMatrix B₁ B₂` intersects
$P = \mathrm{upperBlockSubgroup}\,n$ trivially. -/
theorem stabilizer_stdEvolutionMatrix_inter_upperBlockSubgroup {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) {g : GL (Fin n ⊕ Fin n) ℝ}
    (hg : g ∈ upperBlockSubgroup n)
    (hstab : ((↑g⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
        stdEvolutionMatrix B₁ B₂ * (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      stdEvolutionMatrix B₁ B₂) : g = 1 := by
  obtain ⟨T, X, rfl⟩ := mem_upperBlockSubgroup_iff.mp hg
  rw [conj_upperBlockGL_blocks] at hstab
  have h21 := congrArg block21 hstab; have h22 := congrArg block22 hstab
  simp only [block21_fromBlocks, block22_fromBlocks, block21_stdEvolutionMatrix,
    block22_stdEvolutionMatrix, one_mul, add_zero] at h21 h22
  have hT : T = 1 := Units.ext h21; rw [hT, h22, upperBlockGL_one]

/-- Section mapping $(B_1, B_2) \in M_n(\mathbb{R}) \times \mathrm{GL}_n(\mathbb{R})$ to
`stdEvolutionMatrix B₁ B₂` (`main.tex` line 391). -/
def stdEvolutionSection {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ × GL (Fin n) ℝ) :
    AdmissibleMatrix n :=
  ⟨stdEvolutionMatrix p.1 (p.2 : Matrix (Fin n) (Fin n) ℝ), isAdmissible_iff.mpr
    ⟨(isUnit_stdEvolutionMatrix_iff p.1 (p.2 : Matrix (Fin n) (Fin n) ℝ)).mpr p.2.isUnit,
      by simp⟩⟩

theorem stdEvolutionSection_def {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ × GL (Fin n) ℝ) :
    (stdEvolutionSection p).1 = stdEvolutionMatrix p.1 (p.2 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp] theorem val_stdEvolutionSection {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ × GL (Fin n) ℝ) :
    (stdEvolutionSection p).1 = stdEvolutionMatrix p.1 (p.2 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- `motionB2 M` bundled in `GL (Fin n) ℝ` for admissible `M`. -/
noncomputable def motionB2GL {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsAdmissible M) : GL (Fin n) ℝ :=
  (isUnit_motionB2_of_isAdmissible hM).unit

theorem motionB2GL_def {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsAdmissible M) :
    motionB2GL hM = (isUnit_motionB2_of_isAdmissible hM).unit := by rfl

@[simp] theorem coe_motionB2GL {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsAdmissible M) :
    (motionB2GL hM : Matrix (Fin n) (Fin n) ℝ) = motionB2 M :=
  (isUnit_motionB2_of_isAdmissible hM).unit_spec

/-- Quotient bijection $\mathcal{A}/P \simeq M_n(\mathbb{R}) \times \mathrm{GL}_n(\mathbb{R})$
(`main.tex` Remark 3.1, lines 381–391). -/
noncomputable def admissibleQuotientEquiv (n : ℕ) :
    Quotient (admissiblePSetoid n) ≃ Matrix (Fin n) (Fin n) ℝ × GL (Fin n) ℝ where
  toFun := Quotient.lift (fun M : AdmissibleMatrix n ↦ (motionB1 M.1, motionB2GL M.2)) (by
    intro M W hMW; have hM21 := (isAdmissible_iff.mp M.2).2
    refine Prod.ext (motionB1_of_isPConj hMW hM21).symm (Units.ext ?_)
    simp only [coe_motionB2GL]; exact (motionB2_of_isPConj hMW hM21).symm)
  invFun p := Quotient.mk (admissiblePSetoid n) (stdEvolutionSection p)
  left_inv q := Quotient.inductionOn q fun M ↦ Quotient.sound (by
    change IsPConj (stdEvolutionSection (motionB1 M.1, motionB2GL M.2)).1 M.1
    rw [val_stdEvolutionSection, coe_motionB2GL]
    exact (isPConj_stdEvolutionMatrix (isAdmissible_iff.mp M.2).2).symm)
  right_inv p := by rcases p with ⟨B₁, B₂⟩; exact Prod.ext (by simp) (Units.ext (by simp))

@[simp] theorem admissibleQuotientEquiv_mk {n : ℕ} (M : AdmissibleMatrix n) :
    admissibleQuotientEquiv n (Quotient.mk (admissiblePSetoid n) M) =
      (motionB1 M.1, motionB2GL M.2) := by rfl

@[simp] theorem admissibleQuotientEquiv_symm_apply {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℝ × GL (Fin n) ℝ) :
    (admissibleQuotientEquiv n).symm p =
      Quotient.mk (admissiblePSetoid n) (stdEvolutionSection p) := by rfl

theorem admissibleQuotientEquiv_mk_fst {n : ℕ} (M : AdmissibleMatrix n) :
    (admissibleQuotientEquiv n (Quotient.mk (admissiblePSetoid n) M)).1 = motionB1 M.1 := by simp

theorem admissibleQuotientEquiv_mk_snd_coe {n : ℕ} (M : AdmissibleMatrix n) :
    ((admissibleQuotientEquiv n (Quotient.mk (admissiblePSetoid n) M)).2 :
      Matrix (Fin n) (Fin n) ℝ) = motionB2 M.1 := by simp

/-- `(0, 0)` is not in the range of `(motionB1 M.1, motionB2 M.1)` on `AdmissibleMatrix 1`. -/
theorem not_in_range_admissibleMotion_zero :
    ¬ ∃ M : AdmissibleMatrix 1, motionB1 M.1 = 0 ∧ motionB2 M.1 = 0 := by
  rintro ⟨M, _, h2⟩
  obtain ⟨U, hU⟩ := isUnit_motionB2_of_isAdmissible M.2
  have hmul : (U : Matrix (Fin 1) (Fin 1) ℝ) * (↑U⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    Units.mul_inv U
  rw [hU, h2, zero_mul] at hmul; simpa using congrFun (congrFun hmul 0) 0

/-- Matrices with invertible bottom-left block $M_{21} \in \mathrm{GL}_n(\mathbb{R})$. -/
abbrev InvBlock21Matrix (n : ℕ) : Type :=
  {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ // IsUnit (block21 M)}

/-- Setoid of $P$-conjugacy on `InvBlock21Matrix n`. -/
def invBlock21PSetoid (n : ℕ) : Setoid (InvBlock21Matrix n) where
  r M W := IsPConj M.1 W.1
  iseqv := ⟨fun M ↦ IsPConj.refl M.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] theorem invBlock21PSetoid_r_iff {n : ℕ} (M W : InvBlock21Matrix n) :
    (invBlock21PSetoid n).r M W ↔ IsPConj M.1 W.1 := by rfl

/-- Section from $M_n(\mathbb{R}) \times M_n(\mathbb{R})$ into `InvBlock21Matrix n`. -/
def invBlock21Section {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :
    InvBlock21Matrix n := ⟨stdEvolutionMatrix p.1 p.2, by simp⟩

@[simp] theorem val_invBlock21Section {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :
    (invBlock21Section p).1 = stdEvolutionMatrix p.1 p.2 := by rfl

/-- Dropping $M \in \mathrm{GL}_{2n}(\mathbb{R})$, $\{M \mid M_{21} \in \mathrm{GL}_n(\mathbb{R})\}
/ P$ bijects onto $M_n(\mathbb{R}) \times M_n(\mathbb{R})$. -/
noncomputable def invBlock21QuotientEquiv (n : ℕ) :
    Quotient (invBlock21PSetoid n) ≃ Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ where
  toFun := Quotient.lift (fun M : InvBlock21Matrix n ↦ (motionB1 M.1, motionB2 M.1)) (by
    intro M W hMW
    exact Prod.ext (motionB1_of_isPConj hMW M.2).symm (motionB2_of_isPConj hMW M.2).symm)
  invFun p := Quotient.mk (invBlock21PSetoid n) (invBlock21Section p)
  left_inv q := Quotient.inductionOn q fun M ↦ Quotient.sound (by
    change IsPConj (invBlock21Section (motionB1 M.1, motionB2 M.1)).1 M.1
    rw [val_invBlock21Section]; exact (isPConj_stdEvolutionMatrix M.2).symm)
  right_inv p := by rcases p with ⟨B₁, B₂⟩; simp [invBlock21Section]

@[simp] theorem invBlock21QuotientEquiv_mk {n : ℕ} (M : InvBlock21Matrix n) :
    invBlock21QuotientEquiv n (Quotient.mk (invBlock21PSetoid n) M) =
      (motionB1 M.1, motionB2 M.1) := by rfl

@[simp] theorem invBlock21QuotientEquiv_symm_apply {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :
    (invBlock21QuotientEquiv n).symm p =
      Quotient.mk (invBlock21PSetoid n) (invBlock21Section p) := by rfl

/-! ### Theorem 2.3: Semi-canonical decomposition and canonical symplectic surgery -/

/-- Alternating factor $\begin{pmatrix} A_1 & -S_1^{-1} \\ S_1^{-1} & 0 \end{pmatrix}$ in eq.
`\label{eq:semi-canonical}`. -/
noncomputable def semiCanonicalSkew {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks A₁ (-S₁⁻¹) S₁⁻¹ 0

theorem semiCanonicalSkew_def {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    semiCanonicalSkew S₁ A₁ = fromBlocks A₁ (-S₁⁻¹) S₁⁻¹ 0 := by rfl

@[simp] theorem block11_semiCanonicalSkew {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    block11 (semiCanonicalSkew S₁ A₁) = A₁ := by simp [semiCanonicalSkew_def]
@[simp] theorem block12_semiCanonicalSkew {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    block12 (semiCanonicalSkew S₁ A₁) = -S₁⁻¹ := by simp [semiCanonicalSkew_def]
@[simp] theorem block21_semiCanonicalSkew {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    block21 (semiCanonicalSkew S₁ A₁) = S₁⁻¹ := by simp [semiCanonicalSkew_def]
@[simp] theorem block22_semiCanonicalSkew {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    block22 (semiCanonicalSkew S₁ A₁) = 0 := by simp [semiCanonicalSkew_def]

/-- Symmetric factor $\begin{pmatrix} S_1 & 0 \\ 0 & -S_1 B_2 \end{pmatrix}$ in eq.
`\label{eq:semi-canonical}`. -/
def semiCanonicalSymm {n : ℕ} (S₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks S₁ 0 0 (-S₁ * B₂)

theorem semiCanonicalSymm_def {n : ℕ} (S₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    semiCanonicalSymm S₁ B₂ = fromBlocks S₁ 0 0 (-S₁ * B₂) := by rfl

@[simp] theorem block11_semiCanonicalSymm {n : ℕ} (S₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block11 (semiCanonicalSymm S₁ B₂) = S₁ := by simp [semiCanonicalSymm_def]
@[simp] theorem block12_semiCanonicalSymm {n : ℕ} (S₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block12 (semiCanonicalSymm S₁ B₂) = 0 := by simp [semiCanonicalSymm_def]
@[simp] theorem block21_semiCanonicalSymm {n : ℕ} (S₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block21 (semiCanonicalSymm S₁ B₂) = 0 := by simp [semiCanonicalSymm_def]
@[simp] theorem block22_semiCanonicalSymm {n : ℕ} (S₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block22 (semiCanonicalSymm S₁ B₂) = -S₁ * B₂ := by simp [semiCanonicalSymm_def]

/-- Semi-canonical matrix factorization (`main.tex` lines 402–408). -/
theorem stdEvolutionMatrix_eq_semiCanonical {n : ℕ}
    {B₁ B₂ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁ = A₁ * S₁) (hS₁ : IsUnit S₁) :
    stdEvolutionMatrix B₁ B₂ = semiCanonicalSkew S₁ A₁ * semiCanonicalSymm S₁ B₂ := by
  have hinv := inv_mul_eq_one_of_isUnit hS₁
  rw [stdEvolutionMatrix_def, semiCanonicalSkew_def, semiCanonicalSymm_def, fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_add, zero_mul, neg_mul, mul_neg, neg_neg, neg_zero,
    ← Matrix.mul_assoc, hinv, one_mul, hB₁]

/-- `semiCanonicalSkew S₁ A₁` is alternating when `A₁` is alternating and `S₁` is symmetric
invertible. -/
theorem isAlternating_semiCanonicalSkew {n : ℕ} {S₁ A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) :
    (semiCanonicalSkew S₁ A₁).IsAlternating := by
  have hSinv := isSymm_inv_of_isUnit hS₁ hUnit
  rw [isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [semiCanonicalSkew_def, fromBlocks_transpose, fromBlocks_neg, hA₁.transpose_eq_neg,
      transpose_neg, hSinv.eq, transpose_zero, neg_zero, neg_neg]
  · cases i with
    | inl i => simp [semiCanonicalSkew_def, hA₁.diag_eq_zero i]
    | inr i => simp [semiCanonicalSkew_def]

/-- `semiCanonicalSkew S₁ A₁` is invertible whenever `S₁` is invertible. -/
theorem isUnit_semiCanonicalSkew {n : ℕ} {S₁ A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hUnit : IsUnit S₁) : IsUnit (semiCanonicalSkew S₁ A₁) := by
  have hmul := mul_inv_eq_one_of_isUnit hUnit; have hinv := inv_mul_eq_one_of_isUnit hUnit
  refine ⟨⟨semiCanonicalSkew S₁ A₁, fromBlocks 0 S₁ (-S₁) (S₁ * A₁ * S₁), ?_, ?_⟩, rfl⟩
  · rw [semiCanonicalSkew_def, fromBlocks_multiply, ← fromBlocks_one]
    simp only [mul_zero, zero_mul, neg_mul, mul_neg, neg_neg, neg_zero, zero_add, add_zero]
    rw [← Matrix.mul_assoc S₁⁻¹ (S₁ * A₁) S₁, ← Matrix.mul_assoc S₁⁻¹ S₁ A₁, hinv, one_mul,
      add_neg_cancel]
  · rw [semiCanonicalSkew_def, fromBlocks_multiply, ← fromBlocks_one]
    simp only [zero_mul, mul_zero, neg_mul, mul_neg, neg_neg, neg_zero, zero_add, add_zero]
    rw [Matrix.mul_assoc (S₁ * A₁) S₁ S₁⁻¹, hmul, mul_one, neg_add_cancel]

/-- `semiCanonicalSymm S₁ B₂` is symmetric whenever `S₁` and `S₁ * B₂` are symmetric. -/
theorem isSymm_semiCanonicalSymm {n : ℕ} {S₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.IsSymm) (hS₂ : (S₁ * B₂).IsSymm) : (semiCanonicalSymm S₁ B₂).IsSymm := by
  rw [semiCanonicalSymm_def]; refine IsSymm.fromBlocks hS₁ transpose_zero ?_
  rw [neg_mul]; exact hS₂.neg

/-- `stdEvolutionMatrix B₁ B₂` allows a quadratic Hamiltonian under Theorem 2.3's hypotheses. -/
theorem allowsHamiltonian_stdEvolutionMatrix_of_surgery {n : ℕ}
    {B₁ B₂ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁ = A₁ * S₁) (hA₁ : A₁.IsAlternating)
    (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) (hS₂ : (S₁ * B₂).IsSymm) :
    AllowsHamiltonian (stdEvolutionMatrix B₁ B₂) := by
  rw [allowsHamiltonian_iff_exists_isAlternating_isUnit_isSymm]
  exact ⟨semiCanonicalSkew S₁ A₁, semiCanonicalSymm S₁ B₂,
    isAlternating_semiCanonicalSkew hA₁ hS₁ hUnit, isUnit_semiCanonicalSkew hUnit,
    isSymm_semiCanonicalSymm hS₁ hS₂, stdEvolutionMatrix_eq_semiCanonical hB₁ hUnit⟩

/-- Auxiliary shift matrix $X = \frac{1}{2} S_1 B_1$ (`main.tex` line 410). -/
noncomputable def surgeryX {n : ℕ} (S₁ B₁ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (S₁ * B₁)

theorem surgeryX_def {n : ℕ} (S₁ B₁ : Matrix (Fin n) (Fin n) ℝ) :
    surgeryX S₁ B₁ = (1 / 2 : ℝ) • (S₁ * B₁) := by rfl

theorem surgeryX_transpose {n : ℕ} {B₁ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁ = A₁ * S₁) (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) :
    (surgeryX S₁ B₁)ᵀ = -surgeryX S₁ B₁ := by
  rw [surgeryX_def, transpose_smul, hB₁, ← Matrix.mul_assoc, transpose_mul, transpose_mul,
    hS₁.eq, hA₁.transpose_eq_neg, neg_mul, mul_neg, smul_neg, Matrix.mul_assoc]

/-- Canonical Hessian matrix $H_{\mathrm{can}}$ (`main.tex` line 414). -/
noncomputable def surgeryHamiltonianMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  let X := surgeryX S₁ B₁
  fromBlocks S₁⁻¹ (S₁⁻¹ * X) (Xᵀ * S₁⁻¹) (Xᵀ * S₁⁻¹ * X + (-S₁ * B₂))

theorem surgeryHamiltonianMatrix_def {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    surgeryHamiltonianMatrix S₁ B₁ B₂ =
      fromBlocks S₁⁻¹ (S₁⁻¹ * surgeryX S₁ B₁) ((surgeryX S₁ B₁)ᵀ * S₁⁻¹)
        ((surgeryX S₁ B₁)ᵀ * S₁⁻¹ * surgeryX S₁ B₁ + (-S₁ * B₂)) := by rfl

@[simp] theorem block11_surgeryHamiltonianMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block11 (surgeryHamiltonianMatrix S₁ B₁ B₂) = S₁⁻¹ := by simp [surgeryHamiltonianMatrix_def]
@[simp] theorem block12_surgeryHamiltonianMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block12 (surgeryHamiltonianMatrix S₁ B₁ B₂) = S₁⁻¹ * surgeryX S₁ B₁ := by
  simp [surgeryHamiltonianMatrix_def]
@[simp] theorem block21_surgeryHamiltonianMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block21 (surgeryHamiltonianMatrix S₁ B₁ B₂) = (surgeryX S₁ B₁)ᵀ * S₁⁻¹ := by
  simp [surgeryHamiltonianMatrix_def]
@[simp] theorem block22_surgeryHamiltonianMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block22 (surgeryHamiltonianMatrix S₁ B₁ B₂) =
      (surgeryX S₁ B₁)ᵀ * S₁⁻¹ * surgeryX S₁ B₁ + (-S₁ * B₂) := by
  simp [surgeryHamiltonianMatrix_def]

/-- Canonical evolution matrix $M_{\mathrm{can}}$ (`main.tex` lines 411–415). -/
noncomputable def surgeryEvolutionMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks 0 (-1) 1 0 * surgeryHamiltonianMatrix S₁ B₁ B₂

theorem surgeryEvolutionMatrix_def {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    surgeryEvolutionMatrix S₁ B₁ B₂ =
      fromBlocks 0 (-1) 1 0 * surgeryHamiltonianMatrix S₁ B₁ B₂ := by rfl

@[simp] theorem block11_surgeryEvolutionMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block11 (surgeryEvolutionMatrix S₁ B₁ B₂) = -((surgeryX S₁ B₁)ᵀ * S₁⁻¹) := by
  simp [surgeryEvolutionMatrix_def, surgeryHamiltonianMatrix_def, fromBlocks_multiply]
@[simp] theorem block12_surgeryEvolutionMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block12 (surgeryEvolutionMatrix S₁ B₁ B₂) =
      -((surgeryX S₁ B₁)ᵀ * S₁⁻¹ * surgeryX S₁ B₁ + (-S₁ * B₂)) := by
  simp [surgeryEvolutionMatrix_def, surgeryHamiltonianMatrix_def, fromBlocks_multiply]
@[simp] theorem block21_surgeryEvolutionMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block21 (surgeryEvolutionMatrix S₁ B₁ B₂) = S₁⁻¹ := by
  simp [surgeryEvolutionMatrix_def, surgeryHamiltonianMatrix_def, fromBlocks_multiply]
@[simp] theorem block22_surgeryEvolutionMatrix {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block22 (surgeryEvolutionMatrix S₁ B₁ B₂) = S₁⁻¹ * surgeryX S₁ B₁ := by
  simp [surgeryEvolutionMatrix_def, surgeryHamiltonianMatrix_def, fromBlocks_multiply]

/-- `surgeryHamiltonianMatrix S₁ B₁ B₂` is symmetric when `S₁` is symmetric invertible and
`S₁ * B₂` is symmetric. -/
theorem isSymm_surgeryHamiltonianMatrix {n : ℕ} {S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) (hS₂ : (S₁ * B₂).IsSymm) :
    (surgeryHamiltonianMatrix S₁ B₁ B₂).IsSymm := by
  have hSinv := isSymm_inv_of_isUnit hS₁ hUnit
  rw [surgeryHamiltonianMatrix_def]
  refine IsSymm.fromBlocks hSinv (by rw [transpose_mul, hSinv.eq]) (IsSymm.add ?_ ?_)
  · change ((surgeryX S₁ B₁)ᵀ * S₁⁻¹ * surgeryX S₁ B₁)ᵀ =
      (surgeryX S₁ B₁)ᵀ * S₁⁻¹ * surgeryX S₁ B₁
    rw [transpose_mul, transpose_mul, transpose_transpose, hSinv.eq, Matrix.mul_assoc]
  · rw [neg_mul]; exact hS₂.neg

/-- `surgeryEvolutionMatrix S₁ B₁ B₂` allows a quadratic Hamiltonian under
`canonicalSymplecticForm n`. -/
theorem allowsCanonicalHamiltonian_surgeryEvolutionMatrix {n : ℕ}
    {S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) (hS₂ : (S₁ * B₂).IsSymm) :
    AllowsCanonicalHamiltonian (surgeryEvolutionMatrix S₁ B₁ B₂) :=
  (allowsCanonicalHamiltonian_iff _).mpr
    ⟨surgeryHamiltonianMatrix S₁ B₁ B₂, isSymm_surgeryHamiltonianMatrix hS₁ hUnit hS₂, rfl⟩

/-- `stdEvolutionMatrix B₁ B₂` is $P$-conjugate to `surgeryEvolutionMatrix S₁ B₁ B₂`. -/
theorem isPConj_stdEvolutionMatrix_surgeryEvolutionMatrix {n : ℕ}
    {B₁ B₂ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁ = A₁ * S₁) (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) :
    IsPConj (stdEvolutionMatrix B₁ B₂) (surgeryEvolutionMatrix S₁ B₁ B₂) := by
  have hS_inv := mul_inv_eq_one_of_isUnit hUnit
  obtain ⟨u₁, hu₁⟩ := hUnit
  have hinv_eq : S₁⁻¹ = (↑u₁⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← hu₁]; exact inv_eq_right_inv (Units.mul_inv u₁)
  let X := surgeryX S₁ B₁
  refine isPConj_iff.mpr ⟨u₁⁻¹, S₁⁻¹ * X, ?_⟩
  rw [conj_upperBlockGL_blocks]
  have hu_inv_inv : (↑(u₁⁻¹)⁻¹ : Matrix (Fin n) (Fin n) ℝ) = S₁ := by rw [inv_inv, hu₁]
  have hSX : S₁ * B₁ - X = -Xᵀ := by
    rw [surgeryX_transpose hB₁ hA₁ hS₁, neg_neg]; dsimp [X]; rw [surgeryX_def]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [stdEvolutionMatrix_def, surgeryEvolutionMatrix_def, surgeryHamiltonianMatrix_def,
    fromBlocks_multiply]
  simp only [block11_fromBlocks, block12_fromBlocks, block21_fromBlocks, block22_fromBlocks,
    hu_inv_inv, ← hinv_eq, zero_mul, neg_mul, one_mul, mul_zero, mul_one, zero_add, add_zero]
  rw [show S₁ * B₁ - S₁ * (S₁⁻¹ * X) = -Xᵀ from by rw [← Matrix.mul_assoc, hS_inv, one_mul, hSX]]
  congr 1; · rw [neg_mul]
  · rw [neg_mul]; simp only [sub_zero, Matrix.mul_assoc]; abel

/-- Theorem 2.3 (`main.tex` lines 253–272, 393–417): if $M_{21} \in \mathrm{GL}_n(\mathbb{R})$,
$B_1 = A_1 S_1$ with $A_1$ alternating, $S_1 \in \mathrm{GL}_n(\mathbb{R})$ symmetric, and
$S_1 B_2$ symmetric, then $M$ is $P$-conjugate to a canonical Hamiltonian matrix $M_{\mathrm{can}}$
with the exact same $(B_1, B_2)$. -/
theorem allowsCanonicalHamiltonian_of_surgery {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (h21 : IsUnit (block21 M)) (hB₁ : motionB1 M = A₁ * S₁) (hA₁ : A₁.IsAlternating)
    (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) (hS₂ : (S₁ * motionB2 M).IsSymm) :
    ∃ M_can : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      IsPConj M M_can ∧ AllowsCanonicalHamiltonian M_can ∧
      motionB1 M_can = motionB1 M ∧ motionB2 M_can = motionB2 M := by
  let M_can := surgeryEvolutionMatrix S₁ (motionB1 M) (motionB2 M)
  have hP := (isPConj_stdEvolutionMatrix h21).trans
    (isPConj_stdEvolutionMatrix_surgeryEvolutionMatrix hB₁ hA₁ hS₁ hUnit)
  exact ⟨M_can, hP, allowsCanonicalHamiltonian_surgeryEvolutionMatrix hS₁ hUnit hS₂,
    motionB1_of_isPConj hP h21, motionB2_of_isPConj hP h21⟩

/-- Second-order trajectory interpretation of Theorem 2.3: every solution $\mathbf{x}$ of the
second-order ODE of $M$ lifts to $\dot{\xi} = \mathbf{X}_{H_{\mathrm{can}}}(\xi) =
M_{\mathrm{can}} \xi$ under `canonicalSymplecticForm n`. -/
theorem secondOrderMotion_canonicalHamiltonian_of_surgery {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (h21 : IsUnit (block21 M)) (hB₁ : motionB1 M = A₁ * S₁) (hA₁ : A₁.IsAlternating)
    (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) (hS₂ : (S₁ * motionB2 M).IsSymm) :
    let H_can := surgeryHamiltonianMatrix S₁ (motionB1 M) (motionB2 M)
    let M_can := surgeryEvolutionMatrix S₁ (motionB1 M) (motionB2 M)
    H_can.IsSymm ∧ (∀ ξ : PhaseSpace n,
      hamiltonianVec (canonicalSymplecticForm n) (quadraticHamiltonian H_can) ξ = M_can *ᵥ ξ) ∧
    (∀ x : ℝ → Fin n → ℝ, SatisfiesSecondOrderMotion (motionB1 M) (motionB2 M) x ↔
      ∃ p : ℝ → Fin n → ℝ, SatisfiesFirstOrderEvolution M_can (fun t ↦ phaseVec (p t) (x t))) := by
  intro H_can M_can
  have hS : H_can.IsSymm := isSymm_surgeryHamiltonianMatrix hS₁ hUnit hS₂
  refine ⟨hS, fun ξ ↦ by
    rw [hamiltonianVec_quadraticHamiltonian (canonicalSymplecticForm n) hS,
      symplecticMatrix_canonicalSymplecticForm, inv_canonicalSymplecticMatrix]; rfl, fun x ↦ ?_⟩
  have hP := (isPConj_stdEvolutionMatrix h21).trans
    (isPConj_stdEvolutionMatrix_surgeryEvolutionMatrix hB₁ hA₁ hS₁ hUnit)
  have h21_can := isUnit_block21_of_isPConj hP h21
  have hB1_can := motionB1_of_isPConj hP h21; have hB2_can := motionB2_of_isPConj hP h21
  refine ⟨fun hx ↦ exists_firstOrder_of_satisfiesSecondOrderMotion h21_can
      (by rw [hB1_can, hB2_can]; exact hx),
    fun ⟨p, hp⟩ ↦ by
      simpa [hB1_can, hB2_can] using satisfiesSecondOrderMotion_of_firstOrder h21_can hp⟩

end Papers.arxiv_2406_10925
