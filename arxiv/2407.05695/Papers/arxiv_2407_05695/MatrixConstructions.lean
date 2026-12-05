module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Keita Ishizuka, Hadi
   Kharaghani, Sho Suda, Andrea Švob, "Constructions of self-orthogonal and LCD subspace codes",
   arXiv:2407.05695v1, https://arxiv.org/abs/2407.05695v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115066. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05695.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.SumFourSquares

/-!
# Matrix Constructions of Self-Orthogonal and LCD Subspace Codes

This module formalizes Section 3 (Theorem 1 and Examples 1–5, together with Tables 1–4) of
Dean Crnković, Keita Ishizuka, Hadi Kharaghani, Sho Suda, and Andrea Švob,
*Constructions of self-orthogonal and LCD subspace codes* (`arXiv:2407.05695`).

## Main Results

- **Theorem 1** (`matSpan_mul_transpose_eq_zero`, `theorem_1_selfOrthogonal`, `theorem_1_lcd`):
  Given integer square matrices `M i` such that `p` divides every entry of `M i * (M j)ᵀ`,
  over any field `F` of characteristic `p`, the row spaces of nonzero elements in `matSpan F M`
  form a self-orthogonal subspace code, and the row spaces of `[X | α I]` (`X ≠ 0`, `α ≠ 0`)
  form an LCD subspace code. A concrete witness over `ZMod 2` is proved in
  `theorem_1_nonvacuous_witness`.
- **Example 1** (`IsQuasiUnbiasedWeighing`, `IsQuasiUnbiasedWeighing.param_eq`,
  `IsMutuallyQuasiUnbiasedWeighing`, `example_1_mquwm_selfOrthogonal`, `example_1_mquwm_lcd`,
  `table_1_divisibility`): mutually quasi-unbiased weighing matrices and Table 1 divisibilities.
- **Example 2** (`IsOrthogonalDesign`, `IsUnbiasedOrthogonalDesigns`,
  `example_2_unbiasedOD_four_squares`, `not_exists_four_pos_squares_two`): unbiased orthogonal
  designs over four variables via Lagrange's four-square theorem.
- **Examples 3–5** (`IsLinkedSystemSymmetricDesigns`, `IsLinkedSystemSGDD`,
  `IsLinkedSystemSGDDTypeII`, `table_2_divisibility`, `table_2_divisibility_iff`,
  `table_2_not_dvd_two_at_two`, `table_3_divisibility`, `table_4_divisibility`): linked systems
  of symmetric designs and symmetric group divisible designs (types I and II) with Tables 2–4
  parameter divisibility verifications and the `n = 2` counterexample for Table 2.
-/

namespace Papers.arxiv_2407_05695

open scoped Matrix

public section

/-! ### Section 1: Theorem 1 (General Matrix Construction) -/

/-- If `p` divides every entry of `M i * (M j)ᵀ` for all `i, j`, then `X * Yᵀ = 0` for all
matrices `X, Y` in the `F`-linear span of `{modMat F (M i)}` over a field `F` of
characteristic `p`. -/
theorem matSpan_mul_transpose_eq_zero {F I n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] {M : I → Matrix n n ℤ}
    (hdvd : ∀ i j x y, (p : ℤ) ∣ (M i * (M j)ᵀ) x y)
    {X Y : Matrix n n F} (hX : X ∈ matSpan F M) (hY : Y ∈ matSpan F M) :
    X * Yᵀ = 0 := by
  rw [matSpan_def] at hX hY
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨j, rfl⟩
      rw [modMat_transpose, ← modMat_mul]
      exact modMat_eq_zero_of_dvd F (hdvd i j)
    · simp
    · intro u v _ _ hu hv
      rw [Matrix.transpose_add, Matrix.mul_add, hu, hv, add_zero]
    · intro a u _ hu
      rw [Matrix.transpose_smul, Matrix.mul_smul, hu, smul_zero]
  · simp
  · intro u v _ _ hu hv
    rw [Matrix.add_mul, hu, hv, add_zero]
  · intro a u _ hu
    rw [Matrix.smul_mul, hu, smul_zero]

/-- If `p` divides every entry of `M i * (M j)ᵀ` for all `i, j`, then the row spaces of all
nonzero matrices in `matSpan F M` form a self-orthogonal subspace code over any field `F` of
characteristic `p`. -/
theorem theorem_1_selfOrthogonal {F I n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] (M : I → Matrix n n ℤ)
    (hdvd : ∀ i j x y, (p : ℤ) ∣ (M i * (M j)ᵀ) x y) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F M) := by
  rw [isSelfOrthogonalSubspaceCode_iff]
  intro C₁ hC₁ C₂ hC₂
  rw [mem_rowSpaceCode_iff] at hC₁ hC₂
  rcases hC₁ with ⟨X, hX, _, rfl⟩
  rcases hC₂ with ⟨Y, hY, _, rfl⟩
  exact (generatedBy_le_euclideanDual_generatedBy_iff X Y).mpr
    (matSpan_mul_transpose_eq_zero hdvd hX hY)

private lemma fromCols_mul_fromCols_transpose {R n : Type*} [CommRing R] [Fintype n]
    (A B C D : Matrix n n R) :
    Matrix.fromCols A B * (Matrix.fromCols C D)ᵀ = A * Cᵀ + B * Dᵀ := by
  ext r s
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromCols, Fintype.sum_sum_type,
    Function.swap]

private lemma isUnit_smul_one {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    {c : F} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix n n F)) := by
  refine ⟨⟨c • (1 : Matrix n n F), c⁻¹ • (1 : Matrix n n F), ?_, ?_⟩, rfl⟩
  · simp [smul_smul, inv_mul_cancel₀ hc]
  · simp [smul_smul, mul_inv_cancel₀ hc]

/-- If `p` divides every entry of `M i * (M j)ᵀ` for all `i, j`, then the row spaces of
`[X | α I]` for nonzero `X ∈ matSpan F M` and nonzero `α ∈ F` form an LCD subspace code over
any field `F` of characteristic `p`. -/
theorem theorem_1_lcd {F I n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] [DecidableEq n] (M : I → Matrix n n ℤ)
    (hdvd : ∀ i j x y, (p : ℤ) ∣ (M i * (M j)ᵀ) x y) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F M) := by
  rw [isLCDSubspaceCode_iff]
  intro C₁ hC₁ C₂ hC₂
  rw [mem_augmentedRowSpaceCode_iff] at hC₁ hC₂
  rcases hC₁ with ⟨X, hX, _, α, hα, rfl⟩
  rcases hC₂ with ⟨Y, hY, _, β, hβ, rfl⟩
  refine generatedBy_inf_euclideanDual_eq_bot_of_isUnit ?_
  have hXY : X * Yᵀ = 0 := matSpan_mul_transpose_eq_zero hdvd hX hY
  have hprod :
      Matrix.fromCols X (α • (1 : Matrix n n F)) *
          (Matrix.fromCols Y (β • (1 : Matrix n n F)))ᵀ =
        (α * β) • (1 : Matrix n n F) := by
    rw [fromCols_mul_fromCols_transpose, hXY, zero_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  rw [hprod]
  exact isUnit_smul_one (mul_ne_zero hα hβ)

/-- Concrete non-vacuity witness for both parts of the general matrix construction over `ZMod 2`,
using the `2 × 2` Sylvester Hadamard matrix `[[1, 1], [1, -1]]`. -/
theorem theorem_1_nonvacuous_witness :
    ∃ M : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ,
      ((rowSpaceCode (ZMod 2) M).Nonempty ∧
        IsSelfOrthogonalSubspaceCode (rowSpaceCode (ZMod 2) M)) ∧
      ((augmentedRowSpaceCode (ZMod 2) M).Nonempty ∧
        IsLCDSubspaceCode (augmentedRowSpaceCode (ZMod 2) M)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, -1]]
  refine ⟨fun _ ↦ H, ?_⟩
  have hdvd : ∀ (i j : Fin 1) (x y : Fin 2), ((2 : ℕ) : ℤ) ∣ (H * Hᵀ) x y := by
    intro _ _ x y
    fin_cases x <;> fin_cases y <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : modMat (ZMod 2) H ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [H, modMat_apply] at h00
  exact ⟨⟨rowSpaceCode_nonempty (ZMod 2) ⟨0, hne⟩, theorem_1_selfOrthogonal _ hdvd⟩,
    ⟨augmentedRowSpaceCode_nonempty (ZMod 2) ⟨0, hne⟩, theorem_1_lcd _ hdvd⟩⟩

/-! ### Section 2: Example 1 — Mutually Quasi-Unbiased Weighing Matrices -/

/-- An integer weighing matrix of order `n` and weight `k`: a `(0, 1, -1)`-matrix `W` satisfying
`W * Wᵀ = k • 1` (Section 3, Example 1).

Defined locally rather than importing `PaperLib.Combinatorics.HadamardMatrix.WeighingMatrix`
because the latter transitively imports `PaperLib.Combinatorics.BlockDesign.Hadamard`, which
conflicts on `Matrix.hadamardTwo_def` with `PaperLib.Statistics.HighDimensional.SparseRegression`
(transitively imported by `PaperLib.LinearAlgebra.Matrix.EquitablePartition` and
`PaperLib.Combinatorics.DivisibleDesignGraph.Defs`). -/
def IsWeighingMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℤ) (k : ℕ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧ W * Wᵀ = (k : ℤ) • (1 : Matrix n n ℤ)

/-- Definitional unfolding of `IsWeighingMatrix`. -/
lemma isWeighingMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℤ) (k : ℕ) :
    IsWeighingMatrix W k =
      ((∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
        W * Wᵀ = (k : ℤ) • (1 : Matrix n n ℤ)) := by
  rfl

/-- Characterization of `IsWeighingMatrix`. -/
@[simp]
lemma isWeighingMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {k : ℕ} :
    IsWeighingMatrix W k ↔
      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
        W * Wᵀ = (k : ℤ) • (1 : Matrix n n ℤ) := by
  rfl

/-- Right orthogonality `W * Wᵀ = k • 1` of an integer weighing matrix. -/
lemma IsWeighingMatrix.mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {k : ℕ} (hW : IsWeighingMatrix W k) :
    W * Wᵀ = (k : ℤ) • (1 : Matrix n n ℤ) :=
  hW.2

/-- Left orthogonality `Wᵀ * W = k • 1` of an integer weighing matrix. -/
lemma IsWeighingMatrix.transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℤ} {k : ℕ} (hW : IsWeighingMatrix W k) :
    Wᵀ * W = (k : ℤ) • (1 : Matrix n n ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hW0 : W = 0 := by
      ext i j
      have hdiag := congr_fun (congr_fun hW.2 i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Nat.cast_zero, zero_smul,
        Matrix.zero_apply] at hdiag
      have hsq : W i j * W i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_self_nonneg (W i l)).mp hdiag j
          (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hsq
    simp [hW0]
  · have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hq : W.map (Int.cast : ℤ → ℚ) * ((k : ℚ)⁻¹ • (W.map (Int.cast : ℤ → ℚ))ᵀ) = 1 := by
      rw [Matrix.mul_smul]
      have hmul : W.map (Int.cast : ℤ → ℚ) * (W.map (Int.cast : ℤ → ℚ))ᵀ =
          (k : ℚ) • (1 : Matrix n n ℚ) := by
        ext i j
        have h := congr_arg (Int.cast (R := ℚ)) (congr_fun (congr_fun hW.2 i) j)
        by_cases hij : i = j
        · subst hij
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
        · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hij] using h
      rw [hmul, smul_smul, inv_mul_cancel₀ hkQ, one_smul]
    have hq' := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).mp hq
    rw [Matrix.smul_mul] at hq'
    have hq'' : (W.map (Int.cast : ℤ → ℚ))ᵀ * W.map (Int.cast : ℤ → ℚ) =
        (k : ℚ) • (1 : Matrix n n ℚ) := by
      have h := congr_arg ((k : ℚ) • ·) hq'
      simpa [smul_smul, mul_inv_cancel₀ hkQ] using h
    ext i j
    have h := congr_fun (congr_fun hq'' i) j
    have hcast : (((Wᵀ * W) i j : ℤ) : ℚ) = ((((k : ℤ) • (1 : Matrix n n ℤ)) i j : ℤ) : ℚ) := by
      by_cases hij : i = j
      · subst hij
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hij] using h
    exact Int.cast_injective hcast

/-- Two integer weighing matrices `W₁, W₂` of order `n` and weight `k` are quasi-unbiased for
parameters `(n, k, l, a)` if `a, l > 0` and `W₁ * W₂ᵀ = s • W` for a weighing matrix `W` of
weight `l` and an integer `s` with `s ^ 2 = a`. -/
def IsQuasiUnbiasedWeighing {n : Type*} [Fintype n] [DecidableEq n]
    (W₁ W₂ : Matrix n n ℤ) (k l a : ℕ) : Prop :=
  IsWeighingMatrix W₁ k ∧ IsWeighingMatrix W₂ k ∧ 0 < a ∧ 0 < l ∧
    ∃ (s : ℕ) (W : Matrix n n ℤ), s ^ 2 = a ∧ IsWeighingMatrix W l ∧ W₁ * W₂ᵀ = (s : ℤ) • W

/-- Definitional unfolding of `IsQuasiUnbiasedWeighing`. -/
lemma isQuasiUnbiasedWeighing_def {n : Type*} [Fintype n] [DecidableEq n]
    (W₁ W₂ : Matrix n n ℤ) (k l a : ℕ) :
    IsQuasiUnbiasedWeighing W₁ W₂ k l a =
      (IsWeighingMatrix W₁ k ∧ IsWeighingMatrix W₂ k ∧ 0 < a ∧ 0 < l ∧
        ∃ (s : ℕ) (W : Matrix n n ℤ),
          s ^ 2 = a ∧ IsWeighingMatrix W l ∧ W₁ * W₂ᵀ = (s : ℤ) • W) := by
  rfl

/-- Characterization of `IsQuasiUnbiasedWeighing`. -/
@[simp]
lemma isQuasiUnbiasedWeighing_iff {n : Type*} [Fintype n] [DecidableEq n]
    {W₁ W₂ : Matrix n n ℤ} {k l a : ℕ} :
    IsQuasiUnbiasedWeighing W₁ W₂ k l a ↔
      IsWeighingMatrix W₁ k ∧ IsWeighingMatrix W₂ k ∧ 0 < a ∧ 0 < l ∧
        ∃ (s : ℕ) (W : Matrix n n ℤ),
          s ^ 2 = a ∧ IsWeighingMatrix W l ∧ W₁ * W₂ᵀ = (s : ℤ) • W := by
  rfl

/-- Parameter identity `a * l = k ^ 2` (equivalently `l = k ^ 2 / a`) for quasi-unbiased
weighing matrices of nonempty order. -/
theorem IsQuasiUnbiasedWeighing.param_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {W₁ W₂ : Matrix n n ℤ} {k l a : ℕ} (h : IsQuasiUnbiasedWeighing W₁ W₂ k l a) :
    a * l = k ^ 2 := by
  rw [isQuasiUnbiasedWeighing_iff] at h
  rcases h with ⟨hW₁, hW₂, _, _, s, W, hs, hW, hmul⟩
  have h1 : (W₁ * W₂ᵀ) * (W₁ * W₂ᵀ)ᵀ = ((k ^ 2 : ℕ) : ℤ) • (1 : Matrix n n ℤ) := by
    calc
      (W₁ * W₂ᵀ) * (W₁ * W₂ᵀ)ᵀ = W₁ * (W₂ᵀ * W₂) * W₁ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = W₁ * ((k : ℤ) • (1 : Matrix n n ℤ)) * W₁ᵀ := by rw [hW₂.transpose_mul]
      _ = (k : ℤ) • (W₁ * W₁ᵀ) := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (k : ℤ) • ((k : ℤ) • (1 : Matrix n n ℤ)) := by rw [hW₁.mul_transpose]
      _ = ((k ^ 2 : ℕ) : ℤ) • (1 : Matrix n n ℤ) := by
        rw [smul_smul]; push_cast; rw [sq]
  have h2 : (W₁ * W₂ᵀ) * (W₁ * W₂ᵀ)ᵀ = ((a * l : ℕ) : ℤ) • (1 : Matrix n n ℤ) := by
    calc
      (W₁ * W₂ᵀ) * (W₁ * W₂ᵀ)ᵀ = ((s : ℤ) • W) * ((s : ℤ) • W)ᵀ := by rw [hmul]
      _ = ((s : ℤ) * (s : ℤ)) • (W * Wᵀ) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((s : ℤ) * (s : ℤ)) • ((l : ℤ) • (1 : Matrix n n ℤ)) := by rw [hW.mul_transpose]
      _ = ((a * l : ℕ) : ℤ) • (1 : Matrix n n ℤ) := by
        rw [smul_smul, ← hs]
        push_cast
        rw [sq]
  have heq : ((a * l : ℕ) : ℤ) • (1 : Matrix n n ℤ) = ((k ^ 2 : ℕ) : ℤ) • (1 : Matrix n n ℤ) :=
    h2.symm.trans h1
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hdiag := congr_fun (congr_fun heq i₀) i₀
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
  exact Int.ofNat.inj hdiag

/-- A family of integer weighing matrices `W i` of order `n` and weight `k` is mutually
quasi-unbiased for parameters `(n, k, l, a)` if any two distinct members are quasi-unbiased
for `(n, k, l, a)`. -/
def IsMutuallyQuasiUnbiasedWeighing {I n : Type*} [Fintype n] [DecidableEq n]
    (W : I → Matrix n n ℤ) (k l a : ℕ) : Prop :=
  (∀ i, IsWeighingMatrix (W i) k) ∧
    ∀ i j, i ≠ j → IsQuasiUnbiasedWeighing (W i) (W j) k l a

/-- Definitional unfolding of `IsMutuallyQuasiUnbiasedWeighing`. -/
lemma isMutuallyQuasiUnbiasedWeighing_def {I n : Type*} [Fintype n] [DecidableEq n]
    (W : I → Matrix n n ℤ) (k l a : ℕ) :
    IsMutuallyQuasiUnbiasedWeighing W k l a =
      ((∀ i, IsWeighingMatrix (W i) k) ∧
        ∀ i j, i ≠ j → IsQuasiUnbiasedWeighing (W i) (W j) k l a) := by
  rfl

/-- Characterization of `IsMutuallyQuasiUnbiasedWeighing`. -/
@[simp]
lemma isMutuallyQuasiUnbiasedWeighing_iff {I n : Type*} [Fintype n] [DecidableEq n]
    {W : I → Matrix n n ℤ} {k l a : ℕ} :
    IsMutuallyQuasiUnbiasedWeighing W k l a ↔
      (∀ i, IsWeighingMatrix (W i) k) ∧
        ∀ i j, i ≠ j → IsQuasiUnbiasedWeighing (W i) (W j) k l a := by
  rfl

/-- If `W` is a mutually quasi-unbiased family of weighing matrices with parameters `(n, k, l, a)`
such that `p ∣ k` and `p ^ 2 ∣ a`, then `p` divides every entry of `W i * (W j)ᵀ`. -/
theorem mquwm_mul_transpose_dvd {I n : Type*} [Fintype n] [DecidableEq n]
    {W : I → Matrix n n ℤ} {k l a p : ℕ}
    (hW : IsMutuallyQuasiUnbiasedWeighing W k l a) (hpk : p ∣ k) (hpa : p ^ 2 ∣ a) :
    ∀ i j x y, (p : ℤ) ∣ (W i * (W j)ᵀ) x y := by
  classical
  rw [isMutuallyQuasiUnbiasedWeighing_iff] at hW
  intro i j x y
  by_cases hij : i = j
  · subst hij
    rw [(hW.1 i).mul_transpose]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpk) _
  · have hq := hW.2 i j hij
    rw [isQuasiUnbiasedWeighing_iff] at hq
    rcases hq with ⟨_, _, _, _, s, M, hs, _, hmul⟩
    have hps : p ∣ s := by
      have hps2 : p ^ 2 ∣ s ^ 2 := hs.symm ▸ hpa
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hps2
    rw [hmul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hps) _

/-- Mutually quasi-unbiased weighing matrices with `p ∣ k` and `p ^ 2 ∣ a` yield a
self-orthogonal subspace code over any field `F` of characteristic `p`. -/
theorem example_1_mquwm_selfOrthogonal {F I n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] [DecidableEq n] (W : I → Matrix n n ℤ) {k l a : ℕ}
    (hW : IsMutuallyQuasiUnbiasedWeighing W k l a) (hpk : p ∣ k) (hpa : p ^ 2 ∣ a) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F W) :=
  theorem_1_selfOrthogonal W (mquwm_mul_transpose_dvd hW hpk hpa)

/-- Mutually quasi-unbiased weighing matrices with `p ∣ k` and `p ^ 2 ∣ a` yield an LCD
subspace code over any field `F` of characteristic `p`. -/
theorem example_1_mquwm_lcd {F I n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype n] [DecidableEq n] (W : I → Matrix n n ℤ) {k l a : ℕ}
    (hW : IsMutuallyQuasiUnbiasedWeighing W k l a) (hpk : p ∣ k) (hpa : p ^ 2 ∣ a) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F W) :=
  theorem_1_lcd W (mquwm_mul_transpose_dvd hW hpk hpa)

/-- Divisibility and parameter consistency (`a * l = k ^ 2`, `p ∣ k`, and `∃ s, s ^ 2 = a ∧ p ∣ s`)
for every parameter tuple of mutually quasi-unbiased weighing matrices in Table 1. -/
theorem table_1_divisibility :
    (∀ t : ℕ, 2 ^ (2 * t + 2) * 2 ^ (2 * t) = (2 ^ (2 * t + 1)) ^ 2 ∧
      2 ∣ 2 ^ (2 * t + 1) ∧ ∃ s : ℕ, s ^ 2 = 2 ^ (2 * t + 2) ∧ 2 ∣ s) ∧
    (4 * 4 = 4 ^ 2 ∧ 2 ∣ 4 ∧ ∃ s : ℕ, s ^ 2 = 4 ∧ 2 ∣ s) ∧
    (16 * 4 = 8 ^ 2 ∧ 2 ∣ 8 ∧ ∃ s : ℕ, s ^ 2 = 16 ∧ 2 ∣ s) ∧
    (16 * 9 = 12 ^ 2 ∧ 2 ∣ 12 ∧ ∃ s : ℕ, s ^ 2 = 16 ∧ 2 ∣ s) ∧
    (64 * 4 = 16 ^ 2 ∧ 2 ∣ 16 ∧ ∃ s : ℕ, s ^ 2 = 64 ∧ 2 ∣ s) ∧
    (144 * 4 = 24 ^ 2 ∧ 2 ∣ 24 ∧ 3 ∣ 24 ∧ ∃ s : ℕ, s ^ 2 = 144 ∧ 2 ∣ s ∧ 3 ∣ s) ∧
    (64 * 9 = 24 ^ 2 ∧ 2 ∣ 24 ∧ ∃ s : ℕ, s ^ 2 = 64 ∧ 2 ∣ s) ∧
    (256 * 4 = 32 ^ 2 ∧ 2 ∣ 32 ∧ ∃ s : ℕ, s ^ 2 = 256 ∧ 2 ∣ s) ∧
    (576 * 4 = 48 ^ 2 ∧ 2 ∣ 48 ∧ 3 ∣ 48 ∧ ∃ s : ℕ, s ^ 2 = 576 ∧ 2 ∣ s ∧ 3 ∣ s) ∧
    (256 * 9 = 48 ^ 2 ∧ 2 ∣ 48 ∧ ∃ s : ℕ, s ^ 2 = 256 ∧ 2 ∣ s) ∧
    (64 * 36 = 48 ^ 2 ∧ 2 ∣ 48 ∧ ∃ s : ℕ, s ^ 2 = 64 ∧ 2 ∣ s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, 2 ^ (t + 1), ?_, ?_⟩
    · rw [← pow_add, ← pow_mul]; congr 1; omega
    · exact dvd_pow_self 2 (by omega)
    · rw [← pow_mul]; congr 1; omega
    · exact dvd_pow_self 2 (by omega)
  · exact ⟨by decide, by decide, 2, by decide, by decide⟩
  · exact ⟨by decide, by decide, 4, by decide, by decide⟩
  · exact ⟨by decide, by decide, 4, by decide, by decide⟩
  · exact ⟨by decide, by decide, 8, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, 12, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, 8, by decide, by decide⟩
  · exact ⟨by decide, by decide, 16, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, 24, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, 16, by decide, by decide⟩
  · exact ⟨by decide, by decide, 8, by decide, by decide⟩

/-! ### Section 3: Example 2 — Unbiased Orthogonal Designs -/

/-- An orthogonal design of order `v` and type `s : u → ℕ` over commuting indeterminates indexed
by `u`: a `(0, ±Xᵣ)`-matrix `D` satisfying `D * Dᵀ = (∑ r, s r * Xᵣ²) • 1`. -/
def IsOrthogonalDesign {v u : Type*} [Fintype v] [DecidableEq v] [Fintype u]
    (D : Matrix v v (MvPolynomial u ℤ)) (s : u → ℕ) : Prop :=
  (∀ i j, D i j = 0 ∨ ∃ r : u, D i j = MvPolynomial.X r ∨ D i j = -MvPolynomial.X r) ∧
    D * Dᵀ = (∑ r : u, (s r : MvPolynomial u ℤ) * (MvPolynomial.X r) ^ 2) •
      (1 : Matrix v v (MvPolynomial u ℤ))

/-- Definitional unfolding of `IsOrthogonalDesign`. -/
lemma isOrthogonalDesign_def {v u : Type*} [Fintype v] [DecidableEq v] [Fintype u]
    (D : Matrix v v (MvPolynomial u ℤ)) (s : u → ℕ) :
    IsOrthogonalDesign D s =
      ((∀ i j, D i j = 0 ∨ ∃ r : u, D i j = MvPolynomial.X r ∨ D i j = -MvPolynomial.X r) ∧
        D * Dᵀ = (∑ r : u, (s r : MvPolynomial u ℤ) * (MvPolynomial.X r) ^ 2) •
          (1 : Matrix v v (MvPolynomial u ℤ))) := by
  rfl

/-- Characterization of `IsOrthogonalDesign`. -/
@[simp]
lemma isOrthogonalDesign_iff {v u : Type*} [Fintype v] [DecidableEq v] [Fintype u]
    {D : Matrix v v (MvPolynomial u ℤ)} {s : u → ℕ} :
    IsOrthogonalDesign D s ↔
      (∀ i j, D i j = 0 ∨ ∃ r : u, D i j = MvPolynomial.X r ∨ D i j = -MvPolynomial.X r) ∧
        D * Dᵀ = (∑ r : u, (s r : MvPolynomial u ℤ) * (MvPolynomial.X r) ^ 2) •
          (1 : Matrix v v (MvPolynomial u ℤ)) := by
  rfl

/-- A family of unbiased orthogonal designs `D i` of order `v`, type `s`, and parameter `α`:
each `D i` is an orthogonal design of type `s`, and for `i ≠ j`,
`√α • (D i * (D j)ᵀ) = (∑ t, s t * Xₜ²) • W` for an integer weighing matrix `W` of weight `α`. -/
def IsUnbiasedOrthogonalDesigns {I v u : Type*} [Fintype v] [DecidableEq v] [Fintype u]
    (D : I → Matrix v v (MvPolynomial u ℤ)) (s : u → ℕ) (α : ℕ) : Prop :=
  (∀ i, IsOrthogonalDesign (D i) s) ∧
    ∃ r : ℕ, r ^ 2 = α ∧ 0 < r ∧ ∀ i j, i ≠ j →
      ∃ W : Matrix v v ℤ, IsWeighingMatrix W α ∧
        (r : MvPolynomial u ℤ) • (D i * (D j)ᵀ) =
          (∑ t : u, (s t : MvPolynomial u ℤ) * (MvPolynomial.X t) ^ 2) •
            W.map (Int.cast : ℤ → MvPolynomial u ℤ)

/-- Definitional unfolding of `IsUnbiasedOrthogonalDesigns`. -/
lemma isUnbiasedOrthogonalDesigns_def {I v u : Type*} [Fintype v] [DecidableEq v] [Fintype u]
    (D : I → Matrix v v (MvPolynomial u ℤ)) (s : u → ℕ) (α : ℕ) :
    IsUnbiasedOrthogonalDesigns D s α =
      ((∀ i, IsOrthogonalDesign (D i) s) ∧
        ∃ r : ℕ, r ^ 2 = α ∧ 0 < r ∧ ∀ i j, i ≠ j →
          ∃ W : Matrix v v ℤ, IsWeighingMatrix W α ∧
            (r : MvPolynomial u ℤ) • (D i * (D j)ᵀ) =
              (∑ t : u, (s t : MvPolynomial u ℤ) * (MvPolynomial.X t) ^ 2) •
                W.map (Int.cast : ℤ → MvPolynomial u ℤ)) := by
  rfl

/-- Characterization of `IsUnbiasedOrthogonalDesigns`. -/
@[simp]
lemma isUnbiasedOrthogonalDesigns_iff {I v u : Type*} [Fintype v] [DecidableEq v] [Fintype u]
    {D : I → Matrix v v (MvPolynomial u ℤ)} {s : u → ℕ} {α : ℕ} :
    IsUnbiasedOrthogonalDesigns D s α ↔
      (∀ i, IsOrthogonalDesign (D i) s) ∧
        ∃ r : ℕ, r ^ 2 = α ∧ 0 < r ∧ ∀ i j, i ≠ j →
          ∃ W : Matrix v v ℤ, IsWeighingMatrix W α ∧
            (r : MvPolynomial u ℤ) • (D i * (D j)ᵀ) =
              (∑ t : u, (s t : MvPolynomial u ℤ) * (MvPolynomial.X t) ^ 2) •
                W.map (Int.cast : ℤ → MvPolynomial u ℤ) := by
  rfl

private lemma map_mul_ringHom {R S v : Type*} [CommRing R] [CommRing S] [Fintype v]
    (φ : R →+* S) (A B : Matrix v v R) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext x y
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_smul_ringHom {R S v : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : R) (A : Matrix v v R) :
    (a • A).map φ = φ a • A.map φ := by
  ext x y
  simp [map_mul]

private lemma map_one_ringHom {R S v : Type*} [CommRing R] [CommRing S] [DecidableEq v]
    (φ : R →+* S) :
    (1 : Matrix v v R).map φ = (1 : Matrix v v S) := by
  ext x y
  by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]

/-- Substituting a four-square decomposition `n₀² + n₁² + n₂² + n₃² = p` (given by Lagrange's
four-square theorem) into a family of unbiased orthogonal designs of equal type `(c, c, c, c)`
and parameter `α = 1` yields integer matrices `W i` with `p ∣ (W i * (W j)ᵀ) x y` for all
`i, j, x, y`, and hence both a self-orthogonal and an LCD subspace code over any field `F` of
characteristic `p`. -/
theorem example_2_unbiasedOD_four_squares {F I v : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype v] [DecidableEq v] (D : I → Matrix v v (MvPolynomial (Fin 4) ℤ))
    (s : Fin 4 → ℕ) (c : ℕ) (hs : ∀ t, s t = c)
    (hD : IsUnbiasedOrthogonalDesigns D s 1) :
    ∃ n : Fin 4 → ℕ,
      (∑ t : Fin 4, n t ^ 2 = p) ∧
      let W : I → Matrix v v ℤ :=
        fun i ↦ (D i).map (MvPolynomial.eval fun t ↦ (n t : ℤ))
      (∀ i j x y, (p : ℤ) ∣ (W i * (W j)ᵀ) x y) ∧
        IsSelfOrthogonalSubspaceCode (rowSpaceCode F W) ∧
        IsLCDSubspaceCode (augmentedRowSpaceCode F W) := by
  classical
  rcases Nat.sum_four_squares p with ⟨a, b, d, e, hsq⟩
  let n : Fin 4 → ℕ := ![a, b, d, e]
  have hnsum : ∑ t : Fin 4, n t ^ 2 = p := by
    simpa [n, Fin.sum_univ_four] using hsq
  refine ⟨n, hnsum, ?_⟩
  let φ : MvPolynomial (Fin 4) ℤ →+* ℤ := MvPolynomial.eval fun t ↦ (n t : ℤ)
  let W : I → Matrix v v ℤ := fun i ↦ (D i).map φ
  have hφsum :
      φ (∑ t : Fin 4, (s t : MvPolynomial (Fin 4) ℤ) * (MvPolynomial.X t) ^ 2) =
        (c : ℤ) * (p : ℤ) := by
    have hsumZ : (∑ t : Fin 4, (n t : ℤ) ^ 2) = (p : ℤ) := by
      exact_mod_cast hnsum
    calc
      φ (∑ t : Fin 4, (s t : MvPolynomial (Fin 4) ℤ) * (MvPolynomial.X t) ^ 2) =
          ∑ t : Fin 4, (s t : ℤ) * (n t : ℤ) ^ 2 := by
        simp [φ, map_sum, map_mul, map_pow]
      _ = ∑ t : Fin 4, (c : ℤ) * (n t : ℤ) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hs t]
      _ = (c : ℤ) * ∑ t : Fin 4, (n t : ℤ) ^ 2 := by rw [← Finset.mul_sum]
      _ = (c : ℤ) * (p : ℤ) := by rw [hsumZ]
  rw [isUnbiasedOrthogonalDesigns_iff] at hD
  rcases hD with ⟨hOD, r, hr2, _, hpair⟩
  have hr1 : r = 1 := by nlinarith
  have hdvd : ∀ i j x y, (p : ℤ) ∣ (W i * (W j)ᵀ) x y := by
    intro i j x y
    by_cases hij : i = j
    · subst hij
      have hdiag := (isOrthogonalDesign_iff.mp (hOD i)).2
      have hWmul : W i * (W i)ᵀ = ((c : ℤ) * (p : ℤ)) • (1 : Matrix v v ℤ) := by
        have hmap := congr_arg (Matrix.map · φ) hdiag
        rw [map_mul_ringHom, map_smul_ringHom, map_one_ringHom, hφsum] at hmap
        simpa [W, Matrix.transpose_map] using hmap
      rw [hWmul]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left (p : ℤ) (c : ℤ)) _
    · rcases hpair i j hij with ⟨M, _, hmul⟩
      rw [hr1, Nat.cast_one, one_smul] at hmul
      have hWmul : W i * (W j)ᵀ = ((c : ℤ) * (p : ℤ)) • M := by
        have hmap := congr_arg (Matrix.map · φ) hmul
        rw [map_mul_ringHom, map_smul_ringHom, hφsum] at hmap
        have hM : (M.map (Int.cast : ℤ → MvPolynomial (Fin 4) ℤ)).map φ = M := by
          ext u₁ u₂
          simp [φ]
        rw [hM] at hmap
        simpa [W, Matrix.transpose_map] using hmap
      rw [hWmul]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left (p : ℤ) (c : ℤ)) _
  exact ⟨hdvd, theorem_1_selfOrthogonal W hdvd, theorem_1_lcd W hdvd⟩

/-- The prime `2` is not a sum of four positive integer squares, so Lagrange's four-square
decomposition uses nonnegative integers in general. -/
theorem not_exists_four_pos_squares_two :
    ¬ ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
  nlinarith

/-! ### Section 4: Examples 3, 4, and 5 — Linked Systems of Symmetric Designs and SGDDs -/

/-- The `n × n` all-ones integer matrix `Jₙ`. -/
def allOnesMat (n : Type*) : Matrix n n ℤ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMat`. -/
lemma allOnesMat_def (n : Type*) : allOnesMat n = Matrix.of fun _ _ ↦ 1 := by
  rfl

/-- Entry evaluation of `allOnesMat`. -/
@[simp]
lemma allOnesMat_apply (n : Type*) (i j : n) : allOnesMat n i j = 1 := by
  rfl

private lemma linked_mul_transpose_dvd {I v : Type*} [Fintype v]
    {A : I → I → Matrix v v ℤ} {p : ℕ}
    (hsymm : ∀ i j, i ≠ j → (A i j)ᵀ = A j i)
    (hdiag : ∀ i j, i ≠ j → ∀ x y, (p : ℤ) ∣ (A i j * A j i) x y)
    (hoff : ∀ i j s, i ≠ j → j ≠ s → i ≠ s → ∀ x y, (p : ℤ) ∣ (A i j * A j s) x y)
    (j₀ : I) :
    ∀ a b : {i : I // i ≠ j₀}, ∀ x y, (p : ℤ) ∣ (A a.1 j₀ * (A b.1 j₀)ᵀ) x y := by
  classical
  intro a b x y
  rw [hsymm b.1 j₀ b.2]
  by_cases hab : a.1 = b.1
  · rw [← hab]
    exact hdiag a.1 j₀ a.2 x y
  · exact hoff a.1 j₀ b.1 a.2 (Ne.symm b.2) hab x y

/-! #### Example 3: Linked Systems of Symmetric Designs -/

/-- A linked system of symmetric designs with parameters `(k, lam, σ, τ)`: a family of `v × v`
`(0, 1)`-matrices `A i j` (`i ≠ j`) satisfying `A i jᵀ = A j i`,
`A i j * A j i = (k - lam) • 1 + lam • Jᵥ`, and
`A i j * A j s = σ • A i s + τ • (Jᵥ - A i s)` for distinct `i, j, s`. -/
def IsLinkedSystemSymmetricDesigns {I v : Type*} [Fintype v] [DecidableEq v]
    (A : I → I → Matrix v v ℤ) (k lam σ τ : ℤ) : Prop :=
  (∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
  (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
  (∀ i j, i ≠ j → A i j * A j i = (k - lam) • (1 : Matrix v v ℤ) + lam • allOnesMat v) ∧
  (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
    A i j * A j s = σ • A i s + τ • (allOnesMat v - A i s))

/-- Definitional unfolding of `IsLinkedSystemSymmetricDesigns`. -/
lemma isLinkedSystemSymmetricDesigns_def {I v : Type*} [Fintype v] [DecidableEq v]
    (A : I → I → Matrix v v ℤ) (k lam σ τ : ℤ) :
    IsLinkedSystemSymmetricDesigns A k lam σ τ =
      ((∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
       (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
       (∀ i j, i ≠ j → A i j * A j i = (k - lam) • (1 : Matrix v v ℤ) + lam • allOnesMat v) ∧
       (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
         A i j * A j s = σ • A i s + τ • (allOnesMat v - A i s))) := by
  rfl

/-- Characterization of `IsLinkedSystemSymmetricDesigns`. -/
@[simp]
lemma isLinkedSystemSymmetricDesigns_iff {I v : Type*} [Fintype v] [DecidableEq v]
    {A : I → I → Matrix v v ℤ} {k lam σ τ : ℤ} :
    IsLinkedSystemSymmetricDesigns A k lam σ τ ↔
      (∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
      (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
      (∀ i j, i ≠ j → A i j * A j i = (k - lam) • (1 : Matrix v v ℤ) + lam • allOnesMat v) ∧
      (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
        A i j * A j s = σ • A i s + τ • (allOnesMat v - A i s)) := by
  rfl

/-- In a linked system of symmetric designs with `p` dividing `k, lam, σ, τ`, fixing a block `j₀`
gives a matrix family `{A i j₀ | i ≠ j₀}` whose pairwise Gram products have all entries divisible
by `p`. -/
theorem example_3_lsd_mul_transpose_dvd {I v : Type*} [Fintype v] [DecidableEq v]
    {A : I → I → Matrix v v ℤ} {k lam σ τ : ℤ} {p : ℕ}
    (hA : IsLinkedSystemSymmetricDesigns A k lam σ τ)
    (hk : (p : ℤ) ∣ k) (hlam : (p : ℤ) ∣ lam) (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ)
    (j₀ : I) :
    ∀ a b : {i : I // i ≠ j₀}, ∀ x y, (p : ℤ) ∣ (A a.1 j₀ * (A b.1 j₀)ᵀ) x y := by
  rw [isLinkedSystemSymmetricDesigns_iff] at hA
  refine linked_mul_transpose_dvd hA.2.1 (fun i j hij x y ↦ ?_) (fun i j s hij hjs his x y ↦ ?_) j₀
  · rw [hA.2.2.1 i j hij]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_sub hk hlam) _) (dvd_mul_of_dvd_left hlam _)
  · rw [hA.2.2.2 i j s hij hjs his]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_left hσ _) (dvd_mul_of_dvd_left hτ _)

/-- Self-orthogonal subspace code from a linked system of symmetric designs. -/
theorem example_3_lsd_selfOrthogonal {F I v : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype v] [DecidableEq v] (A : I → I → Matrix v v ℤ) {k lam σ τ : ℤ}
    (hA : IsLinkedSystemSymmetricDesigns A k lam σ τ)
    (hk : (p : ℤ) ∣ k) (hlam : (p : ℤ) ∣ lam) (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ)
    (j₀ : I) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀) :=
  theorem_1_selfOrthogonal _ (example_3_lsd_mul_transpose_dvd hA hk hlam hσ hτ j₀)

/-- LCD subspace code from a linked system of symmetric designs. -/
theorem example_3_lsd_lcd {F I v : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype v] [DecidableEq v] (A : I → I → Matrix v v ℤ) {k lam σ τ : ℤ}
    (hA : IsLinkedSystemSymmetricDesigns A k lam σ τ)
    (hk : (p : ℤ) ∣ k) (hlam : (p : ℤ) ∣ lam) (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ)
    (j₀ : I) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀) :=
  theorem_1_lcd _ (example_3_lsd_mul_transpose_dvd hA hk hlam hσ hτ j₀)

/-- Divisibility by `2` for the linked system of symmetric designs parameters in Table 2
when `4 ∣ n`. -/
theorem table_2_divisibility {n : ℤ} (hn : (4 : ℤ) ∣ n) :
    (2 : ℤ) ∣ (2 * n ^ 2 - n) ∧ (2 : ℤ) ∣ (n ^ 2 - n) ∧
      (2 : ℤ) ∣ (n ^ 2 - n / 2) ∧ (2 : ℤ) ∣ (n ^ 2 - 3 * n / 2) := by
  rcases hn with ⟨m, rfl⟩
  refine ⟨⟨16 * m ^ 2 - 2 * m, by ring⟩, ⟨8 * m ^ 2 - 2 * m, by ring⟩, ?_, ?_⟩
  · have hdiv : (4 * m) / 2 = 2 * m := by omega
    rw [hdiv]
    exact ⟨8 * m ^ 2 - m, by ring⟩
  · have hdiv : (3 * (4 * m)) / 2 = 6 * m := by omega
    rw [hdiv]
    exact ⟨8 * m ^ 2 - 3 * m, by ring⟩

/-- Sharp characterization of Table 2 divisibility by `2`: for even `n`, all four parameters
`2n² - n, n² - n, n² - n/2, n² - 3n/2` are even if and only if `4 ∣ n`. -/
theorem table_2_divisibility_iff {n : ℤ} (heven : (2 : ℤ) ∣ n) :
    ((2 : ℤ) ∣ (2 * n ^ 2 - n) ∧ (2 : ℤ) ∣ (n ^ 2 - n) ∧
      (2 : ℤ) ∣ (n ^ 2 - n / 2) ∧ (2 : ℤ) ∣ (n ^ 2 - 3 * n / 2)) ↔ (4 : ℤ) ∣ n := by
  refine ⟨fun h ↦ ?_, table_2_divisibility⟩
  rcases heven with ⟨r, rfl⟩
  have hσ := h.2.2.1
  have hdiv : (2 * r) / 2 = r := by omega
  rw [hdiv] at hσ
  have hsq : (2 : ℤ) ∣ (2 * r) ^ 2 := ⟨2 * r ^ 2, by ring⟩
  have hr : (2 : ℤ) ∣ r := by
    have hsub := dvd_sub hsq hσ
    simpa only [sub_sub_cancel] using hsub
  rcases hr with ⟨m, rfl⟩
  exact ⟨m, by ring⟩

/-- Counterexample showing that Table 2's claimed divisibility by `2` fails for even `n` not
divisible by `4`: at `n = 2` (the `(16, 6, 2)` linked system), `σ = 3` and `τ = 1` are odd. -/
theorem table_2_not_dvd_two_at_two :
    (2 : ℤ) ∣ (2 : ℤ) ∧
      ¬ ((2 : ℤ) ∣ ((2 : ℤ) ^ 2 - (2 : ℤ) / 2)) ∧
      ¬ ((2 : ℤ) ∣ ((2 : ℤ) ^ 2 - 3 * (2 : ℤ) / 2)) := by
  decide

/-! #### Example 4: Linked Systems of Symmetric Group Divisible Designs -/

/-- A linked system of symmetric group divisible designs (SGDDs) of order `m × n` with parameters
`(k, lam₁, lam₂, σ, τ)`. -/
def IsLinkedSystemSGDD {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) (k lam₁ lam₂ σ τ : ℤ) : Prop :=
  (∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
  (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
  (∀ i j, i ≠ j →
    A i j * A j i =
      k • (1 : Matrix (m × n) (m × n) ℤ) +
        lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
        lam₂ • (allOnesMat (m × n) - Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) ∧
  (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
    A i j * A j s = σ • A i s + τ • (allOnesMat (m × n) - A i s))

/-- Definitional unfolding of `IsLinkedSystemSGDD`. -/
lemma isLinkedSystemSGDD_def {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) (k lam₁ lam₂ σ τ : ℤ) :
    IsLinkedSystemSGDD A k lam₁ lam₂ σ τ =
      ((∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
       (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
       (∀ i j, i ≠ j →
         A i j * A j i =
           k • (1 : Matrix (m × n) (m × n) ℤ) +
             lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
             lam₂ • (allOnesMat (m × n) -
               Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) ∧
       (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
         A i j * A j s = σ • A i s + τ • (allOnesMat (m × n) - A i s))) := by
  rfl

/-- Characterization of `IsLinkedSystemSGDD`. -/
@[simp]
lemma isLinkedSystemSGDD_iff {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {A : I → I → Matrix (m × n) (m × n) ℤ} {k lam₁ lam₂ σ τ : ℤ} :
    IsLinkedSystemSGDD A k lam₁ lam₂ σ τ ↔
      (∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
      (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
      (∀ i j, i ≠ j →
        A i j * A j i =
          k • (1 : Matrix (m × n) (m × n) ℤ) +
            lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
            lam₂ • (allOnesMat (m × n) -
              Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) ∧
      (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
        A i j * A j s = σ • A i s + τ • (allOnesMat (m × n) - A i s)) := by
  rfl

/-- In a linked system of SGDDs with `p` dividing `k, lam₁, lam₂, σ, τ`, fixing a block `j₀`
gives a matrix family `{A i j₀ | i ≠ j₀}` whose pairwise Gram products have all entries
divisible by `p`. -/
theorem example_4_lsgdd_mul_transpose_dvd {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : I → I → Matrix (m × n) (m × n) ℤ}
    {k lam₁ lam₂ σ τ : ℤ} {p : ℕ}
    (hA : IsLinkedSystemSGDD A k lam₁ lam₂ σ τ)
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (j₀ : I) :
    ∀ a b : {i : I // i ≠ j₀}, ∀ x y, (p : ℤ) ∣ (A a.1 j₀ * (A b.1 j₀)ᵀ) x y := by
  rw [isLinkedSystemSGDD_iff] at hA
  refine linked_mul_transpose_dvd hA.2.1 (fun i j hij x y ↦ ?_) (fun i j s hij hjs his x y ↦ ?_) j₀
  · rw [hA.2.2.1 i j hij]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_left hl₁ _))
      (dvd_mul_of_dvd_left hl₂ _)
  · rw [hA.2.2.2 i j s hij hjs his]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_left hσ _) (dvd_mul_of_dvd_left hτ _)

/-- Self-orthogonal subspace code from a linked system of SGDDs. -/
theorem example_4_lsgdd_selfOrthogonal {F I m n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) {k lam₁ lam₂ σ τ : ℤ}
    (hA : IsLinkedSystemSGDD A k lam₁ lam₂ σ τ)
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (j₀ : I) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀) :=
  theorem_1_selfOrthogonal _ (example_4_lsgdd_mul_transpose_dvd hA hk hl₁ hl₂ hσ hτ j₀)

/-- LCD subspace code from a linked system of SGDDs. -/
theorem example_4_lsgdd_lcd {F I m n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) {k lam₁ lam₂ σ τ : ℤ}
    (hA : IsLinkedSystemSGDD A k lam₁ lam₂ σ τ)
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (j₀ : I) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀) :=
  theorem_1_lcd _ (example_4_lsgdd_mul_transpose_dvd hA hk hl₁ hl₂ hσ hτ j₀)

/-- Divisibility verification for all three rows of Table 3 (linked systems of SGDDs). -/
theorem table_3_divisibility :
    ((56 : ℕ) = 7 * 8 ∧ (2 : ℤ) ∣ 28 ∧ (2 : ℤ) ∣ 12 ∧ (2 : ℤ) ∣ 14 ∧
      (2 : ℤ) ∣ 16 ∧ (2 : ℤ) ∣ 12) ∧
    ((108 : ℕ) = 36 * 3 ∧ (2 : ℤ) ∣ 36 ∧ (2 : ℤ) ∣ 0 ∧ (2 : ℤ) ∣ 12 ∧
      (2 : ℤ) ∣ 16 ∧ (2 : ℤ) ∣ 10) ∧
    ((132 : ℕ) = 11 * 12 ∧ (3 : ℤ) ∣ 66 ∧ (3 : ℤ) ∣ 30 ∧ (3 : ℤ) ∣ 33 ∧
      (3 : ℤ) ∣ 36 ∧ (3 : ℤ) ∣ 30) := by
  decide

/-! #### Example 5: Linked Systems of Symmetric Group Divisible Designs of Type II -/

/-- A linked system of symmetric group divisible designs (SGDDs) of type II of order `m × n` with
parameters `(k, lam₁, lam₂, σ, τ, ρ)`. -/
def IsLinkedSystemSGDDTypeII {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) (k lam₁ lam₂ σ τ ρ : ℤ) : Prop :=
  (∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
  (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
  (∀ i j, i ≠ j →
    A i j * A j i =
      k • (1 : Matrix (m × n) (m × n) ℤ) +
        lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
        lam₂ • (allOnesMat (m × n) - Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) ∧
  (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
    A i j * A j s =
      σ • A i s +
        τ • (allOnesMat (m × n) - A i s -
          Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n)) +
        ρ • Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))

/-- Definitional unfolding of `IsLinkedSystemSGDDTypeII`. -/
lemma isLinkedSystemSGDDTypeII_def {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) (k lam₁ lam₂ σ τ ρ : ℤ) :
    IsLinkedSystemSGDDTypeII A k lam₁ lam₂ σ τ ρ =
      ((∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
       (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
       (∀ i j, i ≠ j →
         A i j * A j i =
           k • (1 : Matrix (m × n) (m × n) ℤ) +
             lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
             lam₂ • (allOnesMat (m × n) -
               Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) ∧
       (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
         A i j * A j s =
           σ • A i s +
             τ • (allOnesMat (m × n) - A i s -
               Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n)) +
             ρ • Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) := by
  rfl

/-- Characterization of `IsLinkedSystemSGDDTypeII`. -/
@[simp]
lemma isLinkedSystemSGDDTypeII_iff {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {A : I → I → Matrix (m × n) (m × n) ℤ} {k lam₁ lam₂ σ τ ρ : ℤ} :
    IsLinkedSystemSGDDTypeII A k lam₁ lam₂ σ τ ρ ↔
      (∀ i j, i ≠ j → ∀ x y, A i j x y = 0 ∨ A i j x y = 1) ∧
      (∀ i j, i ≠ j → (A i j)ᵀ = A j i) ∧
      (∀ i j, i ≠ j →
        A i j * A j i =
          k • (1 : Matrix (m × n) (m × n) ℤ) +
            lam₁ • (Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n) - 1) +
            lam₂ • (allOnesMat (m × n) -
              Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n))) ∧
      (∀ i j s, i ≠ j → j ≠ s → i ≠ s →
        A i j * A j s =
          σ • A i s +
            τ • (allOnesMat (m × n) - A i s -
              Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n)) +
            ρ • Matrix.kronecker (1 : Matrix m m ℤ) (allOnesMat n)) := by
  rfl

/-- In a linked system of SGDDs of type II with `p` dividing `k, lam₁, lam₂, σ, τ, ρ`, fixing a
block `j₀` gives a matrix family `{A i j₀ | i ≠ j₀}` whose pairwise Gram products have all
entries divisible by `p`. -/
theorem example_5_lsgdd2_mul_transpose_dvd {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : I → I → Matrix (m × n) (m × n) ℤ}
    {k lam₁ lam₂ σ τ ρ : ℤ} {p : ℕ}
    (hA : IsLinkedSystemSGDDTypeII A k lam₁ lam₂ σ τ ρ)
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (hρ : (p : ℤ) ∣ ρ) (j₀ : I) :
    ∀ a b : {i : I // i ≠ j₀}, ∀ x y, (p : ℤ) ∣ (A a.1 j₀ * (A b.1 j₀)ᵀ) x y := by
  rw [isLinkedSystemSGDDTypeII_iff] at hA
  refine linked_mul_transpose_dvd hA.2.1 (fun i j hij x y ↦ ?_) (fun i j s hij hjs his x y ↦ ?_) j₀
  · rw [hA.2.2.1 i j hij]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_left hl₁ _))
      (dvd_mul_of_dvd_left hl₂ _)
  · rw [hA.2.2.2 i j s hij hjs his]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_left hσ _) (dvd_mul_of_dvd_left hτ _))
      (dvd_mul_of_dvd_left hρ _)

/-- Self-orthogonal subspace code from a linked system of SGDDs of type II. -/
theorem example_5_lsgdd2_selfOrthogonal {F I m n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) {k lam₁ lam₂ σ τ ρ : ℤ}
    (hA : IsLinkedSystemSGDDTypeII A k lam₁ lam₂ σ τ ρ)
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (hρ : (p : ℤ) ∣ ρ) (j₀ : I) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀) :=
  theorem_1_selfOrthogonal _ (example_5_lsgdd2_mul_transpose_dvd hA hk hl₁ hl₂ hσ hτ hρ j₀)

/-- LCD subspace code from a linked system of SGDDs of type II. -/
theorem example_5_lsgdd2_lcd {F I m n : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : I → I → Matrix (m × n) (m × n) ℤ) {k lam₁ lam₂ σ τ ρ : ℤ}
    (hA : IsLinkedSystemSGDDTypeII A k lam₁ lam₂ σ τ ρ)
    (hk : (p : ℤ) ∣ k) (hl₁ : (p : ℤ) ∣ lam₁) (hl₂ : (p : ℤ) ∣ lam₂)
    (hσ : (p : ℤ) ∣ σ) (hτ : (p : ℤ) ∣ τ) (hρ : (p : ℤ) ∣ ρ) (j₀ : I) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F fun i : {i : I // i ≠ j₀} ↦ A i.1 j₀) :=
  theorem_1_lcd _ (example_5_lsgdd2_mul_transpose_dvd hA hk hl₁ hl₂ hσ hτ hρ j₀)

/-- Divisibility verification for Table 4 (linked systems of SGDDs of type II). -/
theorem table_4_divisibility :
    (378 : ℕ) = 14 * 27 ∧ (3 : ℤ) ∣ 117 ∧ (3 : ℤ) ∣ 36 ∧ (3 : ℤ) ∣ 36 ∧
      (3 : ℤ) ∣ 42 ∧ (3 : ℤ) ∣ 33 ∧ (3 : ℤ) ∣ 39 := by
  decide

end

end Papers.arxiv_2407_05695
