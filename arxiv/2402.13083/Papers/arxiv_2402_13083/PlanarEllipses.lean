module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregor Dolinar, Dijana Ilišević, Bojan
   Kuzma, Janko Marovt, "Bi-monotone maps on the set of all variance-covariance matrices with
   respect to minus partial order", arXiv:2402.13083 (v1), https://arxiv.org/abs/2402.13083,
   DOI: https://doi.org/10.1016/j.laa.2024.10.025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card

/-!
# Planar Concentric Ellipses and Incidence Classification (`arXiv:2402.13083v1`, Section 3 Part 1a)

This module develops the foundational geometry of planar concentric ellipses
`E_Q = {x ∈ ℝ² | xᵀ Q x = 1}` for positive-definite `2 × 2` real matrices `Q`, the 4-way
intersection classification, subspace plane determination (Lemma 3.1), and automatic surjectivity
onto image ellipses under bijections mapping concentric ellipses into concentric ellipses from
Section 3 (lines 384–500) of G. Dolinar, D. Ilišević, B. Kuzma, and J. Marovt, *"Bi-monotone maps
on the set of all variance-covariance matrices with respect to minus partial order"*
(`arXiv:2402.13083v1`, `MPO-PSD1.tex`). All results in this module
are proved under standard Lean axioms.

## Main declarations

- **Planar concentric ellipses, circles, and rotations**:
  `Papers.arxiv_2402_13083.planarEllipse`, `Papers.arxiv_2402_13083.planarEllipseInt`,
  `Papers.arxiv_2402_13083.planarEllipseExt`, `Papers.arxiv_2402_13083.IsConcentricEllipse`,
  `Papers.arxiv_2402_13083.IsStandardEllipse`, `Papers.arxiv_2402_13083.planarCircle`,
  `Papers.arxiv_2402_13083.unitCircle2D`, `Papers.arxiv_2402_13083.rot2`,
  `Papers.arxiv_2402_13083.planarEllipse_subset_union_planarEllipseInt_iff`,
  `Papers.arxiv_2402_13083.planarEllipse_subset_planarEllipseInt_iff`,
  `Papers.arxiv_2402_13083.forall_dotProduct_le_one_iff_sub_one_posSemidef`,
  `Papers.arxiv_2402_13083.planarEllipse_subset_int_one_iff_sub_one_posDef`.
- **Matrix uniqueness & 4-way intersection classification**:
  `Papers.arxiv_2402_13083.eq_of_five_le_encard_inter_planarEllipse`,
  `Papers.arxiv_2402_13083.IsConcentricEllipse.matrix`, `Papers.arxiv_2402_13083.ellipseInt`,
  `Papers.arxiv_2402_13083.TouchesEllipse`,
  `Papers.arxiv_2402_13083.planarEllipse_inter_eq_empty_iff_det_pos`,
  `Papers.arxiv_2402_13083.planarEllipse_inter_eq_empty_iff_subset_int`,
  `Papers.arxiv_2402_13083.touchesEllipse_planarEllipse_iff`,
  `Papers.arxiv_2402_13083.encard_inter_planarEllipse_eq_four_iff`,
  `Papers.arxiv_2402_13083.ncard_inter_planarEllipse_eq_four_iff`.
- **Subspace concentric ellipses (Lemma 3.1)**:
  `Papers.arxiv_2402_13083.IsSubspaceConcentricEllipse`,
  `Papers.arxiv_2402_13083.IsSubspaceConcentricEllipse.eq_iff_exists_four_le_encard_inter`,
  `Papers.arxiv_2402_13083.IsSubspaceConcentricEllipse.exists_ncard_inter_eq_four`.
- **Automatic surjectivity onto image ellipses**:
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto`,
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto.map_zero`,
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto.isConcentricEllipse_image`.

## Source correspondence

- `\label{lem:3.1}`:
  `Papers.arxiv_2402_13083.IsSubspaceConcentricEllipse.eq_iff_exists_four_le_encard_inter`,
  `Papers.arxiv_2402_13083.IsSubspaceConcentricEllipse.exists_ncard_inter_eq_four`.
- Lines 399–406 & 486–500: `Papers.arxiv_2402_13083.planarEllipse`,
  `Papers.arxiv_2402_13083.planarEllipseInt`, `Papers.arxiv_2402_13083.planarEllipseExt`,
  `Papers.arxiv_2402_13083.IsConcentricEllipse`, `Papers.arxiv_2402_13083.IsStandardEllipse`,
  `Papers.arxiv_2402_13083.planarCircle`, `Papers.arxiv_2402_13083.unitCircle2D`,
  `Papers.arxiv_2402_13083.rot2`.

## Formalization Notes

- None in the material covered by this file.
-/

public section

namespace Papers.arxiv_2402_13083

open Matrix Submodule Set
open scoped Matrix

/-! ### 1. Planar concentric ellipses, circles, rotations, and eigenvalue criteria -/

/-- The concentric planar curve `{x ∈ ℝ² | xᵀ Q x = 1}` induced by a `2 × 2` real matrix `Q`. -/
@[expose] def planarEllipse (Q : Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {x | x ⬝ᵥ (Q *ᵥ x) = 1}
lemma planarEllipse_def (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    planarEllipse Q = {x | x ⬝ᵥ (Q *ᵥ x) = 1} := rfl
@[simp, grind =] lemma mem_planarEllipse_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ} :
    x ∈ planarEllipse Q ↔ x ⬝ᵥ (Q *ᵥ x) = 1 := Iff.rfl

/-- The open interior `{x ∈ ℝ² | xᵀ Q x < 1}` of the planar quadric induced by `Q`. -/
@[expose] def planarEllipseInt (Q : Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {x | x ⬝ᵥ (Q *ᵥ x) < 1}
lemma planarEllipseInt_def (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    planarEllipseInt Q = {x | x ⬝ᵥ (Q *ᵥ x) < 1} := rfl
@[simp, grind =] lemma mem_planarEllipseInt_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ} :
    x ∈ planarEllipseInt Q ↔ x ⬝ᵥ (Q *ᵥ x) < 1 := Iff.rfl

/-- The open exterior `{x ∈ ℝ² | 1 < xᵀ Q x}` of the planar quadric induced by `Q`. -/
@[expose] def planarEllipseExt (Q : Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {x | 1 < x ⬝ᵥ (Q *ᵥ x)}
lemma planarEllipseExt_def (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    planarEllipseExt Q = {x | 1 < x ⬝ᵥ (Q *ᵥ x)} := rfl
@[simp, grind =] lemma mem_planarEllipseExt_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ} :
    x ∈ planarEllipseExt Q ↔ 1 < x ⬝ᵥ (Q *ᵥ x) := Iff.rfl

/-- The origin never lies on `planarEllipse Q`. -/
lemma zero_notMem_planarEllipse (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (0 : Fin 2 → ℝ) ∉ planarEllipse Q := by simp

/-- The origin always lies in `planarEllipseInt Q`. -/
lemma zero_mem_planarEllipseInt (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (0 : Fin 2 → ℝ) ∈ planarEllipseInt Q := by simp

/-- Central symmetry (`x ↦ -x`) of `planarEllipse Q`. -/
lemma neg_mem_planarEllipse_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ} :
    -x ∈ planarEllipse Q ↔ x ∈ planarEllipse Q := by simp [mem_planarEllipse_iff, mulVec_neg]

/-- The concentric circle `K_ρ = {x ∈ ℝ² | ‖x‖₂ = ρ}` of radius `ρ` centered at the origin. -/
@[expose] def planarCircle (ρ : ℝ) : Set (Fin 2 → ℝ) := {x | ‖WithLp.toLp 2 x‖ = ρ}
lemma planarCircle_def (ρ : ℝ) : planarCircle ρ = {x | ‖WithLp.toLp 2 x‖ = ρ} := rfl
@[simp, grind =] lemma mem_planarCircle_iff {ρ : ℝ} {x : Fin 2 → ℝ} :
    x ∈ planarCircle ρ ↔ ‖WithLp.toLp 2 x‖ = ρ := Iff.rfl

/-- The Euclidean unit circle `K = E_I` in `ℝ²`. -/
@[expose] def unitCircle2D : Set (Fin 2 → ℝ) := planarEllipse 1
lemma unitCircle2D_def : unitCircle2D = planarEllipse 1 := rfl
@[simp, grind =] lemma mem_unitCircle2D_iff {x : Fin 2 → ℝ} : x ∈ unitCircle2D ↔ x ⬝ᵥ x = 1 := by
  simp [unitCircle2D]

private lemma norm_toLp_two_sq (x : Fin 2 → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, dotProduct, sq]

/-- The unit circle `unitCircle2D` coincides with `planarCircle 1`. -/
theorem unitCircle2D_eq_planarCircle_one : unitCircle2D = planarCircle 1 := by
  ext x; rw [mem_unitCircle2D_iff, mem_planarCircle_iff, ← norm_toLp_two_sq]
  exact ⟨fun h ↦ (sq_eq_one_iff.mp h).resolve_right
    (by linarith [norm_nonneg (WithLp.toLp 2 x)]), fun h ↦ by rw [h, one_pow]⟩

/-- For `0 < ρ`, the circle `K_ρ` of radius `ρ` equals `planarEllipse ((ρ ^ 2)⁻¹ • 1)`. -/
theorem planarCircle_eq_planarEllipse {ρ : ℝ} (hρ : 0 < ρ) :
    planarCircle ρ = planarEllipse ((ρ ^ 2)⁻¹ • 1) := by
  ext x; rw [mem_planarCircle_iff, mem_planarEllipse_iff]
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← norm_toLp_two_sq]
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
  refine ⟨fun hx ↦ by rw [hx, inv_mul_cancel₀ hρ2], fun hx ↦ ?_⟩
  refine (sq_eq_sq₀ (norm_nonneg _) hρ.le).mp ?_
  calc ‖WithLp.toLp 2 x‖ ^ 2 = ρ ^ 2 * ((ρ ^ 2)⁻¹ * ‖WithLp.toLp 2 x‖ ^ 2) := by field_simp [hρ2]
    _ = ρ ^ 2 := by rw [hx, mul_one]

/-- The planar rotation matrix `R_φ = [[cos φ, -sin φ], [sin φ, cos φ]]`. -/
@[expose] noncomputable def rot2 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]]
lemma rot2_def (φ : ℝ) :
    rot2 φ = Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]] := rfl
@[simp] lemma rot2_zero_zero (φ : ℝ) : rot2 φ 0 0 = Real.cos φ := rfl
@[simp] lemma rot2_zero_one (φ : ℝ) : rot2 φ 0 1 = -Real.sin φ := rfl
@[simp] lemma rot2_one_zero (φ : ℝ) : rot2 φ 1 0 = Real.sin φ := rfl
@[simp] lemma rot2_one_one (φ : ℝ) : rot2 φ 1 1 = Real.cos φ := rfl

@[simp] theorem rot2_mul_transpose (φ : ℝ) : rot2 φ * (rot2 φ)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [Real.sin_sq_add_cos_sq φ]

@[simp] theorem transpose_mul_rot2 (φ : ℝ) : (rot2 φ)ᵀ * rot2 φ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [Real.sin_sq_add_cos_sq φ]

@[simp] theorem det_rot2 (φ : ℝ) : (rot2 φ).det = 1 := by
  rw [Matrix.det_fin_two]; simp [rot2]; linarith [Real.sin_sq_add_cos_sq φ]

/-- Negating the angle transposes the planar rotation matrix `rot2`. -/
theorem rot2_neg (φ : ℝ) : rot2 (-φ) = (rot2 φ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2]

/-- Every planar rotation matrix `rot2 φ` is invertible. -/
theorem isUnit_rot2 (φ : ℝ) : IsUnit (rot2 φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_rot2]; exact isUnit_one

/-- A subset `E ⊆ ℝ²` is a concentric ellipse centered at the origin if `E = E_Q` for some
positive-definite `2 × 2` real matrix `Q`. -/
@[expose] def IsConcentricEllipse (E : Set (Fin 2 → ℝ)) : Prop :=
  ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧ E = planarEllipse Q
lemma isConcentricEllipse_def (E : Set (Fin 2 → ℝ)) :
    IsConcentricEllipse E = (∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧ E = planarEllipse Q) :=
  rfl
@[simp, grind =] lemma isConcentricEllipse_iff {E : Set (Fin 2 → ℝ)} :
    IsConcentricEllipse E ↔ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧ E = planarEllipse Q :=
  Iff.rfl

/-- A concentric ellipse in `ℝ²` is standard if `E = E_{diag(a, b)}` with `0 < a` and `0 < b`. -/
@[expose] def IsStandardEllipse (E : Set (Fin 2 → ℝ)) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ E = planarEllipse (diagonal ![a, b])
lemma isStandardEllipse_def (E : Set (Fin 2 → ℝ)) :
    IsStandardEllipse E =
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ E = planarEllipse (diagonal ![a, b])) := rfl
@[simp, grind =] lemma isStandardEllipse_iff {E : Set (Fin 2 → ℝ)} :
    IsStandardEllipse E ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ E = planarEllipse (diagonal ![a, b]) := Iff.rfl

/-- Every standard ellipse is a concentric ellipse. -/
theorem IsStandardEllipse.isConcentricEllipse {E : Set (Fin 2 → ℝ)} (hE : IsStandardEllipse E) :
    IsConcentricEllipse E := by
  rcases hE with ⟨a, b, ha, hb, rfl⟩
  exact ⟨diagonal ![a, b], posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> assumption, rfl⟩

/-- Every positive-definite `2 × 2` real matrix induces a concentric ellipse. -/
theorem isConcentricEllipse_planarEllipse {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    IsConcentricEllipse (planarEllipse Q) := ⟨Q, hQ, rfl⟩

/-- Every positive-radius circle `K_ρ` (`0 < ρ`) is a concentric ellipse. -/
theorem isConcentricEllipse_planarCircle {ρ : ℝ} (hρ : 0 < ρ) :
    IsConcentricEllipse (planarCircle ρ) := by
  rw [planarCircle_eq_planarEllipse hρ]
  exact isConcentricEllipse_planarEllipse (PosDef.one.smul (inv_pos.mpr (pow_pos hρ 2)))

/-- The Euclidean unit circle `unitCircle2D` is a concentric ellipse. -/
theorem isConcentricEllipse_unitCircle2D : IsConcentricEllipse unitCircle2D :=
  isConcentricEllipse_planarEllipse PosDef.one

private noncomputable def rayPoint (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (Real.sqrt (v ⬝ᵥ (Q *ᵥ v)))⁻¹ • v

private lemma rayPoint_mem_planarEllipse {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : rayPoint Q v ∈ planarEllipse Q := by
  have hs : 0 < v ⬝ᵥ (Q *ᵥ v) := hQ.dotProduct_mulVec_pos hv
  rw [rayPoint, mem_planarEllipse_iff, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs.le,
    inv_mul_cancel₀ hs.ne']

private lemma rayPoint_ne_zero {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : rayPoint Q v ≠ 0 :=
  fun h0 ↦ zero_notMem_planarEllipse Q (h0 ▸ rayPoint_mem_planarEllipse hQ hv)

/-- Non-strict Loewner containment criterion:
`planarEllipse Q₁ ⊆ planarEllipse Q₂ ∪ planarEllipseInt Q₂` iff `(Q₁ - Q₂).PosSemidef`. -/
theorem planarEllipse_subset_union_planarEllipseInt_iff {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.IsHermitian) :
    planarEllipse Q₁ ⊆ planarEllipse Q₂ ∪ planarEllipseInt Q₂ ↔ (Q₁ - Q₂).PosSemidef := by
  have hmem_le : ∀ x, x ∈ planarEllipse Q₂ ∪ planarEllipseInt Q₂ ↔ x ⬝ᵥ (Q₂ *ᵥ x) ≤ 1 :=
    fun _ ↦ le_iff_eq_or_lt.symm
  refine ⟨fun h ↦ PosSemidef.of_dotProduct_mulVec_nonneg (h₁.isHermitian.sub h₂) fun y ↦ ?_,
    fun h x hx ↦ ?_⟩
  · simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    by_cases hy : y = 0; · simp [hy]
    have hs : 0 < y ⬝ᵥ (Q₁ *ᵥ y) := h₁.dotProduct_mulVec_pos hy
    have hle := (hmem_le _).mp (h (rayPoint_mem_planarEllipse h₁ hy))
    simp only [rayPoint, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs.le] at hle
    exact (inv_mul_le_iff₀ hs).mp hle |>.trans_eq (mul_one _)
  · have hnn := h.dotProduct_mulVec_nonneg x; rw [mem_planarEllipse_iff] at hx
    simp only [star_trivial, sub_mulVec, dotProduct_sub, hx, sub_nonneg] at hnn
    exact (hmem_le x).mpr hnn

/-- Strict Loewner containment criterion: `planarEllipse Q₁ ⊆ planarEllipseInt Q₂` iff
`(Q₁ - Q₂).PosDef`. -/
theorem planarEllipse_subset_planarEllipseInt_iff {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.IsHermitian) :
    planarEllipse Q₁ ⊆ planarEllipseInt Q₂ ↔ (Q₁ - Q₂).PosDef := by
  refine ⟨fun h ↦ PosDef.of_dotProduct_mulVec_pos (h₁.isHermitian.sub h₂) fun y hy ↦ ?_,
    fun h x hx ↦ ?_⟩
  · simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_pos]
    have hs : 0 < y ⬝ᵥ (Q₁ *ᵥ y) := h₁.dotProduct_mulVec_pos hy
    have hlt : rayPoint Q₁ y ⬝ᵥ (Q₂ *ᵥ rayPoint Q₁ y) < 1 :=
      h (rayPoint_mem_planarEllipse h₁ hy)
    simp only [rayPoint, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs.le] at hlt
    exact (inv_mul_lt_iff₀ hs).mp hlt |>.trans_eq (mul_one _)
  · have hpos := h.dotProduct_mulVec_pos (x := x) (fun h0 ↦ zero_notMem_planarEllipse Q₁ (h0 ▸ hx))
    rw [mem_planarEllipse_iff] at hx
    simp only [star_trivial, sub_mulVec, dotProduct_sub, hx, sub_pos] at hpos; exact hpos

private lemma sub_one_eq_eigenvectorUnitary_conj {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.IsHermitian) :
    Q - 1 = (hQ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
      diagonal (fun i ↦ hQ.eigenvalues i - 1) *
      star (hQ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hu : (hQ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
      star (hQ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hdiag : diagonal (fun i ↦ hQ.eigenvalues i - 1) =
      diagonal (RCLike.ofReal ∘ hQ.eigenvalues) - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, mul_sub, sub_mul, mul_one, hu]; exact congrArg (· - 1) hQ.spectral_theorem

/-- For positive-definite `Q`, `(Q - 1).PosSemidef` iff all eigenvalues of `Q` are `≥ 1`. -/
theorem sub_one_posSemidef_iff_one_le_eigenvalues {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) : (Q - 1).PosSemidef ↔ ∀ i, 1 ≤ hQ.isHermitian.eigenvalues i := by
  rw [sub_one_eq_eigenvectorUnitary_conj hQ.isHermitian,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, posSemidef_diagonal_iff]
  exact forall_congr' fun _ ↦ sub_nonneg

/-- For positive-definite `Q`, `(Q - 1).PosDef` iff all eigenvalues of `Q` are `> 1`. -/
theorem sub_one_posDef_iff_one_lt_eigenvalues {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) : (Q - 1).PosDef ↔ ∀ i, 1 < hQ.isHermitian.eigenvalues i := by
  rw [sub_one_eq_eigenvectorUnitary_conj hQ.isHermitian,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, posDef_diagonal_iff]
  exact forall_congr' fun _ ↦ sub_pos

/-- For positive-definite `Q`, `planarEllipse Q` lies in `{x | x ⬝ᵥ x ≤ 1}` iff
`(Q - 1).PosSemidef`. -/
theorem forall_dotProduct_le_one_iff_sub_one_posSemidef {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) : (∀ x ∈ planarEllipse Q, x ⬝ᵥ x ≤ 1) ↔ (Q - 1).PosSemidef := by
  rw [← planarEllipse_subset_union_planarEllipseInt_iff hQ isHermitian_one]
  exact forall₂_congr fun x _ ↦ by simp [le_iff_eq_or_lt]

/-- For positive-definite `Q`, `planarEllipse Q` lies in `{x | x ⬝ᵥ x ≤ 1}` iff every eigenvalue
of `Q` is at least `1`. -/
theorem forall_dotProduct_le_one_iff_one_le_eigenvalues {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) :
    (∀ x ∈ planarEllipse Q, x ⬝ᵥ x ≤ 1) ↔ ∀ i, 1 ≤ hQ.isHermitian.eigenvalues i :=
  (forall_dotProduct_le_one_iff_sub_one_posSemidef hQ).trans
    (sub_one_posSemidef_iff_one_le_eigenvalues hQ)

/-- For positive-definite `Q`, `planarEllipse Q ⊆ planarEllipseInt 1` iff `(Q - 1).PosDef`. -/
theorem planarEllipse_subset_int_one_iff_sub_one_posDef {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) : planarEllipse Q ⊆ planarEllipseInt 1 ↔ (Q - 1).PosDef :=
  planarEllipse_subset_planarEllipseInt_iff hQ isHermitian_one

/-- For positive-definite `Q`, `planarEllipse Q ⊆ planarEllipseInt 1` iff every eigenvalue of `Q`
exceeds `1`. -/
theorem planarEllipse_subset_int_one_iff_one_lt_eigenvalues {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) :
    planarEllipse Q ⊆ planarEllipseInt 1 ↔ ∀ i, 1 < hQ.isHermitian.eigenvalues i :=
  (planarEllipse_subset_int_one_iff_sub_one_posDef hQ).trans
    (sub_one_posDef_iff_one_lt_eigenvalues hQ)

/-! ### 2. Matrix uniqueness and sharp 4-way intersection classification -/

private lemma vec2_ne_neg_self {v : Fin 2 → ℝ} (hv : v ≠ 0) : v ≠ -v := by
  intro h; apply hv; ext i
  have hi := congrFun h i; simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith

private lemma smul_mem_planarEllipse_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) {c : ℝ} :
    c • v ∈ planarEllipse Q ↔ c • v = rayPoint Q v ∨ c • v = -rayPoint Q v := by
  have hs : 0 < v ⬝ᵥ (Q *ᵥ v) := hQ.dotProduct_mulVec_pos hv
  let r : ℝ := (Real.sqrt (v ⬝ᵥ (Q *ᵥ v)))⁻¹
  have hr2 : r ^ 2 * (v ⬝ᵥ (Q *ᵥ v)) = 1 := by
    dsimp [r]; rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rw [mem_planarEllipse_iff, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← sq] at hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hs.ne' (hc.trans hr2.symm)) with
      rfl | rfl
    · exact Or.inl rfl
    · simp [rayPoint, r]
  · rintro (h | h) <;> rw [h]
    · exact rayPoint_mem_planarEllipse hQ hv
    · exact neg_mem_planarEllipse_iff.mpr (rayPoint_mem_planarEllipse hQ hv)

/-- Every concentric ellipse `planarEllipse Q` (`Q.PosDef`) is infinite. -/
theorem infinite_planarEllipse {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    (planarEllipse Q).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ ↦ rayPoint Q ![1, t]) ?_
    fun t ↦ rayPoint_mem_planarEllipse hQ (fun h0 ↦ one_ne_zero (congrFun h0 0))
  intro t₁ t₂ h
  have hv₁ : (![1, t₁] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [rayPoint, Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul,
    mul_one] at h0 h1
  rw [← h0] at h1
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (hQ.dotProduct_mulVec_pos hv₁)).ne') h1

@[simp] theorem encard_planarEllipse {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    (planarEllipse Q).encard = ⊤ := (infinite_planarEllipse hQ).encard_eq

private lemma isHermitian_quadForm_eigenvectorUnitary {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.IsHermitian) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (D *ᵥ x) =
      hD.eigenvalues 0 * ((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) 0 ^ 2 +
        hD.eigenvalues 1 * ((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) 1 ^ 2 := by
  have hspec : D = (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) * diagonal hD.eigenvalues *
      (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simpa [Matrix.star_eq_conjTranspose] using hD.spectral_theorem
  calc x ⬝ᵥ (D *ᵥ x)
      = x ⬝ᵥ (((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) * diagonal hD.eigenvalues *
          (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *ᵥ x) :=
        congrArg (fun M ↦ x ⬝ᵥ (M *ᵥ x)) hspec
    _ = ((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) ⬝ᵥ
          (diagonal hD.eigenvalues *ᵥ
            ((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    _ = _ := by simp [dotProduct, Fin.sum_univ_two, mulVec_diagonal, sq]; ring

private lemma isHermitian_det_eq_mul_eigenvalues {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.IsHermitian) : D.det = hD.eigenvalues 0 * hD.eigenvalues 1 := by
  simpa [Fin.prod_univ_two] using hD.det_eq_prod_eigenvalues

private lemma unitary_mul_transpose_mulVec {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsHermitian)
    (x : Fin 2 → ℝ) :
    (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      ((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) = x := by
  have hU : (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
      (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hD.eigenvectorUnitary
  rw [mulVec_mulVec, hU, one_mulVec]

private lemma unitary_transpose_mul_mulVec {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsHermitian)
    (y : Fin 2 → ℝ) :
    (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ
      ((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) = y := by
  have hUt : (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hD.eigenvectorUnitary.2
  rw [mulVec_mulVec, hUt, one_mulVec]

private lemma posDef_inter_subset_of_det_pos {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (hdet : 0 < (Q₁ - Q₂).det) :
    planarEllipse Q₁ ⊆ planarEllipseInt Q₂ ∨ planarEllipse Q₂ ⊆ planarEllipseInt Q₁ := by
  have hD := h₁.isHermitian.sub h₂.isHermitian
  have hprod : 0 < hD.eigenvalues 0 * hD.eigenvalues 1 := by
    rwa [← isHermitian_det_eq_mul_eigenvalues hD]
  rcases mul_pos_iff.mp hprod with ⟨he₀, he₁⟩ | ⟨he₀, he₁⟩
  · exact Or.inl <| (planarEllipse_subset_planarEllipseInt_iff h₁ h₂.isHermitian).mpr
      (hD.posDef_iff_eigenvalues_pos.mpr fun i ↦ by fin_cases i <;> assumption)
  · right
    refine (planarEllipse_subset_planarEllipseInt_iff h₂ h₁.isHermitian).mpr
      (PosDef.of_dotProduct_mulVec_pos (h₂.isHermitian.sub h₁.isHermitian) fun x hx ↦ ?_)
    have hx_y : (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x ≠ 0 :=
      fun hy ↦ hx (by rw [← unitary_mul_transpose_mulVec hD x, hy, mulVec_zero])
    have hneg : x ⬝ᵥ ((Q₁ - Q₂) *ᵥ x) < 0 := by
      rw [isHermitian_quadForm_eigenvectorUnitary hD x]
      rcases Function.ne_iff.mp hx_y with ⟨i, hi⟩; fin_cases i
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos he₀ (sq_pos_of_ne_zero hi))
          (mul_nonpos_of_nonpos_of_nonneg he₁.le (sq_nonneg _))
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg he₀.le (sq_nonneg _))
          (mul_neg_of_neg_of_pos he₁ (sq_pos_of_ne_zero hi))
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at hneg ⊢; linarith

private lemma rayPoint_mem_second {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ} (h₁ : Q₁.PosDef)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) (hwD : rayPoint Q₁ w ⬝ᵥ ((Q₁ - Q₂) *ᵥ rayPoint Q₁ w) = 0) :
    rayPoint Q₁ w ∈ planarEllipse Q₂ := by
  rw [sub_mulVec, dotProduct_sub, mem_planarEllipse_iff.mp (rayPoint_mem_planarEllipse h₁ hw),
    sub_eq_zero] at hwD
  exact mem_planarEllipse_iff.mpr hwD.symm

private lemma ray_inter_pair {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ} (h₁ : Q₁.PosDef)
    {w : Fin 2 → ℝ} (hw : w ≠ 0)
    (hiff : ∀ x, x ⬝ᵥ ((Q₁ - Q₂) *ᵥ x) = 0 ↔ ∃ c : ℝ, x = c • w) :
    planarEllipse Q₁ ∩ planarEllipse Q₂ = {rayPoint Q₁ w, -rayPoint Q₁ w} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, ?_⟩
  · rcases (hiff x).mp (by rw [sub_mulVec, dotProduct_sub, mem_planarEllipse_iff.mp hx₁,
      mem_planarEllipse_iff.mp hx₂, sub_self]) with ⟨c, rfl⟩
    exact (smul_mem_planarEllipse_iff h₁ hw).mp hx₁
  · have hp₁ := rayPoint_mem_planarEllipse h₁ hw
    have hp₂ := rayPoint_mem_second h₁ hw ((hiff _).mpr ⟨_, rfl⟩)
    rintro (rfl | rfl)
    · exact ⟨hp₁, hp₂⟩
    · exact ⟨neg_mem_planarEllipse_iff.mpr hp₁, neg_mem_planarEllipse_iff.mpr hp₂⟩

private lemma posDef_inter_eq_pair_of_det_eq_zero {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (hne : Q₁ ≠ Q₂) (hdet : (Q₁ - Q₂).det = 0) :
    (planarEllipse Q₁ ∩ planarEllipse Q₂).ncard = 2 ∧
      (planarEllipse Q₁ ∩ planarEllipse Q₂).encard = 2 ∧
      (planarEllipse Q₁ ⊆ planarEllipse Q₂ ∪ planarEllipseInt Q₂ ∨
        planarEllipse Q₂ ⊆ planarEllipse Q₁ ∪ planarEllipseInt Q₁) := by
  have hD : (Q₁ - Q₂).IsHermitian := h₁.isHermitian.sub h₂.isHermitian
  have heig_ne : hD.eigenvalues ≠ 0 := mt hD.eigenvalues_eq_zero_iff.mp (sub_ne_zero.mpr hne)
  have hprod : hD.eigenvalues 0 * hD.eigenvalues 1 = 0 := by
    rwa [← isHermitian_det_eq_mul_eigenvalues hD]
  have hsub_or : planarEllipse Q₁ ⊆ planarEllipse Q₂ ∪ planarEllipseInt Q₂ ∨
      planarEllipse Q₂ ⊆ planarEllipse Q₁ ∪ planarEllipseInt Q₁ := by
    rw [planarEllipse_subset_union_planarEllipseInt_iff h₁ h₂.isHermitian,
      planarEllipse_subset_union_planarEllipseInt_iff h₂ h₁.isHermitian]
    have hsign : (∀ x, 0 ≤ x ⬝ᵥ ((Q₁ - Q₂) *ᵥ x)) ∨ (∀ x, x ⬝ᵥ ((Q₁ - Q₂) *ᵥ x) ≤ 0) := by
      rcases mul_eq_zero.mp hprod with he0 | he1
      · rcases le_total 0 (hD.eigenvalues 1) with hp | hn
        · exact Or.inl fun x ↦ by
            rw [isHermitian_quadForm_eigenvectorUnitary hD x, he0, zero_mul, zero_add]
            exact mul_nonneg hp (sq_nonneg _)
        · exact Or.inr fun x ↦ by
            rw [isHermitian_quadForm_eigenvectorUnitary hD x, he0, zero_mul, zero_add]
            exact mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)
      · rcases le_total 0 (hD.eigenvalues 0) with hp | hn
        · exact Or.inl fun x ↦ by
            rw [isHermitian_quadForm_eigenvectorUnitary hD x, he1, zero_mul, add_zero]
            exact mul_nonneg hp (sq_nonneg _)
        · exact Or.inr fun x ↦ by
            rw [isHermitian_quadForm_eigenvectorUnitary hD x, he1, zero_mul, add_zero]
            exact mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)
    rcases hsign with hge | hle
    · exact Or.inl (PosSemidef.of_dotProduct_mulVec_nonneg hD fun x ↦ by simpa using hge x)
    · refine Or.inr (PosSemidef.of_dotProduct_mulVec_nonneg
        (h₂.isHermitian.sub h₁.isHermitian) fun x ↦ ?_)
      have h0 := hle x; simp only [star_trivial, sub_mulVec, dotProduct_sub] at h0 ⊢; linarith
  have hex_ray : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧
      ∀ x, x ⬝ᵥ ((Q₁ - Q₂) *ᵥ x) = 0 ↔ ∃ c : ℝ, x = c • w := by
    rcases mul_eq_zero.mp hprod with he0 | he1
    · have he1 : hD.eigenvalues 1 ≠ 0 := fun h1 ↦ heig_ne (by ext i; fin_cases i <;> assumption)
      refine ⟨(hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0], fun h0 ↦ ?_,
        fun x ↦ ?_⟩
      · have h := unitary_transpose_mul_mulVec hD ![1, 0]
        rw [h0, mulVec_zero] at h; exact one_ne_zero (congrFun h.symm 0)
      · rw [isHermitian_quadForm_eigenvectorUnitary hD x, he0, zero_mul, zero_add, mul_eq_zero,
          or_iff_right he1, sq_eq_zero_iff]
        refine ⟨fun hy1 ↦ ⟨((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) 0, ?_⟩,
          fun ⟨c, hcx⟩ ↦ by rw [hcx, mulVec_smul, unitary_transpose_mul_mulVec]; simp⟩
        have hy : (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x =
            (((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) 0) • ![1, 0] := by
          ext i; fin_cases i <;> [simp; simpa using hy1]
        rw [← mulVec_smul, ← hy, unitary_mul_transpose_mulVec]
    · have he0 : hD.eigenvalues 0 ≠ 0 := fun h0 ↦ heig_ne (by ext i; fin_cases i <;> assumption)
      refine ⟨(hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1], fun h0 ↦ ?_,
        fun x ↦ ?_⟩
      · have h := unitary_transpose_mul_mulVec hD ![0, 1]
        rw [h0, mulVec_zero] at h; exact one_ne_zero (congrFun h.symm 1)
      · rw [isHermitian_quadForm_eigenvectorUnitary hD x, he1, zero_mul, add_zero, mul_eq_zero,
          or_iff_right he0, sq_eq_zero_iff]
        refine ⟨fun hy0 ↦ ⟨((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) 1, ?_⟩,
          fun ⟨c, hcx⟩ ↦ by rw [hcx, mulVec_smul, unitary_transpose_mul_mulVec]; simp⟩
        have hy : (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x =
            (((hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) 1) • ![0, 1] := by
          ext i; fin_cases i <;> [simpa using hy0; simp]
        rw [← mulVec_smul, ← hy, unitary_mul_transpose_mulVec]
  rcases hex_ray with ⟨w, hw, hiff⟩
  have hset := ray_inter_pair h₁ hw hiff
  have hne_pt := vec2_ne_neg_self (rayPoint_ne_zero h₁ hw)
  exact ⟨by rw [hset, Set.ncard_pair hne_pt], by rw [hset, Set.encard_pair hne_pt], hsub_or⟩

private lemma posDef_inter_card_four_of_det_neg {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (hdet : (Q₁ - Q₂).det < 0) :
    (planarEllipse Q₁ ∩ planarEllipse Q₂).ncard = 4 ∧
      (planarEllipse Q₁ ∩ planarEllipse Q₂).encard = 4 := by
  have hD : (Q₁ - Q₂).IsHermitian := h₁.isHermitian.sub h₂.isHermitian
  have hprod : hD.eigenvalues 0 * hD.eigenvalues 1 < 0 := by
    rwa [← isHermitian_det_eq_mul_eigenvalues hD]
  have ha0 : 0 < |hD.eigenvalues 0| := abs_pos.mpr fun h ↦ by simp [h] at hprod
  have ha1 : 0 < |hD.eigenvalues 1| := abs_pos.mpr fun h ↦ by simp [h] at hprod
  set α := Real.sqrt |hD.eigenvalues 0|; set β := Real.sqrt |hD.eigenvalues 1|
  have hα : 0 < α := Real.sqrt_pos.mpr ha0; have hβ : 0 < β := Real.sqrt_pos.mpr ha1
  set U : Matrix (Fin 2) (Fin 2) ℝ := (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  set w₁ : Fin 2 → ℝ := U *ᵥ ![β, α]; set w₂ : Fin 2 → ℝ := U *ᵥ ![β, -α]
  have hw₁ : w₁ ≠ 0 := fun h0 ↦ by
    have h := unitary_transpose_mul_mulVec hD ![β, α]
    rw [show (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![β, α] = 0 from h0,
      mulVec_zero] at h; exact hβ.ne' (congrFun h.symm 0)
  have hw₂ : w₂ ≠ 0 := fun h0 ↦ by
    have h := unitary_transpose_mul_mulVec hD ![β, -α]
    rw [show (hD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![β, -α] = 0 from h0,
      mulVec_zero] at h; exact hβ.ne' (congrFun h.symm 0)
  have hquad_zero : ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ ((Q₁ - Q₂) *ᵥ x) = 0 ↔ (∃ c : ℝ, x = c • w₁) ∨ (∃ c : ℝ, x = c • w₂) := by
    intro x; rw [isHermitian_quadForm_eigenvectorUnitary hD x]
    have habs_eq :
        hD.eigenvalues 0 * (Uᵀ *ᵥ x) 0 ^ 2 + hD.eigenvalues 1 * (Uᵀ *ᵥ x) 1 ^ 2 = 0 ↔
          (α * (Uᵀ *ᵥ x) 0) ^ 2 = (β * (Uᵀ *ᵥ x) 1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha0.le, Real.sq_sqrt ha1.le]
      rcases mul_neg_iff.mp hprod with ⟨h0p, h1n⟩ | ⟨h0n, h1p⟩
      · rw [abs_of_pos h0p, abs_of_neg h1n]; constructor <;> intro h <;> linarith
      · rw [abs_of_neg h0n, abs_of_pos h1p]; constructor <;> intro h <;> linarith
    rw [habs_eq, sq_eq_sq_iff_eq_or_eq_neg]
    refine ⟨?_, ?_⟩
    · rintro (heq | heq)
      · let t : ℝ := (Uᵀ *ᵥ x) 1 / α
        have hy : Uᵀ *ᵥ x = t • ![β, α] := by
          ext i; fin_cases i
          · change (Uᵀ *ᵥ x) 0 = (Uᵀ *ᵥ x) 1 / α * β
            rw [div_mul_eq_mul_div, eq_div_iff hα.ne']; linarith
          · exact (div_mul_cancel₀ _ hα.ne').symm
        exact Or.inl ⟨t, by rw [← unitary_mul_transpose_mulVec hD x, hy, mulVec_smul]⟩
      · let t : ℝ := -((Uᵀ *ᵥ x) 1 / α)
        have hy : Uᵀ *ᵥ x = t • ![β, -α] := by
          ext i; fin_cases i
          · change (Uᵀ *ᵥ x) 0 = -((Uᵀ *ᵥ x) 1 / α) * β
            rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hα.ne']; linarith
          · change (Uᵀ *ᵥ x) 1 = -((Uᵀ *ᵥ x) 1 / α) * -α
            rw [neg_mul_neg]; exact (div_mul_cancel₀ _ hα.ne').symm
        exact Or.inr ⟨t, by rw [← unitary_mul_transpose_mulVec hD x, hy, mulVec_smul]⟩
    · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · left; rw [mulVec_smul, unitary_transpose_mul_mulVec]; simp; ring
      · right; rw [mulVec_smul, unitary_transpose_mul_mulVec]; simp; ring
  have hindep : ∀ c₁ c₂ : ℝ, c₁ • w₁ = c₂ • w₂ → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h
    have hUt := congrArg (Uᵀ *ᵥ ·) h
    rw [mulVec_smul, mulVec_smul, unitary_transpose_mul_mulVec hD ![β, α],
      unitary_transpose_mul_mulVec hD ![β, -α]] at hUt
    have hc12 : c₁ = c₂ := mul_right_cancel₀ hβ.ne' (congrFun hUt 0); subst hc12
    have h1 : c₁ * α = (-c₁) * α := by have h1' : c₁ * α = c₁ * -α := congrFun hUt 1; linarith
    have hc1 : c₁ = -c₁ := mul_right_cancel₀ hα.ne' h1
    exact ⟨by linarith, by linarith⟩
  set p₁ := rayPoint Q₁ w₁; set p₂ := rayPoint Q₁ w₂
  have hset : planarEllipse Q₁ ∩ planarEllipse Q₂ = {p₁, -p₁, p₂, -p₂} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, ?_⟩
    · rcases (hquad_zero x).mp (by rw [sub_mulVec, dotProduct_sub, mem_planarEllipse_iff.mp hx₁,
        mem_planarEllipse_iff.mp hx₂, sub_self]) with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ((smul_mem_planarEllipse_iff h₁ hw₁).mp hx₁).imp id Or.inl
      · exact Or.inr <| Or.inr <| (smul_mem_planarEllipse_iff h₁ hw₂).mp hx₁
    · have hp₁Q₂ := rayPoint_mem_second h₁ hw₁ ((hquad_zero p₁).mpr (Or.inl ⟨_, rfl⟩))
      have hp₂Q₂ := rayPoint_mem_second h₁ hw₂ ((hquad_zero p₂).mpr (Or.inr ⟨_, rfl⟩))
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨rayPoint_mem_planarEllipse h₁ hw₁, hp₁Q₂⟩
      · exact ⟨neg_mem_planarEllipse_iff.mpr (rayPoint_mem_planarEllipse h₁ hw₁),
          neg_mem_planarEllipse_iff.mpr hp₁Q₂⟩
      · exact ⟨rayPoint_mem_planarEllipse h₁ hw₂, hp₂Q₂⟩
      · exact ⟨neg_mem_planarEllipse_iff.mpr (rayPoint_mem_planarEllipse h₁ hw₂),
          neg_mem_planarEllipse_iff.mpr hp₂Q₂⟩
  let c₁ : ℝ := (Real.sqrt (w₁ ⬝ᵥ (Q₁ *ᵥ w₁)))⁻¹
  let c₂ : ℝ := (Real.sqrt (w₂ ⬝ᵥ (Q₁ *ᵥ w₂)))⁻¹
  have hc₁ : c₁ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (h₁.dotProduct_mulVec_pos hw₁)).ne'
  have hp₁_eq : p₁ = c₁ • w₁ := rfl; have hp₂_eq : p₂ = c₂ • w₂ := rfl
  have h1_not : p₁ ∉ ({-p₁, p₂, -p₂} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨vec2_ne_neg_self (rayPoint_ne_zero h₁ hw₁), fun h ↦ hc₁ (hindep c₁ c₂ h).1,
      fun h ↦ hc₁ (hindep c₁ (-c₂) (by rw [hp₁_eq, hp₂_eq, ← neg_smul] at h; exact h)).1⟩
  have h2_not : -p₁ ∉ ({p₂, -p₂} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h ↦ neg_ne_zero.mpr hc₁
        (hindep (-c₁) c₂ (by rw [hp₁_eq, hp₂_eq, ← neg_smul] at h; exact h)).1,
      fun h ↦ neg_ne_zero.mpr hc₁
        (hindep (-c₁) (-c₂) (by rw [hp₁_eq, hp₂_eq, ← neg_smul, ← neg_smul] at h; exact h)).1⟩
  have henc : ({p₁, -p₁, p₂, -p₂} : Set (Fin 2 → ℝ)).encard = 4 := by
    rw [Set.encard_insert_of_notMem h1_not, Set.encard_insert_of_notMem h2_not,
      Set.encard_pair (vec2_ne_neg_self (rayPoint_ne_zero h₁ hw₂))]; rfl
  refine ⟨?_, hset ▸ henc⟩
  rw [hset, ← ENat.natCast_inj, Set.Finite.cast_ncard_eq, henc]
  · rfl
  · exact (Set.finite_singleton _).insert _ |>.insert _ |>.insert _

private lemma posDef_inter_empty_of_det_pos {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (hdet : 0 < (Q₁ - Q₂).det) :
    planarEllipse Q₁ ∩ planarEllipse Q₂ = ∅ := by
  rcases posDef_inter_subset_of_det_pos h₁ h₂ hdet with hsub | hsub <;>
    (ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and])
  · exact fun hx₁ hx₂ ↦ (hsub hx₁).ne (mem_planarEllipse_iff.mp hx₂)
  · exact fun hx₁ hx₂ ↦ (hsub hx₂).ne (mem_planarEllipse_iff.mp hx₁)

private lemma posDef_encard_inter_of_ne {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (hne : Q₁ ≠ Q₂) :
    ((Q₁ - Q₂).det < 0 ∧ (planarEllipse Q₁ ∩ planarEllipse Q₂).encard = 4) ∨
      ((Q₁ - Q₂).det = 0 ∧ (planarEllipse Q₁ ∩ planarEllipse Q₂).encard = 2) ∨
      (0 < (Q₁ - Q₂).det ∧ planarEllipse Q₁ ∩ planarEllipse Q₂ = ∅) := by
  rcases lt_trichotomy (Q₁ - Q₂).det 0 with hlt | heq | hgt
  · exact Or.inl ⟨hlt, (posDef_inter_card_four_of_det_neg h₁ h₂ hlt).2⟩
  · exact Or.inr <| Or.inl ⟨heq, (posDef_inter_eq_pair_of_det_eq_zero h₁ h₂ hne heq).2.1⟩
  · exact Or.inr <| Or.inr ⟨hgt, posDef_inter_empty_of_det_pos h₁ h₂ hgt⟩

/-- Matrix uniqueness for concentric ellipses: if two positive-definite `2 × 2` matrices induce
ellipses sharing at least `5` points, then the matrices are equal. -/
theorem eq_of_five_le_encard_inter_planarEllipse {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef)
    (hcard : 5 ≤ (planarEllipse Q₁ ∩ planarEllipse Q₂).encard) : Q₁ = Q₂ := by
  by_contra hne
  rcases posDef_encard_inter_of_ne h₁ h₂ hne with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
  · rw [hc] at hcard; exact absurd hcard (by decide)
  · rw [hc] at hcard; exact absurd hcard (by decide)
  · rw [hc, Set.encard_empty] at hcard; exact absurd hcard (by decide)

/-- Two positive-definite matrices induce the same concentric ellipse iff they are equal. -/
theorem planarEllipse_eq_iff {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) : planarEllipse Q₁ = planarEllipse Q₂ ↔ Q₁ = Q₂ := by
  refine ⟨fun heq ↦ eq_of_five_le_encard_inter_planarEllipse h₁ h₂ ?_, fun h ↦ h ▸ rfl⟩
  rw [← heq, Set.inter_self, encard_planarEllipse h₁]; exact le_top

/-- The unique positive-definite `2 × 2` real matrix inducing a concentric ellipse `E`. -/
noncomputable def IsConcentricEllipse.matrix {E : Set (Fin 2 → ℝ)} (hE : IsConcentricEllipse E) :
    Matrix (Fin 2) (Fin 2) ℝ := hE.choose

/-- The matrix `hE.matrix` of a concentric ellipse `E` is positive-definite. -/
theorem IsConcentricEllipse.posDef_matrix {E : Set (Fin 2 → ℝ)} (hE : IsConcentricEllipse E) :
    hE.matrix.PosDef := hE.choose_spec.1

@[simp] theorem IsConcentricEllipse.planarEllipse_matrix {E : Set (Fin 2 → ℝ)}
    (hE : IsConcentricEllipse E) : planarEllipse hE.matrix = E := hE.choose_spec.2.symm

/-- Uniqueness of `hE.matrix`: if `E = planarEllipse Q` with `Q.PosDef`, then `hE.matrix = Q`. -/
theorem IsConcentricEllipse.matrix_eq_of_planarEllipse_eq {E : Set (Fin 2 → ℝ)}
    (hE : IsConcentricEllipse E) {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    (heq : E = planarEllipse Q) : hE.matrix = Q :=
  (planarEllipse_eq_iff hE.posDef_matrix hQ).mp (hE.planarEllipse_matrix.trans heq)

@[simp] theorem IsConcentricEllipse.matrix_planarEllipse {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) : (isConcentricEllipse_planarEllipse hQ).matrix = Q :=
  (isConcentricEllipse_planarEllipse hQ).matrix_eq_of_planarEllipse_eq hQ rfl

/-- The interior `int E` of a concentric ellipse `E ⊆ ℝ²` (and `∅` if `E` is not a concentric
ellipse). -/
noncomputable def ellipseInt (E : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) := by
  classical exact if h : IsConcentricEllipse E then planarEllipseInt h.matrix else ∅

lemma IsConcentricEllipse.ellipseInt_eq {E : Set (Fin 2 → ℝ)} (hE : IsConcentricEllipse E) :
    ellipseInt E = planarEllipseInt hE.matrix := by simp only [ellipseInt, hE, ↓reduceDIte]

lemma ellipseInt_of_not_isConcentricEllipse {E : Set (Fin 2 → ℝ)}
    (hE : ¬ IsConcentricEllipse E) : ellipseInt E = ∅ := by
  simp only [ellipseInt, hE, ↓reduceDIte]

@[simp] theorem ellipseInt_planarEllipse {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    ellipseInt (planarEllipse Q) = planarEllipseInt Q := by
  rw [(isConcentricEllipse_planarEllipse hQ).ellipseInt_eq,
    IsConcentricEllipse.matrix_planarEllipse hQ]

/-- Two concentric ellipses `E₁` and `E₂` in `ℝ²` touch each other if they intersect in
precisely two (antipodal) points. -/
@[expose] def TouchesEllipse (E₁ E₂ : Set (Fin 2 → ℝ)) : Prop :=
  IsConcentricEllipse E₁ ∧ IsConcentricEllipse E₂ ∧ (E₁ ∩ E₂).encard = 2
lemma touchesEllipse_def (E₁ E₂ : Set (Fin 2 → ℝ)) :
    TouchesEllipse E₁ E₂ =
      (IsConcentricEllipse E₁ ∧ IsConcentricEllipse E₂ ∧ (E₁ ∩ E₂).encard = 2) := rfl
@[simp, grind =] lemma touchesEllipse_iff {E₁ E₂ : Set (Fin 2 → ℝ)} :
    TouchesEllipse E₁ E₂ ↔
      IsConcentricEllipse E₁ ∧ IsConcentricEllipse E₂ ∧ (E₁ ∩ E₂).encard = 2 := Iff.rfl

/-- Characterization of touching concentric ellipses via `Set.ncard`. -/
theorem touchesEllipse_iff_ncard {E₁ E₂ : Set (Fin 2 → ℝ)} :
    TouchesEllipse E₁ E₂ ↔
      IsConcentricEllipse E₁ ∧ IsConcentricEllipse E₂ ∧ (E₁ ∩ E₂).ncard = 2 := by
  rw [touchesEllipse_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfin : (E₁ ∩ E₂).Finite := Set.encard_ne_top_iff.mp (by rw [h]; decide)
    exact ENat.natCast_inj.mp (hfin.cast_ncard_eq.trans h)
  · have hfin : (E₁ ∩ E₂).Finite := Set.finite_of_ncard_ne_zero (by omega)
    rw [← hfin.cast_ncard_eq, h]; rfl

/-- Touching of concentric ellipses is symmetric. -/
theorem TouchesEllipse.symm {E₁ E₂ : Set (Fin 2 → ℝ)} (h : TouchesEllipse E₁ E₂) :
    TouchesEllipse E₂ E₁ := ⟨h.2.1, h.1, by rw [Set.inter_comm, h.2.2]⟩

/-- Touching of concentric ellipses is commutative. -/
theorem touchesEllipse_comm {E₁ E₂ : Set (Fin 2 → ℝ)} :
    TouchesEllipse E₁ E₂ ↔ TouchesEllipse E₂ E₁ := ⟨TouchesEllipse.symm, TouchesEllipse.symm⟩

/-- 4-way classification (disjoint case, determinant criterion): two concentric ellipses are
disjoint iff `Q₁ ≠ Q₂` and `0 < (Q₁ - Q₂).det`. -/
theorem planarEllipse_inter_eq_empty_iff_det_pos {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    planarEllipse Q₁ ∩ planarEllipse Q₂ = ∅ ↔ Q₁ ≠ Q₂ ∧ 0 < (Q₁ - Q₂).det := by
  refine ⟨fun hempty ↦ ?_, fun ⟨_, hdet⟩ ↦ posDef_inter_empty_of_det_pos h₁ h₂ hdet⟩
  have hne : Q₁ ≠ Q₂ := by
    rintro rfl; have hc := encard_planarEllipse h₁
    rw [← Set.inter_self (planarEllipse Q₁), hempty, Set.encard_empty] at hc
    exact ENat.top_ne_zero hc.symm
  rcases posDef_encard_inter_of_ne h₁ h₂ hne with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hgt, _⟩
  · rw [hempty, Set.encard_empty] at hc; exact absurd hc (by decide)
  · rw [hempty, Set.encard_empty] at hc; exact absurd hc (by decide)
  · exact ⟨hne, hgt⟩

/-- 4-way classification (disjoint case, strict nesting criterion): two concentric ellipses are
disjoint iff one lies strictly inside the interior of the other. -/
theorem planarEllipse_inter_eq_empty_iff_subset_int {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    planarEllipse Q₁ ∩ planarEllipse Q₂ = ∅ ↔
      planarEllipse Q₁ ⊆ planarEllipseInt Q₂ ∨ planarEllipse Q₂ ⊆ planarEllipseInt Q₁ := by
  refine ⟨fun h ↦ posDef_inter_subset_of_det_pos h₁ h₂
    ((planarEllipse_inter_eq_empty_iff_det_pos h₁ h₂).mp h).2, ?_⟩
  rintro (hsub | hsub) <;>
    (ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and])
  · exact fun hx₁ hx₂ ↦ (hsub hx₁).ne (mem_planarEllipse_iff.mp hx₂)
  · exact fun hx₁ hx₂ ↦ (hsub hx₂).ne (mem_planarEllipse_iff.mp hx₁)

/-- 4-way classification (touching case): `planarEllipse Q₁` touches `planarEllipse Q₂` iff
`Q₁ ≠ Q₂` and `(Q₁ - Q₂).det = 0`. -/
theorem touchesEllipse_planarEllipse_iff {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    TouchesEllipse (planarEllipse Q₁) (planarEllipse Q₂) ↔
      Q₁ ≠ Q₂ ∧ (Q₁ - Q₂).det = 0 := by
  rw [touchesEllipse_iff]
  refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun ⟨hne, hdet⟩ ↦
    ⟨isConcentricEllipse_planarEllipse h₁, isConcentricEllipse_planarEllipse h₂,
      (posDef_inter_eq_pair_of_det_eq_zero h₁ h₂ hne hdet).2.1⟩⟩
  have hne : Q₁ ≠ Q₂ := by
    rintro rfl; rw [Set.inter_self, encard_planarEllipse h₁] at hcard
    exact absurd hcard (by decide)
  rcases posDef_encard_inter_of_ne h₁ h₂ hne with ⟨_, hc⟩ | ⟨heq, _⟩ | ⟨_, hc⟩
  · rw [hc] at hcard; exact absurd hcard (by decide)
  · exact ⟨hne, heq⟩
  · rw [hc, Set.encard_empty] at hcard; exact absurd hcard (by decide)

/-- Whenever `(Q₁ - Q₂).det = 0` for positive-definite `2 × 2` matrices `Q₁, Q₂`, one concentric
ellipse lies inside the closure `E ∪ int E` of the other. -/
theorem subset_union_planarEllipseInt_of_det_eq_zero {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (hdet : (Q₁ - Q₂).det = 0) :
    planarEllipse Q₁ ⊆ planarEllipse Q₂ ∪ planarEllipseInt Q₂ ∨
      planarEllipse Q₂ ⊆ planarEllipse Q₁ ∪ planarEllipseInt Q₁ := by
  by_cases hne : Q₁ = Q₂
  · exact Or.inl (hne ▸ Set.subset_union_left)
  · exact (posDef_inter_eq_pair_of_det_eq_zero h₁ h₂ hne hdet).2.2

/-- 4-way classification (transverse intersection, `encard` form): `E₁` and `E₂` meet in `4`
points iff `(Q₁ - Q₂).det < 0`. -/
theorem encard_inter_planarEllipse_eq_four_iff {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    (planarEllipse Q₁ ∩ planarEllipse Q₂).encard = 4 ↔ (Q₁ - Q₂).det < 0 := by
  refine ⟨fun hcard ↦ ?_, fun hdet ↦ (posDef_inter_card_four_of_det_neg h₁ h₂ hdet).2⟩
  have hne : Q₁ ≠ Q₂ := by
    rintro rfl; rw [Set.inter_self, encard_planarEllipse h₁] at hcard
    exact absurd hcard (by decide)
  rcases posDef_encard_inter_of_ne h₁ h₂ hne with ⟨hlt, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
  · exact hlt
  · rw [hc] at hcard; exact absurd hcard (by decide)
  · rw [hc, Set.encard_empty] at hcard; exact absurd hcard (by decide)

/-- 4-way classification (transverse intersection, `ncard` form): `(E₁ ∩ E₂).ncard = 4` iff
`(Q₁ - Q₂).det < 0`. -/
theorem ncard_inter_planarEllipse_eq_four_iff {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    (planarEllipse Q₁ ∩ planarEllipse Q₂).ncard = 4 ↔ (Q₁ - Q₂).det < 0 := by
  refine ⟨fun hncard ↦ (encard_inter_planarEllipse_eq_four_iff h₁ h₂).mp ?_,
    fun hdet ↦ (posDef_inter_card_four_of_det_neg h₁ h₂ hdet).1⟩
  have hfin : (planarEllipse Q₁ ∩ planarEllipse Q₂).Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  rw [← hfin.cast_ncard_eq, hncard]; rfl

/-- For any two positive-definite `2 × 2` matrices `Q₁, Q₂`, there exists a positive-definite
diagonal matrix `Q` whose ellipse meets both `planarEllipse Q₁` and `planarEllipse Q₂` in `4`
points. -/
theorem exists_posDef_ncard_inter_eq_four {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧
      (planarEllipse Q ∩ planarEllipse Q₁).ncard = 4 ∧
      (planarEllipse Q ∩ planarEllipse Q₂).ncard = 4 := by
  have hd₁ : 0 < Q₁ 1 1 := h₁.diag_pos; have hd₂ : 0 < Q₂ 1 1 := h₂.diag_pos
  let b : ℝ := 2⁻¹ * min (Q₁ 1 1) (Q₂ 1 1)
  have hb : 0 < b := mul_pos (by norm_num) (lt_min hd₁ hd₂)
  have hb₁ : 0 < Q₁ 1 1 - b := by
    have : b ≤ 2⁻¹ * Q₁ 1 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have hb₂ : 0 < Q₂ 1 1 - b := by
    have : b ≤ 2⁻¹ * Q₂ 1 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith
  let a₁ : ℝ := Q₁ 0 0 + (|Q₁ 0 1 * Q₁ 1 0| + 1) / (Q₁ 1 1 - b)
  let a₂ : ℝ := Q₂ 0 0 + (|Q₂ 0 1 * Q₂ 1 0| + 1) / (Q₂ 1 1 - b)
  let a : ℝ := max 1 (max a₁ a₂)
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQ : (diagonal ![a, b]).PosDef := posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> assumption
  have hdet_lt : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hMb : 0 < M 1 1 - b),
      M 0 0 + (|M 0 1 * M 1 0| + 1) / (M 1 1 - b) ≤ a → (diagonal ![a, b] - M).det < 0 := by
    intro M hMb hMa
    have hmul : |M 0 1 * M 1 0| + 1 ≤ (a - M 0 0) * (M 1 1 - b) :=
      (div_le_iff₀ hMb).mp (by linarith)
    have h00 : (diagonal ![a, b] - M) 0 0 = a - M 0 0 := rfl
    have h01 : (diagonal ![a, b] - M) 0 1 = 0 - M 0 1 := rfl
    have h10 : (diagonal ![a, b] - M) 1 0 = 0 - M 1 0 := rfl
    have h11 : (diagonal ![a, b] - M) 1 1 = b - M 1 1 := rfl
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; linarith [neg_le_abs (M 0 1 * M 1 0)]
  exact ⟨diagonal ![a, b], hQ,
    (ncard_inter_planarEllipse_eq_four_iff hQ h₁).mpr
      (hdet_lt Q₁ hb₁ ((le_max_left a₁ a₂).trans (le_max_right 1 _))),
    (ncard_inter_planarEllipse_eq_four_iff hQ h₂).mpr
      (hdet_lt Q₂ hb₂ ((le_max_right a₁ a₂).trans (le_max_right 1 _)))⟩

/-! ### 3. Concentric ellipses in 2D subspaces of `ℝⁿ` -/

/-- A subset `E ⊆ ℝⁿ` is a concentric ellipse centered at the origin in a 2-dimensional subspace
`P ≤ ℝⁿ` if `finrank ℝ P = 2` and `E` is the image of a planar concentric ellipse `E_Q` under a
linear isomorphism `(Fin 2 → ℝ) ≃ₗ[ℝ] P`. -/
@[expose] def IsSubspaceConcentricEllipse {n : ℕ} (P : Submodule ℝ (Fin n → ℝ))
    (E : Set (Fin n → ℝ)) : Prop :=
  Module.finrank ℝ P = 2 ∧
    ∃ (e : (Fin 2 → ℝ) ≃ₗ[ℝ] P) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      Q.PosDef ∧ E = (Subtype.val ∘ e) '' planarEllipse Q
lemma isSubspaceConcentricEllipse_def {n : ℕ} (P : Submodule ℝ (Fin n → ℝ))
    (E : Set (Fin n → ℝ)) :
    IsSubspaceConcentricEllipse P E =
      (Module.finrank ℝ P = 2 ∧ ∃ (e : (Fin 2 → ℝ) ≃ₗ[ℝ] P) (Q : Matrix (Fin 2) (Fin 2) ℝ),
        Q.PosDef ∧ E = (Subtype.val ∘ e) '' planarEllipse Q) := rfl
@[simp, grind =] lemma isSubspaceConcentricEllipse_iff {n : ℕ} {P : Submodule ℝ (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} :
    IsSubspaceConcentricEllipse P E ↔
      Module.finrank ℝ P = 2 ∧ ∃ (e : (Fin 2 → ℝ) ≃ₗ[ℝ] P) (Q : Matrix (Fin 2) (Fin 2) ℝ),
        Q.PosDef ∧ E = (Subtype.val ∘ e) '' planarEllipse Q := Iff.rfl

/-- Basis invariance of `IsSubspaceConcentricEllipse`: any linear isomorphism
`e' : (Fin 2 → ℝ) ≃ₗ[ℝ] P` represents `E` via a positive-definite `2 × 2` matrix `Q'`. -/
theorem IsSubspaceConcentricEllipse.exists_posDef_of_linearEquiv {n : ℕ}
    {P : Submodule ℝ (Fin n → ℝ)} {E : Set (Fin n → ℝ)}
    (hE : IsSubspaceConcentricEllipse P E) (e' : (Fin 2 → ℝ) ≃ₗ[ℝ] P) :
    ∃ Q' : Matrix (Fin 2) (Fin 2) ℝ,
      Q'.PosDef ∧ E = (Subtype.val ∘ e') '' planarEllipse Q' := by
  rcases hE with ⟨_, e, Q, hQ, rfl⟩
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := e'.trans e.symm
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix' L.toLinearMap
  have hM_mul : ∀ y : Fin 2 → ℝ, M *ᵥ y = L y := LinearMap.toMatrix'_mulVec L.toLinearMap
  have hM_inj : Function.Injective M.mulVec := fun y₁ y₂ h ↦
    L.injective (by simpa only [hM_mul] using h)
  refine ⟨Mᴴ * Q * M, hQ.conjTranspose_mul_mul_same hM_inj, ?_⟩
  ext z; simp only [Set.mem_image, Function.comp_apply, mem_planarEllipse_iff]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨L.symm x, ?_, by rw [← hxz]; simp [L]⟩,
    fun ⟨y, hy, hyz⟩ ↦ ⟨L y, ?_, by rw [← hyz]; simp [L]⟩⟩
  · rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      conjTranspose_eq_transpose_of_trivial, vecMul_transpose, hM_mul,
      LinearEquiv.apply_symm_apply]
  · rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      conjTranspose_eq_transpose_of_trivial, vecMul_transpose, hM_mul] at hy

/-- Every subspace concentric ellipse `E` is contained in its ambient subspace `P`. -/
theorem IsSubspaceConcentricEllipse.subset_coe {n : ℕ} {P : Submodule ℝ (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} (hE : IsSubspaceConcentricEllipse P E) :
    E ⊆ (P : Set (Fin n → ℝ)) := by
  rcases hE with ⟨_, e, _, _, rfl⟩; rintro _ ⟨y, _, rfl⟩; exact (e y).2

private lemma IsSubspaceConcentricEllipse.eq_of_three_le_encard_inter {n : ℕ}
    {P₁ P₂ : Submodule ℝ (Fin n → ℝ)} {E₁ E₂ : Set (Fin n → ℝ)}
    (h₁ : IsSubspaceConcentricEllipse P₁ E₁) (h₂ : IsSubspaceConcentricEllipse P₂ E₂)
    (hcard : 3 ≤ (E₁ ∩ E₂).encard) : P₁ = P₂ := by
  have hfin₁ := h₁.1; have hfin₂ := h₂.1
  rcases h₁ with ⟨_, e, Q, hQ, rfl⟩
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin n → ℝ) := P₁.subtype.comp e.toLinearMap
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let W : Submodule ℝ (Fin 2 → ℝ) := P₂.comap f
  have himg_sub : (Subtype.val ∘ e) '' planarEllipse Q ∩ E₂ ⊆
      f '' (planarEllipse Q ∩ (W : Set (Fin 2 → ℝ))) := by
    rintro z ⟨⟨y, hy, rfl⟩, hz₂⟩; exact ⟨y, ⟨hy, h₂.subset_coe hz₂⟩, rfl⟩
  have henc : 3 ≤ (planarEllipse Q ∩ (W : Set (Fin 2 → ℝ))).encard :=
    hcard.trans ((Set.encard_le_encard himg_sub).trans_eq (hf_inj.encard_image _))
  have hW_le : Module.finrank ℝ W ≤ 2 := by simpa [Module.finrank_fin_fun] using W.finrank_le
  have hW2 : Module.finrank ℝ W = 2 := by
    have h0 : Module.finrank ℝ W ≠ 0 := fun h0 ↦ by
      rw [Submodule.finrank_eq_zero.mp h0] at henc
      have hempty : planarEllipse Q ∩ (⊥ : Submodule ℝ (Fin 2 → ℝ)) = ∅ := by
        ext y; simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_bot,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hy rfl; exact zero_notMem_planarEllipse Q hy
      rw [hempty, Set.encard_empty] at henc; exact absurd henc (by decide)
    have h1 : Module.finrank ℝ W ≠ 1 := fun h1 ↦ by
      rcases finrank_eq_one_iff'.mp h1 with ⟨⟨w, hwW⟩, hw0, hw_span⟩
      have hw_ne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
      have hsub : planarEllipse Q ∩ (W : Set (Fin 2 → ℝ)) ⊆
          {rayPoint Q w, -rayPoint Q w} := by
        rintro y ⟨hyQ, hyW⟩; rcases hw_span ⟨y, hyW⟩ with ⟨c, hcw⟩
        have hyc : y = c • w := congrArg Subtype.val hcw.symm
        exact hyc ▸ (smul_mem_planarEllipse_iff hQ hw_ne).mp (hyc ▸ hyQ)
      have hle2 : (planarEllipse Q ∩ (W : Set (Fin 2 → ℝ))).encard ≤ 2 :=
        (Set.encard_le_encard hsub).trans
          ((Set.encard_insert_le _ _).trans (by simp only [Set.encard_singleton]; decide))
      exact absurd (henc.trans hle2) (by decide)
    omega
  have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [hW2])
  refine Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_) (hfin₁.trans hfin₂.symm)
  have hmem : e.symm ⟨z, hz⟩ ∈ W := hW_top ▸ Submodule.mem_top
  simpa [W, f] using hmem

/-- For any two concentric ellipses `E₁, E₂` in the same 2-dimensional subspace `P`, there exists a
concentric ellipse `E` in `P` intersecting each of `E₁` and `E₂` in `4` points. -/
theorem IsSubspaceConcentricEllipse.exists_ncard_inter_eq_four {n : ℕ}
    {P : Submodule ℝ (Fin n → ℝ)} {E₁ E₂ : Set (Fin n → ℝ)}
    (h₁ : IsSubspaceConcentricEllipse P E₁) (h₂ : IsSubspaceConcentricEllipse P E₂) :
    ∃ E : Set (Fin n → ℝ), IsSubspaceConcentricEllipse P E ∧
      (E ∩ E₁).ncard = 4 ∧ (E ∩ E₂).ncard = 4 := by
  have hfin := h₁.1; rcases h₁ with ⟨_, e, Q₁, hQ₁, rfl⟩
  rcases h₂.exists_posDef_of_linearEquiv e with ⟨Q₂, hQ₂, rfl⟩
  rcases exists_posDef_ncard_inter_eq_four hQ₁ hQ₂ with ⟨Q, hQ, hc₁, hc₂⟩
  have hinj : Function.Injective (Subtype.val ∘ e) := Subtype.val_injective.comp e.injective
  refine ⟨(Subtype.val ∘ e) '' planarEllipse Q, ⟨hfin, e, Q, hQ, rfl⟩, ?_, ?_⟩ <;>
    rw [← Set.image_inter hinj, Set.ncard_image_of_injective _ hinj] <;> assumption

/-- Two concentric ellipses `E₁ ⊆ P₁` and `E₂ ⊆ P₂` in 2-dimensional subspaces of `ℝⁿ` lie in the
same plane (`P₁ = P₂`) iff there exists a concentric ellipse `E` in some 2-dimensional subspace `P`
with `(E ∩ E₁).encard = (E ∩ E₂).encard ≥ 4`. -/
theorem IsSubspaceConcentricEllipse.eq_iff_exists_four_le_encard_inter {n : ℕ}
    {P₁ P₂ : Submodule ℝ (Fin n → ℝ)} {E₁ E₂ : Set (Fin n → ℝ)}
    (h₁ : IsSubspaceConcentricEllipse P₁ E₁) (h₂ : IsSubspaceConcentricEllipse P₂ E₂) :
    P₁ = P₂ ↔ ∃ (P : Submodule ℝ (Fin n → ℝ)) (E : Set (Fin n → ℝ)),
      IsSubspaceConcentricEllipse P E ∧
        (E ∩ E₁).encard = (E ∩ E₂).encard ∧ 4 ≤ (E ∩ E₁).encard := by
  refine ⟨?_, fun ⟨P, E, hE, heq_card, hge⟩ ↦ ?_⟩
  · rintro rfl; rcases h₁.exists_ncard_inter_eq_four h₂ with ⟨E, hE, hc₁, hc₂⟩
    have hf₁ : (E ∩ E₁).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have hf₂ : (E ∩ E₂).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have he₁ : (E ∩ E₁).encard = 4 := by rw [← hf₁.cast_ncard_eq, hc₁]; rfl
    have he₂ : (E ∩ E₂).encard = 4 := by rw [← hf₂.cast_ncard_eq, hc₂]; rfl
    exact ⟨P₁, E, hE, he₁.trans he₂.symm, he₁.symm.le⟩
  · have hge' : 3 ≤ (E ∩ E₁).encard := le_trans (by decide : (3 : ℕ∞) ≤ 4) hge
    exact (hE.eq_of_three_le_encard_inter h₁ hge').symm.trans
      (hE.eq_of_three_le_encard_inter h₂ (heq_card ▸ hge'))

/-! ### 4. Automatic surjectivity onto image ellipses (`MapsConcentricEllipsesInto`) -/

/-- A planar map `Φ : ℝ² → ℝ²` maps concentric ellipses into concentric ellipses if the image of
every concentric ellipse is contained in some concentric ellipse. -/
@[expose] def MapsConcentricEllipsesInto (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ E : Set (Fin 2 → ℝ), IsConcentricEllipse E →
    ∃ F : Set (Fin 2 → ℝ), IsConcentricEllipse F ∧ Φ '' E ⊆ F
lemma mapsConcentricEllipsesInto_def (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    MapsConcentricEllipsesInto Φ =
      (∀ E : Set (Fin 2 → ℝ), IsConcentricEllipse E →
        ∃ F : Set (Fin 2 → ℝ), IsConcentricEllipse F ∧ Φ '' E ⊆ F) := rfl
@[simp, grind =] lemma mapsConcentricEllipsesInto_iff {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} :
    MapsConcentricEllipsesInto Φ ↔
      ∀ E : Set (Fin 2 → ℝ), IsConcentricEllipse E →
        ∃ F : Set (Fin 2 → ℝ), IsConcentricEllipse F ∧ Φ '' E ⊆ F := Iff.rfl

/-- Every bijection `Φ : ℝ² → ℝ²` mapping concentric ellipses into concentric ellipses fixes `0`. -/
theorem MapsConcentricEllipsesInto.map_zero {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ) : Φ 0 = 0 := by
  by_contra h0
  let z : Fin 2 → ℝ := (Equiv.ofBijective Φ hbij).symm 0
  have hzΦ : Φ z = 0 := Equiv.ofBijective_apply_symm_apply Φ hbij 0
  have hz : z ≠ 0 := fun h ↦ h0 (h ▸ hzΦ)
  have hs : 0 < z ⬝ᵥ z := by simpa using PosDef.one.dotProduct_mulVec_pos hz
  have hQ : ((z ⬝ᵥ z)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    PosDef.one.smul (inv_pos.mpr hs)
  have hzE : z ∈ planarEllipse ((z ⬝ᵥ z)⁻¹ • 1) := by
    rw [mem_planarEllipse_iff, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      inv_mul_cancel₀ hs.ne']
  rcases hΦ _ (isConcentricEllipse_planarEllipse hQ) with ⟨_, ⟨Q_F, _, rfl⟩, hsub⟩
  exact zero_notMem_planarEllipse Q_F (hzΦ ▸ hsub ⟨z, hzE, rfl⟩)

private noncomputable def conjInvMatrix (B P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := (B⁻¹)ᵀ * P * B⁻¹

private lemma posDef_conjInvMatrix {B P : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit B) (hP : P.PosDef) : (conjInvMatrix B P).PosDef := by
  have hmul : B * B⁻¹ = 1 := mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hinj : Function.Injective B⁻¹.mulVec := fun u v h ↦ by
    calc u = (B * B⁻¹) *ᵥ u := by rw [hmul, one_mulVec]
      _ = B *ᵥ (B⁻¹ *ᵥ v) := by rw [← mulVec_mulVec, h]
      _ = v := by rw [mulVec_mulVec, hmul, one_mulVec]
  simpa [conjInvMatrix, conjTranspose_eq_transpose_of_trivial] using
    hP.conjTranspose_mul_mul_same hinj

private lemma mem_planarEllipse_conjInvMatrix_iff {B P : Matrix (Fin 2) (Fin 2) ℝ}
    {u : Fin 2 → ℝ} :
    u ∈ planarEllipse (conjInvMatrix B P) ↔ B⁻¹ *ᵥ u ∈ planarEllipse P := by
  simp only [mem_planarEllipse_iff, conjInvMatrix, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose]

private lemma mulVec_mem_planarEllipse_conjInvMatrix_iff {B P : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit B) {v : Fin 2 → ℝ} :
    B *ᵥ v ∈ planarEllipse (conjInvMatrix B P) ↔ v ∈ planarEllipse P := by
  rw [mem_planarEllipse_conjInvMatrix_iff, mulVec_mulVec,
    nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB), one_mulVec]

private lemma det_conjInvMatrix_sub_lt_zero_iff {B P Q₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit B) :
    (conjInvMatrix B P - Q₀).det < 0 ↔ (P - Bᵀ * Q₀ * B).det < 0 := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have h1 : B⁻¹ * B = 1 := nonsing_inv_mul B hdet
  have h2 : Bᵀ * (B⁻¹)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have hid : Bᵀ * conjInvMatrix B P * B = P := by
    calc Bᵀ * ((B⁻¹)ᵀ * P * B⁻¹) * B = (Bᵀ * (B⁻¹)ᵀ) * P * (B⁻¹ * B) := by simp [Matrix.mul_assoc]
      _ = P := by rw [h1, h2, one_mul, mul_one]
  have heq : (P - Bᵀ * Q₀ * B).det = B.det ^ 2 * (conjInvMatrix B P - Q₀).det := by
    have hsub : P - Bᵀ * Q₀ * B = Bᵀ * (conjInvMatrix B P - Q₀) * B := by
      rw [mul_sub, sub_mul, hid]
    rw [hsub, det_mul, det_mul, det_transpose]; ring
  have hsq : 0 < B.det ^ 2 := sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp hdet)
  rw [heq]; exact ⟨mul_neg_of_pos_of_neg hsq, fun h ↦ neg_of_mul_neg_right h hsq.le⟩

private lemma exists_interval_image_subset_of_notMem {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    {Q₀ Q_F : Matrix (Fin 2) (Fin 2) ℝ} (hQ₀ : Q₀.PosDef) (hQF : Q_F.PosDef)
    (hsub : Φ '' planarEllipse Q₀ ⊆ planarEllipse Q_F)
    {x y : Fin 2 → ℝ} (hxΦ : Φ x = y) (hyF : y ∈ planarEllipse Q_F)
    (hxQ₀ : x ∉ planarEllipse Q₀) (hx0 : x ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![x 0, -x 1], ![x 1, x 0]]
    IsUnit B ∧ ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ c₀ < c₁ ∧
      ∀ c ∈ Set.Ioo c₀ c₁,
        Φ '' planarEllipse (conjInvMatrix B (diagonal ![1, c])) ⊆ planarEllipse Q_F := by
  intro B
  have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases Function.ne_iff.mp hx0 with ⟨i, hi⟩; fin_cases i
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  have hBdet : B.det = x 0 ^ 2 + x 1 ^ 2 := by rw [Matrix.det_fin_two]; simp [B]; ring
  have hB : IsUnit B :=
    (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr (hBdet ▸ hs.ne'))
  have hBx : B *ᵥ ![1, 0] = x := by
    ext i; fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Bᵀ * Q₀ * B
  have hM₀ : M₀.PosDef := by
    have h1 : B⁻¹ * B = 1 := nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
    have hinj : Function.Injective B.mulVec := fun u v h ↦ by
      calc u = (B⁻¹ * B) *ᵥ u := by rw [h1, one_mulVec]
        _ = B⁻¹ *ᵥ (B *ᵥ v) := by rw [← mulVec_mulVec, h]
        _ = v := by rw [mulVec_mulVec, h1, one_mulVec]
    simpa [M₀, conjTranspose_eq_transpose_of_trivial] using hQ₀.conjTranspose_mul_mul_same hinj
  have hM₀_00 : M₀ 0 0 ≠ 1 := fun h1 ↦ hxQ₀ <| by
    rw [mem_planarEllipse_iff, ← hBx]
    have hv1 : ![1, 0] ⬝ᵥ (M₀ *ᵥ ![1, 0]) = M₀ 0 0 := by
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    have hv2 : ![1, 0] ⬝ᵥ (M₀ *ᵥ ![1, 0]) = (B *ᵥ ![1, 0]) ⬝ᵥ (Q₀ *ᵥ (B *ᵥ ![1, 0])) := by
      simp only [M₀, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    linarith
  have hγ : 0 < M₀ 1 1 := hM₀.diag_pos
  have hM₀_symm : M₀ 0 1 = M₀ 1 0 := by simpa using congrFun (congrFun hM₀.isHermitian 1) 0
  let c₀ : ℝ := if M₀ 0 0 < 1 then 0 else M₀ 1 1
  let c₁ : ℝ := if M₀ 0 0 < 1 then M₀ 1 1 else M₀ 1 1 + 1
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; split_ifs <;> linarith
  refine ⟨hB, c₀, c₁, hc₀_nn, by dsimp [c₀, c₁]; split_ifs <;> linarith, fun c hc ↦ ?_⟩
  have hc_pos : 0 < c := lt_of_le_of_lt hc₀_nn hc.1
  have hPc : (conjInvMatrix B (diagonal ![1, c])).PosDef :=
    posDef_conjInvMatrix hB (posDef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> [exact zero_lt_one; exact hc_pos])
  have hdet_neg : (diagonal ![1, c] - M₀).det < 0 := by
    have h00 : (diagonal ![1, c] - M₀) 0 0 = 1 - M₀ 0 0 := rfl
    have h01 : (diagonal ![1, c] - M₀) 0 1 = -M₀ 0 1 := by simp
    have h10 : (diagonal ![1, c] - M₀) 1 0 = -M₀ 1 0 := by simp
    have h11 : (diagonal ![1, c] - M₀) 1 1 = c - M₀ 1 1 := rfl
    rw [Matrix.det_fin_two, h00, h01, h10, h11, ← hM₀_symm]
    have hsq : 0 ≤ M₀ 0 1 * M₀ 0 1 := mul_self_nonneg _
    rcases lt_or_gt_of_ne hM₀_00 with hlt | hgt
    · have hc' : c < M₀ 1 1 := by simpa [c₁, hlt] using hc.2
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - M₀ 0 0) (by linarith : c - M₀ 1 1 < 0)]
    · have hnot : ¬ M₀ 0 0 < 1 := not_lt.mpr hgt.le
      have hc' : M₀ 1 1 < c := by simpa [c₀, hnot] using hc.1
      linarith [mul_neg_of_neg_of_pos (by linarith : 1 - M₀ 0 0 < 0) (by linarith : 0 < c - M₀ 1 1)]
  have hcard4 := (encard_inter_planarEllipse_eq_four_iff hPc hQ₀).mpr
    ((det_conjInvMatrix_sub_lt_zero_iff hB).mpr hdet_neg)
  have hx_mem : x ∈ planarEllipse (conjInvMatrix B (diagonal ![1, c])) := by
    rw [← hBx, mulVec_mem_planarEllipse_conjInvMatrix_iff hB]
    simp [mem_planarEllipse_iff, dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  let S := insert x (planarEllipse (conjInvMatrix B (diagonal ![1, c])) ∩ planarEllipse Q₀)
  have hx_not_S : x ∉ planarEllipse (conjInvMatrix B (diagonal ![1, c])) ∩ planarEllipse Q₀ :=
    fun h ↦ hxQ₀ h.2
  have hS_enc : S.encard = 5 := by rw [Set.encard_insert_of_notMem hx_not_S, hcard4]; rfl
  rcases hΦ _ (isConcentricEllipse_planarEllipse hPc) with ⟨_, ⟨Q_c, hQc, rfl⟩, hsub_c⟩
  have hS_sub : Φ '' S ⊆ planarEllipse Q_c ∩ planarEllipse Q_F := by
    rintro _ ⟨z, rfl | ⟨hz₁, hz₂⟩, rfl⟩
    · exact ⟨hsub_c ⟨z, hx_mem, rfl⟩, hxΦ ▸ hyF⟩
    · exact ⟨hsub_c ⟨z, hz₁, rfl⟩, hsub ⟨z, hz₂, rfl⟩⟩
  have h5 : 5 ≤ (planarEllipse Q_c ∩ planarEllipse Q_F).encard := by
    rw [← hS_enc, ← hbij.injective.encard_image S]; exact Set.encard_le_encard hS_sub
  exact (eq_of_five_le_encard_inter_planarEllipse hQc hQF h5) ▸ hsub_c

/-- Automatic surjectivity onto image ellipses: if `Φ : ℝ² → ℝ²` is a bijection that maps every
concentric ellipse into some concentric ellipse, then for every concentric ellipse `E`, the image
`Φ '' E` is itself a full concentric ellipse. -/
theorem MapsConcentricEllipsesInto.isConcentricEllipse_image {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    {E : Set (Fin 2 → ℝ)} (hE : IsConcentricEllipse E) : IsConcentricEllipse (Φ '' E) := by
  rcases hE with ⟨Q₀, hQ₀, rfl⟩
  rcases hΦ _ (isConcentricEllipse_planarEllipse hQ₀) with ⟨_, ⟨Q_F, hQF, rfl⟩, hsub⟩
  suffices hEq : Φ '' planarEllipse Q₀ = planarEllipse Q_F from
    hEq ▸ isConcentricEllipse_planarEllipse hQF
  by_contra hne
  have hex : ∃ y ∈ planarEllipse Q_F, y ∉ Φ '' planarEllipse Q₀ := by
    by_contra hall; push Not at hall; exact hne (Set.Subset.antisymm hsub hall)
  rcases hex with ⟨y, hyF, hy_not⟩
  let eΦ := Equiv.ofBijective Φ hbij; let x : Fin 2 → ℝ := eΦ.symm y
  have hxΦ : Φ x = y := eΦ.apply_symm_apply y
  have hy0 : y ≠ 0 := fun h ↦ zero_notMem_planarEllipse Q_F (h ▸ hyF)
  have hx0 : x ≠ 0 := fun h ↦ hy0 (by rw [← hxΦ, h, hΦ.map_zero hbij])
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![x 0, -x 1], ![x 1, x 0]]
  rcases exists_interval_image_subset_of_notMem hbij hΦ hQ₀ hQF hsub hxΦ hyF
    (fun hx ↦ hy_not ⟨x, hx, hxΦ⟩) hx0 with ⟨hB, c₀, c₁, hc₀_nn, hc₀₁, hEc_sub⟩
  let w : Fin 2 → ℝ := eΦ.symm ((2 : ℝ) • y)
  have hwΦ : Φ w = (2 : ℝ) • y := eΦ.apply_symm_apply ((2 : ℝ) • y)
  have h2y_not : (2 : ℝ) • y ∉ planarEllipse Q_F := by
    rw [mem_planarEllipse_iff, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, mem_planarEllipse_iff.mp hyF]; norm_num
  have hw0 : w ≠ 0 := fun hwz ↦ by
    have h0 : (2 : ℝ) • y = 0 := by rw [← hwΦ, hwz, hΦ.map_zero hbij]
    exact hy0 ((smul_eq_zero.mp h0).resolve_left two_ne_zero)
  let m : ℝ := (c₀ + c₁) / 2
  have hm_mem : m ∈ Set.Ioo c₀ c₁ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_pos : 0 < m := lt_of_le_of_lt hc₀_nn hm_mem.1
  let colMat (a b : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![a 0, b 0], ![a 1, b 1]]
  let u₁ : Fin 2 → ℝ := B *ᵥ ![0, (Real.sqrt m)⁻¹]
  let u₂ : Fin 2 → ℝ := B *ᵥ ![2⁻¹, Real.sqrt (3 / (4 * m))]
  have hdet_u12 : (colMat u₁ u₂).det ≠ 0 := by
    have hmul : colMat u₁ u₂ =
        B * colMat ![0, (Real.sqrt m)⁻¹] ![2⁻¹, Real.sqrt (3 / (4 * m))] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [colMat, u₁, u₂, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    have hv12 : (colMat ![0, (Real.sqrt m)⁻¹] ![2⁻¹, Real.sqrt (3 / (4 * m))]).det =
        -((Real.sqrt m)⁻¹ * 2⁻¹) := by rw [Matrix.det_fin_two]; simp [colMat]; ring
    rw [hmul, det_mul, hv12]
    exact mul_ne_zero (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp hB))
      (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hm_pos).ne') (by norm_num)))
  have hex_u : ∃ p₀ q₀ : ℝ, q₀ ≠ 0 ∧ (1 - p₀ ^ 2) / q₀ ^ 2 = m ∧
      (colMat w (B *ᵥ ![p₀, q₀])).det ≠ 0 := by
    by_cases hd₁ : (colMat w u₁).det ≠ 0
    · refine ⟨0, (Real.sqrt m)⁻¹, inv_ne_zero (Real.sqrt_pos.mpr hm_pos).ne', ?_, hd₁⟩
      rw [sq, zero_mul, sub_zero, one_div, inv_pow, Real.sq_sqrt hm_pos.le, inv_inv]
    · push Not at hd₁
      have hd₂ : (colMat w u₂).det ≠ 0 := fun hd₂ ↦ hw0 <| by
        rw [Matrix.det_fin_two] at hd₁ hd₂
        simp only [colMat, of_apply, cons_val_zero, cons_val_one] at hd₁ hd₂
        have hdet_val : (colMat u₁ u₂).det = u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1 := by
          rw [Matrix.det_fin_two]; rfl
        have hw0_m : w 0 * (colMat u₁ u₂).det = 0 := by
          rw [hdet_val]; linear_combination u₁ 0 * hd₂ - u₂ 0 * hd₁
        have hw1_m : w 1 * (colMat u₁ u₂).det = 0 := by
          rw [hdet_val]; linear_combination u₁ 1 * hd₂ - u₂ 1 * hd₁
        ext i; fin_cases i <;> exact (mul_eq_zero.mp ‹_›).resolve_right hdet_u12
      have h34m : 0 < 3 / (4 * m) := div_pos (by norm_num) (by linarith)
      refine ⟨2⁻¹, Real.sqrt (3 / (4 * m)), (Real.sqrt_pos.mpr h34m).ne', ?_, hd₂⟩
      rw [Real.sq_sqrt h34m.le]; field_simp [hm_pos.ne']; ring
  rcases hex_u with ⟨p₀, q₀, hq₀, hmq₀, hAdet⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := colMat w (B *ᵥ ![p₀, q₀])
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hAdet)
  let Q_star : Matrix (Fin 2) (Fin 2) ℝ := conjInvMatrix A 1
  have hw_mem : w ∈ planarEllipse Q_star := by
    have hAw : A *ᵥ ![1, 0] = w := by
      ext i; fin_cases i <;> simp [A, colMat, mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hAw, mulVec_mem_planarEllipse_conjInvMatrix_iff hA]
    simp [mem_planarEllipse_iff, dotProduct, Fin.sum_univ_two]
  let g : ℝ → (Fin 2 → ℝ) := fun t ↦
    A *ᵥ ![(Real.sqrt (t ^ 2 + 1))⁻¹ * t, (Real.sqrt (t ^ 2 + 1))⁻¹]
  have hg_mem : ∀ t : ℝ, g t ∈ planarEllipse Q_star := fun t ↦ by
    rw [mulVec_mem_planarEllipse_conjInvMatrix_iff hA, mem_planarEllipse_iff, one_mulVec]
    have ht : 0 < t ^ 2 + 1 := by positivity
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    calc (Real.sqrt (t ^ 2 + 1))⁻¹ * t * ((Real.sqrt (t ^ 2 + 1))⁻¹ * t) +
          (Real.sqrt (t ^ 2 + 1))⁻¹ * (Real.sqrt (t ^ 2 + 1))⁻¹
        = ((Real.sqrt (t ^ 2 + 1)) ^ 2)⁻¹ * (t ^ 2 + 1) := by ring
      _ = 1 := by rw [Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ by
    have h1 : A⁻¹ * A = 1 := nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    have hv := congrArg (A⁻¹ *ᵥ ·) h; simp only [g, mulVec_mulVec, h1, one_mulVec] at hv
    have hc1 := congrFun hv 1; have hc0 := congrFun hv 0
    simp only [cons_val_zero, cons_val_one] at hc0 hc1; rw [hc1] at hc0
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') hc0
  have hg0 : B⁻¹ *ᵥ g 0 = ![p₀, q₀] := by
    have hAu0 : g 0 = B *ᵥ ![p₀, q₀] := by
      ext i; fin_cases i <;> simp [g, A, colMat, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hAu0, mulVec_mulVec, nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB), one_mulVec]
  let P_c : ℝ → ℝ := fun t ↦ (B⁻¹ *ᵥ g t) 0; let Q_c : ℝ → ℝ := fun t ↦ (B⁻¹ *ᵥ g t) 1
  have hinv_cont : Continuous (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + 1))⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont_Bg : Continuous (fun t ↦ B⁻¹ *ᵥ g t) := by
    refine continuous_const.matrix_mulVec (continuous_const.matrix_mulVec ?_)
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact hinv_cont.mul continuous_id
    · exact hinv_cont
  have hcont_P : Continuous P_c := (continuous_apply 0).comp hcont_Bg
  have hcont_Q : Continuous Q_c := (continuous_apply 1).comp hcont_Bg
  have hP0 : P_c 0 = p₀ := by simp [P_c, hg0]
  have hQ0 : Q_c 0 = q₀ := by simp [Q_c, hg0]
  have hcont_ratio : ContinuousAt (fun t ↦ (1 - P_c t ^ 2) / Q_c t ^ 2) 0 :=
    ((continuous_const.sub (hcont_P.pow 2)).continuousAt).div
      ((hcont_Q.pow 2).continuousAt) (pow_ne_zero 2 (hQ0.trans_ne hq₀))
  have hm_at0 : (fun t ↦ (1 - P_c t ^ 2) / Q_c t ^ 2) 0 ∈ Set.Ioo c₀ c₁ := by
    dsimp only; rw [hP0, hQ0, hmq₀]; exact hm_mem
  have hev_mem : ∀ᶠ t in nhds (0 : ℝ), Q_c t ≠ 0 ∧ (1 - P_c t ^ 2) / Q_c t ^ 2 ∈ Set.Ioo c₀ c₁ :=
    (hcont_Q.continuousAt.eventually_ne (hQ0.trans_ne hq₀)).and
      (hcont_ratio.eventually (isOpen_Ioo.mem_nhds hm_at0))
  rcases Metric.eventually_nhds_iff.mp hev_mem with ⟨ε, hε_pos, hε_ball⟩
  rcases hΦ _ (isConcentricEllipse_planarEllipse (posDef_conjInvMatrix hA PosDef.one)) with
    ⟨_, ⟨Q_s, hQs, rfl⟩, hsub_s⟩
  have hinf : (planarEllipse Q_s ∩ planarEllipse Q_F).Infinite := by
    refine Set.Infinite.mono (s := (Φ ∘ g) '' Set.Ioo (-ε) ε) ?_
      ((Set.Ioo_infinite (by linarith : -ε < ε)).image ((hbij.injective.comp hg_inj).injOn))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hQt, hct⟩ := hε_ball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)
    refine ⟨hsub_s ⟨g t, hg_mem t, rfl⟩, hEc_sub _ hct ⟨g t, ?_, rfl⟩⟩
    rw [mem_planarEllipse_conjInvMatrix_iff, mem_planarEllipse_iff]
    simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
    change P_c t * (1 * P_c t) + Q_c t * (((1 - P_c t ^ 2) / Q_c t ^ 2) * Q_c t) = 1
    field_simp [hQt]; ring
  have hQs_eq := eq_of_five_le_encard_inter_planarEllipse hQs hQF
    (by rw [hinf.encard_eq]; exact le_top)
  exact h2y_not (hwΦ ▸ hQs_eq ▸ hsub_s ⟨w, hw_mem, rfl⟩)

/-- When every concentric ellipse is the image under a bijection `Φ` of some concentric ellipse,
the inverse `(Equiv.ofBijective Φ hbij).symm` satisfies `MapsConcentricEllipsesInto`. -/
theorem mapsConcentricEllipsesInto_symm_of_surjective_ellipses {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ)
    (hSurjE : ∀ F : Set (Fin 2 → ℝ), IsConcentricEllipse F →
      ∃ E : Set (Fin 2 → ℝ), IsConcentricEllipse E ∧ Φ '' E = F) :
    MapsConcentricEllipsesInto (Equiv.ofBijective Φ hbij).symm := by
  intro F hF; rcases hSurjE F hF with ⟨E, hE, rfl⟩
  let eΦ := Equiv.ofBijective Φ hbij
  have hEq : eΦ.symm '' (Φ '' E) = E := by change eΦ.symm '' (eΦ '' E) = E; ext x; simp
  exact ⟨E, hE, hEq.subset⟩

/-- A bijection `Φ` mapping concentric ellipses into concentric ellipses preserves touching of
concentric ellipses in both directions. -/
theorem MapsConcentricEllipsesInto.touchesEllipse_iff {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    {E₁ E₂ : Set (Fin 2 → ℝ)} (h₁ : IsConcentricEllipse E₁) (h₂ : IsConcentricEllipse E₂) :
    TouchesEllipse E₁ E₂ ↔ TouchesEllipse (Φ '' E₁) (Φ '' E₂) := by
  rw [Papers.arxiv_2402_13083.touchesEllipse_iff,
    Papers.arxiv_2402_13083.touchesEllipse_iff,
    ← Set.image_inter hbij.injective, hbij.injective.encard_image]
  exact ⟨fun ⟨_, _, hc⟩ ↦ ⟨hΦ.isConcentricEllipse_image hbij h₁,
    hΦ.isConcentricEllipse_image hbij h₂, hc⟩, fun ⟨_, _, hc⟩ ↦ ⟨h₁, h₂, hc⟩⟩

end Papers.arxiv_2402_13083
