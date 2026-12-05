module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ho, Uri Shumlak, "Hybridizable
   discontinuous Galerkin methods for solving the two-fluid plasma model", arXiv:2405.02182,
   https://arxiv.org/abs/2405.02182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2405_02182.ModelDefs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Jacobian Characteristic Polynomial Factorization (`arXiv:2405.02182`, Section 2)

Defines the corrected and literal Section 2 source dispersion cubics `sourceCubic` and
`literalSourceCubic`, reduces the `16 × 16` source Jacobian `sourceJacobian16` to
`X ^ 7 * (sourceJacobian9 ...).charpoly` via block-triangularity, constructs an explicit
`SO(3)` rotation aligning any magnetic field `B : Fin 3 → ℝ` along the `z`-axis, decouples
the longitudinal `3 × 3` plasma-oscillation block and the transverse `6 × 6` cyclotron-wave
block, and establishes the complete characteristic polynomial factorization and root
characterization of `sourceJacobian16`.

## Main declarations

* `Papers.arxiv_2405_02182.sourceCubic`, `Papers.arxiv_2405_02182.literalSourceCubic`.
* `Papers.arxiv_2405_02182.sourceJacobian16_charpoly`.
* `Papers.arxiv_2405_02182.exists_specialOrthogonalGroup_mulVec_eq`.
* `Papers.arxiv_2405_02182.sourceJacobian9_charpoly_aligned`.
* `Papers.arxiv_2405_02182.sourceJacobian16_charpoly_factor`,
  `Papers.arxiv_2405_02182.sourceJacobian16_charpoly_isRoot_zero`,
  `Papers.arxiv_2405_02182.sourceJacobian16_charpoly_isRoot_longitudinal`,
  `Papers.arxiv_2405_02182.sourceJacobian16_charpoly_isRoot_transverse`.

## Source correspondence

* `siam_tf_hdg_paper.tex`, Section 2 (`sec:tf_model`),
  lines 259–300.

## Formalization Notes

* Line 264 omits the imaginary unit `i` (or `j`) in `± (ω_p τ) √(ω_{p,i}^2 + ω_{p,e}^2)`.
* Lines 296–298 omit the exponent `2` on `(ω_{p,e}^2 ω_{c,i} + sign(Z_i Z_e) ω_{p,i}^2 ω_{c,e})`.
  Both discrepancies are isolated and refuted in `SourceSpectrum.lean`.
-/

namespace Papers.arxiv_2405_02182

open Matrix Polynomial

public section

noncomputable section

/-! ### Source Dispersion Cubics -/

/-- Corrected transverse dispersion cubic polynomial `z^3 + b z^2 + c z + d` of Section 2
(`siam_tf_hdg_paper.tex:278-299`, restoring the missing square on the constant term `d`). -/
def sourceCubic (wpi2 wpe2 wci wce c0VA sgn : ℝ) : Cubic ℝ where
  a := 1
  b := wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2
  c := wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
    (wpi2 + wpe2) ^ 2 * c0VA ^ 4
  d := (wpe2 * wci + sgn * wpi2 * wce) ^ 2 * c0VA ^ 4

/-- Definitional unfolding of `sourceCubic`. -/
theorem sourceCubic_def (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    sourceCubic wpi2 wpe2 wci wce c0VA sgn =
      { a := 1
        b := wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2
        c := wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
          (wpi2 + wpe2) ^ 2 * c0VA ^ 4
        d := (wpe2 * wci + sgn * wpi2 * wce) ^ 2 * c0VA ^ 4 } := by rfl

@[simp] theorem sourceCubic_a (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    (sourceCubic wpi2 wpe2 wci wce c0VA sgn).a = 1 := by rfl

@[simp] theorem sourceCubic_b (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    (sourceCubic wpi2 wpe2 wci wce c0VA sgn).b =
      wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2 := by rfl

@[simp] theorem sourceCubic_c (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    (sourceCubic wpi2 wpe2 wci wce c0VA sgn).c =
      wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
        (wpi2 + wpe2) ^ 2 * c0VA ^ 4 := by rfl

@[simp] theorem sourceCubic_d (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    (sourceCubic wpi2 wpe2 wci wce c0VA sgn).d =
      (wpe2 * wci + sgn * wpi2 * wce) ^ 2 * c0VA ^ 4 := by rfl

/-- Literal printed dispersion cubic from `siam_tf_hdg_paper.tex:278-299`, missing the exponent
`2` on `(wpe2 * wci + sgn * wpi2 * wce)` in the constant coefficient `d`. -/
def literalSourceCubic (wpi2 wpe2 wci wce c0VA sgn : ℝ) : Cubic ℝ where
  a := 1
  b := wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2
  c := wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
    (wpi2 + wpe2) ^ 2 * c0VA ^ 4
  d := (wpe2 * wci + sgn * wpi2 * wce) * c0VA ^ 4

/-- Definitional unfolding of `literalSourceCubic`. -/
theorem literalSourceCubic_def (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    literalSourceCubic wpi2 wpe2 wci wce c0VA sgn =
      { a := 1
        b := wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2
        c := wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
          (wpi2 + wpe2) ^ 2 * c0VA ^ 4
        d := (wpe2 * wci + sgn * wpi2 * wce) * c0VA ^ 4 } := by rfl

@[simp] theorem literalSourceCubic_a (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    (literalSourceCubic wpi2 wpe2 wci wce c0VA sgn).a = 1 := by rfl

@[simp] theorem literalSourceCubic_b (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    (literalSourceCubic wpi2 wpe2 wci wce c0VA sgn).b =
      wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2 := by rfl

@[simp] theorem literalSourceCubic_c (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    (literalSourceCubic wpi2 wpe2 wci wce c0VA sgn).c =
      wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
        (wpi2 + wpe2) ^ 2 * c0VA ^ 4 := by rfl

@[simp] theorem literalSourceCubic_d (wpi2 wpe2 wci wce c0VA sgn : ℝ) :
    (literalSourceCubic wpi2 wpe2 wci wce c0VA sgn).d =
      (wpe2 * wci + sgn * wpi2 * wce) * c0VA ^ 4 := by rfl

/-! ### Reduction of `sourceJacobian16` to `sourceJacobian9` -/

private def sourceBlockLabel : Fin 16 → Fin 3
  | 4 | 9 => 0
  | 1 | 2 | 3 | 6 | 7 | 8 | 10 | 11 | 12 => 1
  | _ => 2

private lemma sourceJacobian16_blockTriangular (P : TwoFluidParameters) (q : Fin 16 → ℝ) :
    (sourceJacobian16 P q).BlockTriangular sourceBlockLabel := by
  intro i j hij
  have hlt : sourceBlockLabel j = 0 ∨ sourceBlockLabel i = 2 := by
    have h1 := (sourceBlockLabel j).isLt; have h2 := (sourceBlockLabel i).isLt; omega
  rcases hlt with hj | hi
  · have hj' : j = 4 ∨ j = 9 := by
      fin_cases j <;> first | exact absurd hj (by decide) | decide
    exact sourceJacobian16_energy_col_zero P q i hj'
  · have hi' : i = 0 ∨ i = 5 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by
      fin_cases i <;> first | exact absurd hi (by decide) | decide
    exact sourceJacobian16_conserved_row_zero P q hi' j

private def activeEquiv :
    ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ≃ {k : Fin 16 // sourceBlockLabel k = 1} where
  toFun a := ⟨activeIdxToFin16 a, by
    rcases a with (k | k) | k <;> fin_cases k <;> simp [activeIdxToFin16_def, sourceBlockLabel]⟩
  invFun k :=
    match k.1.1 with
    | 1 => Sum.inl (Sum.inl 0) | 2 => Sum.inl (Sum.inl 1) | 3 => Sum.inl (Sum.inl 2)
    | 6 => Sum.inl (Sum.inr 0) | 7 => Sum.inl (Sum.inr 1) | 8 => Sum.inl (Sum.inr 2)
    | 10 => Sum.inr 0 | 11 => Sum.inr 1 | 12 => Sum.inr 2
    | _ => Sum.inl (Sum.inl 0)
  left_inv a := by
    rcases a with (k | k) | k <;> fin_cases k <;> simp [activeIdxToFin16_def]
  right_inv k := by
    rcases k with ⟨k, hk⟩
    apply Subtype.ext
    fin_cases k <;> first | exact absurd hk (by decide) | simp [activeIdxToFin16_def]

/-- The `16 × 16` source Jacobian characteristic polynomial factors as `X ^ 7` times the
characteristic polynomial of the `9 × 9` active `(p_i, p_e, E)` Jacobian block. -/
theorem sourceJacobian16_charpoly (P : TwoFluidParameters) (q : Fin 16 → ℝ) :
    (sourceJacobian16 P q).charpoly =
      X ^ 7 *
        (sourceJacobian9 P (idealPlasmaFieldsOfFin16 q).rhoI
          (idealPlasmaFieldsOfFin16 q).rhoE (idealPlasmaFieldsOfFin16 q).B).charpoly := by
  rw [(sourceJacobian16_blockTriangular P q).charpoly]
  have himg : Finset.image sourceBlockLabel Finset.univ = ({0, 1, 2} : Finset (Fin 3)) := by
    decide
  rw [himg, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  have hb0 : (sourceJacobian16 P q).toSquareBlock sourceBlockLabel 0 = 0 := by
    ext ⟨i, _⟩ ⟨j, hj⟩
    have hj' : j = 4 ∨ j = 9 := by
      fin_cases j <;> first | exact absurd hj (by decide) | decide
    exact sourceJacobian16_energy_col_zero P q i hj'
  have hb2 : (sourceJacobian16 P q).toSquareBlock sourceBlockLabel 2 = 0 := by
    ext ⟨i, hi⟩ ⟨j, _⟩
    have hi' : i = 0 ∨ i = 5 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by
      fin_cases i <;> first | exact absurd hi (by decide) | decide
    exact sourceJacobian16_conserved_row_zero P q hi' j
  have hcp0 : ((sourceJacobian16 P q).toSquareBlock sourceBlockLabel 0).charpoly = X ^ 2 := by
    rw [hb0, Matrix.charpoly_zero]
    have hc : Fintype.card {k : Fin 16 // sourceBlockLabel k = 0} = 2 := by decide
    rw [hc]
  have hcp2 : ((sourceJacobian16 P q).toSquareBlock sourceBlockLabel 2).charpoly = X ^ 5 := by
    rw [hb2, Matrix.charpoly_zero]
    have hc : Fintype.card {k : Fin 16 // sourceBlockLabel k = 2} = 5 := by decide
    rw [hc]
  have hb1 :
      ((sourceJacobian16 P q).toSquareBlock sourceBlockLabel 1).charpoly =
        (sourceJacobian9 P (idealPlasmaFieldsOfFin16 q).rhoI
          (idealPlasmaFieldsOfFin16 q).rhoE (idealPlasmaFieldsOfFin16 q).B).charpoly := by
    rw [← Matrix.charpoly_reindex activeEquiv.symm]
    congr 1; ext a b; exact sourceJacobian16_active_eq P q a b
  rw [hcp0, hb1, hcp2]; ring

/-! ### Explicit `SO(3)` Alignment of Magnetic Field -/

/-- For every magnetic field vector `B : Fin 3 → ℝ`, there exists an explicit special orthogonal
matrix `Q ∈ SO(3)` aligning `B` along the positive `z`-axis `(0, 0, ‖B‖)`. -/
theorem exists_specialOrthogonalGroup_mulVec_eq (B : Fin 3 → ℝ) :
    ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Q *ᵥ B = ![0, 0, Real.sqrt (B ⬝ᵥ B)] := by
  have hBdot : B ⬝ᵥ B = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  by_cases hxy : B 0 = 0 ∧ B 1 = 0
  · by_cases hz : 0 ≤ B 2
    · refine ⟨1, Submonoid.one_mem _, ?_⟩
      ext i; rw [one_mulVec]
      fin_cases i
      · simp [hxy.1]
      · simp [hxy.2]
      · simp [hBdot, hxy.1, hxy.2, Real.sqrt_sq hz]
    · let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
      have hQorth : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
      refine ⟨Q, Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨hQorth, by simp [Q, Matrix.det_fin_three]⟩, ?_⟩
      have hsqrt : Real.sqrt (B ⬝ᵥ B) = -B 2 := by
        rw [hBdot, hxy.1, hxy.2]
        simp [Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hz)]
      ext i
      fin_cases i
      · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hxy.1, hxy.2]
      · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hxy.1, hxy.2]
      · dsimp; rw [hsqrt]; simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have hs2 : 0 < B 0 ^ 2 + B 1 ^ 2 := by
      by_contra hle
      have hle' : B 0 ^ 2 + B 1 ^ 2 ≤ 0 := le_of_not_gt hle
      exact hxy ⟨by nlinarith [sq_nonneg (B 0), sq_nonneg (B 1)],
        by nlinarith [sq_nonneg (B 0), sq_nonneg (B 1)]⟩
    set s : ℝ := Real.sqrt (B 0 ^ 2 + B 1 ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hs2
    have hssq : s ^ 2 = B 0 ^ 2 + B 1 ^ 2 := Real.sq_sqrt hs2.le
    have hr2 : 0 < B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by linarith [sq_nonneg (B 2)]
    set r : ℝ := Real.sqrt (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr2
    have hrsq : r ^ 2 = s ^ 2 + B 2 ^ 2 := by rw [hssq]; exact Real.sq_sqrt hr2.le
    let Rz : Matrix (Fin 3) (Fin 3) ℝ :=
      !![B 0 / s, B 1 / s, 0; -B 1 / s, B 0 / s, 0; 0, 0, 1]
    let Ry : Matrix (Fin 3) (Fin 3) ℝ :=
      !![B 2 / r, 0, -s / r; 0, 1, 0; s / r, 0, B 2 / r]
    have hsne : s ≠ 0 := hs.ne'
    have hrne : r ≠ 0 := hr.ne'
    have hRz : Rz ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, by simp [Rz, Matrix.det_fin_three]; field_simp [hsne]; linarith [hssq]⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Rz, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hsne] <;> linarith [hssq]
    have hRy : Ry ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, by simp [Ry, Matrix.det_fin_three]; field_simp [hrne]; linarith [hrsq]⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hrne] <;> linarith [hrsq]
    refine ⟨Ry * Rz, Submonoid.mul_mem _ hRy hRz, ?_⟩
    have hRzB : Rz *ᵥ B = ![s, 0, B 2] := by
      ext i; fin_cases i <;>
        simp [Rz, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        field_simp [hsne] <;> linarith [hssq]
    have hRyv : Ry *ᵥ ![s, 0, B 2] = ![0, 0, r] := by
      ext i; fin_cases i <;>
        simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        field_simp [hrne] <;> linarith [hrsq]
    rw [← Matrix.mulVec_mulVec, hRzB, hRyv, hBdot]

/-! ### Decoupling and Factorization of `sourceJacobian9` and `sourceJacobian16` -/

private lemma crossProductMatrix_conj_of_mem_SO3
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (B : Fin 3 → ℝ) :
    Q * TauCeti.crossProductMatrix ℝ B * Qᵀ = TauCeti.crossProductMatrix ℝ (Q *ᵥ B) := by
  have hO : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  ext i j
  have hv := congr_fun (by
    calc
      (Q * TauCeti.crossProductMatrix ℝ B * Qᵀ) *ᵥ (Pi.single j 1)
          = Q *ᵥ (TauCeti.crossProductMatrix ℝ B *ᵥ (Qᵀ *ᵥ Pi.single j 1)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Q *ᵥ (B ⨯₃ (Qᵀ *ᵥ Pi.single j 1)) := by rw [TauCeti.crossProductMatrix_mulVec]
      _ = (Q *ᵥ B) ⨯₃ (Q *ᵥ (Qᵀ *ᵥ Pi.single j 1)) :=
            (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hQ B _).symm
      _ = (Q *ᵥ B) ⨯₃ Pi.single j 1 := by rw [Matrix.mulVec_mulVec, hQQt, one_mulVec]
      _ = TauCeti.crossProductMatrix ℝ (Q *ᵥ B) *ᵥ Pi.single j 1 :=
            (TauCeti.crossProductMatrix_mulVec _ _).symm) i
  simpa [Matrix.mulVec_single, mul_one] using hv

private lemma charpoly_conj_eq {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (P Q M : Matrix n n R) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (P * M * Q).charpoly = M.charpoly := by
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  simpa [hinv] using Matrix.charpoly_units_conj ⟨P, Q, hPQ, hQP⟩ M

private lemma sourceJacobian9_charpoly_eq_aligned
    (P : TwoFluidParameters) (rhoI rhoE : ℝ) (B : Fin 3 → ℝ) :
    (sourceJacobian9 P rhoI rhoE B).charpoly =
      (sourceJacobian9 P rhoI rhoE ![0, 0, Real.sqrt (B ⬝ᵥ B)]).charpoly := by
  obtain ⟨Q, hQ, hQB⟩ := exists_specialOrthogonalGroup_mulVec_eq B
  have hO : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hO
  let K : Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ℝ :=
    fromBlocks3 Q 0 0 0 Q 0 0 0 Q
  let Kinv : Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ℝ :=
    fromBlocks3 Qᵀ 0 0 0 Qᵀ 0 0 0 Qᵀ
  have hKKinv : K * Kinv = 1 := by
    simp only [K, Kinv, Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hQQt, Matrix.fromBlocks3_one]
  have hKinvK : Kinv * K = 1 := by
    simp only [K, Kinv, Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hQtQ, Matrix.fromBlocks3_one]
  have hconj :
      K * sourceJacobian9 P rhoI rhoE B * Kinv =
        sourceJacobian9 P rhoI rhoE ![0, 0, Real.sqrt (B ⬝ᵥ B)] := by
    rw [← hQB, sourceJacobian9_def, sourceJacobian9_def]
    simp only [K, Kinv, Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add]
    rw [Matrix.fromBlocks3_ext_iff]
    refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl⟩
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
        crossProductMatrix_conj_of_mem_SO3 hQ B]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQt]
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
        crossProductMatrix_conj_of_mem_SO3 hQ B]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQt]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQt]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQt]
  rw [← hconj, charpoly_conj_eq K Kinv _ hKKinv hKinvK]

private def alignEquiv :
    Fin 3 ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ≃ (Fin 3 ⊕ Fin 3) ⊕ Fin 3 where
  toFun
    | Sum.inl 0 => Sum.inl (Sum.inl 2) | Sum.inl 1 => Sum.inl (Sum.inr 2)
    | Sum.inl 2 => Sum.inr 2
    | Sum.inr (Sum.inl (Sum.inl k)) => Sum.inl (Sum.inl k.castSucc)
    | Sum.inr (Sum.inl (Sum.inr k)) => Sum.inl (Sum.inr k.castSucc)
    | Sum.inr (Sum.inr k) => Sum.inr k.castSucc
  invFun
    | Sum.inl (Sum.inl 0) => Sum.inr (Sum.inl (Sum.inl 0))
    | Sum.inl (Sum.inl 1) => Sum.inr (Sum.inl (Sum.inl 1))
    | Sum.inl (Sum.inl 2) => Sum.inl 0
    | Sum.inl (Sum.inr 0) => Sum.inr (Sum.inl (Sum.inr 0))
    | Sum.inl (Sum.inr 1) => Sum.inr (Sum.inl (Sum.inr 1))
    | Sum.inl (Sum.inr 2) => Sum.inl 1
    | Sum.inr 0 => Sum.inr (Sum.inr 0) | Sum.inr 1 => Sum.inr (Sum.inr 1)
    | Sum.inr 2 => Sum.inl 2
  left_inv x := by
    rcases x with i | ((k | k) | k)
    · fin_cases i <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
  right_inv y := by rcases y with (k | k) | k <;> fin_cases k <;> rfl

private def longBlock (cIrhoI cErhoE cEMaI cEMaE : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, cIrhoI; 0, 0, cErhoE; cEMaI, cEMaE, 0]

private def perpBlock (uI uE cIrhoI cErhoE cEMaI cEMaE : ℝ) :
    Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ℝ :=
  fromBlocks3
    !![0, uI; -uI, 0] 0 (cIrhoI • 1)
    0 !![0, uE; -uE, 0] (cErhoE • 1)
    (cEMaI • 1) (cEMaE • 1) 0

private lemma sourceJacobian9_aligned_reindex (P : TwoFluidParameters) (rhoI rhoE b : ℝ) :
    (sourceJacobian9 P rhoI rhoE ![0, 0, b]).reindex alignEquiv.symm alignEquiv.symm =
      fromBlocks
        (longBlock (P.alphaI * P.invSkinDepth * rhoI) (P.alphaE * P.invSkinDepth * rhoE)
          (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaI)
          (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaE)) 0 0
        (perpBlock (P.alphaI * P.invSkinDepth * b) (P.alphaE * P.invSkinDepth * b)
          (P.alphaI * P.invSkinDepth * rhoI) (P.alphaE * P.invSkinDepth * rhoE)
          (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaI)
          (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaE)) := by
  rw [sourceJacobian9_def]; ext x y
  rcases x with i | ((i | i) | i) <;> rcases y with j | ((j | j) | j) <;>
    (fin_cases i <;> fin_cases j <;>
      simp [alignEquiv, longBlock, perpBlock, TauCeti.crossProductMatrix_apply])

private lemma longBlock_charpoly (P : TwoFluidParameters) (rhoI rhoE : ℝ) :
    (longBlock (P.alphaI * P.invSkinDepth * rhoI) (P.alphaE * P.invSkinDepth * rhoE)
        (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaI)
        (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaE)).charpoly =
      X * (X ^ 2 + C ((omegaPTau P) ^ 2 * (plasmaFreqSqI P rhoI + plasmaFreqSqE P rhoE))) := by
  rw [Matrix.charpoly_fin_three_eq]
  have htr : (longBlock (P.alphaI * P.invSkinDepth * rhoI) (P.alphaE * P.invSkinDepth * rhoE)
      (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaI)
      (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaE)).trace = 0 := by
    simp [longBlock, Matrix.trace_fin_three]
  have hdet : (longBlock (P.alphaI * P.invSkinDepth * rhoI) (P.alphaE * P.invSkinDepth * rhoE)
      (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaI)
      (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaE)).det = 0 := by
    simp [longBlock, Matrix.det_fin_three]
  rw [htr, hdet, omegaPTau_def, plasmaFreqSqI_def, plasmaFreqSqE_def]
  simp only [longBlock, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_zero, zero_mul, sub_zero, zero_add, mul_zero]
  have hcoeff :
      (0 - P.alphaI * P.invSkinDepth * rhoI *
          (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaI)) +
        (0 - P.alphaE * P.invSkinDepth * rhoE *
          (-(P.lightSpeedRatio ^ 2 * P.invSkinDepth) * P.alphaE)) =
        (P.lightSpeedRatio * P.invSkinDepth) ^ 2 *
          (rhoI * P.alphaI ^ 2 + rhoE * P.alphaE ^ 2) := by ring
  rw [hcoeff]; ring

private def modeEquiv : Fin 3 ⊕ Fin 3 ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin 2 where
  toFun
    | Sum.inl 0 => Sum.inl (Sum.inl 0) | Sum.inl 1 => Sum.inl (Sum.inr 0)
    | Sum.inl 2 => Sum.inr 0 | Sum.inr 0 => Sum.inl (Sum.inl 1)
    | Sum.inr 1 => Sum.inl (Sum.inr 1) | Sum.inr 2 => Sum.inr 1
  invFun
    | Sum.inl (Sum.inl 0) => Sum.inl 0 | Sum.inl (Sum.inl 1) => Sum.inr 0
    | Sum.inl (Sum.inr 0) => Sum.inl 1 | Sum.inl (Sum.inr 1) => Sum.inr 1
    | Sum.inr 0 => Sum.inl 2 | Sum.inr 1 => Sum.inr 2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv y := by rcases y with (i | i) | i <;> fin_cases i <;> rfl

private lemma poly_conj_pair_mul (α β γ : ℂ) :
    (X ^ 3 - C (Complex.I * α) * X ^ 2 + C β * X - C (-Complex.I * γ)) *
        (X ^ 3 + C (Complex.I * α) * X ^ 2 + C β * X + C (-Complex.I * γ)) =
      X ^ 6 + C (α ^ 2 + 2 * β) * X ^ 4 + C (β ^ 2 - 2 * α * γ) * X ^ 2 + C (γ ^ 2) := by
  have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat]
  linear_combination -(C α * X ^ 2 - C γ) ^ 2 * hI2

private def u2Mat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, -Complex.I]
private def u2InvMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), -Complex.I / 2; 1 / 2, Complex.I / 2]

private lemma u2Mat_mul_inv : u2Mat * u2InvMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [u2Mat, u2InvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma u2InvMat_mul : u2InvMat * u2Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [u2Mat, u2InvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private def mPlusMat (uI uE cIrhoI cErhoE cEMaI cEMaE : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.I * (uI : ℂ), 0, (cIrhoI : ℂ); 0, Complex.I * (uE : ℂ), (cErhoE : ℂ);
     (cEMaI : ℂ), (cEMaE : ℂ), 0]

private def mMinusMat (uI uE cIrhoI cErhoE cEMaI cEMaE : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-Complex.I * (uI : ℂ), 0, (cIrhoI : ℂ); 0, -Complex.I * (uE : ℂ), (cErhoE : ℂ);
     (cEMaI : ℂ), (cEMaE : ℂ), 0]

private lemma perpBlock_charpoly_map (uI uE cIrhoI cErhoE cEMaI cEMaE : ℝ) :
    ((perpBlock uI uE cIrhoI cErhoE cEMaI cEMaE).charpoly).map (algebraMap ℝ ℂ) =
      X ^ 6 +
        C ((uI ^ 2 + uE ^ 2 - 2 * (cIrhoI * cEMaI + cErhoE * cEMaE) : ℝ) : ℂ) * X ^ 4 +
        C ((uI ^ 2 * uE ^ 2 - 2 * (cIrhoI * cEMaI * uE ^ 2 + cErhoE * cEMaE * uI ^ 2) +
          (cIrhoI * cEMaI + cErhoE * cEMaE) ^ 2 : ℝ) : ℂ) * X ^ 2 +
        C (((uI * cErhoE * cEMaE + uE * cIrhoI * cEMaI) ^ 2 : ℝ) : ℂ) := by
  let U6 : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ℂ :=
    fromBlocks3 u2Mat 0 0 0 u2Mat 0 0 0 u2Mat
  let U6inv : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ℂ :=
    fromBlocks3 u2InvMat 0 0 0 u2InvMat 0 0 0 u2InvMat
  have hU6 : U6 * U6inv = 1 := by
    simp only [U6, U6inv, Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, u2Mat_mul_inv, Matrix.fromBlocks3_one]
  have hU6' : U6inv * U6 = 1 := by
    simp only [U6, U6inv, Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, u2InvMat_mul, Matrix.fromBlocks3_one]
  let Mplus := mPlusMat uI uE cIrhoI cErhoE cEMaI cEMaE
  let Mminus := mMinusMat uI uE cIrhoI cErhoE cEMaI cEMaE
  have hblock :
      (U6inv * (perpBlock uI uE cIrhoI cErhoE cEMaI cEMaE).map (algebraMap ℝ ℂ) * U6).reindex
          modeEquiv.symm modeEquiv.symm =
        fromBlocks Mplus 0 0 Mminus := by
    have hmap2 (w : ℝ) :
        (!![0, w; -w, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) =
          !![0, (w : ℂ); -(w : ℂ), 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdiag (w : ℝ) :
        u2InvMat * !![0, (w : ℂ); -(w : ℂ), 0] * u2Mat =
          !![Complex.I * (w : ℂ), 0; 0, -Complex.I * (w : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [u2Mat, u2InvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hsc (a : ℝ) :
        u2InvMat * ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ)) * u2Mat =
          (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hm : (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ) =
          (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, u2InvMat_mul]
    have hzero : u2InvMat * ((0 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) * u2Mat = 0 :=
      by ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmul :
        U6inv * (perpBlock uI uE cIrhoI cErhoE cEMaI cEMaE).map (algebraMap ℝ ℂ) * U6 =
          fromBlocks3
            !![Complex.I * (uI : ℂ), 0; 0, -Complex.I * (uI : ℂ)] 0 ((cIrhoI : ℂ) • 1)
            0 !![Complex.I * (uE : ℂ), 0; 0, -Complex.I * (uE : ℂ)] ((cErhoE : ℂ) • 1)
            ((cEMaI : ℂ) • 1) ((cEMaE : ℂ) • 1) 0 := by
      simp only [U6, U6inv, perpBlock, Matrix.fromBlocks3_map, Matrix.fromBlocks3_mul,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [Matrix.fromBlocks3_ext_iff]
      refine ⟨?_, hzero, hsc _, hzero, ?_, hsc _, hsc _, hsc _, hzero⟩ <;> rw [hmap2, hdiag]
    rw [hmul]; ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [modeEquiv, Mplus, Mminus, mPlusMat, mMinusMat]
  have hcpPlus :
      Mplus.charpoly =
        X ^ 3 - C (Complex.I * ((uI : ℂ) + (uE : ℂ))) * X ^ 2 +
          C (-(uI : ℂ) * (uE : ℂ) - (cIrhoI : ℂ) * (cEMaI : ℂ) -
            (cErhoE : ℂ) * (cEMaE : ℂ)) * X -
          C (-Complex.I * ((uI : ℂ) * (cErhoE : ℂ) * (cEMaE : ℂ) +
            (uE : ℂ) * (cIrhoI : ℂ) * (cEMaI : ℂ))) := by
    rw [Matrix.charpoly_fin_three_eq]
    have htr : Mplus.trace = Complex.I * ((uI : ℂ) + (uE : ℂ)) := by
      simp [Mplus, mPlusMat, Matrix.trace_fin_three]; ring
    have hdet : Mplus.det = -Complex.I * ((uI : ℂ) * (cErhoE : ℂ) * (cEMaE : ℂ) +
        (uE : ℂ) * (cIrhoI : ℂ) * (cEMaI : ℂ)) := by
      simp [Mplus, mPlusMat, Matrix.det_fin_three]; ring
    have hm :
        (Mplus 0 0 * Mplus 1 1 - Mplus 0 1 * Mplus 1 0) +
          (Mplus 0 0 * Mplus 2 2 - Mplus 0 2 * Mplus 2 0) +
          (Mplus 1 1 * Mplus 2 2 - Mplus 1 2 * Mplus 2 1) =
          -(uI : ℂ) * (uE : ℂ) - (cIrhoI : ℂ) * (cEMaI : ℂ) - (cErhoE : ℂ) * (cEMaE : ℂ) := by
      simp only [Mplus, mPlusMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring_nf; rw [Complex.I_sq]; ring
    rw [htr, hdet, hm]
  have hcpMinus :
      Mminus.charpoly =
        X ^ 3 + C (Complex.I * ((uI : ℂ) + (uE : ℂ))) * X ^ 2 +
          C (-(uI : ℂ) * (uE : ℂ) - (cIrhoI : ℂ) * (cEMaI : ℂ) -
            (cErhoE : ℂ) * (cEMaE : ℂ)) * X +
          C (-Complex.I * ((uI : ℂ) * (cErhoE : ℂ) * (cEMaE : ℂ) +
            (uE : ℂ) * (cIrhoI : ℂ) * (cEMaI : ℂ))) := by
    rw [Matrix.charpoly_fin_three_eq]
    have htr : Mminus.trace = -(Complex.I * ((uI : ℂ) + (uE : ℂ))) := by
      simp [Mminus, mMinusMat, Matrix.trace_fin_three]; ring
    have hdet : Mminus.det = -(-Complex.I * ((uI : ℂ) * (cErhoE : ℂ) * (cEMaE : ℂ) +
        (uE : ℂ) * (cIrhoI : ℂ) * (cEMaI : ℂ))) := by
      simp [Mminus, mMinusMat, Matrix.det_fin_three]; ring
    have hm :
        (Mminus 0 0 * Mminus 1 1 - Mminus 0 1 * Mminus 1 0) +
          (Mminus 0 0 * Mminus 2 2 - Mminus 0 2 * Mminus 2 0) +
          (Mminus 1 1 * Mminus 2 2 - Mminus 1 2 * Mminus 2 1) =
          -(uI : ℂ) * (uE : ℂ) - (cIrhoI : ℂ) * (cEMaI : ℂ) - (cErhoE : ℂ) * (cEMaE : ℂ) := by
      simp only [Mminus, mMinusMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring_nf; rw [Complex.I_sq]; ring
    rw [htr, hdet, hm]
    simp only [map_neg, neg_mul, sub_neg_eq_add]
  calc
    ((perpBlock uI uE cIrhoI cErhoE cEMaI cEMaE).charpoly).map (algebraMap ℝ ℂ)
        = ((perpBlock uI uE cIrhoI cErhoE cEMaI cEMaE).map (algebraMap ℝ ℂ)).charpoly :=
            (Matrix.charpoly_map _ _).symm
    _ = (U6inv * (perpBlock uI uE cIrhoI cErhoE cEMaI cEMaE).map (algebraMap ℝ ℂ) *
          U6).charpoly := (charpoly_conj_eq U6inv U6 _ hU6' hU6).symm
    _ = (fromBlocks Mplus 0 0 Mminus).charpoly := by
          rw [← Matrix.charpoly_reindex modeEquiv.symm, hblock]
    _ = Mplus.charpoly * Mminus.charpoly := by rw [Matrix.charpoly_fromBlocks_zero₁₂]
    _ = _ := by
          rw [hcpPlus, hcpMinus, poly_conj_pair_mul]
          have h4 :
              ((uI : ℂ) + (uE : ℂ)) ^ 2 +
                  2 * (-(uI : ℂ) * (uE : ℂ) - (cIrhoI : ℂ) * (cEMaI : ℂ) -
                    (cErhoE : ℂ) * (cEMaE : ℂ)) =
                ((uI ^ 2 + uE ^ 2 - 2 * (cIrhoI * cEMaI + cErhoE * cEMaE) : ℝ) : ℂ) := by
            push_cast; ring
          have h2 :
              (-(uI : ℂ) * (uE : ℂ) - (cIrhoI : ℂ) * (cEMaI : ℂ) -
                    (cErhoE : ℂ) * (cEMaE : ℂ)) ^ 2 -
                  2 * ((uI : ℂ) + (uE : ℂ)) *
                    ((uI : ℂ) * (cErhoE : ℂ) * (cEMaE : ℂ) +
                      (uE : ℂ) * (cIrhoI : ℂ) * (cEMaI : ℂ)) =
                ((uI ^ 2 * uE ^ 2 - 2 * (cIrhoI * cEMaI * uE ^ 2 + cErhoE * cEMaE * uI ^ 2) +
                  (cIrhoI * cEMaI + cErhoE * cEMaE) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          have h0 :
              ((uI : ℂ) * (cErhoE : ℂ) * (cEMaE : ℂ) +
                  (uE : ℂ) * (cIrhoI : ℂ) * (cEMaI : ℂ)) ^ 2 =
                (((uI * cErhoE * cEMaE + uE * cIrhoI * cEMaI) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [h4, h2, h0]

private lemma signed_cross_sq {zI zE mI mE : ℝ} (hmI : 0 < mI) (hmE : 0 < mE) (hzI : zI ≠ 0)
    (hzE : zE ≠ 0) (wpe2 wpi2 b Lδ c0 : ℝ) :
    ((zI / mI * Lδ * b) * (-(Lδ ^ 2 * c0 ^ 2 * wpe2)) +
        (zE / mE * Lδ * b) * (-(Lδ ^ 2 * c0 ^ 2 * wpi2))) ^ 2 =
      Lδ ^ 6 * ((wpe2 * (|zI / mI| * b) +
        Real.sign (zI * zE) * wpi2 * (|zE / mE| * b)) ^ 2 * c0 ^ 4) := by
  rcases hzI.lt_or_gt with hI | hI <;> rcases hzE.lt_or_gt with hE | hE
  · rw [abs_of_neg (div_neg_of_neg_of_pos hI hmI), abs_of_neg (div_neg_of_neg_of_pos hE hmE),
      Real.sign_of_pos (mul_pos_of_neg_of_neg hI hE)]; ring
  · rw [abs_of_neg (div_neg_of_neg_of_pos hI hmI), abs_of_pos (div_pos hE hmE),
      Real.sign_of_neg (mul_neg_of_neg_of_pos hI hE)]; ring
  · rw [abs_of_pos (div_pos hI hmI), abs_of_neg (div_neg_of_neg_of_pos hE hmE),
      Real.sign_of_neg (mul_neg_of_pos_of_neg hI hE)]; ring
  · rw [abs_of_pos (div_pos hI hmI), abs_of_pos (div_pos hE hmE),
      Real.sign_of_pos (mul_pos hI hE)]; ring

/-- Exact real characteristic polynomial factorization of `sourceJacobian9 P rhoI rhoE B` along
an aligned magnetic field frame. -/
theorem sourceJacobian9_charpoly_aligned (P : TwoFluidParameters) (hP : P.IsPhysical)
    (rhoI rhoE : ℝ) (B : Fin 3 → ℝ) :
    let wpi2 := plasmaFreqSqI P rhoI
    let wpe2 := plasmaFreqSqE P rhoE
    let wci := cyclotronFreqI P B
    let wce := cyclotronFreqE P B
    let sgn := Real.sign (P.zI * P.zE)
    let Lδ := P.invSkinDepth
    let sc := sourceCubic wpi2 wpe2 wci wce P.lightSpeedRatio sgn
    (sourceJacobian9 P rhoI rhoE B).charpoly =
      X * (X ^ 2 + C ((omegaPTau P) ^ 2 * (wpi2 + wpe2))) *
        (X ^ 6 + C (Lδ ^ 2 * sc.b) * X ^ 4 + C (Lδ ^ 4 * sc.c) * X ^ 2 +
          C (Lδ ^ 6 * sc.d)) := by
  dsimp only
  rw [sourceJacobian9_charpoly_eq_aligned]
  set b : ℝ := Real.sqrt (B ⬝ᵥ B)
  rw [← Matrix.charpoly_reindex alignEquiv.symm, sourceJacobian9_aligned_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, longBlock_charpoly]
  congr 1
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [perpBlock_charpoly_map]
  rcases (TwoFluidParameters.isPhysical_def P).mp hP with ⟨hmI, hmE, hzI, hzE, _, _⟩
  set Lδ := P.invSkinDepth; set c0 := P.lightSpeedRatio
  set wpi2 := plasmaFreqSqI P rhoI; set wpe2 := plasmaFreqSqE P rhoE
  set wci := cyclotronFreqI P B; set wce := cyclotronFreqE P B
  have hpi : (P.alphaI * Lδ * rhoI) * (-(c0 ^ 2 * Lδ) * P.alphaI) =
      -(Lδ ^ 2 * c0 ^ 2 * wpi2) := by dsimp [wpi2]; rw [plasmaFreqSqI_def]; ring
  have hpe : (P.alphaE * Lδ * rhoE) * (-(c0 ^ 2 * Lδ) * P.alphaE) =
      -(Lδ ^ 2 * c0 ^ 2 * wpe2) := by dsimp [wpe2]; rw [plasmaFreqSqE_def]; ring
  have hui2 : (P.alphaI * Lδ * b) ^ 2 = Lδ ^ 2 * wci ^ 2 := by
    dsimp [b, wci]; rw [cyclotronFreqI_def]; simp only [mul_pow, sq_abs]; ring
  have hue2 : (P.alphaE * Lδ * b) ^ 2 = Lδ ^ 2 * wce ^ 2 := by
    dsimp [b, wce]; rw [cyclotronFreqE_def]; simp only [mul_pow, sq_abs]; ring
  have hd_eq :
      ((P.alphaI * Lδ * b) * (P.alphaE * Lδ * rhoE) * (-(c0 ^ 2 * Lδ) * P.alphaE) +
          (P.alphaE * Lδ * b) * (P.alphaI * Lδ * rhoI) * (-(c0 ^ 2 * Lδ) * P.alphaI)) ^ 2 =
        Lδ ^ 6 * (sourceCubic wpi2 wpe2 wci wce c0 (Real.sign (P.zI * P.zE))).d := by
    rw [mul_assoc (P.alphaI * Lδ * b), hpe, mul_assoc (P.alphaE * Lδ * b), hpi, sourceCubic_d]
    dsimp [wci, wce]
    rw [cyclotronFreqI_def, cyclotronFreqE_def, TwoFluidParameters.alphaI_def,
      TwoFluidParameters.alphaE_def]
    exact signed_cross_sq hmI hmE hzI hzE wpe2 wpi2 b Lδ c0
  have hb_eq :
      (P.alphaI * Lδ * b) ^ 2 + (P.alphaE * Lδ * b) ^ 2 -
          2 * ((P.alphaI * Lδ * rhoI) * (-(c0 ^ 2 * Lδ) * P.alphaI) +
            (P.alphaE * Lδ * rhoE) * (-(c0 ^ 2 * Lδ) * P.alphaE)) =
        Lδ ^ 2 * (sourceCubic wpi2 wpe2 wci wce c0 (Real.sign (P.zI * P.zE))).b := by
    rw [hui2, hue2, hpi, hpe, sourceCubic_b]; ring
  have hc_eq :
      (P.alphaI * Lδ * b) ^ 2 * (P.alphaE * Lδ * b) ^ 2 -
          2 * ((P.alphaI * Lδ * rhoI) * (-(c0 ^ 2 * Lδ) * P.alphaI) * (P.alphaE * Lδ * b) ^ 2 +
            (P.alphaE * Lδ * rhoE) * (-(c0 ^ 2 * Lδ) * P.alphaE) * (P.alphaI * Lδ * b) ^ 2) +
          ((P.alphaI * Lδ * rhoI) * (-(c0 ^ 2 * Lδ) * P.alphaI) +
            (P.alphaE * Lδ * rhoE) * (-(c0 ^ 2 * Lδ) * P.alphaE)) ^ 2 =
        Lδ ^ 4 * (sourceCubic wpi2 wpe2 wci wce c0 (Real.sign (P.zI * P.zE))).c := by
    rw [hui2, hue2, hpi, hpe, sourceCubic_c]; ring
  rw [hb_eq, hc_eq, hd_eq]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Complex.coe_algebraMap]

/-- Complete complex root characterization of `(sourceJacobian16 P q).charpoly` in terms of the
zero modes, the longitudinal plasma oscillation mode, and the transverse `sourceCubic`. -/
theorem sourceJacobian16_charpoly_factor (P : TwoFluidParameters) (hP : P.IsPhysical)
    (q : Fin 16 → ℝ) (lam : ℂ) :
    let s := idealPlasmaFieldsOfFin16 q
    let wpi2 := plasmaFreqSqI P s.rhoI
    let wpe2 := plasmaFreqSqE P s.rhoE
    let wci := cyclotronFreqI P s.B
    let wce := cyclotronFreqE P s.B
    let sgn := Real.sign (P.zI * P.zE)
    let Lδ := P.invSkinDepth
    ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot lam ↔
      lam = 0 ∨
        lam ^ 2 = -(((omegaPTau P) ^ 2 * (wpi2 + wpe2)) : ℂ) ∨
        ((sourceCubic wpi2 wpe2 wci wce P.lightSpeedRatio sgn).toPoly.map
          (algebraMap ℝ ℂ)).IsRoot ((lam / (Lδ : ℂ)) ^ 2) := by
  dsimp only
  set s := idealPlasmaFieldsOfFin16 q
  set wpi2 := plasmaFreqSqI P s.rhoI; set wpe2 := plasmaFreqSqE P s.rhoE
  set wci := cyclotronFreqI P s.B; set wce := cyclotronFreqE P s.B
  set sgn := Real.sign (P.zI * P.zE); set Lδ := P.invSkinDepth
  set sc := sourceCubic wpi2 wpe2 wci wce P.lightSpeedRatio sgn
  have hLδ_pos : 0 < Lδ := (TwoFluidParameters.isPhysical_def P).mp hP |>.2.2.2.2.1
  have hLδ_ne : (Lδ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLδ_pos.ne'
  rw [sourceJacobian16_charpoly, sourceJacobian9_charpoly_aligned P hP]
  simp only [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff',
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true, Complex.coe_algebraMap]
  have hlong :
      lam ^ 2 + (((omegaPTau P) ^ 2 * (wpi2 + wpe2) : ℝ) : ℂ) = 0 ↔
        lam ^ 2 = -(((omegaPTau P) ^ 2 * (wpi2 + wpe2) : ℝ) : ℂ) := add_eq_zero_iff_eq_neg
  have htrans_eval :
      lam ^ 6 + ((Lδ ^ 2 * sc.b : ℝ) : ℂ) * lam ^ 4 + ((Lδ ^ 4 * sc.c : ℝ) : ℂ) * lam ^ 2 +
          ((Lδ ^ 6 * sc.d : ℝ) : ℂ) =
        (Lδ : ℂ) ^ 6 * (sc.toPoly.map (algebraMap ℝ ℂ)).eval ((lam / (Lδ : ℂ)) ^ 2) := by
    have hpoly :
        (sc.toPoly.map (algebraMap ℝ ℂ)).eval ((lam / (Lδ : ℂ)) ^ 2) =
          1 * ((lam / (Lδ : ℂ)) ^ 2) ^ 3 + (sc.b : ℂ) * ((lam / (Lδ : ℂ)) ^ 2) ^ 2 +
            (sc.c : ℂ) * ((lam / (Lδ : ℂ)) ^ 2) + (sc.d : ℂ) := by
      simp only [Cubic.toPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Complex.coe_algebraMap]
      rw [sourceCubic_a, Complex.ofReal_one]
    rw [hpoly]; simp only [Complex.ofReal_mul, Complex.ofReal_pow]; field_simp [hLδ_ne]
  have htrans :
      lam ^ 6 + ((Lδ ^ 2 * sc.b : ℝ) : ℂ) * lam ^ 4 + ((Lδ ^ 4 * sc.c : ℝ) : ℂ) * lam ^ 2 +
          ((Lδ ^ 6 * sc.d : ℝ) : ℂ) = 0 ↔
        (sc.toPoly.map (algebraMap ℝ ℂ)).eval ((lam / (Lδ : ℂ)) ^ 2) = 0 := by
    rw [htrans_eval, mul_eq_zero]; exact or_iff_right (pow_ne_zero 6 hLδ_ne)
  rw [hlong, htrans]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add]
  tauto

/-- Zero is always a root of `(sourceJacobian16 P q).charpoly`. -/
theorem sourceJacobian16_charpoly_isRoot_zero (P : TwoFluidParameters) (hP : P.IsPhysical)
    (q : Fin 16 → ℝ) : ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot 0 :=
  (sourceJacobian16_charpoly_factor P hP q 0).mpr (Or.inl rfl)

/-- The longitudinal plasma-oscillation pair `± i * (ω_p τ) * √(ω_{p,i}^2 + ω_{p,e}^2)` are
roots of `(sourceJacobian16 P q).charpoly` whenever `0 ≤ ω_{p,i}^2 + ω_{p,e}^2`. -/
theorem sourceJacobian16_charpoly_isRoot_longitudinal (P : TwoFluidParameters)
    (hP : P.IsPhysical) (q : Fin 16 → ℝ)
    (hnonneg :
      0 ≤ plasmaFreqSqI P (idealPlasmaFieldsOfFin16 q).rhoI +
        plasmaFreqSqE P (idealPlasmaFieldsOfFin16 q).rhoE) :
    let s := idealPlasmaFieldsOfFin16 q
    let om : ℂ := ((omegaPTau P * Real.sqrt (plasmaFreqSqI P s.rhoI + plasmaFreqSqE P s.rhoE) :
      ℝ) : ℂ)
    ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot (Complex.I * om) ∧
      ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot (-(Complex.I * om)) := by
  dsimp only
  set s := idealPlasmaFieldsOfFin16 q
  set wsq := plasmaFreqSqI P s.rhoI + plasmaFreqSqE P s.rhoE
  set om : ℂ := ((omegaPTau P * Real.sqrt wsq : ℝ) : ℂ)
  have hsq :
      (Complex.I * om) ^ 2 =
        -((omegaPTau P : ℂ) ^ 2 *
          ((plasmaFreqSqI P s.rhoI : ℂ) + (plasmaFreqSqE P s.rhoE : ℂ))) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
    congr 1; dsimp [om]; rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt hnonneg]
    simp only [wsq, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add]
  have hsq_neg :
      (-(Complex.I * om)) ^ 2 =
        -((omegaPTau P : ℂ) ^ 2 *
          ((plasmaFreqSqI P s.rhoI : ℂ) + (plasmaFreqSqE P s.rhoE : ℂ))) := by
    rw [neg_sq, hsq]
  exact
    ⟨(sourceJacobian16_charpoly_factor P hP q (Complex.I * om)).mpr (Or.inr (Or.inl hsq)),
     (sourceJacobian16_charpoly_factor P hP q (-(Complex.I * om))).mpr (Or.inr (Or.inl hsq_neg))⟩

/-- Any square root `± (L / δ_p) * w` (`w^2 = z`) of a root `z` of `sourceCubic` is a root of
`(sourceJacobian16 P q).charpoly`. -/
theorem sourceJacobian16_charpoly_isRoot_transverse (P : TwoFluidParameters) (hP : P.IsPhysical)
    (q : Fin 16 → ℝ) {z w : ℂ}
    (hz :
      let s := idealPlasmaFieldsOfFin16 q
      ((sourceCubic (plasmaFreqSqI P s.rhoI) (plasmaFreqSqE P s.rhoE)
        (cyclotronFreqI P s.B) (cyclotronFreqE P s.B) P.lightSpeedRatio
        (Real.sign (P.zI * P.zE))).toPoly.map (algebraMap ℝ ℂ)).IsRoot z)
    (hw : w ^ 2 = z) :
    ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot ((P.invSkinDepth : ℂ) * w) ∧
      ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot
        (-((P.invSkinDepth : ℂ) * w)) := by
  have hLδ_pos : 0 < P.invSkinDepth := (TwoFluidParameters.isPhysical_def P).mp hP |>.2.2.2.2.1
  have hLδ_ne : (P.invSkinDepth : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLδ_pos.ne'
  have hpos : (((P.invSkinDepth : ℂ) * w) / (P.invSkinDepth : ℂ)) ^ 2 = z := by
    rw [mul_div_cancel_left₀ _ hLδ_ne, hw]
  have hneg : ((-((P.invSkinDepth : ℂ) * w)) / (P.invSkinDepth : ℂ)) ^ 2 = z := by
    rw [neg_div, neg_sq, hpos]
  exact
    ⟨(sourceJacobian16_charpoly_factor P hP q _).mpr (Or.inr (Or.inr (hpos ▸ hz))),
     (sourceJacobian16_charpoly_factor P hP q _).mpr (Or.inr (Or.inr (hneg ▸ hz)))⟩

end

end

end Papers.arxiv_2405_02182
