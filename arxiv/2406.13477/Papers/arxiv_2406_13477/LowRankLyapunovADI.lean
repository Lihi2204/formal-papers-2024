module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonas Schulze, Jens Saak,
"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences", arXiv:2406.13477 (v1), https://arxiv.org/abs/2406.13477.
Original paper copyright (c) 2024 Jonas Schulze, Jens Saak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2406_13477.SplittingSchemes
public import PaperLib.NumericalAnalysis.LinearAlgebra.CommutingSplitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.ShiftedCayley
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Low-Rank Lyapunov ADI (`arXiv:2406.13477v1`, §4.1)

Formalization of the continuous-time algebraic Lyapunov equation (ALE), ADI operator splitting,
low-rank factored residual recursion, and factored increments from Section 4
(`\label{sec:lyapunov}`, lines 477–690) of Jonas Schulze and Jens Saak, *"A unifying framework for
ADI-like methods for linear matrix equations and beneficial consequences"* (`arXiv:2406.13477v1`):

1. **Continuous-time ALE & unique solvability**: `lyapOp` and `generalizedLyapOp`, Hermitian
preservation
   (`IsHermitian.lyapOp`, `IsHermitian.generalizedLyapOp`), and unique solvability
   (`lyapOp_existsUnique_zero`) under $\mu_1 + \overline{\mu_2} \ne 0$ for all
   $\mu_1, \mu_2 \in \sigma(A)$ via Schur unitary triangularization and downward induction.
2. **Lyapunov ADI operator split**: directional endomorphisms
   `lyapLeftEnd` and `lyapRightEnd`, commutativity, explicit formulas for `adiSplitM` and
   `adiSplitN`, and Hermitian preservation for $\beta = \overline{\alpha}$.
3. **Low-rank factored residual & consistent inner factor**: `lyapResidualR`
   and `lyapResidualT`, congruence identity `lyapResidual_eq_lyapOp`, and Lemma 4.2
   (`lem_4_2_consistent_lyapunov_residual`) showing the inner factor $T$ remains constant across
   iterations.
4. **Factored increments, linear-complexity residual updates & eigenvalue condition**:
`lyapIncrementYhat`,
   `lyap_increment_factorization`, equivalent shifted-Cayley/resolvent/increment residual updates
   (`lyap_residual_factor_updates`), and Remark 4.4 eigenspace vanishing equivalence
   (`lyap_residual_vanish_iff_eigenspace`).

## Main declarations

- `lyapOp`, `generalizedLyapOp`, `IsHermitian.lyapOp`, `IsHermitian.generalizedLyapOp`,
  `lyapOp_existsUnique_zero`
- `lyapLeftEnd`, `lyapRightEnd`, `commute_lyapLeftEnd_lyapRightEnd`, `adiSplitM_lyap_apply`,
  `adiSplitN_lyap_apply`, `IsHermitian.adiSplitM_lyap_conj`, `IsHermitian.adiSplitN_lyap_conj`
- `lyapResidualR`, `lyapResidualT`, `IsHermitian.lyapResidualT`, `lyapResidual_eq_lyapOp`,
  `lem_4_2_consistent_lyapunov_residual_step`, `lem_4_2_consistent_lyapunov_residual`
- `lyapIncrementYhat`, `lyap_increment_factorization`, `lyap_residual_factor_updates`,
  `lyap_residual_vanish_iff_eigenspace`

## Source correspondence

- `content.tex`, Section 4 (`\label{sec:lyapunov}`, lines 477–690):
  `\label{eq:lyapunov}`, Lemma 4.2,
  Remark 4.3, Remark 4.4.
-/

@[expose] public section

namespace Papers.arxiv_2406_13477

open Module.End PaperLib.Module.End Matrix Polynomial
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Continuous-Time ALE, Generalized ALE, and Unique Solvability -/

section LyapunovOperator

variable {n g : Type*} [Fintype n] [Fintype g]

/-- Continuous-time algebraic Lyapunov operator
`lyapOp G S A X = G * S * Gᴴ + A * X + X * Aᴴ`. -/
def lyapOp (G : Matrix n g ℂ) (S : Matrix g g ℂ) (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  G * S * Gᴴ + A * X + X * Aᴴ

/-- Definitional expansion of `lyapOp`. -/
theorem lyapOp_def (G : Matrix n g ℂ) (S : Matrix g g ℂ) (A X : Matrix n n ℂ) :
    lyapOp G S A X = G * S * Gᴴ + A * X + X * Aᴴ := rfl

/-- Evaluating `lyapOp` at `X = 0` yields `G * S * Gᴴ`. -/
@[simp, grind =]
theorem lyapOp_zero (G : Matrix n g ℂ) (S : Matrix g g ℂ) (A : Matrix n n ℂ) :
    lyapOp G S A 0 = G * S * Gᴴ := by
  simp [lyapOp_def]

/-- Generalized continuous-time algebraic Lyapunov operator
`generalizedLyapOp G S E A X = G * S * Gᴴ + A * X * Eᴴ + E * X * Aᴴ`. -/
def generalizedLyapOp (G : Matrix n g ℂ) (S : Matrix g g ℂ) (E A X : Matrix n n ℂ) :
    Matrix n n ℂ :=
  G * S * Gᴴ + A * X * Eᴴ + E * X * Aᴴ

/-- Definitional expansion of `generalizedLyapOp`. -/
theorem generalizedLyapOp_def (G : Matrix n g ℂ) (S : Matrix g g ℂ) (E A X : Matrix n n ℂ) :
    generalizedLyapOp G S E A X = G * S * Gᴴ + A * X * Eᴴ + E * X * Aᴴ := rfl

/-- Setting `E = 1` in `generalizedLyapOp` recovers `lyapOp`. -/
@[simp, grind =]
theorem generalizedLyapOp_one [DecidableEq n] (G : Matrix n g ℂ) (S : Matrix g g ℂ)
    (A X : Matrix n n ℂ) :
    generalizedLyapOp G S 1 A X = lyapOp G S A X := by
  simp [generalizedLyapOp_def, lyapOp_def]

/-- If `S` and `X` are Hermitian, then `lyapOp G S A X` is Hermitian. -/
theorem IsHermitian.lyapOp {G : Matrix n g ℂ} {S : Matrix g g ℂ} (A : Matrix n n ℂ)
    {X : Matrix n n ℂ} (hS : S.IsHermitian) (hX : X.IsHermitian) :
    (lyapOp G S A X).IsHermitian := by
  rw [IsHermitian, lyapOp_def, conjTranspose_add, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, hS.eq, hX.eq]
  simp only [Matrix.mul_assoc]
  abel

/-- If `S` and `X` are Hermitian, then `generalizedLyapOp G S E A X` is Hermitian. -/
theorem IsHermitian.generalizedLyapOp {G : Matrix n g ℂ} {S : Matrix g g ℂ} (E A : Matrix n n ℂ)
    {X : Matrix n n ℂ} (hS : S.IsHermitian) (hX : X.IsHermitian) :
    (generalizedLyapOp G S E A X).IsHermitian := by
  rw [IsHermitian, generalizedLyapOp_def, conjTranspose_add, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    hS.eq, hX.eq]
  simp only [Matrix.mul_assoc]
  abel

private lemma upperTriangular_lyap_eq_zero {d : ℕ} {T Y : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) (hspec : ∀ i j : Fin d, T i i + star (T j j) ≠ 0)
    (hY : T * Y + Y * Tᴴ = 0) : Y = 0 := by
  have hind : ∀ (m : ℕ) (i j : Fin d), (d - i.val) + (d - j.val) = m → Y i j = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i j hm
      have hentry := congrFun (congrFun hY i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.zero_apply]
        at hentry
      have hsum1 : ∑ k : Fin d, T i k * Y k j = T i i * Y i j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have herase : ∑ k ∈ Finset.univ.erase i, T i k * Y k j = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hT (show k < i from hlt), zero_mul]
          · have hk_lt : k.val < d := k.isLt
            have hi_lt : i.val < k.val := hgt
            have hlt_m : (d - k.val) + (d - j.val) < m := by omega
            rw [ih _ hlt_m k j rfl, mul_zero]
        rw [herase, add_zero]
      have hsum2 : ∑ l : Fin d, Y i l * star (T j l) = Y i j * star (T j j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have herase : ∑ l ∈ Finset.univ.erase j, Y i l * star (T j l) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          rcases lt_or_gt_of_ne hlj with hlt | hgt
          · rw [hT (show l < j from hlt), star_zero, mul_zero]
          · have hl_lt : l.val < d := l.isLt
            have hj_lt : j.val < l.val := hgt
            have hlt_m : (d - i.val) + (d - l.val) < m := by omega
            rw [ih _ hlt_m i l rfl, zero_mul]
        rw [herase, add_zero]
      rw [hsum1, hsum2, mul_comm (Y i j), ← add_mul] at hentry
      exact (mul_eq_zero.mp hentry).resolve_left (hspec i j)
  ext i j
  exact hind ((d - i.val) + (d - j.val)) i j rfl

/-- **Unique solvability of the continuous-time ALE**: if `μ₁ + star μ₂ ≠ 0` for all
`μ₁, μ₂ ∈ spectrum ℂ A`, then `lyapOp G S A X = 0` admits a unique solution `X : Matrix n n ℂ`. -/
theorem lyapOp_existsUnique_zero [DecidableEq n] (G : Matrix n g ℂ) (S : Matrix g g ℂ)
    {A : Matrix n n ℂ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ A, ∀ μ₂ ∈ spectrum ℂ A, μ₁ + star μ₂ ≠ 0) :
    ∃! X : Matrix n n ℂ, lyapOp G S A X = 0 := by
  let L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun X ↦ A * X + X * Aᴴ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add] }
  have hInj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro X hLX
    change A * X + X * Aᴴ = 0 at hLX
    let d := Fintype.card n
    let e : n ≃ Fin d := Fintype.equivFin n
    let A' : Matrix (Fin d) (Fin d) ℂ := reindex e e A
    let X' : Matrix (Fin d) (Fin d) ℂ := reindex e e X
    have hLX' : A' * X' + X' * A'ᴴ = 0 := by
      let φ := reindexAlgEquiv ℂ ℂ e
      have h1 : A' * X' = φ (A * X) := (map_mul φ A X).symm
      have h2 : X' * A'ᴴ = φ (X * Aᴴ) := (map_mul φ X Aᴴ).symm
      rw [h1, h2, ← map_add, hLX, map_zero]
    obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
    let T : Matrix (Fin d) (Fin d) ℂ := star U * A' * U
    have hT' : T.IsUpperTriangular := hT
    have hU_left : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    have hU_right : U * Uᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
    have hT_eq : T = Uᴴ * A' * U := by simp only [T, star_eq_conjTranspose]
    have hTh_eq : Tᴴ = Uᴴ * A'ᴴ * U := by
      rw [hT_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    let Y : Matrix (Fin d) (Fin d) ℂ := Uᴴ * X' * U
    have hTY : T * Y + Y * Tᴴ = 0 := by
      have h1 : T * Y = Uᴴ * (A' * X') * U := by
        rw [hT_eq]
        simp only [Y, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul]
      have h2 : Y * Tᴴ = Uᴴ * (X' * A'ᴴ) * U := by
        rw [hTh_eq]
        simp only [Y, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul]
      rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hLX', Matrix.mul_zero, Matrix.zero_mul]
    have hchar_T : T.charpoly = A.charpoly := by
      rw [show T = star U * A' * U from rfl, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Unitary.mul_star_self_of_mem hU, Matrix.one_mul, charpoly_reindex]
    have hT_mem (i : Fin d) : T i i ∈ spectrum ℂ A := by
      rw [mem_spectrum_iff_isRoot_charpoly, ← hchar_T, charpoly_of_isUpperTriangular T hT',
        IsRoot.def, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hY0 : Y = 0 :=
      upperTriangular_lyap_eq_zero hT' (fun i j ↦ hspec _ (hT_mem i) _ (hT_mem j)) hTY
    have hX'0 : X' = 0 := by
      calc X' = (U * Uᴴ) * X' * (U * Uᴴ) := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
        _ = U * Y * Uᴴ := by simp only [Y, Matrix.mul_assoc]
        _ = 0 := by rw [hY0, Matrix.mul_zero, Matrix.zero_mul]
    exact (reindexAlgEquiv ℂ ℂ e).injective (by simpa [X'] using hX'0)
  have hSurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hInj
  obtain ⟨X₀, hX₀⟩ := hSurj (-(G * S * Gᴴ))
  refine ⟨X₀, ?_, fun X hX ↦ hInj ?_⟩
  · dsimp only
    rw [lyapOp_def, add_assoc, show A * X₀ + X₀ * Aᴴ = L X₀ from rfl, hX₀, add_neg_cancel]
  · dsimp only at hX
    rw [hX₀]
    change A * X + X * Aᴴ = -(G * S * Gᴴ)
    rw [lyapOp_def, add_assoc] at hX
    exact eq_neg_of_add_eq_zero_right hX

end LyapunovOperator

/-! ### 2. Lyapunov ADI Operator Split and Symmetry Preservation -/

section LyapunovADISplit

variable {n : Type*} [Fintype n]

/-- Left multiplication endomorphism `U ↦ A * U` on `Matrix n n ℂ`. -/
def lyapLeftEnd (A : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) where
  toFun U := A * U
  map_add' U V := Matrix.mul_add A U V
  map_smul' c U := Matrix.mul_smul A c U

/-- Application of `lyapLeftEnd`. -/
@[simp, grind =]
theorem lyapLeftEnd_apply (A U : Matrix n n ℂ) : lyapLeftEnd A U = A * U := rfl

/-- Right conjugate-transpose multiplication endomorphism `U ↦ U * Aᴴ` on `Matrix n n ℂ`. -/
def lyapRightEnd (A : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) where
  toFun U := U * Aᴴ
  map_add' U V := Matrix.add_mul U V Aᴴ
  map_smul' c U := Matrix.smul_mul c U Aᴴ

/-- Application of `lyapRightEnd`. -/
@[simp, grind =]
theorem lyapRightEnd_apply (A U : Matrix n n ℂ) : lyapRightEnd A U = U * Aᴴ := rfl

/-- The directional Lyapunov operators `lyapLeftEnd A` and `lyapRightEnd A` commute. -/
theorem commute_lyapLeftEnd_lyapRightEnd (A : Matrix n n ℂ) :
    Commute (lyapLeftEnd A) (lyapRightEnd A) :=
  LinearMap.ext fun U ↦ by simp [Matrix.mul_assoc]

/-- Sum of the directional Lyapunov operators evaluated at `U`. -/
@[simp, grind =]
theorem lyapLeftEnd_add_lyapRightEnd_apply (A U : Matrix n n ℂ) :
    (lyapLeftEnd A + lyapRightEnd A) U = A * U + U * Aᴴ := rfl

/-- Explicit matrix formula for the Lyapunov Peaceman–Rachford ADI preconditioner `adiSplitM`. -/
theorem adiSplitM_lyap_apply [DecidableEq n] (A : Matrix n n ℂ) (α β : ℂ) (U : Matrix n n ℂ) :
    adiSplitM (lyapLeftEnd A) (lyapRightEnd A) α β U =
      (α + β)⁻¹ • ((A + α • 1) * U * (A + star β • 1)ᴴ) := by
  rw [adiSplitM_def, LinearMap.smul_apply, mul_apply_eq_comp, adiHPlus_apply, adiVPlus_apply,
    lyapLeftEnd_apply, lyapRightEnd_apply]
  congr 1
  have h1 : A * (U * Aᴴ + β • U) + α • (U * Aᴴ + β • U) =
      (A + α • 1) * U * (Aᴴ + β • 1) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, smul_add, smul_smul, mul_comm α β]
    abel
  have h2 : (A + star β • 1)ᴴ = Aᴴ + β • 1 := by
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, star_star]
  rw [h1, h2]

/-- Explicit matrix formula for the Lyapunov Peaceman–Rachford ADI remainder `adiSplitN`. -/
theorem adiSplitN_lyap_apply [DecidableEq n] (A : Matrix n n ℂ) (α β : ℂ) (U : Matrix n n ℂ) :
    adiSplitN (lyapLeftEnd A) (lyapRightEnd A) α β U =
      (α + β)⁻¹ • ((A - β • 1) * U * (A - star α • 1)ᴴ) := by
  rw [adiSplitN_def, LinearMap.smul_apply, mul_apply_eq_comp, adiHMinus_apply, adiVMinus_apply,
    lyapLeftEnd_apply, lyapRightEnd_apply]
  congr 1
  have h1 : A * (U * Aᴴ - α • U) - β • (U * Aᴴ - α • U) =
      (A - β • 1) * U * (Aᴴ - α • 1) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, smul_sub, smul_smul, mul_comm β α]
    abel
  have h2 : (A - star α • 1)ᴴ = Aᴴ - α • 1 := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_star]
  rw [h1, h2]

/-- Choosing `β = star α` makes the Lyapunov ADI operator `adiSplitM` preserve Hermitian
matrices. -/
theorem IsHermitian.adiSplitM_lyap_conj (A : Matrix n n ℂ) (α : ℂ)
    {U : Matrix n n ℂ} (hU : U.IsHermitian) :
    (adiSplitM (lyapLeftEnd A) (lyapRightEnd A) α (star α) U).IsHermitian := by
  classical
  rw [IsHermitian, adiSplitM_lyap_apply, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, star_star, hU.eq, Matrix.mul_assoc]
  congr 1
  rw [star_inv₀, star_add, star_star, add_comm (star α) α]

/-- Choosing `β = star α` makes the Lyapunov ADI remainder `adiSplitN` preserve Hermitian
matrices. -/
theorem IsHermitian.adiSplitN_lyap_conj (A : Matrix n n ℂ) (α : ℂ)
    {U : Matrix n n ℂ} (hU : U.IsHermitian) :
    (adiSplitN (lyapLeftEnd A) (lyapRightEnd A) α (star α) U).IsHermitian := by
  classical
  rw [IsHermitian, adiSplitN_lyap_apply, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hU.eq, Matrix.mul_assoc]
  congr 1
  rw [star_inv₀, star_add, star_star, add_comm (star α) α]

/-- When `α.re ≠ 0` and `-α ∉ spectrum ℂ A`, the Lyapunov ADI operators `(adiSplitM, adiSplitN)`
with `β = star α` form an operator splitting of `lyapLeftEnd A + lyapRightEnd A`. -/
theorem isOperatorSplitting_adiSplit_lyap_conj [DecidableEq n] {A : Matrix n n ℂ} {α : ℂ}
    (hα_re : α.re ≠ 0) (hα_spec : -α ∉ spectrum ℂ A) :
    (lyapLeftEnd A + lyapRightEnd A).IsOperatorSplitting
      (adiSplitM (lyapLeftEnd A) (lyapRightEnd A) α (star α))
      (adiSplitN (lyapLeftEnd A) (lyapRightEnd A) α (star α)) := by
  have hunit : IsUnit (A + α • 1) := (isUnit_add_smul_one_iff A α).mpr hα_spec
  have hdet : IsUnit (A + α • 1).det := (A + α • 1).isUnit_iff_isUnit_det.mp hunit
  have hαβ : α + star α ≠ 0 := by
    have hsum : α + star α = (2 * α.re : ℂ) := by
      simpa only [RCLike.star_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        Complex.add_conj α
    rw [hsum]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα_re)
  have hH : IsUnit (adiHPlus (lyapLeftEnd A) α) := by
    let invL : Module.End ℂ (Matrix n n ℂ) :=
      { toFun := fun U ↦ (A + α • 1)⁻¹ * U
        map_add' := fun U V ↦ Matrix.mul_add _ U V
        map_smul' := fun c U ↦ Matrix.mul_smul _ c U }
    refine ⟨⟨adiHPlus (lyapLeftEnd A) α, invL, LinearMap.ext fun U ↦ ?_, LinearMap.ext fun U ↦ ?_⟩,
      rfl⟩
    · simp only [mul_apply_eq_comp, adiHPlus_apply, lyapLeftEnd_apply, invL, LinearMap.coe_mk,
        AddHom.coe_mk, one_apply_eq_self]
      calc A * ((A + α • 1)⁻¹ * U) + α • ((A + α • 1)⁻¹ * U)
          = (A + α • 1) * ((A + α • 1)⁻¹ * U) := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = U := by rw [← Matrix.mul_assoc, mul_nonsing_inv (A + α • 1) hdet, Matrix.one_mul]
    · simp only [mul_apply_eq_comp, adiHPlus_apply, lyapLeftEnd_apply, invL, LinearMap.coe_mk,
        AddHom.coe_mk, one_apply_eq_self]
      calc (A + α • 1)⁻¹ * (A * U + α • U)
          = (A + α • 1)⁻¹ * ((A + α • 1) * U) := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = U := by rw [← Matrix.mul_assoc, nonsing_inv_mul (A + α • 1) hdet, Matrix.one_mul]
  have hV : IsUnit (adiVPlus (lyapRightEnd A) (star α)) := by
    let invR : Module.End ℂ (Matrix n n ℂ) :=
      { toFun := fun U ↦ U * ((A + α • 1)⁻¹)ᴴ
        map_add' := fun U V ↦ Matrix.add_mul U V _
        map_smul' := fun c U ↦ Matrix.smul_mul c U _ }
    have hconj_eq : Aᴴ + star α • (1 : Matrix n n ℂ) = (A + α • 1)ᴴ := by
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one]
    refine ⟨⟨adiVPlus (lyapRightEnd A) (star α), invR, LinearMap.ext fun U ↦ ?_,
      LinearMap.ext fun U ↦ ?_⟩, rfl⟩
    · simp only [mul_apply_eq_comp, adiVPlus_apply, lyapRightEnd_apply, invR, LinearMap.coe_mk,
        AddHom.coe_mk, one_apply_eq_self]
      calc U * (A + α • 1)⁻¹ᴴ * Aᴴ + star α • (U * (A + α • 1)⁻¹ᴴ)
          = U * ((A + α • 1)⁻¹ᴴ * (A + α • 1)ᴴ) := by
            simp only [← hconj_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
              Matrix.mul_assoc]
        _ = U := by
            rw [← conjTranspose_mul, mul_nonsing_inv (A + α • 1) hdet, conjTranspose_one,
              Matrix.mul_one]
    · simp only [mul_apply_eq_comp, adiVPlus_apply, lyapRightEnd_apply, invR, LinearMap.coe_mk,
        AddHom.coe_mk, one_apply_eq_self]
      calc (U * Aᴴ + star α • U) * (A + α • 1)⁻¹ᴴ
          = U * ((A + α • 1)ᴴ * (A + α • 1)⁻¹ᴴ) := by
            simp only [← hconj_eq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
        _ = U := by
            rw [← conjTranspose_mul, nonsing_inv_mul (A + α • 1) hdet, conjTranspose_one,
              Matrix.mul_one]
  exact isOperatorSplitting_adiSplit (lyapLeftEnd A) (lyapRightEnd A) hαβ hH hV

end LyapunovADISplit

/-! ### 3. Low-Rank Factored Residual and Consistent Inner Factor Recursion -/

section FactoredResidual

private lemma conjTranspose_fromCols {m n₁ n₂ : Type*} (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ) :
    (fromCols A₁ A₂)ᴴ = fromRows A₁ᴴ A₂ᴴ := by
  ext (i | i) j <;> simp

private lemma fromCols_mul_fromBlocks {m n₁ n₂ p₁ p₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ)
    (B₁₁ : Matrix n₁ p₁ ℂ) (B₁₂ : Matrix n₁ p₂ ℂ)
    (B₂₁ : Matrix n₂ p₁ ℂ) (B₂₂ : Matrix n₂ p₂ ℂ) :
    fromCols A₁ A₂ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromCols (A₁ * B₁₁ + A₂ * B₂₁) (A₁ * B₁₂ + A₂ * B₂₂) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

/-- Outer low-rank residual factor `[G, Z, A * Z] : Matrix n (g ⊕ (z ⊕ z)) ℂ`. -/
def lyapResidualR {n g z : Type*} [Fintype n] (G : Matrix n g ℂ) (A : Matrix n n ℂ)
    (Z : Matrix n z ℂ) : Matrix n (g ⊕ (z ⊕ z)) ℂ :=
  fromCols G (fromCols Z (A * Z))

/-- Definitional expansion of `lyapResidualR`. -/
theorem lyapResidualR_def {n g z : Type*} [Fintype n] (G : Matrix n g ℂ) (A : Matrix n n ℂ)
    (Z : Matrix n z ℂ) :
    lyapResidualR G A Z = fromCols G (fromCols Z (A * Z)) := rfl

/-- Inner low-rank residual factor `diag(S, [[0, Y], [Y, 0]])` on `g ⊕ (z ⊕ z)`. -/
def lyapResidualT {g z : Type*} (S : Matrix g g ℂ) (Y : Matrix z z ℂ) :
    Matrix (g ⊕ (z ⊕ z)) (g ⊕ (z ⊕ z)) ℂ :=
  fromBlocks S 0 0 (fromBlocks 0 Y Y 0)

/-- Definitional expansion of `lyapResidualT`. -/
theorem lyapResidualT_def {g z : Type*} (S : Matrix g g ℂ) (Y : Matrix z z ℂ) :
    lyapResidualT S Y = fromBlocks S 0 0 (fromBlocks 0 Y Y 0) := rfl

/-- If `S` and `Y` are Hermitian, then `lyapResidualT S Y` is Hermitian. -/
theorem IsHermitian.lyapResidualT {g z : Type*} {S : Matrix g g ℂ} {Y : Matrix z z ℂ}
    (hS : S.IsHermitian) (hY : Y.IsHermitian) :
    (lyapResidualT S Y).IsHermitian := by
  simp only [IsHermitian, lyapResidualT_def, fromBlocks_conjTranspose, conjTranspose_zero,
    hS.eq, hY.eq]

/-- Low-rank factorization of the Lyapunov residual:
`lyapResidualR G A Z * lyapResidualT S Y * (lyapResidualR G A Z)ᴴ = lyapOp G S A (Z * Y * Zᴴ)`. -/
theorem lyapResidual_eq_lyapOp {n g z : Type*} [Fintype n] [Fintype g] [Fintype z]
    (G : Matrix n g ℂ) (S : Matrix g g ℂ) (A : Matrix n n ℂ)
    (Z : Matrix n z ℂ) (Y : Matrix z z ℂ) :
    lyapResidualR G A Z * lyapResidualT S Y * (lyapResidualR G A Z)ᴴ =
      lyapOp G S A (Z * Y * Zᴴ) := by
  rw [lyapResidualR_def, lyapResidualT_def, conjTranspose_fromCols, conjTranspose_fromCols,
    fromCols_mul_fromBlocks, fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, zero_add, add_zero]
  rw [fromCols_mul_fromRows, fromCols_mul_fromRows, conjTranspose_mul, lyapOp_def]
  simp only [Matrix.mul_assoc]
  abel

/-- Single-step inner-factor invariance for consistent Lyapunov ADI residual factorizations:
when `(A + α • 1) * R_next = (A - star α • 1) * R`, applying `adiSplitM` to `R_next * T * R_nextᴴ`
matches applying `adiSplitN` to `R * T * Rᴴ`. -/
theorem lem_4_2_consistent_lyapunov_residual_step {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (A : Matrix n n ℂ) (α : ℂ) {R R_next : Matrix n m ℂ} (T : Matrix m m ℂ)
    (hR : (A + α • 1) * R_next = (A - star α • 1) * R) :
    adiSplitM (lyapLeftEnd A) (lyapRightEnd A) α (star α) (R_next * T * R_nextᴴ) =
      adiSplitN (lyapLeftEnd A) (lyapRightEnd A) α (star α) (R * T * Rᴴ) := by
  rw [adiSplitM_lyap_apply, adiSplitN_lyap_apply, star_star]
  congr 1
  have hRh : R_nextᴴ * (A + α • 1)ᴴ = Rᴴ * (A - star α • 1)ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, hR]
  calc (A + α • 1) * (R_next * T * R_nextᴴ) * (A + α • 1)ᴴ
      = ((A + α • 1) * R_next) * T * (R_nextᴴ * (A + α • 1)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = ((A - star α • 1) * R) * T * (Rᴴ * (A - star α • 1)ᴴ) := by rw [hR, hRh]
    _ = (A - star α • 1) * (R * T * Rᴴ) * (A - star α • 1)ᴴ := by simp only [Matrix.mul_assoc]

/-- Consistent Lyapunov residual factorization across all iterations `k : ℕ`:
if `(A + α k • 1) * R (k + 1) = (A - star (α k) • 1) * R k` and `r k` satisfies the Lyapunov ADI
residual recursion `adiSplitM ... (r (k + 1)) = adiSplitN ... (r k)` starting from
`r 0 = R 0 * T * (R 0)ᴴ`, then `r k = R k * T * (R k)ᴴ` for every `k : ℕ` with constant inner
factor `T`. -/
theorem lem_4_2_consistent_lyapunov_residual {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (A : Matrix n n ℂ) (α : ℕ → ℂ) (hα_re : ∀ k, (α k).re ≠ 0)
    (hα_spec : ∀ k, -α k ∉ spectrum ℂ A) (R : ℕ → Matrix n m ℂ) (T : Matrix m m ℂ)
    (hR : ∀ k, (A + α k • 1) * R (k + 1) = (A - star (α k) • 1) * R k)
    (r : ℕ → Matrix n n ℂ) (hr0 : r 0 = R 0 * T * (R 0)ᴴ)
    (hr_rec : ∀ k,
      adiSplitM (lyapLeftEnd A) (lyapRightEnd A) (α k) (star (α k)) (r (k + 1)) =
        adiSplitN (lyapLeftEnd A) (lyapRightEnd A) (α k) (star (α k)) (r k)) :
    ∀ k : ℕ, r k = R k * T * (R k)ᴴ := by
  intro k
  induction k with
  | zero => exact hr0
  | succ k ih =>
    have hunitM : IsUnit (adiSplitM (lyapLeftEnd A) (lyapRightEnd A) (α k) (star (α k))) :=
      (isOperatorSplitting_adiSplit_lyap_conj (hα_re k) (hα_spec k)).isUnit
    have hstep := lem_4_2_consistent_lyapunov_residual_step A (α k) T (hR k)
    have heq : adiSplitM (lyapLeftEnd A) (lyapRightEnd A) (α k) (star (α k)) (r (k + 1)) =
        adiSplitM (lyapLeftEnd A) (lyapRightEnd A) (α k) (star (α k))
          (R (k + 1) * T * (R (k + 1))ᴴ) := by
      rw [hr_rec k, ih, hstep]
    exact Function.LeftInverse.injective (isUnit_inv_apply_apply_of_isUnit hunitM) heq

end FactoredResidual

/-! ### 4. Factored Increments, Linear-Complexity Residual Updates, and Eigenvalues -/

section FactoredIncrements

/-- Inner increment factor `lyapIncrementYhat α T = -(2 * α.re : ℂ) • T`. -/
def lyapIncrementYhat {m : Type*} (α : ℂ) (T : Matrix m m ℂ) : Matrix m m ℂ :=
  (-(2 * α.re : ℂ)) • T

/-- Definitional expansion of `lyapIncrementYhat`. -/
theorem lyapIncrementYhat_def {m : Type*} (α : ℂ) (T : Matrix m m ℂ) :
    lyapIncrementYhat α T = (-(2 * α.re : ℂ)) • T := rfl

/-- Low-rank factored increment identity: when `(A + α • 1) * V = R` and `α.re ≠ 0`,
`adiSplitM (lyapLeftEnd A) (lyapRightEnd A) α (star α) (V * lyapIncrementYhat α T * Vᴴ) =
-(R * T * Rᴴ)`. -/
theorem lyap_increment_factorization {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℂ) {α : ℂ} (hα_re : α.re ≠ 0) {V R : Matrix n m ℂ} (T : Matrix m m ℂ)
    (hV : (A + α • 1) * V = R) :
    adiSplitM (lyapLeftEnd A) (lyapRightEnd A) α (star α)
      (V * lyapIncrementYhat α T * Vᴴ) = -(R * T * Rᴴ) := by
  have h2re : (2 * α.re : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα_re)
  have hsum : α + star α = (2 * α.re : ℂ) := by
    simpa only [RCLike.star_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj α
  have hVh : Vᴴ * (A + α • 1)ᴴ = Rᴴ := by rw [← conjTranspose_mul, hV]
  rw [adiSplitM_lyap_apply, lyapIncrementYhat_def, star_star, hsum, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_neg,
    inv_mul_cancel₀ h2re, neg_one_smul]
  congr 1
  calc (A + α • 1) * (V * T * Vᴴ) * (A + α • 1)ᴴ
      = ((A + α • 1) * V) * T * (Vᴴ * (A + α • 1)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = R * T * Rᴴ := by rw [hV, hVh]

/-- Equivalent forms of the low-rank residual factor update:
`A.shiftedCayley α * R = R - (2 * α.re : ℂ) • ((A + α • 1)⁻¹ * R) = R - (2 * α.re : ℂ) • V =
(A - star α • 1) * V`, and `(A + α • 1) * (R - (2 * α.re : ℂ) • V) = (A - star α • 1) * R`. -/
theorem lyap_residual_factor_updates {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (α : ℂ) {V R : Matrix n m ℂ} (hV : (A + α • 1) * V = R) :
    (IsUnit (A + α • 1) →
      A.shiftedCayley α * R = R - (2 * α.re : ℂ) • ((A + α • 1)⁻¹ * R) ∧
      R - (2 * α.re : ℂ) • ((A + α • 1)⁻¹ * R) = R - (2 * α.re : ℂ) • V) ∧
    R - (2 * α.re : ℂ) • V = (A - star α • 1) * V ∧
    (A + α • 1) * (R - (2 * α.re : ℂ) • V) = (A - star α • 1) * R := by
  have hsum : α + star α = (2 * α.re : ℂ) := by
    simpa only [RCLike.star_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj α
  have hRV : R - (2 * α.re : ℂ) • V = (A - star α • 1) * V := by
    rw [← hV, ← hsum, add_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.one_mul]
    abel
  have hcomm : Commute (A + α • 1) (A - star α • 1) := by
    have hc1 : Commute A (-(star α • (1 : Matrix n n ℂ))) :=
      ((Commute.one_right A).smul_right (star α)).neg_right
    have hc2 : Commute (α • (1 : Matrix n n ℂ)) A := (Commute.one_left A).smul_left α
    have hc3 : Commute (α • (1 : Matrix n n ℂ)) (-(star α • (1 : Matrix n n ℂ))) :=
      (((Commute.one_left (1 : Matrix n n ℂ)).smul_left α).smul_right (star α)).neg_right
    simpa only [sub_eq_add_neg] using ((Commute.refl A).add_right hc1).add_left (hc2.add_right hc3)
  have hclear : (A + α • 1) * (R - (2 * α.re : ℂ) • V) = (A - star α • 1) * R := by
    rw [hRV, ← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc, hV]
  refine ⟨fun hunit ↦ ?_, hRV, hclear⟩
  have hdet : IsUnit (A + α • 1).det := (A + α • 1).isUnit_iff_isUnit_det.mp hunit
  have hinvV : (A + α • 1)⁻¹ * R = V := by
    rw [← hV, ← Matrix.mul_assoc, nonsing_inv_mul (A + α • 1) hdet, Matrix.one_mul]
  refine ⟨?_, by rw [hinvV]⟩
  rw [shiftedCayley_eq_one_sub hunit, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]

/-- The eigenvalue-form residual factor `(A - star α • 1) * V` vanishes if and only if
`A * V = star α • V`. -/
theorem lyap_residual_vanish_iff_eigenspace {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (α : ℂ) (V : Matrix n m ℂ) :
    (A - star α • 1) * V = 0 ↔ A * V = star α • V := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero]

end FactoredIncrements

end Papers.arxiv_2406_13477
