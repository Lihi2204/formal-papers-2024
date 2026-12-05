module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v1), https://arxiv.org/abs/2403.06391v1, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.KrylovComplexity
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos

/-!
# Birth-Death Hamiltonians and Orthonormal Eigenbasis Spectral Theory

Formalizes Section 3 of Ryu Sasaki, *Towards verifications of Krylov
complexity* (`arXiv:2403.06391v1`): tridiagonal birth-death Hamiltonians (`\eqref{Hdef}`,
`\eqref{bdcon}`), positive semi-definite factorization `H = A† A`, eigenvalue nonnegativity
(`\eqref{ndef1}`), stationary birth-death weights, bridge from `Hypergeometric.secondOrderDiffOp`,
and orthonormal eigenbasis diagonalization (`\eqref{ndef2}`).

## Main declarations

- `IsBirthDeathRates`, `weightOfBD`: birth-death positivity/boundary rules and stationary weight.
- `birthDeathHam`, `birthDeathLadder`, `birthDeathHam_eq_conjTranspose_mul_ladder`,
  `birthDeathHam_eigenvalue_nonneg`: tridiagonal Hamiltonian and PSD factorization.
- `eigenvecOfWeight`, `secondOrderDiffOp_bridge`, `birthDeathHam_mulVec_eigenvecOfWeight`,
  `orthonormal_eigenbasis_of_diffOp`: eigenvector construction and diagonalization.

## Source correspondence

- `main.tex` `\label{sec:solvquant}` (`main.tex:432-547`), equations `\eqref{Hdef}`--`\eqref{bdcon}`
  and `\eqref{ndef1}`--`\eqref{ndef2}` (`arXiv:2403.06391v1`).

## Formalization Notes

None.
-/

noncomputable section

open Complex Finset Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section BirthDeath

/-- Positivity and boundary conditions for finite birth-death rates `B, D : ℕ → ℝ` on
`{0, …, N}` (`\eqref{bdcon}`). -/
def IsBirthDeathRates (N : ℕ) (B D : ℕ → ℝ) : Prop :=
  (∀ x, x < N → 0 < B x) ∧ (∀ x, 1 ≤ x → x ≤ N → 0 < D x) ∧ D 0 = 0 ∧ B N = 0

lemma isBirthDeathRates_iff (N : ℕ) (B D : ℕ → ℝ) :
    IsBirthDeathRates N B D ↔
      (∀ x, x < N → 0 < B x) ∧ (∀ x, 1 ≤ x → x ≤ N → 0 < D x) ∧ D 0 = 0 ∧ B N = 0 := by
  rfl

lemma IsBirthDeathRates.B_nonneg {N : ℕ} {B D : ℕ → ℝ} (h : IsBirthDeathRates N B D)
    {x : ℕ} (hx : x ≤ N) : 0 ≤ B x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [h.2.2.2]
  · exact le_of_lt (h.1 x hlt)

lemma IsBirthDeathRates.D_nonneg {N : ℕ} {B D : ℕ → ℝ} (h : IsBirthDeathRates N B D)
    {x : ℕ} (hx : x ≤ N) : 0 ≤ D x := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · rw [h.2.2.1]
  · exact le_of_lt (h.2.1 x hpos hx)

/-- Stationary birth-death weight `\phi_0^2(x)` normalized by `\phi_0^2(0) = 1` and
`D(x + 1) w(x + 1) = B(x) w(x)`. -/
def weightOfBD (B D : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | x + 1 => (B x / D (x + 1)) * weightOfBD B D x

@[simp]
lemma weightOfBD_zero (B D : ℕ → ℝ) : weightOfBD B D 0 = 1 := by rfl

@[simp]
lemma weightOfBD_succ (B D : ℕ → ℝ) (x : ℕ) :
    weightOfBD B D (x + 1) = (B x / D (x + 1)) * weightOfBD B D x := by
  rfl

/-- Positivity of `weightOfBD B D x` on `{0, …, N}` under `IsBirthDeathRates N B D`. -/
lemma weightOfBD_pos {N : ℕ} {B D : ℕ → ℝ} (hBD : IsBirthDeathRates N B D) :
    ∀ x, x ≤ N → 0 < weightOfBD B D x := by
  intro x hx
  induction x with
  | zero => simp
  | succ x ih =>
      rw [weightOfBD_succ]
      have hBx : 0 < B x := hBD.1 x (by omega)
      have hDx1 : 0 < D (x + 1) := hBD.2.1 (x + 1) (Nat.succ_pos x) hx
      exact mul_pos (div_pos hBx hDx1) (ih (by omega))

/-- Detailed-balance step `D(x + 1) w(x + 1) = B(x) w(x)` for `x < N`. -/
lemma weightOfBD_step {N : ℕ} {B D : ℕ → ℝ} (hBD : IsBirthDeathRates N B D)
    {x : ℕ} (hx : x < N) :
    D (x + 1) * weightOfBD B D (x + 1) = B x * weightOfBD B D x := by
  have hDx1 : D (x + 1) ≠ 0 := ne_of_gt (hBD.2.1 (x + 1) (Nat.succ_pos x) hx)
  rw [weightOfBD_succ, ← mul_assoc, mul_div_cancel₀ _ hDx1]

/-- Tridiagonal `(N + 1) × (N + 1)` birth-death Hamiltonian (`\eqref{Hdef}`) via
`Matrix.symTridiagonal`. -/
abbrev birthDeathHam (N : ℕ) (B D : ℕ → ℝ) : OpMat N :=
  Matrix.symTridiagonal (k := N + 1) (fun x ↦ ((B x + D x : ℝ) : ℂ))
    (fun x ↦ ((-Real.sqrt (B x * D (x + 1)) : ℝ) : ℂ))

lemma birthDeathHam_def (N : ℕ) (B D : ℕ → ℝ) :
    birthDeathHam N B D = Matrix.symTridiagonal (k := N + 1) (fun x ↦ ((B x + D x : ℝ) : ℂ))
      (fun x ↦ ((-Real.sqrt (B x * D (x + 1)) : ℝ) : ℂ)) := by
  rfl

@[simp]
lemma birthDeathHam_apply (N : ℕ) (B D : ℕ → ℝ) (x y : Fin (N + 1)) :
    birthDeathHam N B D x y =
      if x = y then ((B x.val + D x.val : ℝ) : ℂ)
      else if x.val + 1 = y.val then ((-Real.sqrt (B x.val * D y.val) : ℝ) : ℂ)
      else if y.val + 1 = x.val then ((-Real.sqrt (B y.val * D x.val) : ℝ) : ℂ)
      else 0 := by
  by_cases hxy : x = y
  · subst hxy; simp [birthDeathHam, Matrix.symTridiagonal_apply_diag]
  · by_cases h1 : x.val + 1 = y.val
    · rw [birthDeathHam, Matrix.symTridiagonal_apply_superdiag _ _ h1, h1, Complex.star_def,
        Complex.conj_ofReal]
      simp only [hxy, ↓reduceIte]
    · by_cases h2 : y.val + 1 = x.val
      · rw [birthDeathHam, Matrix.symTridiagonal_apply_subdiag _ _ h2.symm, h2]
        simp only [hxy, h1, ↓reduceIte]
      · rw [birthDeathHam, Matrix.symTridiagonal_apply_of_off_tridiag _ _
          (by omega : x.val + 1 < y.val ∨ y.val + 1 < x.val)]
        simp only [hxy, h1, h2, ↓reduceIte]

/-- Hermiticity (real symmetry) of `birthDeathHam N B D` (`\eqref{Hdef}`). -/
theorem birthDeathHam_isHermitian (N : ℕ) (B D : ℕ → ℝ) :
    (birthDeathHam N B D).IsHermitian :=
  Matrix.isHermitian_symTridiagonal _ _ fun _ _ ↦ Complex.conj_ofReal _

/-- Upper-bidiagonal factor `A` with `H = Aᴴ A` for birth-death Hamiltonians. -/
def birthDeathLadder (N : ℕ) (B D : ℕ → ℝ) : OpMat N :=
  Matrix.of fun z y : Fin (N + 1) ↦
    if z = y then ((Real.sqrt (B z.val) : ℝ) : ℂ)
    else if z.val + 1 = y.val then ((-Real.sqrt (D y.val) : ℝ) : ℂ)
    else 0

lemma birthDeathLadder_def (N : ℕ) (B D : ℕ → ℝ) :
    birthDeathLadder N B D = Matrix.of fun z y : Fin (N + 1) ↦
      if z = y then ((Real.sqrt (B z.val) : ℝ) : ℂ)
      else if z.val + 1 = y.val then ((-Real.sqrt (D y.val) : ℝ) : ℂ)
      else 0 := by
  rfl

@[simp]
lemma birthDeathLadder_apply (N : ℕ) (B D : ℕ → ℝ) (z y : Fin (N + 1)) :
    birthDeathLadder N B D z y =
      if z = y then ((Real.sqrt (B z.val) : ℝ) : ℂ)
      else if z.val + 1 = y.val then ((-Real.sqrt (D y.val) : ℝ) : ℂ)
      else 0 := by
  rfl

/-- PSD factorization `birthDeathHam N B D = Aᴴ * A` under birth-death conditions. -/
theorem birthDeathHam_eq_conjTranspose_mul_ladder {N : ℕ} {B D : ℕ → ℝ}
    (hBD : IsBirthDeathRates N B D) :
    birthDeathHam N B D = (birthDeathLadder N B D)ᴴ * birthDeathLadder N B D := by
  ext x y
  rw [Matrix.mul_apply, birthDeathHam_apply]
  have hterm : ∀ z : Fin (N + 1),
      (birthDeathLadder N B D)ᴴ x z * birthDeathLadder N B D z y =
        (if z = x ∧ z = y then ((B x.val : ℝ) : ℂ) else 0) +
        (if z.val + 1 = x.val ∧ z.val + 1 = y.val then ((D x.val : ℝ) : ℂ) else 0) +
        (if z = x ∧ x.val + 1 = y.val then
          ((-Real.sqrt (B x.val * D y.val) : ℝ) : ℂ) else 0) +
        (if z = y ∧ y.val + 1 = x.val then
          ((-Real.sqrt (B y.val * D x.val) : ℝ) : ℂ) else 0) := by
    intro z
    simp only [Matrix.conjTranspose_apply, birthDeathLadder_apply, Complex.star_def]
    have hBx : 0 ≤ B x.val := hBD.B_nonneg (Nat.lt_succ_iff.mp x.isLt)
    have hDx : 0 ≤ D x.val := hBD.D_nonneg (Nat.lt_succ_iff.mp x.isLt)
    have hBy : 0 ≤ B y.val := hBD.B_nonneg (Nat.lt_succ_iff.mp y.isLt)
    by_cases hzx : z = x <;> by_cases hzy : z = y
    · subst hzx; subst hzy
      simp only [↓reduceIte, Complex.conj_ofReal, show ¬(z.val + 1 = z.val) by omega,
        and_false, and_self, add_zero]
      norm_cast
      exact Real.mul_self_sqrt hBx
    · have hxy : x ≠ y := by intro h; apply hzy; rw [hzx, h]
      have hxy_val : y.val ≠ x.val := Fin.val_ne_of_ne hxy.symm
      have hneq : ¬(z.val + 1 = x.val) := by subst hzx; omega
      by_cases hxy1 : x.val + 1 = y.val
      · have hzx1 : z.val + 1 = y.val := by subst hzx; exact hxy1
        have hyx1 : ¬(y.val + 1 = x.val) := by omega
        simp only [hzx, hxy, hxy_val, hxy1, hyx1, ↓reduceIte, Complex.conj_ofReal,
          and_self, false_and, and_false, zero_add, add_zero]
        norm_cast
        rw [mul_neg, ← Real.sqrt_mul hBx]
      · have hzx1 : ¬(z.val + 1 = y.val) := by subst hzx; exact hxy1
        simp [hzx, hxy, hxy1]
    · have hyx : y ≠ x := by intro h; apply hzx; rw [hzy, h]
      have hxy_val : x.val ≠ y.val := Fin.val_ne_of_ne hyx.symm
      have hneq : ¬(z.val + 1 = y.val) := by subst hzy; omega
      by_cases hyx1 : y.val + 1 = x.val
      · have hzy1 : z.val + 1 = x.val := by subst hzy; exact hyx1
        have hxy1 : ¬(x.val + 1 = y.val) := by omega
        simp only [hzy, hyx, hxy_val, hyx1, hxy1, ↓reduceIte, Complex.conj_ofReal,
          and_self, false_and, and_false, zero_add, add_zero]
        norm_cast
        rw [neg_mul, mul_comm (Real.sqrt (D x.val)) (Real.sqrt (B y.val)), ← Real.sqrt_mul hBy]
      · have hzy1 : ¬(z.val + 1 = x.val) := by subst hzy; exact hyx1
        simp [hzy, hyx, hyx1]
    · have hlt_x := x.isLt
      have hlt_y := y.isLt
      have hlt_z := z.isLt
      by_cases hzx1 : z.val + 1 = x.val <;> by_cases hzy1 : z.val + 1 = y.val
      · have hxy : x = y := Fin.ext (by omega)
        subst hxy
        simp only [hzx, ↓reduceIte, hzx1, and_self, show ¬(x.val + 1 = x.val) by omega,
          Complex.conj_ofReal, zero_add, add_zero]
        norm_cast
        rw [neg_mul_neg, Real.mul_self_sqrt hDx]
      · have hxy : x ≠ y := fun h ↦ hzy1 (h ▸ hzx1)
        have hxy_val : x.val ≠ y.val := Fin.val_ne_of_ne hxy
        simp [hzx, hzy, hzx1, hxy_val]
      · have hxy : x ≠ y := fun h ↦ hzx1 (h ▸ hzy1)
        have hyx_val : y.val ≠ x.val := Fin.val_ne_of_ne hxy.symm
        simp [hzx, hzy, hzy1, hyx_val]
      · simp [hzx, hzy, hzx1, hzy1]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ z : Fin (N + 1), if z = x ∧ z = y then ((B x.val : ℝ) : ℂ) else 0) =
      if x = y then ((B x.val : ℝ) : ℂ) else 0 := by
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [hzx]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hne : ¬(z = x ∧ z = y) := fun ⟨h1, h2⟩ ↦ hxy (h1.symm.trans h2)
      simp [hne]
  have h2 : (∑ z : Fin (N + 1), if z.val + 1 = x.val ∧ z.val + 1 = y.val then
      ((D x.val : ℝ) : ℂ) else 0) = if x = y then ((D x.val : ℝ) : ℂ) else 0 := by
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      by_cases hx0 : x.val = 0
      · simp [hx0, hBD.2.2.1]
      · rw [Finset.sum_eq_single ⟨x.val - 1, by omega⟩]
        · simp [show x.val - 1 + 1 = x.val by omega]
        · intro z _ hzx
          have hne : ¬(z.val + 1 = x.val) := by
            intro h; apply hzx; ext; dsimp; omega
          simp [hne]
        · intro hx; exact absurd (Finset.mem_univ _) hx
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hne : ¬(z.val + 1 = x.val ∧ z.val + 1 = y.val) := fun ⟨ha, hb⟩ ↦
        hxy (Fin.ext (by omega))
      simp [hne]
  have h3 : (∑ z : Fin (N + 1), if z = x ∧ x.val + 1 = y.val then
      ((-Real.sqrt (B x.val * D y.val) : ℝ) : ℂ) else 0) =
      if x.val + 1 = y.val then ((-Real.sqrt (B x.val * D y.val) : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx; simp [hzx]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have h4 : (∑ z : Fin (N + 1), if z = y ∧ y.val + 1 = x.val then
      ((-Real.sqrt (B y.val * D x.val) : ℝ) : ℂ) else 0) =
      if y.val + 1 = x.val then ((-Real.sqrt (B y.val * D x.val) : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [hzy]
    · intro hy; exact absurd (Finset.mem_univ _) hy
  rw [h1, h2, h3, h4]
  by_cases hxy : x = y
  · subst hxy
    simp [Complex.ofReal_add]
  · by_cases hxy1 : x.val + 1 = y.val
    · have hyx1 : ¬(y.val + 1 = x.val) := by omega
      simp [hxy, hxy1, hyx1]
    · by_cases hyx1 : y.val + 1 = x.val
      · simp [hxy, hxy1, hyx1]
      · simp [hxy, hxy1, hyx1]

/-- Nonnegativity of eigenvalues of `birthDeathHam N B D` (`\eqref{ndef1}`). -/
theorem birthDeathHam_eigenvalue_nonneg {N : ℕ} {B D : ℕ → ℝ} (hBD : IsBirthDeathRates N B D)
    {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) {E : ℝ}
    (heig : birthDeathHam N B D *ᵥ v = (E : ℂ) • v) : 0 ≤ E := by
  let A := birthDeathLadder N B D
  have hH : birthDeathHam N B D = Aᴴ * A := birthDeathHam_eq_conjTranspose_mul_ladder hBD
  let w : Fin (N + 1) → ℂ := A *ᵥ v
  have hnorm_v : 0 < ∑ x : Fin (N + 1), Complex.normSq (v x) := by
    by_contra hle
    have h0 : ∑ x : Fin (N + 1), Complex.normSq (v x) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)] at h0
    apply hv
    ext x
    exact Complex.normSq_eq_zero.mp (h0 x (Finset.mem_univ x))
  have hid : (E : ℂ) * (((∑ x : Fin (N + 1), Complex.normSq (v x)) : ℝ) : ℂ) =
      (((∑ x : Fin (N + 1), Complex.normSq (w x)) : ℝ) : ℂ) := by
    have h1 : star v ⬝ᵥ (birthDeathHam N B D *ᵥ v) =
        (E : ℂ) * (((∑ x : Fin (N + 1), Complex.normSq (v x)) : ℝ) : ℂ) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
    have h2 : star v ⬝ᵥ (birthDeathHam N B D *ᵥ v) =
        (((∑ x : Fin (N + 1), Complex.normSq (w x)) : ℝ) : ℂ) := by
      rw [hH, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, Complex.ofReal_sum]
      simp only [w, dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
    exact h1.symm.trans h2
  have hid_real : E * ∑ x : Fin (N + 1), Complex.normSq (v x) =
      ∑ x : Fin (N + 1), Complex.normSq (w x) := by
    exact_mod_cast hid
  have hw_nonneg : 0 ≤ ∑ x : Fin (N + 1), Complex.normSq (w x) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [← hid_real] at hw_nonneg
  exact nonneg_of_mul_nonneg_left hw_nonneg hnorm_v

/-- Unnormalized eigenvector candidate `√(w(x)) * f(x)` (`\eqref{ndef2}`). -/
def eigenvecOfWeight (N : ℕ) (w f : ℕ → ℝ) : Fin (N + 1) → ℂ :=
  fun x ↦ ((Real.sqrt (w x.val) * f x.val : ℝ) : ℂ)

lemma eigenvecOfWeight_def (N : ℕ) (w f : ℕ → ℝ) :
    eigenvecOfWeight N w f = fun x ↦ ((Real.sqrt (w x.val) * f x.val : ℝ) : ℂ) := by
  rfl

@[simp]
lemma eigenvecOfWeight_apply (N : ℕ) (w f : ℕ → ℝ) (x : Fin (N + 1)) :
    eigenvecOfWeight N w f x = ((Real.sqrt (w x.val) * f x.val : ℝ) : ℂ) := by
  rfl

/-- Bridge from `Hypergeometric.secondOrderDiffOp` on `ℤ → ℝ` to the birth-death difference
equation on `ℕ → ℝ` when `D 0 = 0`. -/
lemma secondOrderDiffOp_bridge {B D f : ℕ → ℝ} (hD0 : D 0 = 0) {E : ℝ} {x : ℕ}
    (hdiff : Hypergeometric.secondOrderDiffOp
      (fun z : ℤ ↦ if 0 ≤ z then B z.toNat else 0)
      (fun z : ℤ ↦ if 0 ≤ z then D z.toNat else 0)
      (fun z : ℤ ↦ if 0 ≤ z then f z.toNat else 0) (x : ℤ) =
      -E * f x) :
    B x * (f x - f (x + 1)) + D x * (f x - f (x - 1)) = E * f x := by
  rw [Hypergeometric.secondOrderDiffOp_apply] at hdiff
  have hx0 : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
  have hx1 : (0 : ℤ) ≤ (x : ℤ) + 1 := by omega
  have hto1 : ((x : ℤ) + 1).toNat = x + 1 := by omega
  simp only [hx0, hx1, ↓reduceIte, Int.toNat_natCast, hto1] at hdiff
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · simp only [Nat.cast_zero, hD0, zero_mul, add_zero, Nat.zero_sub] at hdiff ⊢
    linarith
  · have hxm : (0 : ℤ) ≤ (x : ℤ) - 1 := by omega
    have htom : ((x : ℤ) - 1).toNat = x - 1 := by omega
    simp only [hxm, ↓reduceIte, htom] at hdiff
    linarith

/-- Difference-operator eigenvector criterion: if `D(x+1) w(x+1) = B(x) w(x)` and `f` satisfies
the birth-death difference equation, then `eigenvecOfWeight N w f` is an eigenvector of
`birthDeathHam N B D`. -/
theorem birthDeathHam_mulVec_eigenvecOfWeight {N : ℕ} {B D w f : ℕ → ℝ} {E : ℝ}
    (hBD : IsBirthDeathRates N B D)
    (hw_step : ∀ x, x < N → D (x + 1) * w (x + 1) = B x * w x)
    (hdiff : ∀ x, x ≤ N →
      B x * (f x - f (x + 1)) + D x * (f x - f (x - 1)) = E * f x) :
    birthDeathHam N B D *ᵥ eigenvecOfWeight N w f = (E : ℂ) • eigenvecOfWeight N w f := by
  ext x
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, eigenvecOfWeight_apply]
  have hxN : x.val ≤ N := Nat.lt_succ_iff.mp x.isLt
  have hterm : ∀ y : Fin (N + 1),
      birthDeathHam N B D x y * eigenvecOfWeight N w f y =
        (if y = x then (((B x.val + D x.val) * Real.sqrt (w x.val) * f x.val : ℝ) : ℂ) else 0) +
        (if x.val + 1 = y.val then
          ((-B x.val * Real.sqrt (w x.val) * f (x.val + 1) : ℝ) : ℂ) else 0) +
        (if y.val + 1 = x.val then
          ((-D x.val * Real.sqrt (w x.val) * f (x.val - 1) : ℝ) : ℂ) else 0) := by
    intro y
    simp only [birthDeathHam_apply, eigenvecOfWeight_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, show ¬(x.val + 1 = x.val) by omega, add_zero]
      norm_cast
      ring
    · have hyx : y ≠ x := Ne.symm hxy
      by_cases h1 : x.val + 1 = y.val
      · have h2 : ¬(y.val + 1 = x.val) := by omega
        simp only [hxy, hyx, h1, h2, ↓reduceIte, zero_add, add_zero]
        norm_cast
        have hBx : 0 ≤ B x.val := hBD.B_nonneg hxN
        have hstep := hw_step x.val (by have := y.isLt; omega)
        have hsq : Real.sqrt (B x.val * D y.val) * Real.sqrt (w y.val) =
            B x.val * Real.sqrt (w x.val) := by
          have hyN : y.val ≤ N := Nat.lt_succ_iff.mp y.isLt
          rw [← Real.sqrt_mul (mul_nonneg hBx (hBD.D_nonneg hyN)), mul_assoc, ← h1, hstep,
            ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _) (w x.val), Real.sqrt_sq hBx]
        rw [← h1] at hsq ⊢
        linear_combination (-f (x.val + 1)) * hsq
      · by_cases h2 : y.val + 1 = x.val
        · simp only [hxy, hyx, h1, h2, ↓reduceIte, zero_add, add_zero]
          norm_cast
          have hDx : 0 ≤ D x.val := hBD.D_nonneg hxN
          have hBy : 0 ≤ B y.val := hBD.B_nonneg (Nat.lt_succ_iff.mp y.isLt)
          have hstep := hw_step y.val (by omega)
          have hsq : Real.sqrt (B y.val * D x.val) * Real.sqrt (w y.val) =
              D x.val * Real.sqrt (w x.val) := by
            rw [← Real.sqrt_mul (mul_nonneg hBy hDx), mul_right_comm, ← h2, ← hstep,
              mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _) (w (y.val + 1)), h2,
              Real.sqrt_sq hDx]
          have hsub : y.val = x.val - 1 := by omega
          rw [hsub] at hsq ⊢
          linear_combination (-f (x.val - 1)) * hsq
        · simp [hxy, hyx, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : (∑ y : Fin (N + 1),
      if y = x then (((B x.val + D x.val) * Real.sqrt (w x.val) * f x.val : ℝ) : ℂ) else 0) =
      (((B x.val + D x.val) * Real.sqrt (w x.val) * f x.val : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have s2 : (∑ y : Fin (N + 1),
      if x.val + 1 = y.val then ((-B x.val * Real.sqrt (w x.val) * f (x.val + 1) : ℝ) : ℂ)
      else 0) = ((-B x.val * Real.sqrt (w x.val) * f (x.val + 1) : ℝ) : ℂ) := by
    by_cases hxlt : x.val < N
    · rw [Finset.sum_eq_single ⟨x.val + 1, by omega⟩]
      · simp
      · intro y _ hy
        have hne : ¬(x.val + 1 = y.val) := fun h ↦ hy (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hx_eq : x.val = N := by omega
      have h0 : ∑ y : Fin (N + 1),
          (if x.val + 1 = y.val then
            ((-B x.val * Real.sqrt (w x.val) * f (x.val + 1) : ℝ) : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : ¬(x.val + 1 = y.val) := by have := y.isLt; omega
        simp [hne]
      rw [h0, hx_eq, hBD.2.2.2]
      simp
  have s3 : (∑ y : Fin (N + 1),
      if y.val + 1 = x.val then ((-D x.val * Real.sqrt (w x.val) * f (x.val - 1) : ℝ) : ℂ)
      else 0) = ((-D x.val * Real.sqrt (w x.val) * f (x.val - 1) : ℝ) : ℂ) := by
    by_cases hx0 : 0 < x.val
    · rw [Finset.sum_eq_single ⟨x.val - 1, by omega⟩]
      · simp [show x.val - 1 + 1 = x.val by omega]
      · intro y _ hy
        have hne : ¬(y.val + 1 = x.val) := fun h ↦ hy (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hx_eq : x.val = 0 := by omega
      have h0 : ∑ y : Fin (N + 1),
          (if y.val + 1 = x.val then
            ((-D x.val * Real.sqrt (w x.val) * f (x.val - 1) : ℝ) : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : ¬(y.val + 1 = x.val) := by omega
        simp [hne]
      rw [h0, hx_eq, hBD.2.2.1]
      simp
  rw [s1, s2, s3]
  norm_cast
  have hd := hdiff x.val hxN
  calc (B x.val + D x.val) * Real.sqrt (w x.val) * f x.val +
        -B x.val * Real.sqrt (w x.val) * f (x.val + 1) +
        -D x.val * Real.sqrt (w x.val) * f (x.val - 1)
      = Real.sqrt (w x.val) * (B x.val * (f x.val - f (x.val + 1)) +
          D x.val * (f x.val - f (x.val - 1))) := by ring
    _ = Real.sqrt (w x.val) * (E * f x.val) := by rw [hd]
    _ = E * (Real.sqrt (w x.val) * f x.val) := by ring

/-- Given `N + 1` distinct eigenvalues `E(n)` and difference-operator eigenfunctions `f n` with
`f n 0 ≠ 0`, builds the normalized eigenbasis matrix `U` (`Uᴴ U = 1`, `U Uᴴ = 1`), normalization
constants `d n > 0`, and spectral diagonalization `H = U * diag(E) * Uᴴ` (`\eqref{ndef1}`,
`\eqref{ndef2}`). -/
theorem orthonormal_eigenbasis_of_diffOp {N : ℕ} {B D w : ℕ → ℝ} (hBD : IsBirthDeathRates N B D)
    (hw_pos : ∀ x, x ≤ N → 0 < w x)
    (hw_step : ∀ x, x < N → D (x + 1) * w (x + 1) = B x * w x)
    {E : ℕ → ℝ} (hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n → E m ≠ E n)
    {f : ℕ → ℕ → ℝ} (hf0 : ∀ n, n ≤ N → f n 0 ≠ 0)
    (hdiff : ∀ n x, n ≤ N → x ≤ N →
      B x * (f n x - f n (x + 1)) + D x * (f n x - f n (x - 1)) = E n * f n x) :
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      (∀ (x n : Fin (N + 1)),
        U x n = ((Real.sqrt (w x.val) * f n.val x.val * d n.val : ℝ) : ℂ)) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      birthDeathHam N B D = U * Matrix.diagonal (fun n : Fin (N + 1) ↦ (E n.val : ℂ)) * Uᴴ ∧
      (∀ n, n ≤ N → 0 ≤ E n) := by
  let H := birthDeathHam N B D
  have hH : H.IsHermitian := birthDeathHam_isHermitian N B D
  let v : ℕ → Fin (N + 1) → ℂ := fun n ↦ eigenvecOfWeight N w (f n)
  have hv_eig : ∀ n ≤ N, H *ᵥ v n = (E n : ℂ) • v n := fun n hn ↦
    birthDeathHam_mulVec_eigenvecOfWeight hBD hw_step (fun x hx ↦ hdiff n x hn hx)
  have hv_ne : ∀ n ≤ N, v n ≠ 0 := by
    intro n hn h0
    have h0' := congr_fun h0 0
    simp only [v, eigenvecOfWeight_apply, Fin.val_zero, Pi.zero_apply, Complex.ofReal_eq_zero,
      mul_eq_zero] at h0'
    rcases h0' with hsq | hf
    · exact absurd (Real.sqrt_eq_zero'.mp hsq) (not_le_of_gt (hw_pos 0 (Nat.zero_le N)))
    · exact hf0 n hn hf
  let nrm : ℕ → ℝ := fun n ↦ Real.sqrt (∑ x : Fin (N + 1), Complex.normSq (v n x))
  have hnrm_pos : ∀ n ≤ N, 0 < nrm n := by
    intro n hn
    refine Real.sqrt_pos.mpr ?_
    by_contra hle
    have h0 : ∑ x : Fin (N + 1), Complex.normSq (v n x) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)] at h0
    apply hv_ne n hn
    ext x
    exact Complex.normSq_eq_zero.mp (h0 x (Finset.mem_univ x))
  let d : ℕ → ℝ := fun n ↦ (nrm n)⁻¹
  have hd_pos : ∀ n ≤ N, 0 < d n := fun n hn ↦ inv_pos.mpr (hnrm_pos n hn)
  let U : OpMat N := Matrix.of fun x n : Fin (N + 1) ↦ (d n.val : ℂ) * v n.val x
  have hU_apply : ∀ (x n : Fin (N + 1)),
      U x n = ((Real.sqrt (w x.val) * f n.val x.val * d n.val : ℝ) : ℂ) := by
    intro x n
    simp only [U, Matrix.of_apply, v, eigenvecOfWeight_apply]
    push_cast
    ring
  have horth : Uᴴ * U = 1 := by
    ext m n
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hmN : m.val ≤ N := Nat.lt_succ_iff.mp m.isLt
    have hnN : n.val ≤ N := Nat.lt_succ_iff.mp n.isLt
    have hsum : (∑ x : Fin (N + 1), (Uᴴ m x * U x n)) =
        ((d m.val * d n.val : ℝ) : ℂ) * (star (v m.val) ⬝ᵥ v n.val) := by
      simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, dotProduct, Pi.star_apply,
        Complex.star_def, map_mul, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      push_cast
      ring
    rw [hsum]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hdot : star (v m.val) ⬝ᵥ v m.val =
          ((∑ x : Fin (N + 1), Complex.normSq (v m.val x) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      rw [hdot]
      norm_cast
      have hsq : ∑ x : Fin (N + 1), Complex.normSq (v m.val x) = nrm m.val ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)]
      have hne : nrm m.val ≠ 0 := ne_of_gt (hnrm_pos m.val hmN)
      rw [hsq]
      dsimp only [d]
      field_simp [hne]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)]
      have hdot : star (v m.val) ⬝ᵥ v n.val = 0 := by
        have hleft : star (v m.val) ⬝ᵥ (H *ᵥ v n.val) =
            (E n.val : ℂ) * (star (v m.val) ⬝ᵥ v n.val) := by
          rw [hv_eig n.val hnN, dotProduct_smul, smul_eq_mul]
        have hright : star (v m.val) ⬝ᵥ (H *ᵥ v n.val) =
            (E m.val : ℂ) * (star (v m.val) ⬝ᵥ v n.val) := by
          rw [Matrix.dotProduct_mulVec]
          have hvec : star (v m.val) ᵥ* H = (E m.val : ℂ) • star (v m.val) := by
            have h1 := congr_arg star (hv_eig m.val hmN)
            ext j
            have hconj : star (H *ᵥ v m.val) = star (v m.val) ᵥ* H := by
              ext i
              simp only [Pi.star_apply, Matrix.vecMul, dotProduct, Matrix.mulVec,
                star_sum, star_mul']
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hij : star (H i k) = H k i := congr_fun (congr_fun hH.eq k) i
              rw [mul_comm, hij]
            have hh := congr_fun hconj j
            have he := congr_fun h1 j
            simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
              Complex.star_def, Complex.conj_ofReal] at he
            rw [← hh]
            exact he
          rw [hvec, smul_dotProduct, smul_eq_mul]
        have hdiffE : ((E n.val - E m.val : ℝ) : ℂ) * (star (v m.val) ⬝ᵥ v n.val) = 0 := by
          rw [Complex.ofReal_sub, sub_mul, ← hleft, ← hright, sub_self]
        have hEne : ((E n.val - E m.val : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]
          exact sub_ne_zero.mpr (hE_inj n.val m.val hnN hmN (Fin.val_ne_of_ne (Ne.symm hmn)))
        exact (mul_eq_zero.mp hdiffE).resolve_left hEne
      rw [hdot, mul_zero]
  have hU_right : U * Uᴴ = 1 :=
    mul_eq_one_comm.mp horth
  have hHU : H = U * Matrix.diagonal (fun n : Fin (N + 1) ↦ (E n.val : ℂ)) * Uᴴ := by
    have hHU0 : H * U = U * Matrix.diagonal (fun n : Fin (N + 1) ↦ (E n.val : ℂ)) := by
      ext x n
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have hcol : (H *ᵥ fun i ↦ U i n) x = ((U x n) * (E n.val : ℂ)) := by
        have h1 : (fun i ↦ U i n) = (d n.val : ℂ) • v n.val := by
          ext i; simp [U, Pi.smul_apply, smul_eq_mul]
        rw [h1, Matrix.mulVec_smul, hv_eig n.val (Nat.lt_succ_iff.mp n.isLt), smul_smul,
          Pi.smul_apply, smul_eq_mul]
        dsimp only [U, Matrix.of_apply]
        ring
      simpa [Matrix.mulVec, dotProduct] using hcol
    calc H = H * 1 := (Matrix.mul_one H).symm
      _ = H * (U * Uᴴ) := by rw [hU_right]
      _ = (H * U) * Uᴴ := (Matrix.mul_assoc H U Uᴴ).symm
      _ = U * Matrix.diagonal (fun n : Fin (N + 1) ↦ (E n.val : ℂ)) * Uᴴ := by rw [hHU0]
  have hEnonneg : ∀ n, n ≤ N → 0 ≤ E n := fun n hn ↦
    birthDeathHam_eigenvalue_nonneg hBD (hv_ne n hn) (hv_eig n hn)
  exact ⟨U, d, hd_pos, hU_apply, horth, hU_right, hHU, hEnonneg⟩

end BirthDeath

end

end Papers.arxiv_2403_06391
