module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-juan Tian, Abdselam Silem, "Cauchy
   matrix approach to novel extended semi-discrete KP-type systems", arXiv:2406.18101 (v1),
   https://arxiv.org/abs/2406.18101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2406_18101.CauchyKernel
public import Papers.arxiv_2406_18101.PlaneWaveSolutions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jordan-Block Generalized Eigenvector Solutions and Dispersion Relations (Section 3, Case 2)

Formalization of the Case 2 Jordan-block vector constructions and dispersion relations from
Section 3 (Eq. (3.4)) of `arXiv:2406.18101v1`:

1. **Jordan generalized eigenvector columns and rows**: `jordanVecR`
   (`r_i = \partial_{k_1}^i \rho_1 / i!`), `jordanVecS`
   (`s_j = \partial_{l_1}^{N - 1 - j} \sigma_1 / (N - 1 - j)!`), and their unextended (`CInt = 0`)
   specializations `jordanVecRBase` and `jordanVecSBase`.
2. **Discrete lattice shifts and continuous `x`-derivatives**: `shiftN_jordanVecR`,
   `shiftM_jordanVecR`, `shiftN_jordanVecS`, `vecMul_shiftN_jordanVecS`, `shiftM_jordanVecS`,
   `vecMul_shiftM_jordanVecS`, `hasDerivAt_jordanVecR`, and `hasDerivAt_jordanVecS`.
3. **Complete Case 2 dispersion verification**: `jordan_dispersion_ext1` (with scalar block
   `C(x) = c_1(x) I_N`) and `jordan_dispersion_base` (unextended `CInt = 0`).

## Main declarations

* `jordanVecR`, `jordanVecRBase`, `jordanVecS`, `jordanVecSBase`: Jordan-block vectors.
* `shiftN_jordanVecR`, `shiftM_jordanVecR`, `shiftN_jordanVecS`, `vecMul_shiftN_jordanVecS`,
  `shiftM_jordanVecS`, `vecMul_shiftM_jordanVecS`: discrete `(n, m)`-shift laws.
* `hasDerivAt_jordanVecR`, `hasDerivAt_jordanVecS`: continuous `x`-derivative laws.
* `jordan_dispersion_ext1`, `jordan_dispersion_base`: full Case 2 dispersion verification.

## Source correspondence

Corresponds to Section 3, Case 2 (Eq. (3.4)) of `arXiv:2406.18101v1`.
-/

public section

namespace Papers.arxiv_2406_18101

open Matrix

section JordanVectors

/-- Generalized eigenvector column vector for a Jordan block `J^{[N]}(k_1)`:
`r_i = \partial_{k_1}^i \rho_1 / i!`. -/
@[expose]
noncomputable def jordanVecR (N : ℕ) (p q k₁ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (i : Fin N) : ℂ :=
  iteratedDeriv (i : ℕ) (fun k ↦ pwfRhoExt p q k eta0 CInt n m x) k₁ /
    ((i : ℕ).factorial : ℂ)

/-- Definitional expansion of `jordanVecR`. -/
theorem jordanVecR_def (N : ℕ) (p q k₁ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (i : Fin N) :
    jordanVecR N p q k₁ eta0 CInt n m x i =
      iteratedDeriv (i : ℕ) (fun k ↦ pwfRhoExt p q k eta0 CInt n m x) k₁ /
        ((i : ℕ).factorial : ℂ) := rfl

/-- Evaluation formula for `jordanVecR`. -/
@[simp, grind =]
theorem jordanVecR_apply (N : ℕ) (p q k₁ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (i : Fin N) :
    jordanVecR N p q k₁ eta0 CInt n m x i =
      iteratedDeriv (i : ℕ) (fun k ↦ pwfRhoExt p q k eta0 CInt n m x) k₁ /
        ((i : ℕ).factorial : ℂ) := rfl

/-- Unextended (`CInt = 0`) specialization of `jordanVecR`. -/
@[expose]
noncomputable def jordanVecRBase (N : ℕ) (p q k₁ eta0 : ℂ) (n m : ℤ) (x : ℝ)
    (i : Fin N) : ℂ :=
  jordanVecR N p q k₁ eta0 0 n m x i

/-- Definitional expansion of `jordanVecRBase`. -/
theorem jordanVecRBase_def (N : ℕ) (p q k₁ eta0 : ℂ) (n m : ℤ) (x : ℝ) (i : Fin N) :
    jordanVecRBase N p q k₁ eta0 n m x i = jordanVecR N p q k₁ eta0 0 n m x i := rfl

/-- Evaluation formula for `jordanVecRBase`. -/
@[simp, grind =]
theorem jordanVecRBase_apply (N : ℕ) (p q k₁ eta0 : ℂ) (n m : ℤ) (x : ℝ) (i : Fin N) :
    jordanVecRBase N p q k₁ eta0 n m x i = jordanVecR N p q k₁ eta0 0 n m x i := rfl

/-- Generalized eigenvector row vector for a Jordan block `J^{[N]}(l_1)`:
`s_j = \partial_{l_1}^{N - 1 - j} \sigma_1 / (N - 1 - j)!`. -/
@[expose]
noncomputable def jordanVecS (N : ℕ) (p q l₁ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (j : Fin N) : ℂ :=
  iteratedDeriv (N - 1 - (j : ℕ)) (fun l ↦ pwfSigmaExt p q l zeta0 CInt n m x) l₁ /
    ((N - 1 - (j : ℕ)).factorial : ℂ)

/-- Definitional expansion of `jordanVecS`. -/
theorem jordanVecS_def (N : ℕ) (p q l₁ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (j : Fin N) :
    jordanVecS N p q l₁ zeta0 CInt n m x j =
      iteratedDeriv (N - 1 - (j : ℕ)) (fun l ↦ pwfSigmaExt p q l zeta0 CInt n m x) l₁ /
        ((N - 1 - (j : ℕ)).factorial : ℂ) := rfl

/-- Evaluation formula for `jordanVecS`. -/
@[simp, grind =]
theorem jordanVecS_apply (N : ℕ) (p q l₁ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (j : Fin N) :
    jordanVecS N p q l₁ zeta0 CInt n m x j =
      iteratedDeriv (N - 1 - (j : ℕ)) (fun l ↦ pwfSigmaExt p q l zeta0 CInt n m x) l₁ /
        ((N - 1 - (j : ℕ)).factorial : ℂ) := rfl

/-- Unextended (`CInt = 0`) specialization of `jordanVecS`. -/
@[expose]
noncomputable def jordanVecSBase (N : ℕ) (p q l₁ zeta0 : ℂ) (n m : ℤ) (x : ℝ)
    (j : Fin N) : ℂ :=
  jordanVecS N p q l₁ zeta0 0 n m x j

/-- Definitional expansion of `jordanVecSBase`. -/
theorem jordanVecSBase_def (N : ℕ) (p q l₁ zeta0 : ℂ) (n m : ℤ) (x : ℝ) (j : Fin N) :
    jordanVecSBase N p q l₁ zeta0 n m x j = jordanVecS N p q l₁ zeta0 0 n m x j := rfl

/-- Evaluation formula for `jordanVecSBase`. -/
@[simp, grind =]
theorem jordanVecSBase_apply (N : ℕ) (p q l₁ zeta0 : ℂ) (n m : ℤ) (x : ℝ) (j : Fin N) :
    jordanVecSBase N p q l₁ zeta0 n m x j = jordanVecS N p q l₁ zeta0 0 n m x j := rfl

private theorem contDiffAt_affine_zpow {a b k₀ : ℂ} {n : ℤ}
    (h : 0 ≤ n ∨ a + b * k₀ ≠ 0) :
    ContDiffAt ℂ ⊤ (fun k : ℂ ↦ (a + b * k) ^ n) k₀ := by
  have hlin : ContDiffAt ℂ ⊤ (fun k : ℂ ↦ a + b * k) k₀ :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  rcases h with hn | hnz
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hn; simpa [zpow_natCast] using hlin.pow d
  · rcases Int.eq_nat_or_neg n with ⟨d, rfl | rfl⟩
    · simpa [zpow_natCast] using hlin.pow d
    · simp_rw [_root_.zpow_neg, zpow_natCast]; exact (hlin.pow d).inv (pow_ne_zero d hnz)

private theorem contDiffAt_pwfRho_kernel {p q k₁ eta0 : ℂ} {n m : ℤ}
    (hp : 0 ≤ n ∨ p + k₁ ≠ 0) (hq : 0 ≤ m ∨ q + k₁ ≠ 0) :
    ContDiffAt ℂ ⊤ (fun k : ℂ ↦ (p + k) ^ n * (q + k) ^ m * Complex.exp eta0) k₁ := by
  have h1 := contDiffAt_affine_zpow (a := p) (b := 1) (k₀ := k₁) (by simpa using hp)
  have h2 := contDiffAt_affine_zpow (a := q) (b := 1) (k₀ := k₁) (by simpa using hq)
  simpa using (h1.mul h2).mul contDiffAt_const

private theorem contDiffAt_pwfSigma_kernel {p q l₁ zeta0 : ℂ} {n m : ℤ}
    (hp : n ≤ 0 ∨ p - l₁ ≠ 0) (hq : m ≤ 0 ∨ q - l₁ ≠ 0) :
    ContDiffAt ℂ ⊤ (fun l : ℂ ↦ (p - l) ^ (-n) * (q - l) ^ (-m) * Complex.exp zeta0) l₁ := by
  have hp' : 0 ≤ -n ∨ p + (-1 : ℂ) * l₁ ≠ 0 := by
    rcases hp with hn | hnz
    · exact Or.inl (by omega)
    · exact Or.inr (by simpa [sub_eq_add_neg] using hnz)
  have hq' : 0 ≤ -m ∨ q + (-1 : ℂ) * l₁ ≠ 0 := by
    rcases hq with hm | hnz
    · exact Or.inl (by omega)
    · exact Or.inr (by simpa [sub_eq_add_neg] using hnz)
  have h1 := contDiffAt_affine_zpow (a := p) (b := -1) (k₀ := l₁) hp'
  have h2 := contDiffAt_affine_zpow (a := q) (b := -1) (k₀ := l₁) hq'
  simpa [sub_eq_add_neg] using (h1.mul h2).mul contDiffAt_const

private theorem contDiffAt_pwfRhoExt {p q k₁ eta0 : ℂ} (CInt : ℝ → ℂ) {n m : ℤ} (x : ℝ)
    (hp : 0 ≤ n ∨ p + k₁ ≠ 0) (hq : 0 ≤ m ∨ q + k₁ ≠ 0) :
    ContDiffAt ℂ ⊤ (fun k : ℂ ↦ pwfRhoExt p q k eta0 CInt n m x) k₁ := by
  refine ((contDiffAt_pwfRho_kernel (eta0 := CInt x + eta0) hp hq).mul
    ((Complex.contDiff_exp (𝕜 := ℂ)).comp
      (contDiff_id.mul (contDiff_const (c := (x : ℂ))))).contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [pwfRhoExt_apply, Complex.exp_add, Function.comp_apply, id_eq]; ring

private theorem contDiffAt_pwfSigmaExt {p q l₁ zeta0 : ℂ} (CInt : ℝ → ℂ) {n m : ℤ} (x : ℝ)
    (hp : n ≤ 0 ∨ p - l₁ ≠ 0) (hq : m ≤ 0 ∨ q - l₁ ≠ 0) :
    ContDiffAt ℂ ⊤ (fun l : ℂ ↦ pwfSigmaExt p q l zeta0 CInt n m x) l₁ := by
  refine ((contDiffAt_pwfSigma_kernel (zeta0 := CInt x + zeta0) hp hq).mul
    ((Complex.contDiff_exp (𝕜 := ℂ)).comp
      (contDiff_id.mul (contDiff_const (c := (x : ℂ))))).contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun l ↦ ?_)
  simp only [pwfSigmaExt_apply, Complex.exp_add, Function.comp_apply, id_eq]; ring

private theorem iteratedDeriv_affine_mul {f : ℂ → ℂ} {a b k₀ : ℂ} {d : ℕ}
    (hf : ContDiffAt ℂ d f k₀) :
    iteratedDeriv d (fun k ↦ (a + b * k) * f k) k₀ =
      (a + b * k₀) * iteratedDeriv d f k₀ +
        if d = 0 then 0 else (d : ℂ) * b * iteratedDeriv (d - 1) f k₀ := by
  cases d with
  | zero => simp
  | succ d' =>
    have haff : ContDiffAt ℂ ((d' + 1 : ℕ) : WithTop ℕ∞) (fun k : ℂ ↦ a + b * k) k₀ :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).of_le le_top
    have hd : deriv (fun k : ℂ ↦ a + b * k) = fun _ ↦ b :=
      funext fun k ↦ (by simpa using ((hasDerivAt_id k).const_mul b).const_add a :
        HasDerivAt (fun z : ℂ ↦ a + b * z) b k).deriv
    change iteratedDeriv (d' + 1) ((fun k ↦ a + b * k) * f) k₀ = _
    rw [iteratedDeriv_mul haff hf, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
    rw [Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range d', (Nat.choose (d' + 1) (x + 2) : ℂ) *
        iteratedDeriv (x + 2) (fun k : ℂ ↦ a + b * k) k₀ *
        iteratedDeriv (d' + 1 - (x + 2)) f k₀ = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [iteratedDeriv_succ', hd, iteratedDeriv_const,
          ite_eq_right (Nat.succ_ne_zero x), mul_zero, zero_mul]
    rw [hrest, zero_add, iteratedDeriv_one, hd, Nat.choose_one_right,
      ite_eq_right (Nat.succ_ne_zero d'), Nat.add_sub_cancel]
    ring

private theorem jordanVecR_shift_aux (N : ℕ) (a k₁ : ℂ) (F f : ℂ → ℂ)
    (hev : F =ᶠ[nhds k₁] fun k ↦ (a + 1 * k) * f k) (hf : ContDiffAt ℂ ⊤ f k₁) :
    (fun i : Fin N ↦ iteratedDeriv (i : ℕ) F k₁ / ((i : ℕ).factorial : ℂ)) =
      (a • 1 + jordanBlock N k₁) *ᵥ
        (fun i : Fin N ↦ iteratedDeriv (i : ℕ) f k₁ / ((i : ℕ).factorial : ℂ)) := by
  ext i
  rw [hev.iteratedDeriv_eq, iteratedDeriv_affine_mul (hf.of_le le_top), one_mul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, sum_jordanBlock_mul]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hpos
  · have h0 : ¬(0 < (i : ℕ)) := by omega
    rw [ite_eq_left hi0, dite_eq_right h0]; ring
  · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    have hsub : (⟨(i : ℕ) - 1, by omega⟩ : Fin N) = ⟨i', by omega⟩ :=
      Fin.ext (by simp [hi'])
    rw [ite_eq_right (by omega), dite_eq_left hpos, hsub, hi', Nat.succ_sub_one i',
      Nat.factorial_succ, Nat.cast_mul]
    have hne : ((i' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i')
    field_simp; ring

private theorem jordanVecS_shift_aux (N : ℕ) (a l₁ : ℂ) (F g : ℂ → ℂ)
    (hev : F =ᶠ[nhds l₁] fun l ↦ (a + (-1) * l) * g l) (hg : ContDiffAt ℂ ⊤ g l₁) :
    (a • 1 - (jordanBlock N l₁)ᵀ) *ᵥ
        (fun j : Fin N ↦
          iteratedDeriv (N - 1 - (j : ℕ)) g l₁ / ((N - 1 - (j : ℕ)).factorial : ℂ)) =
      (fun j : Fin N ↦
        iteratedDeriv (N - 1 - (j : ℕ)) F l₁ / ((N - 1 - (j : ℕ)).factorial : ℂ)) := by
  ext j
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, sum_jordanBlock_transpose_mul, hev.iteratedDeriv_eq,
    iteratedDeriv_affine_mul (hg.of_le le_top)]
  by_cases hj : (j : ℕ) + 1 < N
  · rw [dite_eq_left hj]
    have hd : N - 1 - (j : ℕ) ≠ 0 := by omega
    rw [ite_eq_right hd, show N - 1 - (j : ℕ) - 1 = N - 1 - ((j : ℕ) + 1) by omega]
    have heq : N - 1 - (j : ℕ) = (N - 1 - ((j : ℕ) + 1)) + 1 := by omega
    have hfac : ((N - 1 - (j : ℕ)).factorial : ℂ) =
        ((N - 1 - (j : ℕ) : ℕ) : ℂ) * ((N - 1 - ((j : ℕ) + 1)).factorial : ℂ) := by
      rw [heq, Nat.factorial_succ, Nat.cast_mul, ← heq]
    have hne : ((N - 1 - (j : ℕ) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [hfac]; field_simp; ring
  · rw [dite_eq_right hj, ite_eq_left (by omega)]; ring

/-- Forward `n`-shift of `jordanVecR`:
`\widetilde{\mathbf{r}} = (p\mathbf{I} + \mathbf{J}^{[N]}(k_1)) \mathbf{r}`. -/
theorem shiftN_jordanVecR (N : ℕ) (p q k₁ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (hp : p + k₁ ≠ 0) (hq : 0 ≤ m ∨ q + k₁ ≠ 0) :
    shiftN (fun n m ↦ jordanVecR N p q k₁ eta0 CInt n m x) n m =
      (p • 1 + jordanBlock N k₁) *ᵥ jordanVecR N p q k₁ eta0 CInt n m x := by
  have hev : (fun k ↦ pwfRhoExt p q k eta0 CInt (n + 1) m x) =ᶠ[nhds k₁]
      fun k ↦ (p + 1 * k) * pwfRhoExt p q k eta0 CInt n m x := by
    filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds hp] with k hk
    change p + k ≠ 0 at hk
    simp only [pwfRhoExt_apply]; rw [show 1 * k = k from one_mul k, zpow_add_one₀ hk]; ring
  rw [shiftN_apply]
  change (fun i : Fin N ↦ iteratedDeriv (i : ℕ)
      (fun k ↦ pwfRhoExt p q k eta0 CInt (n + 1) m x) k₁ / ((i : ℕ).factorial : ℂ)) =
    (p • 1 + jordanBlock N k₁) *ᵥ
      (fun i : Fin N ↦ iteratedDeriv (i : ℕ)
        (fun k ↦ pwfRhoExt p q k eta0 CInt n m x) k₁ / ((i : ℕ).factorial : ℂ))
  exact jordanVecR_shift_aux N p k₁ _ _ hev (contDiffAt_pwfRhoExt CInt x (Or.inr hp) hq)

/-- Forward `m`-shift of `jordanVecR`:
`\widehat{\mathbf{r}} = (q\mathbf{I} + \mathbf{J}^{[N]}(k_1)) \mathbf{r}`. -/
theorem shiftM_jordanVecR (N : ℕ) (p q k₁ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (hp : 0 ≤ n ∨ p + k₁ ≠ 0) (hq : q + k₁ ≠ 0) :
    shiftM (fun n m ↦ jordanVecR N p q k₁ eta0 CInt n m x) n m =
      (q • 1 + jordanBlock N k₁) *ᵥ jordanVecR N p q k₁ eta0 CInt n m x := by
  have hev : (fun k ↦ pwfRhoExt p q k eta0 CInt n (m + 1) x) =ᶠ[nhds k₁]
      fun k ↦ (q + 1 * k) * pwfRhoExt p q k eta0 CInt n m x := by
    filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds hq] with k hk
    change q + k ≠ 0 at hk
    simp only [pwfRhoExt_apply]; rw [show 1 * k = k from one_mul k, zpow_add_one₀ hk]; ring
  rw [shiftM_apply]
  change (fun i : Fin N ↦ iteratedDeriv (i : ℕ)
      (fun k ↦ pwfRhoExt p q k eta0 CInt n (m + 1) x) k₁ / ((i : ℕ).factorial : ℂ)) =
    (q • 1 + jordanBlock N k₁) *ᵥ
      (fun i : Fin N ↦ iteratedDeriv (i : ℕ)
        (fun k ↦ pwfRhoExt p q k eta0 CInt n m x) k₁ / ((i : ℕ).factorial : ℂ))
  exact jordanVecR_shift_aux N q k₁ _ _ hev (contDiffAt_pwfRhoExt CInt x hp (Or.inr hq))

/-- Forward `n`-shift of `jordanVecS`:
`(p\mathbf{I} - (\mathbf{J}^{[N]}(l_1))^T) \widetilde{\mathbf{s}} = \mathbf{s}`. -/
theorem shiftN_jordanVecS (N : ℕ) (p q l₁ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (hp : p - l₁ ≠ 0) (hq : m ≤ 0 ∨ q - l₁ ≠ 0) :
    (p • 1 - (jordanBlock N l₁)ᵀ) *ᵥ
        shiftN (fun n m ↦ jordanVecS N p q l₁ zeta0 CInt n m x) n m =
      jordanVecS N p q l₁ zeta0 CInt n m x := by
  have hev : (fun l ↦ pwfSigmaExt p q l zeta0 CInt n m x) =ᶠ[nhds l₁]
      fun l ↦ (p + (-1) * l) * pwfSigmaExt p q l zeta0 CInt (n + 1) m x := by
    filter_upwards [(isOpen_ne.preimage (continuous_const.sub continuous_id)).mem_nhds hp] with l hl
    change p - l ≠ 0 at hl
    simp only [pwfSigmaExt_apply]; rw [show -n = -(n + 1) + 1 by ring, zpow_add_one₀ hl]; ring
  rw [shiftN_apply]
  change (p • 1 - (jordanBlock N l₁)ᵀ) *ᵥ
      (fun j : Fin N ↦ iteratedDeriv (N - 1 - (j : ℕ))
        (fun l ↦ pwfSigmaExt p q l zeta0 CInt (n + 1) m x) l₁ /
        ((N - 1 - (j : ℕ)).factorial : ℂ)) =
    fun j : Fin N ↦ iteratedDeriv (N - 1 - (j : ℕ))
      (fun l ↦ pwfSigmaExt p q l zeta0 CInt n m x) l₁ / ((N - 1 - (j : ℕ)).factorial : ℂ)
  exact jordanVecS_shift_aux N p l₁ _ _ hev (contDiffAt_pwfSigmaExt CInt x (Or.inr hp) hq)

/-- Row-vector forward `n`-shift of `jordanVecS`:
`\widetilde{\mathbf{s}}^T (p\mathbf{I} - \mathbf{J}^{[N]}(l_1)) = \mathbf{s}^T`. -/
theorem vecMul_shiftN_jordanVecS (N : ℕ) (p q l₁ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (hp : p - l₁ ≠ 0) (hq : m ≤ 0 ∨ q - l₁ ≠ 0) :
    shiftN (fun n m ↦ jordanVecS N p q l₁ zeta0 CInt n m x) n m ᵥ*
        (p • 1 - jordanBlock N l₁) =
      jordanVecS N p q l₁ zeta0 CInt n m x := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one]
  exact shiftN_jordanVecS N p q l₁ zeta0 CInt n m x hp hq

/-- Forward `m`-shift of `jordanVecS`:
`(q\mathbf{I} - (\mathbf{J}^{[N]}(l_1))^T) \widehat{\mathbf{s}} = \mathbf{s}`. -/
theorem shiftM_jordanVecS (N : ℕ) (p q l₁ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (hp : n ≤ 0 ∨ p - l₁ ≠ 0) (hq : q - l₁ ≠ 0) :
    (q • 1 - (jordanBlock N l₁)ᵀ) *ᵥ
        shiftM (fun n m ↦ jordanVecS N p q l₁ zeta0 CInt n m x) n m =
      jordanVecS N p q l₁ zeta0 CInt n m x := by
  have hev : (fun l ↦ pwfSigmaExt p q l zeta0 CInt n m x) =ᶠ[nhds l₁]
      fun l ↦ (q + (-1) * l) * pwfSigmaExt p q l zeta0 CInt n (m + 1) x := by
    filter_upwards [(isOpen_ne.preimage (continuous_const.sub continuous_id)).mem_nhds hq] with l hl
    change q - l ≠ 0 at hl
    simp only [pwfSigmaExt_apply]; rw [show -m = -(m + 1) + 1 by ring, zpow_add_one₀ hl]; ring
  rw [shiftM_apply]
  change (q • 1 - (jordanBlock N l₁)ᵀ) *ᵥ
      (fun j : Fin N ↦ iteratedDeriv (N - 1 - (j : ℕ))
        (fun l ↦ pwfSigmaExt p q l zeta0 CInt n (m + 1) x) l₁ /
        ((N - 1 - (j : ℕ)).factorial : ℂ)) =
    fun j : Fin N ↦ iteratedDeriv (N - 1 - (j : ℕ))
      (fun l ↦ pwfSigmaExt p q l zeta0 CInt n m x) l₁ / ((N - 1 - (j : ℕ)).factorial : ℂ)
  exact jordanVecS_shift_aux N q l₁ _ _ hev (contDiffAt_pwfSigmaExt CInt x hp (Or.inr hq))

/-- Row-vector forward `m`-shift of `jordanVecS`:
`\widehat{\mathbf{s}}^T (q\mathbf{I} - \mathbf{J}^{[N]}(l_1)) = \mathbf{s}^T`. -/
theorem vecMul_shiftM_jordanVecS (N : ℕ) (p q l₁ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (hp : n ≤ 0 ∨ p - l₁ ≠ 0) (hq : q - l₁ ≠ 0) :
    shiftM (fun n m ↦ jordanVecS N p q l₁ zeta0 CInt n m x) n m ᵥ*
        (q • 1 - jordanBlock N l₁) =
      jordanVecS N p q l₁ zeta0 CInt n m x := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one]
  exact shiftM_jordanVecS N p q l₁ zeta0 CInt n m x hp hq

private theorem iteratedDeriv_cexp_mul_real (t : ℝ) (s : ℕ) (k : ℂ) :
    iteratedDeriv s (fun z : ℂ ↦ Complex.exp (z * (t : ℂ))) k =
      (t : ℂ) ^ s * Complex.exp (k * (t : ℂ)) := by
  induction s generalizing k with
  | zero => simp
  | succ s ih =>
    have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)))
        ((t : ℂ) * Complex.exp (k * (t : ℂ))) k := by
      simpa [mul_comm] using ((hasDerivAt_id k).mul_const (t : ℂ)).cexp
    rw [iteratedDeriv_succ, funext ih]
    exact ((h1.const_mul ((t : ℂ) ^ s)).congr_deriv (by rw [pow_succ]; ring)).deriv

private theorem hasDerivAt_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {f' : ι → ℂ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf; simp_rw [Finset.sum_insert ha]; exact hf.1.add (ih hf.2)

private theorem hasDerivAt_iteratedDeriv_exp_mul
    {g : ℂ → ℂ} {k₁ : ℂ} {d : ℕ} (hg : ContDiffAt ℂ d g k₁)
    {CInt : ℝ → ℂ} {c_x : ℂ} {x : ℝ} (hC : HasDerivAt CInt c_x x) :
    HasDerivAt
      (fun t : ℝ ↦ iteratedDeriv d (fun k : ℂ ↦ g k * Complex.exp (k * (t : ℂ) + CInt t)) k₁)
      ((k₁ + c_x) *
          iteratedDeriv d (fun k : ℂ ↦ g k * Complex.exp (k * (x : ℂ) + CInt x)) k₁ +
        if d = 0 then 0 else (d : ℂ) *
          iteratedDeriv (d - 1) (fun k : ℂ ↦ g k * Complex.exp (k * (x : ℂ) + CInt x)) k₁)
      x := by
  have hexp_form : ∀ (t : ℝ) (m : ℕ), m ≤ d →
      iteratedDeriv m (fun k : ℂ ↦ g k * Complex.exp (k * (t : ℂ) + CInt t)) k₁ =
        Complex.exp (k₁ * (t : ℂ) + CInt t) *
          ∑ s ∈ Finset.range (m + 1),
            (Nat.choose m s : ℂ) * iteratedDeriv s g k₁ * (t : ℂ) ^ (m - s) := fun t m hm ↦ by
    have hsplit : (fun k : ℂ ↦ g k * Complex.exp (k * (t : ℂ) + CInt t)) =
        fun k : ℂ ↦ Complex.exp (CInt t) * (g k * Complex.exp (k * (t : ℂ))) :=
      funext fun k ↦ by rw [Complex.exp_add]; ring
    have hgm : ContDiffAt ℂ m g k₁ := hg.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm))
    have hexpm : ContDiffAt ℂ m (fun k : ℂ ↦ Complex.exp (k * (t : ℂ))) k₁ :=
      ((Complex.contDiff_exp (𝕜 := ℂ)).comp
        (contDiff_id.mul (contDiff_const (c := (t : ℂ))))).contDiffAt.of_le le_top
    rw [hsplit]
    change iteratedDeriv m (fun k : ℂ ↦ Complex.exp (CInt t) *
      (g k * Complex.exp (k * (t : ℂ)))) k₁ = _
    rw [iteratedDeriv_const_mul_field]
    change Complex.exp (CInt t) * iteratedDeriv m (g * fun k : ℂ ↦ Complex.exp (k * (t : ℂ))) k₁ = _
    rw [iteratedDeriv_mul hgm hexpm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [iteratedDeriv_cexp_mul_real, Complex.exp_add]; ring
  rw [funext fun t ↦ hexp_form t d le_rfl, hexp_form x d le_rfl]
  have hE : HasDerivAt (fun t : ℝ ↦ Complex.exp (k₁ * (t : ℂ) + CInt t))
      (Complex.exp (k₁ * (x : ℂ) + CInt x) * (k₁ + c_x)) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul k₁).add hC).cexp
  cases d with
  | zero =>
    have hP0 : HasDerivAt
        (fun t : ℝ ↦ ∑ s ∈ Finset.range (0 + 1),
          (Nat.choose 0 s : ℂ) * iteratedDeriv s g k₁ * (t : ℂ) ^ (0 - s)) 0 x := by
      rw [show (fun t : ℝ ↦ ∑ s ∈ Finset.range (0 + 1),
          (Nat.choose 0 s : ℂ) * iteratedDeriv s g k₁ * (t : ℂ) ^ (0 - s)) =
          fun _ : ℝ ↦ iteratedDeriv 0 g k₁ from funext fun t ↦ by simp]
      exact hasDerivAt_const x (iteratedDeriv 0 g k₁)
    refine (hE.mul hP0).congr_deriv ?_
    simp; ring
  | succ d' =>
    have hPd : HasDerivAt
        (fun t : ℝ ↦ ∑ s ∈ Finset.range (d' + 1 + 1),
          (Nat.choose (d' + 1) s : ℂ) * iteratedDeriv s g k₁ * (t : ℂ) ^ (d' + 1 - s))
        ((d' + 1 : ℕ) * ∑ s ∈ Finset.range (d' + 1),
          (Nat.choose d' s : ℂ) * iteratedDeriv s g k₁ * (x : ℂ) ^ (d' - s)) x := by
      rw [show (fun t : ℝ ↦ ∑ s ∈ Finset.range (d' + 1 + 1),
          (Nat.choose (d' + 1) s : ℂ) * iteratedDeriv s g k₁ * (t : ℂ) ^ (d' + 1 - s)) =
          fun t : ℝ ↦ (∑ s ∈ Finset.range (d' + 1),
            (Nat.choose (d' + 1) s : ℂ) * iteratedDeriv s g k₁ * (t : ℂ) ^ (d' + 1 - s)) +
            iteratedDeriv (d' + 1) g k₁ from funext fun t ↦ by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
            one_mul, mul_one]]
      have hsum : HasDerivAt
          (fun t : ℝ ↦ ∑ s ∈ Finset.range (d' + 1),
            (Nat.choose (d' + 1) s : ℂ) * iteratedDeriv s g k₁ * (t : ℂ) ^ (d' + 1 - s))
          (∑ s ∈ Finset.range (d' + 1),
            (Nat.choose (d' + 1) s : ℂ) * iteratedDeriv s g k₁ *
              (((d' + 1 - s : ℕ) : ℂ) * (x : ℂ) ^ (d' - s))) x := by
        refine hasDerivAt_finset_sum_complex (Finset.range (d' + 1)) fun s hs ↦ ?_
        have hs' : s ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [show d' + 1 - s = (d' - s) + 1 by omega]
        have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ ((d' - s) + 1))
            ((((d' - s) + 1 : ℕ) : ℂ) * (x : ℂ) ^ (d' - s)) x := by
          simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one,
            Nat.add_sub_cancel, mul_one] using
            (hasDerivAt_pow ((d' - s) + 1) (x : ℂ)).comp x Complex.ofRealCLM.hasDerivAt
        exact hpow.const_mul _
      refine (hsum.add_const _).congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hch : (Nat.choose (d' + 1) s : ℂ) * ((d' + 1 - s : ℕ) : ℂ) =
          ((d' + 1 : ℕ) : ℂ) * (Nat.choose d' s : ℂ) := by
        rw [← Nat.cast_mul, ← Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq, Nat.cast_mul]
      linear_combination iteratedDeriv s g k₁ * (x : ℂ) ^ (d' - s) * hch
    refine (hE.mul hPd).congr_deriv ?_
    rw [ite_eq_right (Nat.succ_ne_zero d'), Nat.add_sub_cancel,
      hexp_form x d' (Nat.le_succ d')]
    ring

/-- Continuous `x`-derivative of `jordanVecR`:
`\mathbf{r}_x = (\mathbf{J}^{[N]}(k_1) + c_1(x)\mathbf{I}) \mathbf{r}`. -/
theorem hasDerivAt_jordanVecR (N : ℕ) (p q k₁ eta0 : ℂ) {CInt : ℝ → ℂ} {c₁ : ℝ → ℂ}
    (n m : ℤ) {x : ℝ} (hp : 0 ≤ n ∨ p + k₁ ≠ 0) (hq : 0 ≤ m ∨ q + k₁ ≠ 0)
    (hC : HasDerivAt CInt (c₁ x) x) (i : Fin N) :
    HasDerivAt (fun t ↦ jordanVecR N p q k₁ eta0 CInt n m t i)
      (((jordanBlock N k₁ + c₁ x • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
        jordanVecR N p q k₁ eta0 CInt n m x) i) x := by
  let g : ℂ → ℂ := fun k ↦ (p + k) ^ n * (q + k) ^ m * Complex.exp eta0
  have hgx : ∀ (t : ℝ) (m' : ℕ),
      iteratedDeriv m' (fun k : ℂ ↦ g k * Complex.exp (k * (t : ℂ) + CInt t)) k₁ =
        iteratedDeriv m' (fun k : ℂ ↦ pwfRhoExt p q k eta0 CInt n m t) k₁ := fun t m' ↦ by
    rw [show (fun k : ℂ ↦ g k * Complex.exp (k * (t : ℂ) + CInt t)) =
      fun k : ℂ ↦ pwfRhoExt p q k eta0 CInt n m t from funext fun k ↦ by
        simp only [g, pwfRhoExt_apply, Complex.exp_add]; ring]
  simp_rw [jordanVecR_apply, ← hgx _ (i : ℕ)]
  refine ((hasDerivAt_iteratedDeriv_exp_mul ((contDiffAt_pwfRho_kernel hp hq).of_le le_top)
    hC).div_const ((i : ℕ).factorial : ℂ)).congr_deriv ?_
  rw [hgx x (i : ℕ), Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, sum_jordanBlock_mul]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hpos
  · have h0 : ¬(0 < (i : ℕ)) := by omega
    rw [ite_eq_left hi0, dite_eq_right h0, jordanVecR_apply]; ring
  · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    have hsub : (⟨(i : ℕ) - 1, by omega⟩ : Fin N) = ⟨i', by omega⟩ :=
      Fin.ext (by simp [hi'])
    rw [ite_eq_right (by omega), dite_eq_left hpos, hsub, hi', Nat.succ_sub_one i', hgx x i']
    simp only [jordanVecR_apply, hi', Nat.factorial_succ, Nat.cast_mul]
    have hne : ((i' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i')
    field_simp; ring

/-- Continuous `x`-derivative of `jordanVecS`:
`\mathbf{s}_x = (\mathbf{J}^{[N]}(l_1) + c_1(x)\mathbf{I})^T \mathbf{s}`. -/
theorem hasDerivAt_jordanVecS (N : ℕ) (p q l₁ zeta0 : ℂ) {CInt : ℝ → ℂ} {c₁ : ℝ → ℂ}
    (n m : ℤ) {x : ℝ} (hp : n ≤ 0 ∨ p - l₁ ≠ 0) (hq : m ≤ 0 ∨ q - l₁ ≠ 0)
    (hC : HasDerivAt CInt (c₁ x) x) (j : Fin N) :
    HasDerivAt (fun t ↦ jordanVecS N p q l₁ zeta0 CInt n m t j)
      ((((jordanBlock N l₁ + c₁ x • (1 : Matrix (Fin N) (Fin N) ℂ))ᵀ) *ᵥ
        jordanVecS N p q l₁ zeta0 CInt n m x) j) x := by
  let g : ℂ → ℂ := fun l ↦ (p - l) ^ (-n) * (q - l) ^ (-m) * Complex.exp zeta0
  have hgx : ∀ (t : ℝ) (m' : ℕ),
      iteratedDeriv m' (fun l : ℂ ↦ g l * Complex.exp (l * (t : ℂ) + CInt t)) l₁ =
        iteratedDeriv m' (fun l : ℂ ↦ pwfSigmaExt p q l zeta0 CInt n m t) l₁ := fun t m' ↦ by
    rw [show (fun l : ℂ ↦ g l * Complex.exp (l * (t : ℂ) + CInt t)) =
      fun l : ℂ ↦ pwfSigmaExt p q l zeta0 CInt n m t from funext fun l ↦ by
        simp only [g, pwfSigmaExt_apply, Complex.exp_add]; ring]
  simp_rw [jordanVecS_apply, ← hgx _ (N - 1 - (j : ℕ))]
  refine ((hasDerivAt_iteratedDeriv_exp_mul ((contDiffAt_pwfSigma_kernel hp hq).of_le le_top)
    hC).div_const ((N - 1 - (j : ℕ)).factorial : ℂ)).congr_deriv ?_
  rw [hgx x (N - 1 - (j : ℕ)), Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, sum_jordanBlock_transpose_mul]
  by_cases hj : (j : ℕ) + 1 < N
  · rw [dite_eq_left hj]
    have hd0 : N - 1 - (j : ℕ) ≠ 0 := by omega
    rw [ite_eq_right hd0, show N - 1 - (j : ℕ) - 1 = N - 1 - ((j : ℕ) + 1) by omega,
      hgx x (N - 1 - ((j : ℕ) + 1)), jordanVecS_apply, jordanVecS_apply]
    have heq : N - 1 - (j : ℕ) = (N - 1 - ((j : ℕ) + 1)) + 1 := by omega
    have hfac : ((N - 1 - (j : ℕ)).factorial : ℂ) =
        ((N - 1 - (j : ℕ) : ℕ) : ℂ) * ((N - 1 - ((j : ℕ) + 1)).factorial : ℂ) := by
      rw [heq, Nat.factorial_succ, Nat.cast_mul, ← heq]
    have hne : ((N - 1 - (j : ℕ) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    rw [hfac]; field_simp; ring
  · rw [dite_eq_right hj, ite_eq_left (by omega), jordanVecS_apply]; ring

/-- Scalar block `c • 1` commutes with `jordanBlock N a`. -/
theorem jordanBlock_comm_scalar (N : ℕ) (c a : ℂ) :
    Commute (c • (1 : Matrix (Fin N) (Fin N) ℂ)) (jordanBlock N a) := by
  rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- Complete verification of Case 2 (Jordan block `K = J(k_1)`, `L = J(l_1)`, scalar block
`C(x) = c_1(x) I`) Sylvester, discrete `(n, m)`-shift, continuous `x`-derivative, and commutation
conditions for the first-type extended system. -/
theorem jordan_dispersion_ext1 (N : ℕ) (p q k₁ l₁ eta0 zeta0 : ℂ)
    (CInt c₁ : ℝ → ℂ) (hC : ∀ x, HasDerivAt CInt (c₁ x) x)
    (hpK : p + k₁ ≠ 0) (hqK : q + k₁ ≠ 0)
    (hpL : p - l₁ ≠ 0) (hqL : q - l₁ ≠ 0)
    (hkl : k₁ + l₁ ≠ 0) :
    let K := jordanBlock N k₁
    let L := jordanBlock N l₁
    let C : ℝ → Matrix (Fin N) (Fin N) ℂ := fun x ↦ c₁ x • (1 : Matrix (Fin N) (Fin N) ℂ)
    let r := jordanVecR N p q k₁ eta0 CInt
    let s := jordanVecS N p q l₁ zeta0 CInt
    let M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun n m x ↦ lowerToeplitz N (r n m x) * cauchyJordanMatrix N k₁ l₁ *
        skewLowerToeplitz N (s n m x)
    IsCoprime K.charpoly (-L).charpoly ∧
    (∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x)) ∧
    (∀ n m x, shiftN (fun n m ↦ r n m x) n m = (p • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftM (fun n m ↦ r n m x) n m = (q • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, (p • 1 - Lᵀ) *ᵥ shiftN (fun n m ↦ s n m x) n m = s n m x) ∧
    (∀ n m x, (q • 1 - Lᵀ) *ᵥ shiftM (fun n m ↦ s n m x) n m = s n m x) ∧
    (∀ n m x i, HasDerivAt (fun t ↦ r n m t i) (((K + C x) *ᵥ r n m x) i) x) ∧
    (∀ n m x j, HasDerivAt (fun t ↦ s n m t j) (((L + C x)ᵀ *ᵥ s n m x) j) x) ∧
    (∀ x, Commute (C x) L ∧ Commute (C x) K) :=
  ⟨jordanIsCoprime_charpoly N k₁ l₁ hkl,
    fun n m x ↦ jordanSylvester_eq N k₁ l₁ hkl
      (jordanVecR N p q k₁ eta0 CInt n m x) (jordanVecS N p q l₁ zeta0 CInt n m x),
    fun n m x ↦ shiftN_jordanVecR N p q k₁ eta0 CInt n m x hpK (Or.inr hqK),
    fun n m x ↦ shiftM_jordanVecR N p q k₁ eta0 CInt n m x (Or.inr hpK) hqK,
    fun n m x ↦ shiftN_jordanVecS N p q l₁ zeta0 CInt n m x hpL (Or.inr hqL),
    fun n m x ↦ shiftM_jordanVecS N p q l₁ zeta0 CInt n m x (Or.inr hpL) hqL,
    fun n m x i ↦ hasDerivAt_jordanVecR N p q k₁ eta0 n m (Or.inr hpK) (Or.inr hqK) (hC x) i,
    fun n m x j ↦ hasDerivAt_jordanVecS N p q l₁ zeta0 n m (Or.inr hpL) (Or.inr hqL) (hC x) j,
    fun x ↦ ⟨jordanBlock_comm_scalar N (c₁ x) l₁, jordanBlock_comm_scalar N (c₁ x) k₁⟩⟩

/-- Unextended (`CInt = 0`) Case 2 Jordan-block verification for `SemiDiscreteKP` and second-type
dressed systems (including dressing by `C(m) = J^{[N]}(c_1(m))`). -/
theorem jordan_dispersion_base (N : ℕ) (p q k₁ l₁ eta0 zeta0 : ℂ)
    (hpK : p + k₁ ≠ 0) (hqK : q + k₁ ≠ 0)
    (hpL : p - l₁ ≠ 0) (hqL : q - l₁ ≠ 0)
    (hkl : k₁ + l₁ ≠ 0) :
    let K := jordanBlock N k₁
    let L := jordanBlock N l₁
    let r := jordanVecRBase N p q k₁ eta0
    let s := jordanVecSBase N p q l₁ zeta0
    let M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun n m x ↦ lowerToeplitz N (r n m x) * cauchyJordanMatrix N k₁ l₁ *
        skewLowerToeplitz N (s n m x)
    IsCoprime K.charpoly (-L).charpoly ∧
    (∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x)) ∧
    (∀ n m x, shiftN r n m x = (p • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftM r n m x = (q • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftN s n m x ᵥ* (p • 1 - L) = s n m x) ∧
    (∀ n m x, shiftM s n m x ᵥ* (q • 1 - L) = s n m x) ∧
    (∀ n m x i, HasDerivAt (fun t ↦ r n m t i) ((K *ᵥ r n m x) i) x) ∧
    (∀ n m x j, HasDerivAt (fun t ↦ s n m t j) ((s n m x ᵥ* L) j) x) :=
  ⟨jordanIsCoprime_charpoly N k₁ l₁ hkl,
    fun n m x ↦ jordanSylvester_eq N k₁ l₁ hkl
      (jordanVecRBase N p q k₁ eta0 n m x) (jordanVecSBase N p q l₁ zeta0 n m x),
    fun n m x ↦ shiftN_jordanVecR N p q k₁ eta0 0 n m x hpK (Or.inr hqK),
    fun n m x ↦ shiftM_jordanVecR N p q k₁ eta0 0 n m x (Or.inr hpK) hqK,
    fun n m x ↦ vecMul_shiftN_jordanVecS N p q l₁ zeta0 0 n m x hpL (Or.inr hqL),
    fun n m x ↦ vecMul_shiftM_jordanVecS N p q l₁ zeta0 0 n m x (Or.inr hpL) hqL,
    fun n m x i ↦ by
      have hR : jordanVecRBase N p q k₁ eta0 n m x = jordanVecR N p q k₁ eta0 0 n m x :=
        funext fun _ ↦ rfl
      rw [hR]; simp only [jordanVecRBase_apply]
      simpa only [Pi.zero_apply, zero_smul, add_zero] using hasDerivAt_jordanVecR N p q k₁ eta0
        (CInt := 0) (c₁ := 0) n m (Or.inr hpK) (Or.inr hqK) (hasDerivAt_const x (0 : ℂ)) i,
    fun n m x j ↦ by
      have hS : jordanVecSBase N p q l₁ zeta0 n m x = jordanVecS N p q l₁ zeta0 0 n m x :=
        funext fun _ ↦ rfl
      rw [hS]; simp only [jordanVecSBase_apply]
      simpa only [Pi.zero_apply, zero_smul, add_zero, ← Matrix.mulVec_transpose] using
        hasDerivAt_jordanVecS N p q l₁ zeta0
          (CInt := 0) (c₁ := 0) n m (Or.inr hpL) (Or.inr hqL) (hasDerivAt_const x (0 : ℂ)) j⟩

end JordanVectors

end Papers.arxiv_2406_18101
