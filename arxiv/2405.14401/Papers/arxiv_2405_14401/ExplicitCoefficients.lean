module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingbo Xia, Congquan Yan, Danjun Zhao, and Jingming Zhu, "Roots and logarithms of multipliers",
arXiv:2405.14401 (staged LaTeX source; published in Proc. Amer. Math. Soc., 2025,
DOI: https://doi.org/10.1090/proc/17094), https://arxiv.org/abs/2405.14401.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Explicit Coefficient Formulas for Multiplier Roots and Logarithms

Formalization of the falling-factorial linear system, its nilpotent matrix-exponential
factorization, and the closed-form evaluations of the coefficients $a_k$ and $\rho_k$ appearing in
the higher radial-derivative formulas for logarithms and real powers of non-vanishing multipliers.

## Main declarations

- `betaEntry`, `invEntry`, `betaMatrix`, `invMatrix`:
  the falling-factorial matrix $[\beta_{i,k}]$ and its rational inverse $[c_{k,r}]$.
- `superdiagShiftMatrix`, `factDiagMatrix`, `factDiagInvMatrix`, `nilpotentExp`:
  the superdiagonal shift $N$, factorial diagonal matrix $F$, its inverse $F^{-1}$, and the
  truncated matrix exponential $e^M$.
- `superdiagShiftMatrix_pow_apply`, `nilpotentExp_superdiagShiftMatrix_mul_factDiagMatrix`,
  `factDiagInvMatrix_mul_nilpotentExp_neg_superdiagShiftMatrix`, `betaMatrix_mul_invMatrix`,
  `invMatrix_mul_betaMatrix`, `sum_betaEntry_mul_invEntry`:
  matrix factorizations $[\beta_{i,k}] = e^N F$ and $[c_{k,r}] = F^{-1} e^{-N}$ together with the
  matrix and entrywise inverse identities.
- `sum_factorial_div_factorial`: the factorial-ratio identity
  $\sum_{j=0}^q (j + p)! / j! = (q + p + 1)! / (q! (p + 1))$.
- `uCoeff`, `vCoeff`, `uCoeff_eq_neg_one_pow_mul_prod`, `logMultiplierCoeff`,
  `logMultiplierCoeff_eq_explicit`:
  derivative coefficients $u(r)$, $v(r)$, and the explicit formula
  $a_k = (-1)^{k+1} / k \cdot \binom{m}{k}$.
- `powMultiplierCoeff`, `powMultiplierCoeff_eq_sum_range`, `powMultiplierCoeff_neg_int`,
  `powMultiplierCoeff_eq_explicit`, `powMultiplierCoeff_neg_one`,
  `one_sub_sum_powMultiplierCoeff_neg_one`:
  shifted sum, negative-integer evaluation, explicit product formula for $\rho_k$, and
  specialization at $t = -1$.
- `logMultiplierCoeff_one_one`, `logMultiplierCoeff_two_one`, `logMultiplierCoeff_two_two`,
  `powMultiplierCoeff_one_one`, `powMultiplierCoeff_two_one`, `powMultiplierCoeff_two_two`:
  benchmark evaluations for $m = 1$ and $m = 2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.14401`):
- Equations (3.2)–(3.3): `betaEntry`, `betaMatrix`, `betaMatrix_mul_invMatrix`,
  `invMatrix_mul_betaMatrix`, `sum_betaEntry_mul_invEntry`.
- Equations (3.5) and (3.8): `uCoeff`, `uCoeff_eq_neg_one_pow_mul_prod`, `vCoeff`,
  `powMultiplierCoeff`, `logMultiplierCoeff`.
- Section 4 and equations (4.1)–(4.4): `superdiagShiftMatrix`, `factDiagMatrix`,
  `factDiagInvMatrix`, `nilpotentExp`, `nilpotentExp_superdiagShiftMatrix_mul_factDiagMatrix`,
  `factDiagInvMatrix_mul_nilpotentExp_neg_superdiagShiftMatrix`, `invEntry`, `invMatrix`,
  `sum_factorial_div_factorial`, `logMultiplierCoeff_eq_explicit`,
  `powMultiplierCoeff_eq_sum_range`, `powMultiplierCoeff_neg_int`, `powMultiplierCoeff_eq_explicit`.
- Equation (1.2) comparison at $t = -1$: `powMultiplierCoeff_neg_one`,
  `one_sub_sum_powMultiplierCoeff_neg_one`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_14401

@[expose] public section

/-! ### Falling-factorial matrix and its rational inverse -/

/-- The `(i, k)` entry of the falling-factorial matrix: $k! / (k - i)!$ when $i \le k$ and $0$
otherwise. -/
def betaEntry (i k : ℕ) : ℚ :=
  if i ≤ k then (k.factorial : ℚ) / ((k - i).factorial : ℚ) else 0

lemma betaEntry_def (i k : ℕ) :
    betaEntry i k = if i ≤ k then (k.factorial : ℚ) / ((k - i).factorial : ℚ) else 0 := rfl

@[simp, grind =]
lemma betaEntry_of_le {i k : ℕ} (h : i ≤ k) :
    betaEntry i k = (k.factorial : ℚ) / ((k - i).factorial : ℚ) := by simp [betaEntry_def, h]

@[simp, grind =]
lemma betaEntry_of_gt {i k : ℕ} (h : k < i) : betaEntry i k = 0 := by
  simp [betaEntry_def, not_le.mpr h]

/-- The `(k, r)` entry of the rational inverse matrix: $(-1)^{r - k} / (k! (r - k)!)$ when
$k \le r$ and $0$ otherwise. -/
def invEntry (k r : ℕ) : ℚ :=
  if k ≤ r then (-1 : ℚ) ^ (r - k) / ((k.factorial : ℚ) * ((r - k).factorial : ℚ)) else 0

lemma invEntry_def (k r : ℕ) :
    invEntry k r =
      if k ≤ r then (-1 : ℚ) ^ (r - k) / ((k.factorial : ℚ) * ((r - k).factorial : ℚ)) else 0 :=
  rfl

@[simp, grind =]
lemma invEntry_of_le {k r : ℕ} (h : k ≤ r) :
    invEntry k r = (-1 : ℚ) ^ (r - k) / ((k.factorial : ℚ) * ((r - k).factorial : ℚ)) := by
  simp [invEntry_def, h]

@[simp, grind =]
lemma invEntry_of_gt {k r : ℕ} (h : r < k) : invEntry k r = 0 := by
  simp [invEntry_def, not_le.mpr h]

/-- The $m \times m$ upper-triangular falling-factorial matrix indexed by $1, \dots, m$. -/
def betaMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i k ↦ betaEntry (i.1 + 1) (k.1 + 1)

lemma betaMatrix_def (m : ℕ) :
    betaMatrix m = Matrix.of fun i k ↦ betaEntry (i.1 + 1) (k.1 + 1) := rfl

@[simp, grind =]
lemma betaMatrix_apply (m : ℕ) (i k : Fin m) :
    betaMatrix m i k = betaEntry (i.1 + 1) (k.1 + 1) := rfl

/-- The $m \times m$ rational inverse matrix indexed by $1, \dots, m$. -/
def invMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun k r ↦ invEntry (k.1 + 1) (r.1 + 1)

lemma invMatrix_def (m : ℕ) :
    invMatrix m = Matrix.of fun k r ↦ invEntry (k.1 + 1) (r.1 + 1) := rfl

@[simp, grind =]
lemma invMatrix_apply (m : ℕ) (k r : Fin m) :
    invMatrix m k r = invEntry (k.1 + 1) (r.1 + 1) := rfl

/-! ### Matrix-exponential factorization and invertibility -/

/-- The $m \times m$ superdiagonal nilpotent shift matrix with $1$ on the first superdiagonal
and $0$ elsewhere. -/
def superdiagShiftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i k ↦ if i.1 + 1 = k.1 then 1 else 0

lemma superdiagShiftMatrix_def (m : ℕ) :
    superdiagShiftMatrix m = Matrix.of fun i k ↦ if i.1 + 1 = k.1 then 1 else 0 := rfl

@[simp, grind =]
lemma superdiagShiftMatrix_apply (m : ℕ) (i k : Fin m) :
    superdiagShiftMatrix m i k = if i.1 + 1 = k.1 then 1 else 0 := rfl

/-- The $m \times m$ diagonal matrix with diagonal entries $1!, 2!, \dots, m!$. -/
def factDiagMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.diagonal fun k : Fin m ↦ ((k.1 + 1).factorial : ℚ)

lemma factDiagMatrix_def (m : ℕ) :
    factDiagMatrix m = Matrix.diagonal fun k : Fin m ↦ ((k.1 + 1).factorial : ℚ) := rfl

@[simp, grind =]
lemma factDiagMatrix_apply (m : ℕ) (i k : Fin m) :
    factDiagMatrix m i k = if i = k then ((i.1 + 1).factorial : ℚ) else 0 := by
  simp [factDiagMatrix_def, Matrix.diagonal_apply]

/-- The $m \times m$ diagonal matrix with diagonal entries $(1!)^{-1}, \dots, (m!)^{-1}$. -/
def factDiagInvMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.diagonal fun k : Fin m ↦ (((k.1 + 1).factorial : ℚ))⁻¹

lemma factDiagInvMatrix_def (m : ℕ) :
    factDiagInvMatrix m = Matrix.diagonal fun k : Fin m ↦ (((k.1 + 1).factorial : ℚ))⁻¹ := rfl

@[simp, grind =]
lemma factDiagInvMatrix_apply (m : ℕ) (i k : Fin m) :
    factDiagInvMatrix m i k = if i = k then (((i.1 + 1).factorial : ℚ))⁻¹ else 0 := by
  simp [factDiagInvMatrix_def, Matrix.diagonal_apply]

/-- The $m$-term truncated matrix exponential $\sum_{d=0}^{m-1} (d!)^{-1} M^d$ for an
$m \times m$ rational matrix $M$. -/
def nilpotentExp (m : ℕ) (M : Matrix (Fin m) (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  ∑ d ∈ Finset.range m, ((d.factorial : ℚ)⁻¹) • M ^ d

lemma nilpotentExp_def (m : ℕ) (M : Matrix (Fin m) (Fin m) ℚ) :
    nilpotentExp m M = ∑ d ∈ Finset.range m, ((d.factorial : ℚ)⁻¹) • M ^ d := rfl

@[simp, grind =]
lemma nilpotentExp_apply (m : ℕ) (M : Matrix (Fin m) (Fin m) ℚ) (i k : Fin m) :
    nilpotentExp m M i k = ∑ d ∈ Finset.range m, ((d.factorial : ℚ)⁻¹) * (M ^ d) i k := by
  simp [nilpotentExp_def, Matrix.sum_apply]

/-- The `d`-th power of the $m \times m$ superdiagonal shift matrix has `1` on the `d`-th
superdiagonal (`i + d = k`) and `0` elsewhere. -/
theorem superdiagShiftMatrix_pow_apply (m d : ℕ) (i k : Fin m) :
    (superdiagShiftMatrix m ^ d) i k = if i.1 + d = k.1 then 1 else 0 := by
  induction d generalizing k with
  | zero => simp [pow_zero, Matrix.one_apply, Fin.ext_iff]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, superdiagShiftMatrix_apply]
    by_cases h : i.1 + (d + 1) = k.1
    · simp only [h, ↓reduceIte]
      let j₀ : Fin m := ⟨i.1 + d, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀, show i.1 + d + 1 = k.1 by omega]
      · exact fun j _ hj ↦ by simp [show i.1 + d ≠ j.1 from fun hEq ↦ hj (Fin.ext hEq.symm)]
      · exact fun hmem ↦ absurd (Finset.mem_univ j₀) hmem
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : i.1 + d = j.1
      · simp [hj, show j.1 + 1 ≠ k.1 by omega]
      · simp [hj]

private lemma nilpotentExp_smul_superdiagShiftMatrix_apply (m : ℕ) (c : ℚ) (i k : Fin m) :
    nilpotentExp m (c • superdiagShiftMatrix m) i k =
      if i.1 ≤ k.1 then c ^ (k.1 - i.1) / ((k.1 - i.1).factorial : ℚ) else 0 := by
  rw [nilpotentExp_apply]
  have hpow : ∀ d : ℕ, ((c • superdiagShiftMatrix m) ^ d) i k =
      c ^ d * (if i.1 + d = k.1 then 1 else 0) := fun d ↦ by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, superdiagShiftMatrix_pow_apply]
  simp_rw [hpow]
  by_cases h : i.1 ≤ k.1
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (k.1 - i.1)]
    · simp [show i.1 + (k.1 - i.1) = k.1 by omega, div_eq_inv_mul]
    · exact fun d _ hd ↦ by simp [show i.1 + d ≠ k.1 by omega]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun d _ ↦ by simp [show i.1 + d ≠ k.1 by omega]

/-- The falling-factorial matrix factors as the product of the truncated exponential of the
superdiagonal shift matrix and the factorial diagonal matrix. -/
theorem nilpotentExp_superdiagShiftMatrix_mul_factDiagMatrix (m : ℕ) :
    nilpotentExp m (superdiagShiftMatrix m) * factDiagMatrix m = betaMatrix m := by
  ext i k
  have hexp := nilpotentExp_smul_superdiagShiftMatrix_apply m 1 i k
  rw [one_smul] at hexp
  rw [factDiagMatrix_def, Matrix.mul_diagonal, hexp, betaMatrix_apply, betaEntry_def]
  by_cases h : i.1 ≤ k.1
  · simp [h, div_eq_inv_mul]
  · simp [h, show ¬ i.1 + 1 ≤ k.1 + 1 by omega]

/-- The rational inverse matrix factors as the product of the inverse factorial diagonal matrix
and the truncated exponential of the negated superdiagonal shift matrix. -/
theorem factDiagInvMatrix_mul_nilpotentExp_neg_superdiagShiftMatrix (m : ℕ) :
    factDiagInvMatrix m * nilpotentExp m (-superdiagShiftMatrix m) = invMatrix m := by
  ext k r
  have hexp := nilpotentExp_smul_superdiagShiftMatrix_apply m (-1) k r
  rw [neg_one_smul] at hexp
  rw [factDiagInvMatrix_def, Matrix.diagonal_mul, hexp, invMatrix_apply, invEntry_def]
  by_cases h : k.1 ≤ r.1
  · simp only [h, Nat.add_le_add_iff_right, Nat.add_sub_add_right, ↓reduceIte]; ring
  · simp [h, show ¬ k.1 + 1 ≤ r.1 + 1 by omega]

private lemma factDiagMatrix_mul_factDiagInvMatrix (m : ℕ) :
    factDiagMatrix m * factDiagInvMatrix m = 1 := by
  ext i k
  rw [factDiagMatrix_def, factDiagInvMatrix_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = k <;> simp [h, Nat.factorial_ne_zero]

private lemma factDiagInvMatrix_mul_factDiagMatrix (m : ℕ) :
    factDiagInvMatrix m * factDiagMatrix m = 1 := by
  ext i k
  rw [factDiagMatrix_def, factDiagInvMatrix_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = k <;> simp [h, Nat.factorial_ne_zero]

private lemma sum_inv_factorial_mul_neg_one_pow (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1),
      (j.factorial : ℚ)⁻¹ * ((-1 : ℚ) ^ (d - j) / ((d - j).factorial : ℚ)) =
      if d = 0 then 1 else 0 := by
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (j.factorial : ℚ)⁻¹ * ((-1 : ℚ) ^ (d - j) / ((d - j).factorial : ℚ)) =
        (d.factorial : ℚ)⁻¹ * ((1 : ℚ) ^ j * (-1 : ℚ) ^ (d - j) * (d.choose j : ℚ)) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (d.choose j : ℚ) * (j.factorial : ℚ) * ((d - j).factorial : ℚ) =
        (d.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjd
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdjf : ((d - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch0 : (d.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjd).ne'
    rw [one_pow, one_mul, ← hch]
    field_simp [hjf, hdjf, hch0]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (1 : ℚ) (-1 : ℚ) d]
  cases d <;> simp

private lemma nilpotentExp_smul_mul_neg_smul (m : ℕ) (c : ℚ) :
    nilpotentExp m (c • superdiagShiftMatrix m) *
      nilpotentExp m ((-c) • superdiagShiftMatrix m) = 1 := by
  ext i r
  simp only [nilpotentExp_def, Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply, Matrix.one_apply]
  have hterm : ∀ a b : ℕ,
      (((a.factorial : ℚ)⁻¹ • (c • superdiagShiftMatrix m) ^ a) *
        ((b.factorial : ℚ)⁻¹ • ((-c) • superdiagShiftMatrix m) ^ b)) i r =
        c ^ (a + b) * ((a.factorial : ℚ)⁻¹ *
          (((-1 : ℚ) ^ b / (b.factorial : ℚ)) * if i.1 + (a + b) = r.1 then 1 else 0)) := by
    intro a b
    rw [smul_pow, smul_pow, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      ← pow_add, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
      superdiagShiftMatrix_pow_apply]
    simp only [smul_eq_mul, neg_pow c b, pow_add]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  by_cases hle : i.1 ≤ r.1
  · let f (a : ℕ) : ℚ :=
      (a.factorial : ℚ)⁻¹ * ((-1 : ℚ) ^ (r.1 - i.1 - a) / ((r.1 - i.1 - a).factorial : ℚ))
    have hinner : ∀ a ∈ Finset.range m,
        ∑ b ∈ Finset.range m, c ^ (a + b) * ((a.factorial : ℚ)⁻¹ *
          (((-1 : ℚ) ^ b / (b.factorial : ℚ)) * if i.1 + (a + b) = r.1 then 1 else 0)) =
        if a ≤ r.1 - i.1 then c ^ (r.1 - i.1) * f a else 0 := by
      intro a _
      by_cases ha : a ≤ r.1 - i.1
      · simp only [ha, ↓reduceIte]
        rw [Finset.sum_eq_single (r.1 - i.1 - a)]
        · simp [f, show a + (r.1 - i.1 - a) = r.1 - i.1 by omega,
            show i.1 + (r.1 - i.1) = r.1 by omega]
        · exact fun b _ hb ↦ by simp [show i.1 + (a + b) ≠ r.1 by omega]
        · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
      · simp only [ha, ↓reduceIte]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [show i.1 + (a + b) ≠ r.1 by omega]
    rw [Finset.sum_congr rfl hinner]
    have hsub : ∑ a ∈ Finset.range m, (if a ≤ r.1 - i.1 then c ^ (r.1 - i.1) * f a else 0) =
        c ^ (r.1 - i.1) * ∑ a ∈ Finset.range (r.1 - i.1 + 1), f a := by
      rw [Finset.mul_sum]
      symm
      refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans
        (Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha ↦ ?_)
      · simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)]
      · simp [show ¬ a ≤ r.1 - i.1 by intro h; exact ha (Finset.mem_range.mpr (by omega))]
    rw [hsub, sum_inv_factorial_mul_neg_one_pow]
    by_cases heq : i = r
    · subst heq; simp
    · simp [heq, show r.1 - i.1 ≠ 0 from fun hzero ↦ heq (Fin.ext (by omega))]
  · simp only [show i ≠ r from fun h ↦ hle (h ▸ le_rfl), ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [show i.1 + (a + b) ≠ r.1 by omega]

/-- Right-inverse identity `betaMatrix m * invMatrix m = 1` for all `m : ℕ`. -/
theorem betaMatrix_mul_invMatrix (m : ℕ) : betaMatrix m * invMatrix m = 1 := by
  have hexp : nilpotentExp m (superdiagShiftMatrix m) *
      nilpotentExp m (-superdiagShiftMatrix m) = 1 := by
    simpa using nilpotentExp_smul_mul_neg_smul m 1
  rw [← nilpotentExp_superdiagShiftMatrix_mul_factDiagMatrix,
    ← factDiagInvMatrix_mul_nilpotentExp_neg_superdiagShiftMatrix,
    Matrix.mul_assoc, ← Matrix.mul_assoc (factDiagMatrix m),
    factDiagMatrix_mul_factDiagInvMatrix, Matrix.one_mul, hexp]

/-- Left-inverse identity `invMatrix m * betaMatrix m = 1` for all `m : ℕ`. -/
theorem invMatrix_mul_betaMatrix (m : ℕ) : invMatrix m * betaMatrix m = 1 := by
  have hexp : nilpotentExp m (-superdiagShiftMatrix m) *
      nilpotentExp m (superdiagShiftMatrix m) = 1 := by
    simpa using nilpotentExp_smul_mul_neg_smul m (-1)
  rw [← factDiagInvMatrix_mul_nilpotentExp_neg_superdiagShiftMatrix,
    ← nilpotentExp_superdiagShiftMatrix_mul_factDiagMatrix,
    Matrix.mul_assoc, ← Matrix.mul_assoc (nilpotentExp m (-superdiagShiftMatrix m)),
    hexp, Matrix.one_mul, factDiagInvMatrix_mul_factDiagMatrix]

/-- Entrywise orthogonality between `betaEntry` and `invEntry` over `1 ≤ k ≤ m`: for all
`1 ≤ i ≤ m` and `1 ≤ r ≤ m`, $\sum_{k=1}^m \beta_{i,k} c_{k,r} = \delta_{i,r}$. -/
theorem sum_betaEntry_mul_invEntry {m i r : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ m) (hr₁ : 1 ≤ r) (hr₂ : r ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, betaEntry i k * invEntry k r = if i = r then 1 else 0 := by
  let i' : Fin m := ⟨i - 1, by omega⟩
  let r' : Fin m := ⟨r - 1, by omega⟩
  have h := congr_fun (congr_fun (betaMatrix_mul_invMatrix m) i') r'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp_rw [betaMatrix_apply, invMatrix_apply] at h
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ betaEntry (i'.1 + 1) (k + 1) * invEntry (k + 1) (r'.1 + 1)),
    show i'.1 + 1 = i by simp [i']; omega, show r'.1 + 1 = r by simp [r']; omega] at h
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by ext x; simp,
    Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
  simp_rw [add_comm 1]
  rw [h]
  by_cases heq : i = r
  · simp [heq, show i' = r' from Fin.ext (by simp [i', r', heq])]
  · have hne' : i' ≠ r' := fun hEq ↦ heq (by
      have hval := congr_arg Fin.val hEq; simp [i', r'] at hval; omega)
    simp [heq, hne']

/-! ### Combinatorial factorial-ratio identity -/

/-- For all `p q : ℕ`, $\sum_{j=0}^q (j + p)! / j! = (q + p + 1)! / (q! (p + 1))$. -/
theorem sum_factorial_div_factorial (p q : ℕ) :
    ∑ j ∈ Finset.range (q + 1), ((j + p).factorial : ℚ) / (j.factorial : ℚ) =
      ((q + p + 1).factorial : ℚ) / ((q.factorial : ℚ) * ((p + 1 : ℕ) : ℚ)) := by
  induction q with
  | zero =>
    have hp : ((p + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    simp [Nat.factorial_succ]
    field_simp [hp]
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    have hq : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hq1 : ((q + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    have hp1 : ((p + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    rw [show q + 1 + p = q + p + 1 by omega, Nat.factorial_succ (q + p + 1), Nat.factorial_succ q]
    push_cast
    field_simp [hq, hq1, hp1]
    ring

/-! ### Derivative coefficients and explicit multiplier coefficients -/

private lemma sum_Icc_eq_sum_range_add {M : Type*} [AddCommMonoid M]
    {m k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m) (f : ℕ → M) (hf : ∀ r < k, f r = 0) :
    ∑ r ∈ Finset.Icc 1 m, f r = ∑ j ∈ Finset.range (m - k + 1), f (j + k) := by
  have hsub : ∑ r ∈ Finset.Icc 1 m, f r = ∑ r ∈ Finset.Icc k m, f r := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc hk₁ le_rfl) fun r hr hnot ↦ ?_
    rcases Finset.mem_Icc.mp hr with ⟨_, hrm⟩
    refine hf r ?_
    by_contra hge
    exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hrm⟩)
  rw [hsub, show Finset.Icc k m = Finset.Ico k (m + 1) by ext x; simp,
    Finset.sum_Ico_eq_sum_range, show m + 1 - k = m - k + 1 by omega]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]

/-- The falling-factorial power-rule coefficient $u(r) = \prod_{j=0}^{r-1} (t - j)$ for
`t : ℝ` and `r : ℕ`. -/
def uCoeff (t : ℝ) (r : ℕ) : ℝ := ∏ j ∈ Finset.range r, (t - (j : ℝ))

lemma uCoeff_def (t : ℝ) (r : ℕ) : uCoeff t r = ∏ j ∈ Finset.range r, (t - (j : ℝ)) := rfl

@[simp, grind =]
lemma uCoeff_zero (t : ℝ) : uCoeff t 0 = 1 := by simp [uCoeff_def]

@[simp, grind =]
lemma uCoeff_succ (t : ℝ) (r : ℕ) : uCoeff t (r + 1) = uCoeff t r * (t - (r : ℝ)) := by
  simp [uCoeff_def, Finset.prod_range_succ]

/-- Sign-flipped form of `uCoeff`: $\prod_{j=0}^{r-1} (t - j) = (-1)^r \prod_{j=0}^{r-1} (j - t)$.
-/
theorem uCoeff_eq_neg_one_pow_mul_prod (t : ℝ) (r : ℕ) :
    uCoeff t r = (-1 : ℝ) ^ r * ∏ j ∈ Finset.range r, ((j : ℝ) - t) := by
  rw [uCoeff_def]
  have hterm : ∀ j ∈ Finset.range r, t - (j : ℝ) = (-1 : ℝ) * ((j : ℝ) - t) := fun j _ ↦ by ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- The logarithm-derivative coefficient $v(r) = (r - 1)! (-1)^{r - 1}$ for `r : ℕ` (intended
for `r ≥ 1`). -/
def vCoeff (r : ℕ) : ℚ := ((r - 1).factorial : ℚ) * (-1 : ℚ) ^ (r - 1)

lemma vCoeff_def (r : ℕ) : vCoeff r = ((r - 1).factorial : ℚ) * (-1 : ℚ) ^ (r - 1) := rfl

lemma vCoeff_one : vCoeff 1 = 1 := by simp [vCoeff_def]

@[simp, grind =]
lemma vCoeff_succ (r : ℕ) : vCoeff (r + 1) = (r.factorial : ℚ) * (-1 : ℚ) ^ r := by
  simp [vCoeff_def]

/-- The rational coefficient $a_k = \sum_{r=1}^m v(r) c_{k,r}$ in the `m`-th radial-derivative
formula for logarithms of non-vanishing multipliers. -/
def logMultiplierCoeff (m k : ℕ) : ℚ := ∑ r ∈ Finset.Icc 1 m, vCoeff r * invEntry k r

lemma logMultiplierCoeff_def (m k : ℕ) :
    logMultiplierCoeff m k = ∑ r ∈ Finset.Icc 1 m, vCoeff r * invEntry k r := rfl

/-- Explicit closed form of `logMultiplierCoeff`: for all `1 ≤ k ≤ m`,
$a_k = (-1)^{k+1} / k \cdot \binom{m}{k}$. -/
theorem logMultiplierCoeff_eq_explicit {m k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m) :
    logMultiplierCoeff m k = (-1 : ℚ) ^ (k + 1) / (k : ℚ) * (m.choose k : ℚ) := by
  rw [logMultiplierCoeff_def,
    sum_Icc_eq_sum_range_add hk₁ hk₂ _ (fun r hr ↦ by simp [invEntry_of_gt hr])]
  have hterm : ∀ j ∈ Finset.range (m - k + 1),
      vCoeff (j + k) * invEntry k (j + k) =
        ((-1 : ℚ) ^ (k + 1) / (k.factorial : ℚ)) *
          (((j + (k - 1)).factorial : ℚ) / (j.factorial : ℚ)) := fun j _ ↦ by
    rw [vCoeff_def, invEntry_of_le (by omega), show j + k - 1 = j + (k - 1) by omega,
      show j + k - k = j by omega]
    have hsign : (-1 : ℚ) ^ (j + (k - 1)) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ (k + 1) := by
      rw [← pow_add, show j + (k - 1) + j = 2 * j + (k - 1) by omega, pow_add, pow_mul,
        show k + 1 = (k - 1) + 2 by omega, pow_add]
      norm_num
    rw [show ((j + (k - 1)).factorial : ℚ) * (-1 : ℚ) ^ (j + (k - 1)) *
        ((-1 : ℚ) ^ j / ((k.factorial : ℚ) * (j.factorial : ℚ))) =
      ((j + (k - 1)).factorial : ℚ) * ((-1 : ℚ) ^ (j + (k - 1)) * (-1 : ℚ) ^ j) /
        ((k.factorial : ℚ) * (j.factorial : ℚ)) by ring, hsign]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_factorial_div_factorial,
    show m - k + (k - 1) + 1 = m by omega, show k - 1 + 1 = k by omega]
  have hch : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
      (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk₂
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hkpos : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hch]
  field_simp [hkf, hmkf, hkpos]

/-- The real coefficient $\rho_k = \sum_{r=1}^m u(r) c_{k,r}$ in the `m`-th radial-derivative
formula for the `t`-th power of a non-vanishing multiplier. -/
def powMultiplierCoeff (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, uCoeff t r * (invEntry k r : ℝ)

lemma powMultiplierCoeff_def (m : ℕ) (t : ℝ) (k : ℕ) :
    powMultiplierCoeff m t k = ∑ r ∈ Finset.Icc 1 m, uCoeff t r * (invEntry k r : ℝ) := rfl

/-- Shifted-index sum representation of `powMultiplierCoeff`: for `1 ≤ k ≤ m` and `t : ℝ`,
$\rho_k = \frac{(-1)^k}{k!} \sum_{j=0}^{m-k} \frac{\prod_{i=0}^{j+k-1} (i - t)}{j!}$. -/
theorem powMultiplierCoeff_eq_sum_range {m k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m) (t : ℝ) :
    powMultiplierCoeff m t k =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (m - k + 1),
          (∏ i ∈ Finset.range (j + k), ((i : ℝ) - t)) / (j.factorial : ℝ) := by
  rw [powMultiplierCoeff_def,
    sum_Icc_eq_sum_range_add hk₁ hk₂ _ (fun r hr ↦ by simp [invEntry_of_gt hr]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [uCoeff_eq_neg_one_pow_mul_prod, invEntry_of_le (by omega), show j + k - k = j by omega]
  have hpow : (((-1 : ℚ) ^ j : ℚ) : ℝ) = (-1 : ℝ) ^ j := by
    simpa using (Rat.castHom ℝ).map_pow (-1) j
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, hpow]
  have hsign : (-1 : ℝ) ^ (j + k) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ k := by
    rw [← pow_add, show j + k + j = 2 * j + k by omega, pow_add, pow_mul]
    norm_num
  rw [show (-1 : ℝ) ^ (j + k) * (∏ i ∈ Finset.range (j + k), ((i : ℝ) - t)) *
      ((-1 : ℝ) ^ j / ((k.factorial : ℝ) * (j.factorial : ℝ))) =
    ((-1 : ℝ) ^ (j + k) * (-1 : ℝ) ^ j) * (∏ i ∈ Finset.range (j + k), ((i : ℝ) - t)) /
      ((k.factorial : ℝ) * (j.factorial : ℝ)) by ring, hsign]
  ring

private lemma factorial_mul_prod_range_add (n a : ℕ) :
    n.factorial * ∏ i ∈ Finset.range a, (i + n + 1) = (a + n).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show a + 1 + n = (a + n) + 1 by omega,
      Nat.factorial_succ]
    ring

private lemma prod_range_add_eq_div_factorial (n a : ℕ) :
    ∏ i ∈ Finset.range a, ((i : ℝ) + ((n + 1 : ℕ) : ℝ)) =
      ((a + n).factorial : ℝ) / (n.factorial : ℝ) := by
  have hnat : (n.factorial : ℝ) * ∏ i ∈ Finset.range a, ((i : ℝ) + ((n + 1 : ℕ) : ℝ)) =
      ((a + n).factorial : ℝ) := by
    have h := congr_arg (fun x : ℕ ↦ (x : ℝ)) (factorial_mul_prod_range_add n a)
    push_cast at h
    convert h using 2
    exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by linarith)

private lemma prod_erase_range_add {m k : ℕ} (hk : k ≤ m) (n : ℕ) :
    ∏ i ∈ (Finset.range (m + 1)).erase k, ((i : ℝ) + ((n + 1 : ℕ) : ℝ)) =
      ((m + 1 + n).factorial : ℝ) / ((n.factorial : ℝ) * ((k : ℝ) + ((n + 1 : ℕ) : ℝ))) := by
  have herase :
      ((k : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ∏ i ∈ (Finset.range (m + 1)).erase k, ((i : ℝ) + ((n + 1 : ℕ) : ℝ)) =
          ((m + 1 + n).factorial : ℝ) / (n.factorial : ℝ) := by
    rw [Finset.mul_prod_erase (Finset.range (m + 1))
      (fun i : ℕ ↦ (i : ℝ) + ((n + 1 : ℕ) : ℝ)) (Finset.mem_range.mpr (by omega)),
      prod_range_add_eq_div_factorial]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkn : ((k : ℝ) + ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hmul := congr_arg (fun x : ℝ ↦ (n.factorial : ℝ) * x) herase
  rw [mul_div_cancel₀ _ hnf] at hmul
  rw [eq_div_iff (mul_ne_zero hnf hkn)]
  linarith

/-- Explicit product evaluation of `powMultiplierCoeff` at every negative integer `z < 0`:
for `1 ≤ k ≤ m`,
$\rho_k(z) = \frac{(-1)^k}{k! (m - k)!} \prod_{i \in \{0, \dots, m\} \setminus \{k\}} (i - z)$. -/
theorem powMultiplierCoeff_neg_int {m k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m)
    {z : ℤ} (hz : z < 0) :
    powMultiplierCoeff m (z : ℝ) k =
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) *
        ∏ i ∈ (Finset.range (m + 1)).erase k, ((i : ℝ) - (z : ℝ)) := by
  let n : ℕ := (-z - 1).toNat
  have hz_eq : (z : ℝ) = -((n + 1 : ℕ) : ℝ) := by
    have hz_int : z = -((n + 1 : ℕ) : ℤ) := by omega
    exact_mod_cast hz_int
  rw [powMultiplierCoeff_eq_sum_range hk₁ hk₂, hz_eq]
  simp_rw [sub_neg_eq_add]
  have hterm : ∀ j ∈ Finset.range (m - k + 1),
      (∏ i ∈ Finset.range (j + k), ((i : ℝ) + ((n + 1 : ℕ) : ℝ))) / (j.factorial : ℝ) =
        (n.factorial : ℝ)⁻¹ * (((j + (k + n)).factorial : ℝ) / (j.factorial : ℝ)) := fun j _ ↦ by
    rw [prod_range_add_eq_div_factorial n (j + k), add_assoc]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrat := congr_arg (fun x : ℚ ↦ (x : ℝ)) (sum_factorial_div_factorial (k + n) (m - k))
  push_cast at hrat
  rw [hrat, show m - k + (k + n) + 1 = m + 1 + n by omega, prod_erase_range_add hk₂ n,
    show (k : ℝ) + (n : ℝ) + 1 = (k : ℝ) + ((n + 1 : ℕ) : ℝ) by push_cast; ring]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hkn : ((k : ℝ) + ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hnf, hkf, hmkf, hkn]

/-- Explicit closed form of `powMultiplierCoeff` for all real exponents `t : ℝ` and `1 ≤ k ≤ m`:
$\rho_k(t) = \frac{(-1)^k}{k! (m - k)!} \prod_{i \in \{0, \dots, m\} \setminus \{k\}} (i - t)$. -/
theorem powMultiplierCoeff_eq_explicit {m k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m) (t : ℝ) :
    powMultiplierCoeff m t k =
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) *
        ∏ i ∈ (Finset.range (m + 1)).erase k, ((i : ℝ) - t) := by
  let P : Polynomial ℝ :=
    ∑ r ∈ Finset.Icc 1 m,
      (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℝ))) *
        Polynomial.C (invEntry k r : ℝ)
  let Q : Polynomial ℝ :=
    Polynomial.C ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) *
      ∏ i ∈ (Finset.range (m + 1)).erase k, (Polynomial.C (i : ℝ) - Polynomial.X)
  have hP : ∀ x : ℝ, Polynomial.eval x P = powMultiplierCoeff m x k := fun x ↦ by
    rw [← Polynomial.coe_evalRingHom]
    simp only [P, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C, powMultiplierCoeff_def, uCoeff_def]
  have hQ : ∀ x : ℝ, Polynomial.eval x Q =
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) *
        ∏ i ∈ (Finset.range (m + 1)).erase k, ((i : ℝ) - x) := fun x ↦ by
    simp [Q, Polynomial.eval_prod]
  have hinf : Set.Infinite {x : ℝ | Polynomial.eval x P = Polynomial.eval x Q} := by
    have hinj : Function.Injective (fun n : ℕ ↦ -((n + 1 : ℕ) : ℝ)) := fun a b hab ↦
      Nat.succ.inj (Nat.cast_injective (neg_inj.mp hab))
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro x ⟨n, rfl⟩
    change Polynomial.eval (-((n + 1 : ℕ) : ℝ)) P = Polynomial.eval (-((n + 1 : ℕ) : ℝ)) Q
    rw [hP, hQ]
    have hz : (-((n + 1 : ℕ) : ℤ)) < 0 := by omega
    have hcast : ((-((n + 1 : ℕ) : ℤ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    simpa [hcast] using powMultiplierCoeff_neg_int hk₁ hk₂ hz
  have hev := congr_arg (Polynomial.eval t) (Polynomial.eq_of_infinite_eval_eq P Q hinf)
  rwa [hP, hQ] at hev

/-! ### Specialization at `t = -1` and reciprocal-formula coefficients -/

/-- At `t = -1`, the explicit power-multiplier coefficient evaluates to the signed binomial
coefficient $(-1)^k \binom{m + 1}{k + 1}$ for every `1 ≤ k ≤ m`. -/
theorem powMultiplierCoeff_neg_one {m k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m) :
    powMultiplierCoeff m (-1 : ℝ) k = (-1 : ℝ) ^ k * ((m + 1).choose (k + 1) : ℝ) := by
  rw [powMultiplierCoeff_eq_explicit hk₁ hk₂]
  have hprod :
      ∏ i ∈ (Finset.range (m + 1)).erase k, ((i : ℝ) - (-1 : ℝ)) =
        ((m + 1).factorial : ℝ) / ((k : ℝ) + 1) := by
    simpa [sub_neg_eq_add] using prod_erase_range_add hk₂ 0
  rw [hprod]
  have hch :
      ((m + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ) =
        ((m + 1).factorial : ℝ) := by
    rw [← show m + 1 - (k + 1) = m - k by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ m + 1)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [← hch, Nat.factorial_succ k]
  push_cast
  field_simp [hkf, hmkf, hk1]

/-- At `t = -1`, the complementary coefficient $\rho_0 = 1 - \sum_{k=1}^m \rho_k$ equals
$m + 1 = \binom{m + 1}{1}$ for every `m : ℕ`. -/
theorem one_sub_sum_powMultiplierCoeff_neg_one (m : ℕ) :
    1 - ∑ k ∈ Finset.Icc 1 m, powMultiplierCoeff m (-1 : ℝ) k = (m + 1 : ℝ) := by
  have hsum :
      ∑ k ∈ Finset.Icc 1 m, powMultiplierCoeff m (-1 : ℝ) k =
        ∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k * ((m + 1).choose (k + 1) : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨hk₁, hk₂⟩
      exact powMultiplierCoeff_neg_one hk₁ hk₂
  rw [hsum, show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by ext x; simp,
    Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
  have hbin : ∑ j ∈ Finset.range (m + 2), (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) = 0 := by
    have h := add_pow (-1 : ℝ) (1 : ℝ) (m + 1)
    simp only [one_pow, mul_one, neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at h
    exact h.symm
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hbin
  have hshift :
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1 + 1) * ((m + 1).choose (k + 1 + 1) : ℝ) =
        -(∑ k ∈ Finset.range m, (-1 : ℝ) ^ (1 + k) * ((m + 1).choose (1 + k + 1) : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, pow_succ]
    ring
  rw [hshift] at hbin
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_add, mul_one] at hbin
  linarith

/-! ### Benchmark evaluations for `m = 1` and `m = 2` -/

/-- Benchmark evaluation of `logMultiplierCoeff` for `m = 1, k = 1`: $a_1 = 1$. -/
theorem logMultiplierCoeff_one_one : logMultiplierCoeff 1 1 = 1 := by
  rw [logMultiplierCoeff_eq_explicit (by decide) (by decide)]; norm_num

/-- Benchmark evaluation of `logMultiplierCoeff` for `m = 2, k = 1`: $a_1 = 2$. -/
theorem logMultiplierCoeff_two_one : logMultiplierCoeff 2 1 = 2 := by
  rw [logMultiplierCoeff_eq_explicit (by decide) (by decide)]; norm_num

/-- Benchmark evaluation of `logMultiplierCoeff` for `m = 2, k = 2`: $a_2 = -1/2$. -/
theorem logMultiplierCoeff_two_two : logMultiplierCoeff 2 2 = -(1 / 2) := by
  rw [logMultiplierCoeff_eq_explicit (by decide) (by decide)]; norm_num

/-- Benchmark evaluation of `powMultiplierCoeff` for `m = 1, k = 1`: $\rho_1(t) = t$. -/
theorem powMultiplierCoeff_one_one (t : ℝ) : powMultiplierCoeff 1 t 1 = t := by
  rw [powMultiplierCoeff_eq_explicit (by decide) (by decide),
    show (Finset.range 2).erase 1 = {0} by decide]
  simp

/-- Benchmark evaluation of `powMultiplierCoeff` for `m = 2, k = 1`: $\rho_1(t) = t (2 - t)$. -/
theorem powMultiplierCoeff_two_one (t : ℝ) : powMultiplierCoeff 2 t 1 = t * (2 - t) := by
  rw [powMultiplierCoeff_eq_explicit (by decide) (by decide),
    show (Finset.range 3).erase 1 = {0, 2} by decide]
  simp

/-- Benchmark evaluation of `powMultiplierCoeff` for `m = 2, k = 2`:
$\rho_2(t) = t (t - 1) / 2$. -/
theorem powMultiplierCoeff_two_two (t : ℝ) : powMultiplierCoeff 2 t 2 = t * (t - 1) / 2 := by
  rw [powMultiplierCoeff_eq_explicit (by decide) (by decide),
    show (Finset.range 3).erase 2 = {0, 1} by decide]
  simp only [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1), Nat.cast_zero, Nat.cast_one,
    Nat.sub_self, Nat.factorial_zero, Nat.factorial_two]
  norm_num
  ring

end

end Papers.arxiv_2405_14401
