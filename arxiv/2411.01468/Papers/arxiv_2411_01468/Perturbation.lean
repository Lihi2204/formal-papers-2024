module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Perturbation Analysis of the Projected Transition Matrix `T(ε)`

This module formalizes the spectral perturbation analysis of the `(k + 1) × (k + 1)` projected
random-walk transition matrix `T(ε)` from Section 4 of Taisuke Hosaka and
Etsuo Segawa, *Pulsation of quantum walk on Johnson graph* (`arXiv:2411.01468v1`).

## Main declarations

- `perturbT0`, `perturbT1`, `perturbTq`, `perturbT`: the unperturbed upper-bidiagonal matrix
  `T^{(0)}`, the first-order tridiagonal perturbation `T^{(1)}`, the higher-order rank-one
  perturbations `T^{(q)}` (`q ≥ 2`), and the full matrix `T(ε)` (`\eqref{eq: expand of T}`,
  `\eqref{eq: T1}`, `\eqref{eq: T23}`).
- `hasSum_perturbT`, `perturbT_eq_tsum`: convergence of `T(ε) = T^{(0)} + ε T^{(1)} + ∑_{q ≥ 2}
  ε^q T^{(q)}` for `|m * ε| < 1`.
- `rightEigvecT0`, `leftEigvecT0`, `perturbT0_mulVec_rightEigvecT0`,
  `vecMul_perturbT0_leftEigvecT0`, `dotProduct_leftEigvecT0_rightEigvecT0`, `charpoly_perturbT0`:
  eigenvalues `j / k` (`0 ≤ j ≤ k`), characteristic polynomial, and biorthogonal eigenvectors of
  `T^{(0)}`.
- `reducedResolventT0`, `katoEigenCoeff`, `exists_simple_eigenvalue_branch_perturbT`: the
  reduced resolvent `S` (`\eqref{eq: def_S}`), Kato's trace formula (`\eqref{eq: lambda}`), and
  the analytic simple-eigenvalue branch `λ(ε)` perturbed from `1`.
- `katoEigenCoeff_eq_zero_of_le`, `katoEigenCoeff_succ`, `perturbT_eigenvalue_asymptotic`:
  vanishing of `λ^{(1)} = … = λ^{(k)} = 0`, evaluation `λ^{(k+1)} = -m * k! * k^k`, and the
  asymptotic expansion `λ(ε) = 1 - m * k! * k^k * ε^{k+1} + O(ε^{k+2})`
  (`\eqref{eq: lambda expand}`).

## Source correspondence

- `main.tex` (`arXiv:2411.01468v1`), Section 4 (`\label{sec_proof}`,
  lines 706–925): `\eqref{eq: expand of T}`, `\eqref{eq: T1}`, `\eqref{eq: T23}`, `\eqref{eq:
  lambda}`,
  `\eqref{eq: def_S}`, and `\eqref{eq: lambda expand}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_01468

open scoped Matrix BigOperators

/-! ### Perturbation series expansion of `T(ε)` -/

/-- The unperturbed `(k + 1) × (k + 1)` upper-bidiagonal transition matrix `T^{(0)}` with diagonal
entries `j / k` and superdiagonal entries `1 - j / k`. -/
noncomputable def perturbT0 (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j ℓ ↦
    if j = ℓ then (j.1 : ℝ) / (k : ℝ)
    else if j.1 + 1 = ℓ.1 then 1 - (j.1 : ℝ) / (k : ℝ)
    else 0

/-- The first-order `(k + 1) × (k + 1)` tridiagonal perturbation matrix `T^{(1)}` parameterized by
`m : ℝ`. -/
def perturbT1 (k : ℕ) (m : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j ℓ ↦
    if j.1 = 0 ∧ ℓ.1 = 1 then -m
    else if j = ℓ then (j.1 : ℝ) * ((k : ℝ) - 2 * (j.1 : ℝ))
    else if j.1 + 1 = ℓ.1 then (j.1 : ℝ) * ((j.1 : ℝ) - (k : ℝ))
    else if ℓ.1 + 1 = j.1 then (j.1 : ℝ) ^ 2
    else 0

/-- The `q`-th order `(k + 1) × (k + 1)` perturbation matrix `T^{(q)}` (`q ≥ 2`), supported solely
at the `(0, 1)` entry with value `(-m) ^ q`. -/
def perturbTq (k : ℕ) (m : ℝ) (q : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j ℓ ↦ if j.1 = 0 ∧ ℓ.1 = 1 then (-m) ^ q else 0

/-- Definitional expansion of `perturbTq`. -/
theorem perturbTq_def (k : ℕ) (m : ℝ) (q : ℕ) :
    perturbTq k m q = Matrix.of fun j ℓ ↦ if j.1 = 0 ∧ ℓ.1 = 1 then (-m) ^ q else 0 := rfl

/-- The full `(k + 1) × (k + 1)` projected transition matrix `T(ε)` at perturbation parameter
`ε : ℝ` and star-leaf parameter `m : ℝ`. -/
noncomputable def perturbT (k : ℕ) (m ε : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j ℓ ↦
    if j.1 = 0 ∧ ℓ.1 = 1 then 1 / (1 + m * ε)
    else if j = ℓ then (j.1 : ℝ) / (k : ℝ) + ε * (j.1 : ℝ) * ((k : ℝ) - 2 * (j.1 : ℝ))
    else if j.1 + 1 = ℓ.1 then
      1 - (j.1 : ℝ) / (k : ℝ) + ε * (j.1 : ℝ) * ((j.1 : ℝ) - (k : ℝ))
    else if ℓ.1 + 1 = j.1 then ε * (j.1 : ℝ) ^ 2
    else 0

/-- Definitional expansion of `perturbT`. -/
theorem perturbT_def (k : ℕ) (m ε : ℝ) :
    perturbT k m ε = Matrix.of fun j ℓ ↦
      if j.1 = 0 ∧ ℓ.1 = 1 then 1 / (1 + m * ε)
      else if j = ℓ then (j.1 : ℝ) / (k : ℝ) + ε * (j.1 : ℝ) * ((k : ℝ) - 2 * (j.1 : ℝ))
      else if j.1 + 1 = ℓ.1 then
        1 - (j.1 : ℝ) / (k : ℝ) + ε * (j.1 : ℝ) * ((j.1 : ℝ) - (k : ℝ))
      else if ℓ.1 + 1 = j.1 then ε * (j.1 : ℝ) ^ 2
      else 0 := rfl

@[simp]
theorem perturbT_zero (k : ℕ) (m : ℝ) : perturbT k m 0 = perturbT0 k := by
  ext j ℓ
  by_cases h01 : j.1 = 0 ∧ ℓ.1 = 1
  · have hjl : j ≠ ℓ := fun h ↦ by have := congrArg Fin.val h; omega
    simp [perturbT, perturbT0, h01, hjl]
  · simp only [perturbT, perturbT0, Matrix.of_apply, h01, ↓reduceIte]; split_ifs <;> ring

private def basis01 (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j ℓ ↦ if j.1 = 0 ∧ ℓ.1 = 1 then 1 else 0

private lemma perturbT_sub_eq_smul_basis01 {k : ℕ} {m ε : ℝ} (hε : |m * ε| < 1) :
    perturbT k m ε - perturbT0 k - ε • perturbT1 k m =
      ((1 - (-m * ε))⁻¹ - 1 - (-m * ε)) • basis01 k := by
  ext j ℓ
  simp only [perturbT, perturbT0, perturbT1, basis01, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases h01 : j.1 = 0 ∧ ℓ.1 = 1
  · have hjl : j ≠ ℓ := fun h ↦ by have := congrArg Fin.val h; omega
    have hden : 1 + m * ε ≠ 0 := by linarith [abs_lt.mp hε]
    rw [show 1 - (-m * ε) = 1 + m * ε by ring]
    simp only [h01.1, h01.2, and_self, hjl, ↓reduceIte, inv_eq_one_div]; field_simp; ring
  · simp only [h01, ↓reduceIte, mul_zero]; split_ifs <;> ring

/-- The higher-order series `∑_{q ≥ 0} ε^{q + 2} T^{(q + 2)}` converges to
`T(ε) - T^{(0)} - ε T^{(1)}` whenever `|m * ε| < 1`. -/
theorem hasSum_perturbT {k : ℕ} {m ε : ℝ} (hε : |m * ε| < 1) :
    HasSum (fun q : ℕ ↦ ε ^ (q + 2) • perturbTq k m (q + 2))
      (perturbT k m ε - perturbT0 k - ε • perturbT1 k m) := by
  have hnorm : ‖-m * ε‖ < 1 := by rw [Real.norm_eq_abs, neg_mul, abs_neg]; exact hε
  have hgeom_full : HasSum (fun n : ℕ ↦ (-m * ε) ^ n) ((1 - (-m * ε))⁻¹) :=
    hasSum_geometric_of_norm_lt_one hnorm
  have hshift : HasSum (fun q : ℕ ↦ (-m * ε) ^ (q + 2)) ((1 - (-m * ε))⁻¹ - 1 - (-m * ε)) := by
    have h0 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (-m * ε) ^ n) 2).mpr hgeom_full
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h0
    convert h0 using 1; ring
  rw [perturbT_sub_eq_smul_basis01 hε]
  change HasSum (fun q : ℕ ↦ fun j ℓ ↦ (ε ^ (q + 2) • perturbTq k m (q + 2)) j ℓ)
    (fun j ℓ ↦ (((1 - -m * ε)⁻¹ - 1 - -m * ε) • basis01 k) j ℓ)
  rw [Pi.hasSum]; intro j; rw [Pi.hasSum]; intro ℓ
  simp only [perturbTq, basis01, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h01 : j.1 = 0 ∧ ℓ.1 = 1
  · simp only [h01, and_self, ↓reduceIte, mul_one]
    convert hshift using 1; ext q; rw [← mul_pow, mul_comm ε (-m)]
  · simp only [h01, ↓reduceIte, mul_zero]; exact hasSum_zero

/-- Power-series identity `T(ε) = T^{(0)} + ε T^{(1)} + ∑' q, ε^{q + 2} T^{(q + 2)}` for
`|m * ε| < 1`. -/
theorem perturbT_eq_tsum {k : ℕ} {m ε : ℝ} (hε : |m * ε| < 1) :
    perturbT k m ε =
      perturbT0 k + ε • perturbT1 k m + ∑' q : ℕ, ε ^ (q + 2) • perturbTq k m (q + 2) := by
  rw [(hasSum_perturbT hε).tsum_eq]; abel

/-! ### Eigenvalues, characteristic polynomial, and biorthogonal eigenvectors of `T^{(0)}` -/

/-- The right eigenvector `u^{(j)}` of `T^{(0)}` associated to eigenvalue `j / k`. -/
noncomputable def rightEigvecT0 (k : ℕ) (j : Fin (k + 1)) : Fin (k + 1) → ℝ :=
  fun r ↦ if r.1 ≤ j.1 then (Nat.choose j.1 r.1 : ℝ) / (Nat.choose k r.1 : ℝ) else 0

/-- The left eigenvector `v^{(j)}` of `T^{(0)}` associated to eigenvalue `j / k`. -/
def leftEigvecT0 (k : ℕ) (j : Fin (k + 1)) : Fin (k + 1) → ℝ :=
  fun r ↦ if j.1 ≤ r.1 then (-1 : ℝ) ^ (r.1 - j.1) * (Nat.choose (k - j.1) (r.1 - j.1) : ℝ) else 0

private lemma perturbT0_mulVec_apply (k : ℕ) (x : Fin (k + 1) → ℝ) (r : Fin (k + 1)) :
    (perturbT0 k *ᵥ x) r = ((r.1 : ℝ) / (k : ℝ)) * x r +
      if hr : r.1 < k then (1 - (r.1 : ℝ) / (k : ℝ)) * x ⟨r.1 + 1, Nat.succ_lt_succ hr⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, perturbT0, Matrix.of_apply]
  by_cases hr : r.1 < k
  · simp only [hr, ↓reduceDIte]
    let r' : Fin (k + 1) := ⟨r.1 + 1, Nat.succ_lt_succ hr⟩
    have hrr' : r ≠ r' := fun h ↦ by have := congrArg Fin.val h; simp only [r'] at this; omega
    rw [Finset.sum_eq_add r r' hrr' (fun ℓ _ ⟨h1, h2⟩ ↦ by
      have : r.1 + 1 ≠ ℓ.1 := fun heq ↦ h2 (Fin.ext heq.symm); simp [h1.symm, this])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hrr', r']
  · simp only [hr, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single r (fun ℓ _ h1 ↦ by
      have : r.1 + 1 ≠ ℓ.1 := by have := ℓ.2; omega
      simp [h1.symm, this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp

/-- Each `rightEigvecT0 k j` is a right eigenvector of `perturbT0 k` with eigenvalue `j / k`. -/
theorem perturbT0_mulVec_rightEigvecT0 {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    perturbT0 k *ᵥ rightEigvecT0 k j = ((j.1 : ℝ) / (k : ℝ)) • rightEigvecT0 k j := by
  ext r; rw [perturbT0_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  by_cases hr : r.1 < k
  · simp only [hr, ↓reduceDIte]
    by_cases hrj : r.1 < j.1
    · have hrle : r.1 ≤ j.1 := Nat.le_of_lt hrj
      have hr1le : r.1 + 1 ≤ j.1 := hrj
      simp only [rightEigvecT0, hrle, hr1le, ↓reduceIte]
      have hck : (Nat.choose k (r.1 + 1) : ℝ) * ((r.1 : ℝ) + 1) =
          (Nat.choose k r.1 : ℝ) * ((k : ℝ) - (r.1 : ℝ)) := by
        have h : ((Nat.choose k (r.1 + 1) * (r.1 + 1) : ℕ) : ℝ) =
            ((Nat.choose k r.1 * (k - r.1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq k r.1
        push_cast [Nat.cast_sub (Nat.le_of_lt hr)] at h; exact h
      have hcj : (Nat.choose j.1 (r.1 + 1) : ℝ) * ((r.1 : ℝ) + 1) =
          (Nat.choose j.1 r.1 : ℝ) * ((j.1 : ℝ) - (r.1 : ℝ)) := by
        have h : ((Nat.choose j.1 (r.1 + 1) * (r.1 + 1) : ℕ) : ℝ) =
            ((Nat.choose j.1 r.1 * (j.1 - r.1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq j.1 r.1
        push_cast [Nat.cast_sub hrle] at h; exact h
      have hck0 : (Nat.choose k r.1 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_of_lt hr)).ne'
      have hck'0 : (Nat.choose k (r.1 + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
      have hkr : (k : ℝ) - (r.1 : ℝ) ≠ 0 := by
        have : (r.1 : ℝ) < (k : ℝ) := by exact_mod_cast hr
        linarith
      have hratio : (Nat.choose j.1 (r.1 + 1) : ℝ) / (Nat.choose k (r.1 + 1) : ℝ) =
          ((Nat.choose j.1 r.1 : ℝ) / (Nat.choose k r.1 : ℝ)) *
            (((j.1 : ℝ) - (r.1 : ℝ)) / ((k : ℝ) - (r.1 : ℝ))) := by
        rw [div_mul_div_comm, div_eq_div_iff hck'0 (mul_ne_zero hck0 hkr)]
        exact mul_right_cancel₀ (by positivity : (r.1 : ℝ) + 1 ≠ 0)
          (by linear_combination hcj * ((Nat.choose k r.1 : ℝ) * ((k : ℝ) - (r.1 : ℝ))) -
            hck * ((Nat.choose j.1 r.1 : ℝ) * ((j.1 : ℝ) - (r.1 : ℝ))))
      rw [hratio]; field_simp; ring
    · by_cases hreq : r.1 = j.1
      · simp [rightEigvecT0, hreq]
      · have hrle : ¬ (r.1 ≤ j.1) := by omega
        have hr'le : ¬ (r.1 + 1 ≤ j.1) := by omega
        simp [rightEigvecT0, hrle, hr'le]
  · simp only [hr, ↓reduceDIte, add_zero]
    have hrk : r.1 = k := by have := r.2; omega
    by_cases hjk : j.1 = k
    · simp [hrk, hjk, hk0]
    · have hrle : ¬ (r.1 ≤ j.1) := by omega
      simp [rightEigvecT0, hrle]

private lemma vecMul_perturbT0_apply (k : ℕ) (x : Fin (k + 1) → ℝ) (r : Fin (k + 1)) :
    (x ᵥ* perturbT0 k) r = ((r.1 : ℝ) / (k : ℝ)) * x r +
      if hr : 0 < r.1 then
        (1 - ((r.1 - 1 : ℕ) : ℝ) / (k : ℝ)) * x ⟨r.1 - 1, by omega⟩
      else 0 := by
  simp only [Matrix.vecMul, dotProduct, perturbT0, Matrix.of_apply]
  by_cases hr : 0 < r.1
  · simp only [hr, ↓reduceDIte]
    let r' : Fin (k + 1) := ⟨r.1 - 1, by omega⟩
    have hrr' : r ≠ r' := fun h ↦ by have := congrArg Fin.val h; simp only [r'] at this; omega
    rw [Finset.sum_eq_add r r' hrr' (fun i _ ⟨h1, h2⟩ ↦ by
      have : i.1 + 1 ≠ r.1 := fun heq ↦ h2 (Fin.ext (by simp only [r']; omega)); simp [h1, this])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hsucc : r'.1 + 1 = r.1 := by simp only [r']; omega
    simp [hrr'.symm, hsucc, r']; ring
  · simp only [hr, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single r (fun i _ h1 ↦ by
      have : i.1 + 1 ≠ r.1 := by omega
      simp [h1, this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [mul_comm]

/-- Each `leftEigvecT0 k j` is a left eigenvector of `perturbT0 k` with eigenvalue `j / k`. -/
theorem vecMul_perturbT0_leftEigvecT0 {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    leftEigvecT0 k j ᵥ* perturbT0 k = ((j.1 : ℝ) / (k : ℝ)) • leftEigvecT0 k j := by
  ext r; rw [vecMul_perturbT0_apply, Pi.smul_apply, smul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hr_bound := r.2
  by_cases hr : 0 < r.1
  · simp only [hr, ↓reduceDIte]
    by_cases hjr : j.1 < r.1
    · simp only [leftEigvecT0, Nat.le_of_lt hjr, (by omega : j.1 ≤ r.1 - 1), ↓reduceIte]
      set a := r.1 - 1 - j.1; rw [show r.1 - j.1 = a + 1 by omega, pow_succ]
      have hcho : (Nat.choose (k - j.1) (a + 1) : ℝ) * ((a : ℝ) + 1) =
          (Nat.choose (k - j.1) a : ℝ) * ((k : ℝ) - ((r.1 - 1 : ℕ) : ℝ)) := by
        have h : ((Nat.choose (k - j.1) (a + 1) * (a + 1) : ℕ) : ℝ) =
            ((Nat.choose (k - j.1) a * ((k - j.1) - a) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq (k - j.1) a
        rw [show (k - j.1) - a = k - (r.1 - 1) by omega] at h
        push_cast [Nat.cast_sub (by omega : r.1 - 1 ≤ k)] at h; exact h
      have ha_cast : (r.1 : ℝ) = (j.1 : ℝ) + (a : ℝ) + 1 := by
        exact_mod_cast (by omega : r.1 = j.1 + a + 1)
      calc
        ((r.1 : ℝ) / (k : ℝ)) * ((-1 : ℝ) ^ a * -1 * (Nat.choose (k - j.1) (a + 1) : ℝ)) +
            (1 - ((r.1 - 1 : ℕ) : ℝ) / (k : ℝ)) *
              ((-1 : ℝ) ^ a * (Nat.choose (k - j.1) a : ℝ))
            = (-1 : ℝ) ^ a / (k : ℝ) *
                (((Nat.choose (k - j.1) a : ℝ) * ((k : ℝ) - ((r.1 - 1 : ℕ) : ℝ))) -
                  (r.1 : ℝ) * (Nat.choose (k - j.1) (a + 1) : ℝ)) := by field_simp; ring
        _ = (-1 : ℝ) ^ a / (k : ℝ) *
              ((Nat.choose (k - j.1) (a + 1) : ℝ) * ((a : ℝ) + 1) -
                ((j.1 : ℝ) + (a : ℝ) + 1) * (Nat.choose (k - j.1) (a + 1) : ℝ)) := by
            rw [← hcho, ← ha_cast]
        _ = ((j.1 : ℝ) / (k : ℝ)) *
              ((-1 : ℝ) ^ a * -1 * (Nat.choose (k - j.1) (a + 1) : ℝ)) := by field_simp; ring
    · by_cases hjreq : j.1 = r.1
      · have hle' : ¬ (r.1 ≤ r.1 - 1) := by omega
        simp [leftEigvecT0, hjreq, hle']
      · have hjle : ¬ (j.1 ≤ r.1) := by omega
        have hjle' : ¬ (j.1 ≤ r.1 - 1) := by omega
        simp [leftEigvecT0, hjle, hjle']
  · simp only [hr, ↓reduceDIte, add_zero]
    by_cases hj0 : j.1 = 0
    · have hr0 : r.1 = 0 := by omega
      simp [hr0, hj0]
    · have hjle : ¬ (j.1 ≤ r.1) := by omega
      simp [leftEigvecT0, hjle]

/-- Biorthogonality relation `v^{(i)} ⬝ᵥ u^{(j)} = δ_{i, j} / choose k j` for `1 ≤ k`. -/
theorem dotProduct_leftEigvecT0_rightEigvecT0 {k : ℕ} (hk : 1 ≤ k) (i j : Fin (k + 1)) :
    dotProduct (leftEigvecT0 k i) (rightEigvecT0 k j) =
      if i = j then (Nat.choose k j.1 : ℝ)⁻¹ else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, dotProduct]
    rw [Finset.sum_eq_single i (fun r _ hri ↦ by
      have : i.1 ≠ r.1 := fun h ↦ hri (Fin.ext h.symm)
      by_cases hir : i.1 ≤ r.1
      · have hrj : ¬ (r.1 ≤ i.1) := by omega
        simp [leftEigvecT0, rightEigvecT0, hir, hrj]
      · simp [leftEigvecT0, hir]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [leftEigvecT0, rightEigvecT0]
  · simp only [hij, ↓reduceIte]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have heig_ne : (i.1 : ℝ) / (k : ℝ) ≠ (j.1 : ℝ) / (k : ℝ) := fun heq ↦ hij (Fin.ext (by
      have h1 : (i.1 : ℝ) = (j.1 : ℝ) := by
        have := congrArg (· * (k : ℝ)) heq; simpa [div_mul_cancel₀ _ hk0] using this
      exact_mod_cast h1))
    have h1 : ((i.1 : ℝ) / (k : ℝ)) * dotProduct (leftEigvecT0 k i) (rightEigvecT0 k j) =
        ((j.1 : ℝ) / (k : ℝ)) * dotProduct (leftEigvecT0 k i) (rightEigvecT0 k j) := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← vecMul_perturbT0_leftEigvecT0 hk i,
        ← Matrix.dotProduct_mulVec, perturbT0_mulVec_rightEigvecT0 hk j, dotProduct_smul,
        smul_eq_mul]
    exact (mul_eq_zero.mp (by linarith : ((i.1 : ℝ) / (k : ℝ) - (j.1 : ℝ) / (k : ℝ)) *
      dotProduct (leftEigvecT0 k i) (rightEigvecT0 k j) = 0)).resolve_left
      (sub_ne_zero.mpr heig_ne)

/-- The characteristic polynomial of the upper-triangular matrix `perturbT0 k` is
`∏_{j=0}^k (X - j / k)`. -/
theorem charpoly_perturbT0 (k : ℕ) :
    (perturbT0 k).charpoly =
      ∏ j : Fin (k + 1), (Polynomial.X - Polynomial.C ((j.1 : ℝ) / (k : ℝ))) := by
  have hut : (perturbT0 k).IsUpperTriangular := fun i j hij ↦ by
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : i.1 + 1 ≠ j.1 := by have : j.1 < i.1 := hij; omega
    simp [perturbT0, Matrix.of_apply, h1, h2]
  rw [Matrix.charpoly_of_isUpperTriangular _ hut]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [perturbT0, Matrix.of_apply]

/-- At `j = k`, `rightEigvecT0 k (Fin.last k)` is the all-ones vector `[1, …, 1]ᵀ`. -/
theorem rightEigvecT0_last (k : ℕ) : rightEigvecT0 k (Fin.last k) = fun _ ↦ 1 := by
  ext r; have hr : r.1 ≤ k := Nat.le_of_lt_succ r.2
  have hpos : (Nat.choose k r.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  simp [rightEigvecT0, hr, div_self hpos]

/-- At `j = k`, `leftEigvecT0 k (Fin.last k)` is the coordinate vector `[0, …, 0, 1]`. -/
theorem leftEigvecT0_last (k : ℕ) : leftEigvecT0 k (Fin.last k) = Pi.single (Fin.last k) 1 := by
  ext r; by_cases hr : r = Fin.last k
  · subst hr; simp [leftEigvecT0]
  · have hlt : r.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ r.2) (fun h ↦ hr (Fin.ext h))
    have hle : ¬ (k ≤ r.1) := by omega
    simp [leftEigvecT0, hle, hr]

/-! ### Reduced resolvent `S` and Kato perturbation expansion -/

private lemma mulVec_vecMulVec {n R : Type*} [Fintype n] [CommSemiring R] (u v w : n → R) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMul_vecMulVec {n R : Type*} [Fintype n] [CommSemiring R] (u v w : n → R) :
    w ᵥ* Matrix.vecMulVec u v = (w ⬝ᵥ u) • v := by
  ext j; simp only [Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The reduced resolvent `S` of `T^{(0)}` at eigenvalue `1` (`\eqref{eq: def_S}`). -/
noncomputable def reducedResolventT0 (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  -∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j ≠ Fin.last k),
    ((1 - (j.1 : ℝ) / (k : ℝ))⁻¹ * (Nat.choose k j.1 : ℝ)) •
      Matrix.vecMulVec (rightEigvecT0 k j) (leftEigvecT0 k j)

/-- `reducedResolventT0 k` annihilates the right eigenvector `u = [1, …, 1]ᵀ`. -/
theorem reducedResolventT0_mulVec_one {k : ℕ} (hk : 1 ≤ k) :
    reducedResolventT0 k *ᵥ (fun _ ↦ 1) = 0 := by
  rw [← rightEigvecT0_last k, reducedResolventT0, Matrix.neg_mulVec, Matrix.sum_mulVec,
    Finset.sum_eq_zero fun x hx ↦ ?_, neg_zero]
  rw [Matrix.smul_mulVec, mulVec_vecMulVec,
    dotProduct_leftEigvecT0_rightEigvecT0 hk x (Fin.last k)]
  simp [(Finset.mem_filter.mp hx).2]

/-- `reducedResolventT0 k` annihilates the left eigenvector `v = [0, …, 0, 1]`. -/
theorem vecMul_reducedResolventT0_last {k : ℕ} (hk : 1 ≤ k) :
    (Pi.single (Fin.last k) (1 : ℝ)) ᵥ* reducedResolventT0 k = 0 := by
  rw [← leftEigvecT0_last k, reducedResolventT0, Matrix.vecMul_neg, Matrix.vecMul_sum,
    Finset.sum_eq_zero fun x hx ↦ ?_, neg_zero]
  rw [Matrix.vecMul_smul, vecMul_vecMulVec,
    dotProduct_leftEigvecT0_rightEigvecT0 hk (Fin.last k) x]
  simp [(Finset.mem_filter.mp hx).2.symm]

private lemma reducedResolventT0_mulVec_rightEigvecT0 {k : ℕ} (hk : 1 ≤ k)
    {i : Fin (k + 1)} (hi : i ≠ Fin.last k) :
    reducedResolventT0 k *ᵥ rightEigvecT0 k i =
      -((1 - (i.1 : ℝ) / (k : ℝ))⁻¹) • rightEigvecT0 k i := by
  rw [reducedResolventT0, Matrix.neg_mulVec, Matrix.sum_mulVec]
  have himem : i ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j ≠ Fin.last k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by
      rw [Matrix.smul_mulVec, mulVec_vecMulVec, dotProduct_leftEigvecT0_rightEigvecT0 hk j i]
      simp [hji])
    (fun h ↦ absurd himem h)]
  rw [Matrix.smul_mulVec, mulVec_vecMulVec, dotProduct_leftEigvecT0_rightEigvecT0 hk i i]
  simp only [↓reduceIte, smul_smul, neg_smul]
  have hpos : (Nat.choose k i.1 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.2)).ne'
  congr 1; field_simp

private lemma eq_of_mulVec_rightEigvecT0 (k : ℕ)
    {A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : ∀ j : Fin (k + 1), A *ᵥ rightEigvecT0 k j = B *ᵥ rightEigvecT0 k j) : A = B := by
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun r j : Fin (k + 1) ↦ rightEigvecT0 k j r
  have hut : U.IsUpperTriangular := fun r j hjr ↦ by
    have hle : ¬ (r.1 ≤ j.1) := not_le.mpr hjr
    simp only [U, Matrix.of_apply, rightEigvecT0, hle, ↓reduceIte]
  have hunit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hut,
      isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    have hpos : (Nat.choose k j.1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.2)).ne'
    simp [U, Matrix.of_apply, rightEigvecT0, hpos]
  exact hunit.mul_right_cancel (by
    ext r j; simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (h j) r)

/-- Fundamental resolvent relation `(T^{(0)} - 1) S = 1 - |u⟩⟨v|`. -/
theorem perturbT0_sub_one_mul_reducedResolventT0 {k : ℕ} (hk : 1 ≤ k) :
    (perturbT0 k - 1) * reducedResolventT0 k =
      1 - Matrix.vecMulVec (fun _ ↦ 1) (Pi.single (Fin.last k) 1) := by
  refine eq_of_mulVec_rightEigvecT0 k fun j ↦ ?_
  rw [← Matrix.mulVec_mulVec]
  by_cases hj : j = Fin.last k
  · subst hj; rw [rightEigvecT0_last, reducedResolventT0_mulVec_one hk, Matrix.mulVec_zero,
      Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec]; simp
  · rw [reducedResolventT0_mulVec_rightEigvecT0 hk hj, Matrix.mulVec_smul,
      Matrix.sub_mulVec, perturbT0_mulVec_rightEigvecT0 hk j, Matrix.one_mulVec]
    nth_rw 2 [← one_smul ℝ (rightEigvecT0 k j)]
    rw [← sub_smul, smul_smul]
    have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h ↦ hj (Fin.ext h))
    have hne : 1 - (j.1 : ℝ) / (k : ℝ) ≠ 0 := by
      have : (j.1 : ℝ) / (k : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)
      linarith
    have hcoeff : -((1 - (j.1 : ℝ) / (k : ℝ))⁻¹) * ((j.1 : ℝ) / (k : ℝ) - 1) = 1 := by
      rw [show (j.1 : ℝ) / (k : ℝ) - 1 = -(1 - (j.1 : ℝ) / (k : ℝ)) by ring,
        neg_mul_neg, inv_mul_cancel₀ hne]
    rw [hcoeff, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec,
      ← leftEigvecT0_last k, dotProduct_leftEigvecT0_rightEigvecT0 hk (Fin.last k) j]
    simp [Ne.symm hj]

/-- Right-sided resolvent relation `S (T^{(0)} - 1) = 1 - |u⟩⟨v|`. -/
theorem reducedResolventT0_mul_perturbT0_sub_one {k : ℕ} (hk : 1 ≤ k) :
    reducedResolventT0 k * (perturbT0 k - 1) =
      1 - Matrix.vecMulVec (fun _ ↦ 1) (Pi.single (Fin.last k) 1) := by
  refine eq_of_mulVec_rightEigvecT0 k fun j ↦ ?_
  rw [← Matrix.mulVec_mulVec]
  by_cases hj : j = Fin.last k
  · subst hj; rw [Matrix.sub_mulVec, perturbT0_mulVec_rightEigvecT0 hk (Fin.last k),
      Matrix.one_mulVec, rightEigvecT0_last, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    simp [div_self hk0]
  · rw [Matrix.sub_mulVec, perturbT0_mulVec_rightEigvecT0 hk j, Matrix.one_mulVec]
    nth_rw 2 [← one_smul ℝ (rightEigvecT0 k j)]
    rw [← sub_smul, Matrix.mulVec_smul, reducedResolventT0_mulVec_rightEigvecT0 hk hj, smul_smul]
    have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h ↦ hj (Fin.ext h))
    have hne : 1 - (j.1 : ℝ) / (k : ℝ) ≠ 0 := by
      have : (j.1 : ℝ) / (k : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)
      linarith
    have hcoeff : ((j.1 : ℝ) / (k : ℝ) - 1) * -((1 - (j.1 : ℝ) / (k : ℝ))⁻¹) = 1 := by
      rw [show (j.1 : ℝ) / (k : ℝ) - 1 = -(1 - (j.1 : ℝ) / (k : ℝ)) by ring,
        neg_mul_neg, mul_inv_cancel₀ hne]
    rw [hcoeff, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec,
      ← leftEigvecT0_last k, dotProduct_leftEigvecT0_rightEigvecT0 hk (Fin.last k) j]
    simp [Ne.symm hj]

/-- The reduced resolvent `reducedResolventT0 k` is upper triangular. -/
theorem reducedResolventT0_upperTriangular {k : ℕ} {i j : Fin (k + 1)} (hij : j.1 < i.1) :
    reducedResolventT0 k i j = 0 := by
  simp only [reducedResolventT0, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, neg_eq_zero]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hir : i.1 ≤ r.1
  · have hrj : ¬ (r.1 ≤ j.1) := by omega
    simp [leftEigvecT0, hrj]
  · simp [rightEigvecT0, hir]

/-- Diagonal entries of `reducedResolventT0 k` (`\eqref{eq: def_S}`): `-(1 - j / k)⁻¹` for `j < k`
and `0` for `j = k`. -/
theorem reducedResolventT0_diag {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    reducedResolventT0 k j j =
      if j = Fin.last k then 0 else -((1 - (j.1 : ℝ) / (k : ℝ))⁻¹) := by
  simp only [reducedResolventT0, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  by_cases hj : j = Fin.last k
  · simp only [hj, ↓reduceIte, neg_eq_zero]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrne : r ≠ Fin.last k := (Finset.mem_filter.mp hr).2
    have hlt : r.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ r.2) (fun h ↦ hrne (Fin.ext h))
    have hle : ¬ (k ≤ r.1) := by omega
    simp [rightEigvecT0, hle]
  · simp only [hj, ↓reduceIte]
    have hjmem : j ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ r ≠ Fin.last k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [Finset.sum_eq_single j (fun r _ hrj ↦ by
      by_cases hjr : j.1 ≤ r.1
      · have hrj' : ¬ (r.1 ≤ j.1) := fun hle ↦ hrj (Fin.ext (Nat.le_antisymm hle hjr))
        simp [leftEigvecT0, hrj']
      · simp [rightEigvecT0, hjr]) (fun h ↦ absurd hjmem h)]
    have hpos : (Nat.choose k j.1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.2)).ne'
    simp only [rightEigvecT0, leftEigvecT0, le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one,
      one_div, Nat.sub_self, pow_zero, Nat.choose_zero_right, mul_one]
    field_simp

/-- The `ν`-th perturbation operator `T^{(ν)}` in Kato's series (`\eqref{eq: expand of T}`). -/
noncomputable def katoTMat (k : ℕ) (m : ℝ) (ν : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  match ν with
  | 0 => perturbT0 k
  | 1 => perturbT1 k m
  | ν + 2 => perturbTq k m (ν + 2)

/-- Definitional expansion of `katoTMat`. -/
theorem katoTMat_def (k : ℕ) (m : ℝ) (ν : ℕ) :
    katoTMat k m ν = match ν with
      | 0 => perturbT0 k | 1 => perturbT1 k m | ν + 2 => perturbTq k m (ν + 2) := rfl

/-- The resolvent power `S^{(\omega)}` in Kato's series (`\eqref{eq: Sn}`): `-|u⟩⟨v|` at `ω = 0`
and `S^ω` at `ω ≥ 1`. -/
noncomputable def katoSMat (k : ℕ) (ω : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  match ω with
  | 0 => -Matrix.vecMulVec (fun _ ↦ 1) (Pi.single (Fin.last k) 1)
  | r + 1 => reducedResolventT0 k ^ (r + 1)

/-- Definitional expansion of `katoSMat`. -/
theorem katoSMat_def (k : ℕ) (ω : ℕ) :
    katoSMat k ω = match ω with
      | 0 => -Matrix.vecMulVec (fun _ ↦ 1) (Pi.single (Fin.last k) 1)
      | r + 1 => reducedResolventT0 k ^ (r + 1) := rfl

/-- The `n`-th Kato perturbation coefficient `λ^{(n)}` (`n ≥ 1`) for the simple eigenvalue `1` of
`T^{(0)}` (`\eqref{eq: lambda}`). -/
noncomputable def katoEigenCoeff (k : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 n,
    ((-1 : ℝ) ^ p / (p : ℝ)) *
      ∑ ν ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.Icc 1 n).filter
          (fun ν ↦ ∑ i : Fin p, ν i = n),
        ∑ ω ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.Icc 0 p).filter
            (fun ω ↦ ∑ i : Fin p, ω i = p - 1),
          Matrix.trace ((List.ofFn fun i : Fin p ↦ katoTMat k m (ν i) * katoSMat k (ω i)).prod)

/-- Definitional expansion of `katoEigenCoeff`. -/
theorem katoEigenCoeff_def (k : ℕ) (m : ℝ) (n : ℕ) :
    katoEigenCoeff k m n =
      ∑ p ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ p / (p : ℝ)) *
        ∑ ν ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.Icc 1 n).filter
            (fun ν ↦ ∑ i : Fin p, ν i = n),
          ∑ ω ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.Icc 0 p).filter
              (fun ω ↦ ∑ i : Fin p, ω i = p - 1),
            Matrix.trace ((List.ofFn fun i : Fin p ↦ katoTMat k m (ν i) * katoSMat k (ω i)).prod) :=
  rfl

/-! ### Recursive power series and Kato trace identity -/

/-- Recursive pair `(λ^{(n)}, u^{(n)})` of Kato perturbation series coefficients at order `n`
(`(0, 0)` at `n = 0`), satisfying `T(ε) (1 + ∑_{n ≥ 1} ε^n u^{(n)}) = (1 + ∑_{n ≥ 1} ε^n λ^{(n)})
(1 + ∑_{n ≥ 1} ε^n u^{(n)})`. -/
noncomputable def katoSeriesPair (k : ℕ) (m : ℝ) : ℕ → ℝ × (Fin (k + 1) → ℝ)
  | 0 => (0, 0)
  | n + 1 =>
    (∑ q ∈ (Finset.Icc 1 (n + 1)).attach,
        dotProduct (Pi.single (Fin.last k) 1)
          (katoTMat k m q.1 *ᵥ
            (if n + 1 - q.1 = 0 then (fun _ ↦ 1) else (katoSeriesPair k m (n + 1 - q.1)).2)),
      (∑ r ∈ (Finset.Icc 1 n).attach,
          (katoSeriesPair k m r.1).1 •
            (reducedResolventT0 k *ᵥ (katoSeriesPair k m (n + 1 - r.1)).2)) -
        (∑ q ∈ (Finset.Icc 1 (n + 1)).attach,
          reducedResolventT0 k *ᵥ
            (katoTMat k m q.1 *ᵥ
              (if n + 1 - q.1 = 0 then (fun _ ↦ 1) else (katoSeriesPair k m (n + 1 - q.1)).2))))
termination_by n => n
decreasing_by
  · have := (Finset.mem_Icc.mp q.2).1; omega
  · have := (Finset.mem_Icc.mp r.2).2; omega
  · have := (Finset.mem_Icc.mp r.2).1; omega
  · have := (Finset.mem_Icc.mp q.2).1; omega

/-- Base case `katoSeriesPair k m 0 = (0, 0)`. -/
theorem katoSeriesPair_zero (k : ℕ) (m : ℝ) : katoSeriesPair k m 0 = (0, 0) := by
  rw [katoSeriesPair]

/-- Recursive formula for `katoSeriesPair k m (n + 1)`. -/
theorem katoSeriesPair_succ (k : ℕ) (m : ℝ) (n : ℕ) :
    katoSeriesPair k m (n + 1) =
      (∑ q ∈ Finset.Icc 1 (n + 1),
          dotProduct (Pi.single (Fin.last k) 1)
            (katoTMat k m q *ᵥ
              (if n + 1 - q = 0 then (fun _ ↦ 1) else (katoSeriesPair k m (n + 1 - q)).2)),
        (∑ r ∈ Finset.Icc 1 n,
            (katoSeriesPair k m r).1 •
              (reducedResolventT0 k *ᵥ (katoSeriesPair k m (n + 1 - r)).2)) -
          (∑ q ∈ Finset.Icc 1 (n + 1),
            reducedResolventT0 k *ᵥ
              (katoTMat k m q *ᵥ
                (if n + 1 - q = 0 then (fun _ ↦ 1) else (katoSeriesPair k m (n + 1 - q)).2)))) := by
  rw [katoSeriesPair.eq_2,
    Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun q ↦
      dotProduct (Pi.single (Fin.last k) 1)
        (katoTMat k m q *ᵥ
          (if n + 1 - q = 0 then (fun _ ↦ 1) else (katoSeriesPair k m (n + 1 - q)).2))),
    Finset.sum_attach (Finset.Icc 1 n) (fun r ↦
      (katoSeriesPair k m r).1 • (reducedResolventT0 k *ᵥ (katoSeriesPair k m (n + 1 - r)).2)),
    Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun q ↦
      reducedResolventT0 k *ᵥ
        (katoTMat k m q *ᵥ
          (if n + 1 - q = 0 then (fun _ ↦ 1) else (katoSeriesPair k m (n + 1 - q)).2)))]

/-- Orthogonality of each eigenvector correction `(katoSeriesPair k m n).2` to
`v = [0, …, 0, 1]`. -/
theorem katoSeriesPair_last_eq_zero {k : ℕ} (hk : 1 ≤ k) (m : ℝ) (n : ℕ) :
    (katoSeriesPair k m n).2 (Fin.last k) = 0 := by
  rcases n with _ | n
  · rw [katoSeriesPair_zero]; simp
  · rw [katoSeriesPair_succ]
    have hzero : ∀ y : Fin (k + 1) → ℝ, (reducedResolventT0 k *ᵥ y) (Fin.last k) = 0 := fun y ↦ by
      have hv := congrArg (fun f ↦ dotProduct f y) (vecMul_reducedResolventT0_last hk)
      rw [← Matrix.dotProduct_mulVec] at hv; simpa using hv
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hzero, mul_zero, Finset.sum_const_zero, sub_self]

private lemma inv_sq_sum_bound (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 1 := by
  suffices h : ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1) by
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have ht : (1 : ℝ) / ((m : ℝ) + 1 + 1) ^ 2 ≤
        1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at ih ⊢; linarith

private lemma katoTMat_entry_bound (k : ℕ) (m : ℝ) {q : ℕ} (hq : 1 ≤ q) (i j : Fin (k + 1)) :
    |katoTMat k m q i j| ≤ (|m| + ((k : ℝ) + 1) ^ 2 + 1) ^ q := by
  have hi : (i.1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt i.2
  have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ |m| := abs_nonneg m
  have hsq0 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := sq_nonneg _
  rcases q with _ | _ | q
  · omega
  · rw [katoTMat.eq_2, pow_one]; simp only [perturbT1, Matrix.of_apply]
    split_ifs
    · rw [abs_neg]; linarith
    · rw [abs_mul, abs_of_nonneg hi0]
      have hik : (i.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.2
      have h2 : |(k : ℝ) - 2 * (i.1 : ℝ)| ≤ (k : ℝ) + 1 := by rw [abs_le]; constructor <;> linarith
      linarith [mul_le_mul hi h2 (abs_nonneg _) (by positivity),
        show ((k : ℝ) + 1) * ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ 2 by ring]
    · rw [abs_mul, abs_of_nonneg hi0]
      have h2 : |(i.1 : ℝ) - (k : ℝ)| ≤ (k : ℝ) + 1 := by rw [abs_le]; constructor <;> linarith
      linarith [mul_le_mul hi h2 (abs_nonneg _) (by positivity),
        show ((k : ℝ) + 1) * ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ 2 by ring]
    · rw [abs_pow, abs_of_nonneg hi0]
      linarith [pow_le_pow_left₀ hi0 hi 2]
    · simp only [abs_zero]; positivity
  · rw [katoTMat.eq_3]; simp only [perturbTq, Matrix.of_apply]
    split_ifs
    · rw [abs_pow, abs_neg]; gcongr; linarith
    · simp only [abs_zero]; positivity

private lemma inv_sq_conv_bound (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (((r : ℝ) + 1) ^ 2 * (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2) ≤
      8 / ((n + 1 : ℝ) + 1) ^ 2 := by
  have h1 := inv_sq_sum_bound n
  have hrev : ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2 =
      ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 :=
    Finset.sum_bij (fun r _ ↦ n + 1 - r)
      (fun _ hr ↦ by
        rcases Finset.mem_Icc.mp hr with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ h1 _ h2 _ ↦ by
        rcases Finset.mem_Icc.mp h1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp h2 with ⟨_, _⟩; omega)
      (fun r hr ↦ by
        rcases Finset.mem_Icc.mp hr with ⟨_, _⟩
        exact ⟨n + 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  calc
    ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (((r : ℝ) + 1) ^ 2 * (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2)
        ≤ ∑ r ∈ Finset.Icc 1 n, (4 / ((n + 1 : ℝ) + 1) ^ 2) *
            (1 / ((r : ℝ) + 1) ^ 2 + 1 / (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_; rcases Finset.mem_Icc.mp hr with ⟨_, _⟩
          have hmax : ((n + 1 : ℝ) + 1) ^ 2 ≤ 4 * ((r : ℝ) + 1) ^ 2 ∨
              ((n + 1 : ℝ) + 1) ^ 2 ≤ 4 * (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2 := by
            by_cases hhalf : n + 2 ≤ 2 * (r + 1)
            · left; have hc : ((n + 2 : ℕ) : ℝ) ≤ ((2 * (r + 1) : ℕ) : ℝ) := by exact_mod_cast hhalf
              push_cast at hc; nlinarith
            · right; have hc : ((n + 2 : ℕ) : ℝ) ≤ ((2 * (n + 1 - r + 1) : ℕ) : ℝ) := by
                exact_mod_cast (by omega : n + 2 ≤ 2 * (n + 1 - r + 1))
              push_cast at hc; nlinarith
          rcases hmax with hm | hm
          · rw [mul_add]; refine le_add_of_nonneg_of_le (by positivity) ?_
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [show (0 : ℝ) < (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2 by positivity]
          · rw [mul_add]; refine le_add_of_le_of_nonneg ?_ (by positivity)
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [show (0 : ℝ) < ((r : ℝ) + 1) ^ 2 by positivity]
    _ = (4 / ((n + 1 : ℝ) + 1) ^ 2) *
          (∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 +
            ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (4 / ((n + 1 : ℝ) + 1) ^ 2) * 2 := by
          rw [hrev]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8 / ((n + 1 : ℝ) + 1) ^ 2 := by ring

/-- Geometric upper bound on the Kato perturbation coefficients `(katoSeriesPair k m n).1` and
`(katoSeriesPair k m n).2`, establishing absolute convergence for small `|ε|`. -/
theorem katoSeriesPair_bound (k : ℕ) (m : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n : ℕ,
      |(katoSeriesPair k m n).1| ≤ R ^ n / (((n : ℝ) + 1) ^ 2 * (16 *
          ((∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |reducedResolventT0 k i j|) + 1) ^ 2)) ∧
        ∀ i : Fin (k + 1), |(katoSeriesPair k m n).2 i| ≤ R ^ n / ((n : ℝ) + 1) ^ 2 := by
  set BT : ℝ := |m| + ((k : ℝ) + 1) ^ 2 + 1
  set BS : ℝ := (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |reducedResolventT0 k i j|) + 1
  set R : ℝ := 128 * ((k : ℝ) + 1) * BS ^ 2 * BT + 1
  have hBT1 : 1 ≤ BT := by linarith [abs_nonneg m, sq_nonneg ((k : ℝ) + 1)]
  have hBS1 : 1 ≤ BS := by
    linarith [show 0 ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |reducedResolventT0 k i j| from
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hR1 : 1 ≤ R := by linarith [show 0 ≤ 128 * ((k : ℝ) + 1) * BS ^ 2 * BT by positivity]
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  refine ⟨R, hR1, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · rw [katoSeriesPair_zero]; simp only [Nat.cast_zero, zero_add, one_pow, one_mul, pow_zero,
        abs_zero, Pi.zero_apply, div_one]; exact ⟨by positivity, fun _ ↦ zero_le_one⟩
    · have hS_mul : ∀ (y : Fin (k + 1) → ℝ) (C : ℝ), (∀ j, |y j| ≤ C) →
          ∀ i, |(reducedResolventT0 k *ᵥ y) i| ≤ BS * C := fun y C hy i ↦ by
        have hle : ∑ j, |reducedResolventT0 k i j| ≤ BS := by
          linarith [Finset.single_le_sum (f := fun i' ↦ ∑ j, |reducedResolventT0 k i' j|)
            (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)]
        simp only [Matrix.mulVec, dotProduct]
        have hsum_le : ∑ j, |reducedResolventT0 k i j * y j| ≤
            ∑ j, |reducedResolventT0 k i j| * C :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans hsum_le ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hle (le_trans (abs_nonneg _) (hy i))
      have hgeom : ∀ m : ℕ, ∑ q ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ q ≤ 1 := fun m ↦ by
        suffices h : ∑ q ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ q = 1 - (1 / 2 : ℝ) ^ m by
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm, pow_succ]; ring
      have hT_mul : ∀ q ∈ Finset.Icc 1 (n + 1), ∀ i,
          |(katoTMat k m q *ᵥ
            (if n + 1 - q = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m (n + 1 - q)).2)) i| ≤
              (1 / 2 : ℝ) ^ q * (R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * (16 * BS ^ 2))) := by
        intro q hq i; rcases Finset.mem_Icc.mp hq with ⟨hq1, hqn⟩; set d := n + 1 - q
        have hu_bound : ∀ j, |(if d = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m d).2) j| ≤
            R ^ d / ((d : ℝ) + 1) ^ 2 := fun j ↦ by
          by_cases hd0 : d = 0
          · simp [hd0]
          · simp only [hd0, ↓reduceIte]; exact (ih d (by omega)).2 j
        have hstep : |(katoTMat k m q *ᵥ
            (if d = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m d).2)) i| ≤
              ((k : ℝ) + 1) * BT ^ q * (R ^ d / ((d : ℝ) + 1) ^ 2) := by
          calc
            |∑ j, katoTMat k m q i j *
                (if d = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m d).2) j|
                ≤ ∑ _j : Fin (k + 1), BT ^ q * (R ^ d / ((d : ℝ) + 1) ^ 2) :=
                  le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ by
                    rw [abs_mul]; exact mul_le_mul (katoTMat_entry_bound k m hq1 i j)
                      (hu_bound j) (abs_nonneg _) (by positivity))
            _ = ((k : ℝ) + 1) * BT ^ q * (R ^ d / ((d : ℝ) + 1) ^ 2) := by simp [mul_assoc]
        have hBT_le : BT ≤ R / 32 := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 32 * BT ≤ (128 * (((k : ℝ) + 1) * BS ^ 2)) * BT := mul_le_mul_of_nonneg_right
            (by linarith [mul_le_mul hk1 (one_le_pow₀ hBS1 (n := 2)) zero_le_one (by positivity)])
            (by positivity)
          linarith [show (128 * (((k : ℝ) + 1) * BS ^ 2)) * BT =
            128 * ((k : ℝ) + 1) * BS ^ 2 * BT by ring]
        have hBSR : ((k : ℝ) + 1) * BT ≤ R / (128 * BS ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [show 128 * BS ^ 2 * (((k : ℝ) + 1) * BT) =
            128 * ((k : ℝ) + 1) * BS ^ 2 * BT by ring]
        have hBTq : ((k : ℝ) + 1) * BT ^ q ≤ R ^ q / (4 * 32 ^ q * BS ^ 2) := by
          set q' := q - 1; have hqsplit : q = q' + 1 := (Nat.sub_add_cancel hq1).symm
          calc
            ((k : ℝ) + 1) * BT ^ q = (((k : ℝ) + 1) * BT) * BT ^ q' := by
              rw [hqsplit, pow_succ']; ring
            _ ≤ (R / (128 * BS ^ 2)) * (R / 32) ^ q' :=
                  mul_le_mul hBSR (pow_le_pow_left₀ (by positivity) hBT_le q')
                    (by positivity) (by positivity)
            _ = R ^ q / (4 * 32 ^ q * BS ^ 2) := by
                  rw [div_pow, div_mul_div_comm, ← pow_succ', ← hqsplit]
                  have : 128 * BS ^ 2 * 32 ^ q' = 4 * 32 ^ q * BS ^ 2 := by
                    rw [hqsplit, pow_succ']; ring
                  rw [this]
        have hratio : ((n + 1 : ℝ) + 1) ≤ ((q : ℝ) + 1) * ((d : ℝ) + 1) := by
          have hcast : ((n + 2 : ℕ) : ℝ) ≤ (((q + 1) * (d + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by nlinarith [hq1, show q + d = n + 1 by omega] :
              n + 2 ≤ (q + 1) * (d + 1))
          push_cast at hcast; linarith
        have hq4 : ((q : ℝ) + 1) ^ 2 ≤ 4 ^ q := by
          clear hstep hBT_le hBSR hBTq hratio ih hu_bound hq hq1 hqn d
          induction q with
          | zero => norm_num
          | succ q ihq =>
            push_cast; have h1 : (1 : ℝ) ≤ 4 ^ q := one_le_pow₀ (by norm_num)
            have hlin : (q : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
            linarith [show ((q : ℝ) + 1 + 1) ^ 2 =
                ((q : ℝ) + 1) ^ 2 + 2 * ((q : ℝ) + 1) + 1 by ring,
              show (4 : ℝ) ^ (q + 1) = 4 * 4 ^ q by ring]
        have h32 : (4 : ℝ) ^ q * (4 * 2 ^ q) ≤ 32 ^ q := by
          rcases q with _ | q; · omega
          · rw [show (32 : ℝ) = 4 * (4 * 2) by norm_num, mul_pow, mul_pow, ← mul_assoc]
            have h4 : (4 : ℝ) ≤ 4 ^ (q + 1) := by
              have : (1 : ℝ) ≤ 4 ^ q := one_le_pow₀ (by norm_num)
              linarith [show (4 : ℝ) ^ (q + 1) = 4 * 4 ^ q by ring]
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h4 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (q + 1)))
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (q + 1))
        have hsq : ((n + 1 : ℝ) + 1) ^ 2 ≤ 4 ^ q * ((d : ℝ) + 1) ^ 2 :=
          le_trans (pow_le_pow_left₀ (by positivity) hratio 2)
            (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hq4 (by positivity))
        calc
          |(katoTMat k m q *ᵥ
              (if d = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m d).2)) i|
              ≤ (R ^ q / (4 * 32 ^ q * BS ^ 2)) * (R ^ d / ((d : ℝ) + 1) ^ 2) :=
                le_trans hstep (mul_le_mul_of_nonneg_right hBTq (by positivity))
          _ = R ^ (n + 1) / (4 * 32 ^ q * BS ^ 2 * ((d : ℝ) + 1) ^ 2) := by
                rw [div_mul_div_comm, ← pow_add, show q + d = n + 1 by omega]
          _ ≤ (1 / 2 : ℝ) ^ q * (R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * (16 * BS ^ 2))) := by
                rw [one_div, inv_pow, inv_mul_eq_div, div_div]
                refine div_le_div_of_nonneg_left (pow_nonneg hR0 (n + 1)) (by positivity) ?_
                have hstep1 : ((n + 1 : ℝ) + 1) ^ 2 * (4 * 2 ^ q) ≤ 32 ^ q * ((d : ℝ) + 1) ^ 2 :=
                  le_trans (mul_le_mul_of_nonneg_right hsq (by positivity))
                    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h32 (by positivity))
                have hmul :=
                  mul_le_mul_of_nonneg_right hstep1 (show (0 : ℝ) ≤ 4 * BS ^ 2 by positivity)
                linarith [show 4 * 32 ^ q * BS ^ 2 * ((d : ℝ) + 1) ^ 2 =
                    32 ^ q * ((d : ℝ) + 1) ^ 2 * (4 * BS ^ 2) by ring,
                  show ((n + 1 : ℝ) + 1) ^ 2 * (4 * 2 ^ q) * (4 * BS ^ 2) =
                    2 ^ q * (((n + 1 : ℝ) + 1) ^ 2 * (16 * BS ^ 2)) by ring]
      simp only [katoSeriesPair_succ]; push_cast
      have hδ : |∑ q ∈ Finset.Icc 1 (n + 1), dotProduct (Pi.single (Fin.last k) (1 : ℝ))
          (katoTMat k m q *ᵥ
            (if n + 1 - q = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m (n + 1 - q)).2))| ≤
            R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * (16 * BS ^ 2)) := by
        simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        calc
          |∑ q ∈ Finset.Icc 1 (n + 1), _|
              ≤ (∑ q ∈ Finset.Icc 1 (n + 1), (1 / 2 : ℝ) ^ q) *
                  (R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * (16 * BS ^ 2))) := by
                rw [Finset.sum_mul]; exact le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun q hq ↦ hT_mul q hq (Fin.last k))
          _ ≤ R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * (16 * BS ^ 2)) := by
                nlinarith [hgeom (n + 1),
                  show 0 ≤ R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * (16 * BS ^ 2)) by positivity]
      refine ⟨hδ, fun i ↦ ?_⟩
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hBSle : BS / (16 * BS ^ 2) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hpart1 : |∑ r ∈ Finset.Icc 1 n,
          (katoSeriesPair k m r).1 *
            (reducedResolventT0 k *ᵥ (katoSeriesPair k m (n + 1 - r)).2) i| ≤
            R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2) := by
        calc
          |∑ r ∈ Finset.Icc 1 n, _|
              ≤ ∑ r ∈ Finset.Icc 1 n, (R ^ (n + 1) / 16) *
                  (1 / (((r : ℝ) + 1) ^ 2 * (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2)) := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r hr ↦ ?_)
                rcases Finset.mem_Icc.mp hr with ⟨_, _⟩; rw [abs_mul]
                refine le_trans (mul_le_mul (ih r (by omega)).1
                  (hS_mul _ _ (ih (n + 1 - r) (by omega)).2 i) (abs_nonneg _) (by positivity)) ?_
                have hpow : R ^ r * R ^ (n + 1 - r) = R ^ (n + 1) := by
                  rw [← pow_add, show r + (n + 1 - r) = n + 1 by omega]
                have hrearr : (R ^ r / (((r : ℝ) + 1) ^ 2 * (16 * BS ^ 2))) *
                    (BS * (R ^ (n + 1 - r) / (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2)) =
                    (BS / (16 * BS ^ 2)) * (R ^ r * R ^ (n + 1 - r)) *
                      (1 / (((r : ℝ) + 1) ^ 2 * (((n + 1 - r : ℕ) : ℝ) + 1) ^ 2)) := by
                  field_simp
                rw [hrearr, hpow]
                exact mul_le_mul_of_nonneg_right
                  (by nlinarith [pow_nonneg hR0 (n + 1)]) (by positivity)
          _ ≤ (R ^ (n + 1) / 16) * (8 / ((n + 1 : ℝ) + 1) ^ 2) := by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (inv_sq_conv_bound n) (by positivity)
          _ = R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2) := by field_simp; norm_num
      have hpart2 : |∑ q ∈ Finset.Icc 1 (n + 1),
          (reducedResolventT0 k *ᵥ (katoTMat k m q *ᵥ
            (if n + 1 - q = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m (n + 1 - q)).2))) i| ≤
              R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2) := by
        calc
          |∑ q ∈ Finset.Icc 1 (n + 1), _|
              ≤ (∑ q ∈ Finset.Icc 1 (n + 1), (1 / 2 : ℝ) ^ q) *
                  (R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2)) := by
                rw [Finset.sum_mul]; refine le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun q hq ↦ le_trans (hS_mul _ _ (hT_mul q hq) i) ?_)
                have hrearr : BS * ((1 / 2 : ℝ) ^ q *
                    (R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * (16 * BS ^ 2)))) =
                    (1 / 2 : ℝ) ^ q * ((BS / (16 * BS ^ 2)) *
                      (R ^ (n + 1) / ((n + 1 : ℝ) + 1) ^ 2)) := by field_simp
                rw [hrearr]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have h2 : (BS / (16 * BS ^ 2)) * (R ^ (n + 1) / ((n + 1 : ℝ) + 1) ^ 2) ≤
                    (1 / 2) * (R ^ (n + 1) / ((n + 1 : ℝ) + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                linarith [show (1 / 2 : ℝ) * (R ^ (n + 1) / ((n + 1 : ℝ) + 1) ^ 2) =
                  R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2) by field_simp]
          _ ≤ R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2) := by
                nlinarith [hgeom (n + 1),
                  show 0 ≤ R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2) by positivity]
      have hhalf : R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2) +
          R ^ (n + 1) / (((n + 1 : ℝ) + 1) ^ 2 * 2) = R ^ (n + 1) / ((n + 1 : ℝ) + 1) ^ 2 := by
        field_simp; norm_num
      exact le_trans (abs_sub _ _) (by linarith [add_le_add hpart1 hpart2])

/-! ### Leading nonzero Kato coefficient and asymptotic expansion (`\eqref{eq: lambda expand}`) -/

private def StepBounded {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (d : ℕ) : Prop :=
  ∀ i j : Fin (k + 1), d + j.1 < i.1 → A i j = 0

private lemma stepBounded_one (k : ℕ) :
    StepBounded (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) 0 := fun i j hij ↦ by
  have hne : i ≠ j := fun h ↦ by subst h; simp at hij
  simp [hne]

private lemma stepBounded_mul {k d₁ d₂ : ℕ} {A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hA : StepBounded A d₁) (hB : StepBounded B d₂) : StepBounded (A * B) (d₁ + d₂) := by
  intro i j hij; simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases h1 : d₁ + r.1 < i.1
  · rw [hA i r h1, zero_mul]
  · rw [hB r j (by omega), mul_zero]

private lemma stepBounded_pow {k d : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hA : StepBounded A d) (r : ℕ) : StepBounded (A ^ r) (r * d) := by
  induction r with
  | zero => simpa using stepBounded_one k
  | succ r ih => rw [pow_succ, show (r + 1) * d = r * d + d by ring]; exact stepBounded_mul ih hA

private lemma stepBounded_katoTMat (k : ℕ) (m : ℝ) {ν : ℕ} (hν : 1 ≤ ν) :
    StepBounded (katoTMat k m ν) (if ν = 1 then 1 else 0) := by
  intro i j hij
  rcases ν with _ | _ | ν
  · omega
  · rw [katoTMat.eq_2]; simp only [↓reduceIte] at hij
    have h01 : ¬ (i = 0 ∧ j.1 = 1) := fun h ↦ by have : i.1 = 0 := congrArg Fin.val h.1; omega
    have hij' : i ≠ j := fun h ↦ by subst h; omega
    have hsucc : i.1 + 1 ≠ j.1 := by omega
    have hpred : j.1 + 1 ≠ i.1 := by omega
    simp [perturbT1, Matrix.of_apply, h01, hij', hsucc, hpred]
  · rw [katoTMat.eq_3]
    split_ifs at hij with h
    · omega
    · simp only [zero_add] at hij
      have h01 : ¬ (i = 0 ∧ j.1 = 1) := fun h ↦ by have : i.1 = 0 := congrArg Fin.val h.1; omega
      simp [perturbTq, Matrix.of_apply, h01]

private lemma stepBounded_katoSMat (k : ℕ) {ω : ℕ} (hω : 1 ≤ ω) :
    StepBounded (katoSMat k ω) 0 := by
  rcases ω with _ | r
  · omega
  · have h1 : StepBounded (reducedResolventT0 k) 0 := fun _ _ hij ↦
      reducedResolventT0_upperTriangular (by omega)
    rw [katoSMat.eq_2]; simpa using stepBounded_pow h1 (r + 1)

private lemma katoTMat_mulVec_one {k : ℕ} (hk : 1 ≤ k) (m : ℝ) {ν : ℕ} (hν : 1 ≤ ν) :
    katoTMat k m ν *ᵥ (fun _ ↦ 1) = (-m) ^ ν • Pi.single 0 1 := by
  have hk1 : (1 : Fin (k + 1)).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hne01 : (0 : Fin (k + 1)) ≠ 1 := fun h ↦ by
    have h0 := congrArg Fin.val h; rw [Fin.val_zero, hk1] at h0; omega
  rcases ν with _ | _ | ν
  · omega
  · rw [katoTMat.eq_2, pow_one]; ext i
    simp only [Matrix.mulVec, dotProduct, perturbT1, Matrix.of_apply, mul_one,
      Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_add (0 : Fin (k + 1)) 1 hne01 (fun j _ ⟨h1, h2⟩ ↦ by
        have : j.1 ≠ 1 := fun h ↦ h2 (Fin.ext (h.trans hk1.symm)); simp [h1.symm, this])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
        Fin.val_zero, hk1]
      simp
    · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp only [hi0, Pi.single_eq_of_ne, ne_eq, not_false_eq_true, mul_zero]
      let f (j : Fin (k + 1)) : ℝ :=
        if i = j then (i.1 : ℝ) * ((k : ℝ) - 2 * (i.1 : ℝ))
        else if i.1 + 1 = j.1 then (i.1 : ℝ) * ((i.1 : ℝ) - (k : ℝ))
        else if j.1 + 1 = i.1 then (i.1 : ℝ) ^ 2 else 0
      rw [Finset.sum_congr rfl fun j _ ↦ show (if i.1 = 0 ∧ j.1 = 1 then -m else f j) = f j from
        ite_eq_right (fun h ↦ hi0' h.1)]
      change ∑ j, f j = 0
      let ip : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
      have h1 : ip ≠ i := fun h ↦ by have := congrArg Fin.val h; simp only [ip] at this; omega
      have hip : f ip = (i.1 : ℝ) ^ 2 := by
        have hs : i.1 + 1 ≠ ip.1 := by simp only [ip]; omega
        have hp : ip.1 + 1 = i.1 := by simp only [ip]; omega
        simp [f, h1.symm, hs, hp]
      have hi_eq : f i = (i.1 : ℝ) * ((k : ℝ) - 2 * (i.1 : ℝ)) := by simp [f]
      by_cases hik : i.1 < k
      · let is_ : Fin (k + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hik⟩
        have h2 : ip ≠ is_ := fun h ↦ by
          have := congrArg Fin.val h; simp only [ip, is_] at this; omega
        have h3 : i ≠ is_ := fun h ↦ by have := congrArg Fin.val h; simp only [is_] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ip),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ i⟩),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨h3.symm, Finset.mem_erase.mpr ⟨h2.symm, Finset.mem_univ is_⟩⟩)]
        have hrest : ∑ j ∈ ((Finset.univ.erase ip).erase i).erase is_, f j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            simp only [Finset.mem_erase] at hj
            have hjs : i.1 + 1 ≠ j.1 := fun heq ↦ hj.1 (Fin.ext (by simp only [is_]; omega))
            have hjp : j.1 + 1 ≠ i.1 := fun heq ↦ hj.2.2.1 (Fin.ext (by simp only [ip]; omega))
            simp [f, hj.2.1.symm, hjs, hjp]
        have his_eq : f is_ = (i.1 : ℝ) * ((i.1 : ℝ) - (k : ℝ)) := by
          have hs : i.1 + 1 = is_.1 := rfl; simp [f, h3, hs]
        rw [hip, hi_eq, his_eq, hrest]; ring
      · rw [Finset.sum_eq_add ip i h1 (fun j _ ⟨hjp, hji⟩ ↦ by
          have hjs : i.1 + 1 ≠ j.1 := by have := j.2; omega
          have hjp' : j.1 + 1 ≠ i.1 := fun heq ↦ hjp (Fin.ext (by simp only [ip]; omega))
          simp [f, hji.symm, hjs, hjp'])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
          hip, hi_eq, (by exact_mod_cast (by have := i.2; omega : i.1 = k) : (i.1 : ℝ) = k)]
        ring
  · rw [katoTMat.eq_3]; ext i
    simp only [Matrix.mulVec, dotProduct, perturbTq, Matrix.of_apply, mul_one,
      Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_single (1 : Fin (k + 1)) (fun j _ hj1 ↦ by
        have hjv1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext (h.trans hk1.symm)); simp [hjv1])
        (fun h ↦ absurd (Finset.mem_univ _) h), hk1]
      simp
    · simp [hi0]

private noncomputable def katoWordProd (k : ℕ) (m : ℝ) (L : List (ℕ × ℕ)) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (L.map fun x ↦ katoTMat k m x.1 * katoSMat k x.2).prod

private lemma katoWordProd_append (k : ℕ) (m : ℝ) (L₁ L₂ : List (ℕ × ℕ)) :
    katoWordProd k m (L₁ ++ L₂) = katoWordProd k m L₁ * katoWordProd k m L₂ := by
  simp [katoWordProd, List.map_append, List.prod_append]

private lemma katoWordProd_insert_zero_last_zero (k : ℕ) (m : ℝ)
    (L₁ L₂ : List (ℕ × ℕ)) (ν : ℕ) :
    katoWordProd k m (L₁ ++ (ν, 0) :: L₂) (Fin.last k) 0 =
      -(((katoWordProd k m L₁ * katoTMat k m ν) *ᵥ (fun _ ↦ (1 : ℝ))) (Fin.last k) *
        katoWordProd k m L₂ (Fin.last k) 0) := by
  rw [katoWordProd_append, show ((ν, 0) :: L₂) = [(ν, 0)] ++ L₂ from rfl, katoWordProd_append]
  have hxmat : katoWordProd k m [(ν, 0)] =
      -(katoTMat k m ν *
        Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (Pi.single (Fin.last k) (1 : ℝ))) := by
    simp [katoWordProd, katoSMat]
  rw [hxmat, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.vecMulVec (fun _ ↦ 1) (Pi.single (Fin.last k) 1)
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := katoWordProd k m L₁ * katoTMat k m ν
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := katoWordProd k m L₂
  change -((A * P) * B) (Fin.last k) 0 = -((A *ᵥ (fun _ ↦ 1)) (Fin.last k) * B (Fin.last k) 0)
  congr 1
  simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.mulVec,
    dotProduct, mul_one, one_mul]
  calc
    ∑ j, (∑ r, A (Fin.last k) r * (if j = Fin.last k then 1 else 0)) * B j 0
        = ∑ j, (if j = Fin.last k then (∑ r, A (Fin.last k) r) * B j 0 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = Fin.last k <;> simp [hj]
    _ = (∑ r, A (Fin.last k) r) * B (Fin.last k) 0 := by simp

private lemma katoWordProd_last_zero_eq_zero {k : ℕ} (m : ℝ)
    (L : List (ℕ × ℕ)) (hν : ∀ x ∈ L, 1 ≤ x.1) (hlen : L.length < k) :
    katoWordProd k m L (Fin.last k) 0 = 0 := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    subst hn
    by_cases hpos : ∀ x ∈ L, 1 ≤ x.2
    · have hsb : StepBounded (katoWordProd k m L) L.length := by
        clear hlen ih
        induction L with
        | nil => simpa [katoWordProd] using stepBounded_one k
        | cons x xs ihs =>
          simp only [katoWordProd, List.map_cons, List.prod_cons, List.length_cons]
          have h1 := stepBounded_mul (stepBounded_katoTMat k m (hν x (List.mem_cons_self ..)))
            (stepBounded_katoSMat k (hpos x (List.mem_cons_self ..)))
          have h2 : StepBounded (katoTMat k m x.1 * katoSMat k x.2) 1 := fun i j hij ↦ by
            apply h1 i j; split_ifs at hij ⊢ <;> omega
          have h3 := stepBounded_mul h2 (ihs (fun y hy ↦ hν y (List.mem_cons_of_mem _ hy))
            (fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)))
          rwa [Nat.add_comm 1 xs.length] at h3
      exact hsb (Fin.last k) 0 (by simp; omega)
    · push Not at hpos; rcases hpos with ⟨x, hxmem, hx0⟩
      rcases List.append_of_mem hxmem with ⟨L₁, L₂, rfl⟩
      rcases x with ⟨νx, ωx⟩
      have hx2 : ωx = 0 := by omega
      subst hx2
      rw [katoWordProd_insert_zero_last_zero,
        ih L₂.length (by simp; omega) L₂ (fun y hy ↦ hν y (by simp [hy]))
          (by simp at hlen ⊢; omega) rfl, mul_zero, neg_zero]

private lemma trace_katoWord_rotate {k : ℕ} (hk : 1 ≤ k) (m : ℝ) {p : ℕ}
    (ν ω : Fin p → ℕ) (q : Fin p) (hνq : 1 ≤ ν q) (hωq : ω q = 0) :
    Matrix.trace ((List.ofFn fun i : Fin p ↦ katoTMat k m (ν i) * katoSMat k (ω i)).prod) =
      -((-m) ^ (ν q) *
        katoWordProd k m
          ((List.ofFn fun i : Fin p ↦ (ν i, ω i)).drop (q.1 + 1) ++
            (List.ofFn fun i : Fin p ↦ (ν i, ω i)).take q.1) (Fin.last k) 0) := by
  let L := List.ofFn fun i : Fin p ↦ (ν i, ω i)
  have hprod : (List.ofFn fun i : Fin p ↦ katoTMat k m (ν i) * katoSMat k (ω i)).prod =
      katoWordProd k m L := by simp [katoWordProd, L, List.map_ofFn, Function.comp_def]
  have hL : L = (L.take q.1 ++ [(ν q, 0)]) ++ L.drop (q.1 + 1) := by
    have hq_lt : q.1 < L.length := by simp [L]
    have hget : L[q.1]'hq_lt = (ν q, 0) := by rw [List.getElem_ofFn]; exact Prod.ext rfl hωq
    conv_lhs => rw [← List.take_append_drop (q.1 + 1) L, List.take_add_one,
      List.getElem?_eq_getElem hq_lt, hget]
    rfl
  rw [hprod, hL, katoWordProd_append, Matrix.trace_mul_comm, katoWordProd_append,
    ← Matrix.mul_assoc, ← katoWordProd_append]
  have hlast_mat : katoWordProd k m [(ν q, 0)] =
      -(katoTMat k m (ν q) *
        Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (Pi.single (Fin.last k) (1 : ℝ))) := by
    simp [katoWordProd, katoSMat]
  rw [hlast_mat, Matrix.mul_neg, Matrix.trace_neg]
  congr 1
  have hmul : katoWordProd k m (L.drop (q.1 + 1) ++ L.take q.1) *
      (katoTMat k m (ν q) *
        Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (Pi.single (Fin.last k) (1 : ℝ))) =
      Matrix.vecMulVec (katoWordProd k m (L.drop (q.1 + 1) ++ L.take q.1) *ᵥ
        (katoTMat k m (ν q) *ᵥ (fun _ ↦ (1 : ℝ)))) (Pi.single (Fin.last k) (1 : ℝ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hmul, Matrix.trace_vecMulVec, katoTMat_mulVec_one hk m hνq, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_single, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (0 : Fin (k + 1)) (fun _ _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [L]

private lemma kato_prod_T1_S_last_zero {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    ((perturbT1 k m * reducedResolventT0 k) ^ k) (Fin.last k) 0 =
      (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) * (k : ℝ) ^ k := by
  let A := perturbT1 k m * reducedResolventT0 k
  have hA_sb : StepBounded A 1 := by
    simpa [A, katoTMat, katoSMat] using
      stepBounded_mul (stepBounded_katoTMat k m le_rfl) (stepBounded_katoSMat k le_rfl)
  have hA_sub : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k),
      A ⟨j, Nat.lt_succ_of_le hjk⟩ ⟨j - 1, by omega⟩ =
        -(j : ℝ) ^ 2 * ((k : ℝ) / ((k : ℝ) - ((j - 1 : ℕ) : ℝ))) := by
    intro j hj1 hjk
    let jF : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hjk⟩
    let jmF : Fin (k + 1) := ⟨j - 1, by omega⟩
    simp only [A, Matrix.mul_apply]
    rw [Finset.sum_eq_single jmF (fun r _ hrjm ↦ by
      by_cases h1 : r.1 < j - 1
      · have h1' : StepBounded (perturbT1 k m) 1 := by
          simpa [katoTMat] using stepBounded_katoTMat k m le_rfl
        rw [h1' jF r (by simp [jF]; omega), zero_mul]
      · have h2 : jmF.1 < r.1 := by
          have : r.1 ≠ j - 1 := fun heq ↦ hrjm (Fin.ext (by simp [jmF, heq]))
          simp [jmF]; omega
        rw [reducedResolventT0_upperTriangular h2, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hT : perturbT1 k m jF jmF = (j : ℝ) ^ 2 := by
      have h01 : ¬ (jF.1 = 0 ∧ jmF.1 = 1) := by simp [jF]; omega
      have hne : jF ≠ jmF := fun h ↦ by have := congrArg Fin.val h; simp [jF, jmF] at this; omega
      simp [perturbT1, Matrix.of_apply, h01, hne, (by simp [jF, jmF]; omega : jF.1 + 1 ≠ jmF.1),
        (by simp [jF, jmF]; omega : jmF.1 + 1 = jF.1), jF]
    have hS : reducedResolventT0 k jmF jmF = -((1 - ((j - 1 : ℕ) : ℝ) / (k : ℝ))⁻¹) := by
      have hne : jmF ≠ Fin.last k := fun h ↦ by
        have := congrArg Fin.val h; simp [jmF] at this; omega
      rw [reducedResolventT0_diag hk jmF]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hT, hS]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hden : (k : ℝ) - ((j - 1 : ℕ) : ℝ) ≠ 0 := by
      have : ((j - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : j - 1 < k)
      linarith
    field_simp
  have hpow : ∀ (r : ℕ) (hr : r ≤ k), (A ^ r) ⟨r, Nat.lt_succ_of_le hr⟩ 0 =
      ∏ j ∈ Finset.Icc 1 r, (-(j : ℝ) ^ 2 * ((k : ℝ) / ((k : ℝ) - ((j - 1 : ℕ) : ℝ)))) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', Matrix.mul_apply, Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1)]
      let rF : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le (by omega)⟩
      rw [Finset.sum_eq_single rF (fun j _ hjr ↦ by
        by_cases h1 : j.1 < r
        · rw [hA_sb ⟨r + 1, Nat.lt_succ_of_le hr⟩ j (by simp; omega), zero_mul]
        · have : j.1 ≠ r := fun heq ↦ hjr (Fin.ext (by simp [rF, heq]))
          rw [stepBounded_pow hA_sb r j 0 (by simp; omega), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hstep := hA_sub (r + 1) (by omega) hr; simp only [Nat.add_sub_cancel] at hstep
      rw [hstep, ihr (by omega), mul_comm]; rfl
  have hfact : ∀ n : ℕ, ∏ j ∈ Finset.Icc 1 n, (j : ℝ) = (Nat.factorial n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ihn, Nat.factorial_succ,
        Nat.cast_mul]; ring
  change (A ^ k) (Fin.last k) 0 = _
  rw [show (Fin.last k : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ from rfl, hpow k le_rfl,
    Finset.prod_congr rfl (fun (j : ℕ) _ ↦ show -(j : ℝ) ^ 2 *
      ((k : ℝ) / ((k : ℝ) - ((j - 1 : ℕ) : ℝ))) =
      ((-1 : ℝ) * ((j : ℝ) ^ 2 * (k : ℝ))) / ((k : ℝ) - ((j - 1 : ℕ) : ℝ)) by ring),
    Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  have hden_fact : ∏ j ∈ Finset.Icc 1 k, ((k : ℝ) - ((j - 1 : ℕ) : ℝ)) = (Nat.factorial k : ℝ) := by
    rw [← hfact k]
    refine Finset.prod_bij (fun j _ ↦ k + 1 - j)
      (fun _ hj ↦ by
        rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ h1 _ h2 _ ↦ by
        rcases Finset.mem_Icc.mp h1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp h2 with ⟨_, _⟩; omega)
      (fun r hr ↦ by
        rcases Finset.mem_Icc.mp hr with ⟨_, _⟩
        exact ⟨k + 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
        have hcast : ((k - (j - 1) : ℕ) : ℝ) = ((k + 1 - j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - (j - 1) = k + 1 - j)
        push_cast [Nat.cast_sub (by omega : j - 1 ≤ k)] at hcast; exact hcast)
  simp only [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hfact k, hden_fact]
  have hfact_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

private lemma trace_katoWord_zero_of_lt {k : ℕ} (hk : 1 ≤ k) (m : ℝ) {p : ℕ} (hp1 : 1 ≤ p)
    (hpk : p ≤ k) (ν ω : Fin p → ℕ) (hν : ∀ i : Fin p, 1 ≤ ν i)
    (hω : ∑ i : Fin p, ω i = p - 1) :
    Matrix.trace ((List.ofFn fun i : Fin p ↦ katoTMat k m (ν i) * katoSMat k (ω i)).prod) = 0 := by
  have hω_zero : ∃ q : Fin p, ω q = 0 := by
    by_contra hall; push Not at hall
    have hge : ∑ i : Fin p, 1 ≤ ∑ i : Fin p, ω i :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (hall i)
    simp at hge; omega
  rcases hω_zero with ⟨q, hωq⟩
  rw [trace_katoWord_rotate hk m ν ω q (hν q) hωq]
  let L := List.ofFn fun i : Fin p ↦ (ν i, ω i)
  have hlen : (L.drop (q.1 + 1) ++ L.take q.1).length < k := by simp [L]; have := q.2; omega
  have hν_rem : ∀ x ∈ L.drop (q.1 + 1) ++ L.take q.1, 1 ≤ x.1 := fun x hx ↦ by
    have hxL : x ∈ L := (List.mem_append.mp hx).elim List.mem_of_mem_drop List.mem_of_mem_take
    rcases List.mem_ofFn.mp hxL with ⟨i, rfl⟩; exact hν i
  rw [katoWordProd_last_zero_eq_zero m _ hν_rem hlen, mul_zero, neg_zero]

/-- Vanishing of the first `k` Kato perturbation coefficients: `λ^{(1)} = … = λ^{(k)} = 0`
for `1 ≤ k` (`\eqref{eq: lambda expand}`). -/
theorem katoEigenCoeff_eq_zero_of_le {k : ℕ} (hk : 1 ≤ k) (m : ℝ) {n : ℕ}
    (_hn1 : 1 ≤ n) (hnk : n ≤ k) : katoEigenCoeff k m n = 0 := by
  simp only [katoEigenCoeff]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hpn⟩
  rw [Finset.sum_eq_zero fun ν hν ↦ Finset.sum_eq_zero fun ω hω ↦
    trace_katoWord_zero_of_lt hk m hp1 (by omega) ν ω
      (fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hν).1 i)).1)
      (Finset.mem_filter.mp hω).2, mul_zero]

/-- Evaluation of the leading nonzero Kato coefficient `λ^{(k+1)} = -m * k! * k^k`
(`\eqref{eq: lambda expand}`). -/
theorem katoEigenCoeff_succ {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    katoEigenCoeff k m (k + 1) = -m * (Nat.factorial k : ℝ) * (k : ℝ) ^ k := by
  rw [katoEigenCoeff, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  have hlow : ∑ p ∈ Finset.Icc 1 k, ((-1 : ℝ) ^ p / (p : ℝ)) *
      ∑ ν ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.Icc 1 (k + 1)).filter
        (fun ν ↦ ∑ i : Fin p, ν i = k + 1),
      ∑ ω ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.Icc 0 p).filter
        (fun ω ↦ ∑ i : Fin p, ω i = p - 1),
        Matrix.trace
          ((List.ofFn fun i : Fin p ↦ katoTMat k m (ν i) * katoSMat k (ω i)).prod) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rcases Finset.mem_Icc.mp hp with ⟨hp1, hpk⟩
      rw [Finset.sum_eq_zero fun ν hν ↦ Finset.sum_eq_zero fun ω hω ↦
        trace_katoWord_zero_of_lt hk m hp1 hpk ν ω
          (fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hν).1 i)).1)
          (Finset.mem_filter.mp hω).2, mul_zero]
  rw [hlow, zero_add]
  let ν₁ : Fin (k + 1) → ℕ := fun _ ↦ 1
  have hν_single : (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 1 (k + 1)).filter
      (fun ν ↦ ∑ i : Fin (k + 1), ν i = k + 1) = {ν₁} := by
    ext ν; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨hmem, hsum⟩ ↦ funext fun i ↦ by_contra fun hne ↦ ?_,
      fun h ↦ h ▸ ⟨fun _ ↦ ⟨le_rfl, Nat.le_add_left 1 k⟩, by simp [ν₁]⟩⟩
    have hne1 : ν i ≠ 1 := by simpa [ν₁] using hne
    have hmem_i : 1 ≤ ν i := (hmem i).1
    have hgt : ∑ j : Fin (k + 1), 1 < ∑ j : Fin (k + 1), ν j :=
      Finset.sum_lt_sum (f := fun _ ↦ 1) (g := ν) (fun j _ ↦ (hmem j).1)
        ⟨i, Finset.mem_univ i, by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hgt
    rw [hsum] at hgt; omega
  rw [hν_single, Finset.sum_singleton]
  let ωOf (q : Fin (k + 1)) : Fin (k + 1) → ℕ := fun i ↦ if i = q then 0 else 1
  have hω_eval : ∑ ω ∈ (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 0 (k + 1)).filter
      (fun ω ↦ ∑ i : Fin (k + 1), ω i = k + 1 - 1),
      Matrix.trace
        ((List.ofFn fun i : Fin (k + 1) ↦ katoTMat k m (ν₁ i) * katoSMat k (ω i)).prod) =
      ∑ q : Fin (k + 1),
        Matrix.trace
          ((List.ofFn fun i : Fin (k + 1) ↦ katoTMat k m 1 * katoSMat k (ωOf q i)).prod) := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.image ωOf)]
    · rw [Finset.sum_image fun q₁ _ q₂ _ heq ↦ by
        have h0 := congrFun heq q₁
        simp only [ωOf, ↓reduceIte] at h0; split_ifs at h0 with hq; exact hq]
    · intro ω hω; rcases Finset.mem_image.mp hω with ⟨q, _, rfl⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, ωOf]
      refine ⟨fun i ↦ by split_ifs <;> omega, ?_⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
      simp [Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1,
        Finset.card_erase_of_mem (Finset.mem_univ q)]
    · intro ω hω hnot
      have hω_sum := (Finset.mem_filter.mp hω).2
      have hzero : ∃ q : Fin (k + 1), ω q = 0 := by
        by_contra hall; push Not at hall
        have hge : ∑ i : Fin (k + 1), 1 ≤ ∑ i : Fin (k + 1), ω i :=
          Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (hall i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at hge
        omega
      rcases hzero with ⟨q, hωq⟩
      have hex_second : ∃ r : Fin (k + 1), r ≠ q ∧ ω r = 0 := by
        by_contra hall; push Not at hall; apply hnot
        refine Finset.mem_image.mpr ⟨q, Finset.mem_univ q, funext fun i ↦ ?_⟩
        by_cases hiq : i = q
        · simp [ωOf, hiq, hωq]
        · have hi_mem : i ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hiq, Finset.mem_univ i⟩
          have hsum_eq := hω_sum
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), hωq, zero_add,
            ← Finset.add_sum_erase _ _ hi_mem] at hsum_eq
          have hge2 : ∑ j ∈ (Finset.univ.erase q).erase i, 1 ≤
              ∑ j ∈ (Finset.univ.erase q).erase i, ω j :=
            Finset.sum_le_sum fun j hj ↦ Nat.one_le_iff_ne_zero.mpr
              (hall j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1)
          simp only [Finset.sum_const, Finset.card_erase_of_mem hi_mem,
            Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel, smul_eq_mul, mul_one] at hge2
          have := hall i hiq; simp [ωOf, hiq]; omega
      rcases hex_second with ⟨r, hrq, hωr⟩
      rw [trace_katoWord_rotate hk m ν₁ ω q le_rfl hωq]
      let L := List.ofFn fun i : Fin (k + 1) ↦ (ν₁ i, ω i)
      let R := L.drop (q.1 + 1) ++ L.take q.1
      have hmem_r : (1, 0) ∈ R := by
        by_cases hlt : r.1 < q.1
        · exact List.mem_append_right _ (List.mem_iff_getElem.mpr
            ⟨r.1, by simp only [L, List.length_take, List.length_ofFn]; have := r.2; omega,
              by rw [List.getElem_take]; simp only [L, List.getElem_ofFn, ν₁, hωr]⟩)
        · have hgt : q.1 < r.1 := by have : r.1 ≠ q.1 := fun heq ↦ hrq (Fin.ext heq); omega
          exact List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨r.1 - (q.1 + 1),
            by simp only [L, List.length_drop, List.length_ofFn]; have := r.2; omega, by
              rw [List.getElem_drop]
              simp only [show q.1 + 1 + (r.1 - (q.1 + 1)) = r.1 by omega, L,
                List.getElem_ofFn, ν₁, hωr]⟩)
      rcases List.append_of_mem hmem_r with ⟨M₁, M₂, hM⟩
      change -((-m) ^ ν₁ q * katoWordProd k m R (Fin.last k) 0) = 0
      rw [hM, katoWordProd_insert_zero_last_zero, katoWordProd_last_zero_eq_zero m M₂ (fun x hx ↦ by
        have hxR : x ∈ R := by rw [hM]; simp [hx]
        have hxL : x ∈ L := (List.mem_append.mp hxR).elim List.mem_of_mem_drop List.mem_of_mem_take
        rcases List.mem_ofFn.mp hxL with ⟨i, rfl⟩; simp [ν₁]) (by
          have h1 : R.length = k := by simp only [R, L, List.length_append, List.length_drop,
            List.length_take, List.length_ofFn]; omega
          rw [hM] at h1; simp at h1; omega), mul_zero, neg_zero, mul_zero, neg_zero]
  rw [hω_eval]
  have hterm_q : ∀ q : Fin (k + 1),
      Matrix.trace
        ((List.ofFn fun i : Fin (k + 1) ↦ katoTMat k m 1 * katoSMat k (ωOf q i)).prod) =
        m * ((perturbT1 k m * reducedResolventT0 k) ^ k) (Fin.last k) 0 := fun q ↦ by
    rw [trace_katoWord_rotate hk m (fun _ ↦ 1) (ωOf q) q le_rfl (by simp [ωOf])]
    let L := List.ofFn fun i : Fin (k + 1) ↦ (1, ωOf q i)
    let R := L.drop (q.1 + 1) ++ L.take q.1
    change -((-m) ^ 1 * katoWordProd k m R (Fin.last k) 0) = _
    have hrem_eq : katoWordProd k m R = (perturbT1 k m * reducedResolventT0 k) ^ k := by
      have hall1 : ∀ x ∈ R, x = (1, 1) := fun x hx ↦ by
        by_cases h2 : x ∈ L.drop (q.1 + 1)
        · rcases List.mem_iff_getElem.mp h2 with ⟨idx, hidx, rfl⟩
          simp only [L, List.length_drop, List.length_ofFn] at hidx
          have hqidx : q.1 + 1 + idx ≠ q.1 := by omega
          rw [List.getElem_drop]; simp only [L, List.getElem_ofFn, ωOf, Prod.mk.injEq, true_and]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hqidx
        · rcases List.mem_iff_getElem.mp ((List.mem_append.mp hx).resolve_left h2) with
            ⟨idx, hidx, rfl⟩
          simp only [L, List.length_take, List.length_ofFn] at hidx
          have hqidx : idx ≠ q.1 := by omega
          rw [List.getElem_take]; simp only [L, List.getElem_ofFn, ωOf, Prod.mk.injEq, true_and]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hqidx
      have hlen_r : R.length = k := by
        simp only [R, L, List.length_append, List.length_drop, List.length_take,
          List.length_ofFn]; omega
      rw [List.eq_replicate_iff.mpr ⟨hlen_r, hall1⟩]
      simp [katoWordProd, katoTMat, katoSMat, List.map_replicate, List.prod_replicate]
    rw [hrem_eq]; ring
  simp_rw [hterm_q]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    kato_prod_T1_S_last_zero hk m]
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow2 : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring, pow_add, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) *
      (m * ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ) * (k : ℝ) ^ k)))
      = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * m * (Nat.factorial k : ℝ) * (k : ℝ) ^ k *
          (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by ring
    _ = -m * (Nat.factorial k : ℝ) * (k : ℝ) ^ k := by rw [hpow2, div_self hk1_ne]; ring

/-- Leading-order asymptotic expansion `λ(ε) = 1 - m * k! * k^k * ε^{k+1} + O(ε^{k+2})` as `ε → 0⁺`
for `1 ≤ k` and `m > 0` (`\eqref{eq: lambda expand}`). -/
theorem perturbT_eigenvalue_asymptotic_of_branch {k : ℕ} (hk : 1 ≤ k) (m : ℝ)
    (ε₁ : ℝ) (lam : ℝ → ℝ) (hε₁ : 0 < ε₁)
    (hser : ∀ ε, |ε| < ε₁ →
      HasSum (fun n : ℕ ↦ ε ^ n * (if n = 0 then 1 else katoEigenCoeff k m n)) (lam ε))
    (hbound : ∃ R : ℝ, 1 ≤ R ∧ ∀ n : ℕ, |katoEigenCoeff k m n| ≤ R ^ n) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧ ε₀ ≤ ε₁ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        |lam ε - (1 - m * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * ε ^ (k + 1))| ≤
          C * ε ^ (k + 2) := by
  rcases hbound with ⟨R, hR1, hRbound⟩
  refine ⟨min ε₁ (1 / (2 * R)), 2 * R ^ (k + 2), lt_min hε₁ (by positivity), by positivity,
    min_le_left _ _, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε1 : |ε| < ε₁ := by rw [abs_of_pos hε_pos]; exact lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεR : ε * R < 1 / 2 := by
    have hlt : ε < 1 / (2 * R) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hlt; linarith
  have hs := (hasSum_nat_add_iff
    (f := fun n : ℕ ↦ ε ^ n * (if n = 0 then 1 else katoEigenCoeff k m n)) (k + 2)).mpr
    (by rw [sub_add_cancel]; exact hser ε hε1)
  have hhead : ∑ n ∈ Finset.range (k + 2), ε ^ n * (if n = 0 then 1 else katoEigenCoeff k m n) =
      1 - m * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * ε ^ (k + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero fun n hn ↦ by
      rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        katoEigenCoeff_eq_zero_of_le hk m (by omega) (by have := Finset.mem_range.mp hn; omega),
        mul_zero]]
    simp only [zero_add, ↓reduceIte,
      ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)), katoEigenCoeff_succ hk m]
    ring
  rw [hhead] at hs
  have hdom : HasSum (fun n : ℕ ↦ (ε * R) ^ (k + 2) * (1 / 2 : ℝ) ^ n)
      (2 * R ^ (k + 2) * ε ^ (k + 2)) := by
    convert (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)).mul_left ((ε * R) ^ (k + 2)) using 1
    have : (1 - 1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [this, mul_pow]; ring
  have hterm_bound : ∀ n : ℕ,
      ‖ε ^ (n + (k + 2)) * (if n + (k + 2) = 0 then 1 else katoEigenCoeff k m (n + (k + 2)))‖ ≤
        (ε * R) ^ (k + 2) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hε_pos, Nat.add_eq_zero_iff,
      OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    calc ε ^ (n + (k + 2)) * |katoEigenCoeff k m (n + (k + 2))|
        ≤ ε ^ (n + (k + 2)) * R ^ (n + (k + 2)) :=
            mul_le_mul_of_nonneg_left (hRbound _) (by positivity)
      _ = (ε ^ (k + 2) * R ^ (k + 2)) * (ε * R) ^ n := by
            rw [pow_add ε n (k + 2), pow_add R n (k + 2), mul_pow]; ring
      _ ≤ (ε ^ (k + 2) * R ^ (k + 2)) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt hεR) n)
              (by positivity)
      _ = (ε * R) ^ (k + 2) * (1 / 2 : ℝ) ^ n := by rw [mul_pow]
  have hnorm : Summable (fun n : ℕ ↦
      ‖ε ^ (n + (k + 2)) * (if n + (k + 2) = 0 then 1 else katoEigenCoeff k m (n + (k + 2)))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound hdom.summable
  rw [← hs.tsum_eq, ← hdom.tsum_eq]
  exact le_trans (norm_tsum_le_tsum_norm hnorm) (hnorm.tsum_le_tsum hterm_bound hdom.summable)

end Papers.arxiv_2411_01468
