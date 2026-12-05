module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2412_11319.PeriodicDynamics

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Ultimately Periodic Shifts with Infinitely Many Zeros: Matrix Dynamics

This module develops the `2 × 2` integer linear-form and matrix-power framework used in the
infinitely-many-zeros branch of Theorem 6.5 and Remark 6.6 from Section 6 of
Miska, Sobolewski, and Ulas (`arXiv:2412.11319v2`).

Starting at `n₀ = t + 2` where `u (t + 2) = 0`, the terms `metaFib a b u (t + s)` are linear
combinations of `(f (t + 1), f t)` with integer coefficients `periodLinCoeff a b u n₀ s`,
packaged into `periodPairMat` and the one-period transition matrix `periodStepMat`. Real
matrix-power, Cayley–Hamilton, elliptic power, and residue-class convergence lemmas prepare the
branch trichotomy in `PeriodicZeroInf`.

## Main declarations

* `periodLinCoeff`, `periodLinCoeff_zero`, `periodLinCoeff_one`, `periodLinCoeff_two`,
  `periodLinCoeff_add_three`, `metaFib_eq_periodLinCoeff`: integer linear-form coefficients
  expressing `f (n₀ - 2 + s)` in terms of `(f (n₀ - 1), f (n₀ - 2))`.
* `periodPairMat`, `periodStepMat`, `metaFib_pair_period_pow`, `metaFib_pair_period_mod`:
  `2 × 2` integer transition matrices across one period `l` and each residue class `i < l`.
* `mat2_cayley_hamilton`, `projRatioSeq_periodic_of_real_step`,
  `accPt_and_kepler_le_of_tendsto_mod`, `tendsto_mod_of_scaled`, `tendsto_mod_of_geometric`,
  `complex_polar_re_im`, `mat2_elliptic_pow`: real/complex matrix-power and residue-class limit
  lemmas.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`, Theorem 6.5 (`\label{period}`, lines 495–600; infinitely-many-zeros
  branch, lines 537–600) and Remark 6.6 (lines 602–604).
-/

public section

open scoped OnePoint Topology Matrix

namespace Papers.arxiv_2412_11319

/-! ### 1. Linear forms and `2 × 2` integer transition matrices -/

/-- The integer coefficient pair `(c₁, c₂)` of the linear form `L_{u_{n₀},...,u_{n₀+s-2}}(x₁, x₂)
= c₁ * x₁ + c₂ * x₂` representing `metaFib a b u (n₀ - 2 + s)` from `n₀ ≥ 2` with `u n₀ = 0`. -/
def periodLinCoeff (a b : ℤ) (u : ℕ → Fin 2) (n₀ : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (a, b)
  | s + 3 =>
    let p := if u (n₀ + s + 1) = 0 then periodLinCoeff a b u n₀ (s + 2)
             else periodLinCoeff a b u n₀ (s + 1)
    let q := if u (n₀ + s + 1) = 0 then periodLinCoeff a b u n₀ (s + 1)
             else periodLinCoeff a b u n₀ s
    (a * p.1 + b * q.1, a * p.2 + b * q.2)

/-- Value of `periodLinCoeff` at `s = 0`. -/
@[simp] theorem periodLinCoeff_zero (a b : ℤ) (u : ℕ → Fin 2) (n₀ : ℕ) :
    periodLinCoeff a b u n₀ 0 = (0, 1) := by
  unfold periodLinCoeff; rfl

/-- Value of `periodLinCoeff` at `s = 1`. -/
@[simp] theorem periodLinCoeff_one (a b : ℤ) (u : ℕ → Fin 2) (n₀ : ℕ) :
    periodLinCoeff a b u n₀ 1 = (1, 0) := by
  unfold periodLinCoeff; rfl

/-- Value of `periodLinCoeff` at `s = 2`. -/
@[simp] theorem periodLinCoeff_two (a b : ℤ) (u : ℕ → Fin 2) (n₀ : ℕ) :
    periodLinCoeff a b u n₀ 2 = (a, b) := by
  unfold periodLinCoeff; rfl

/-- Step recurrence for `periodLinCoeff` at `s + 3`. -/
theorem periodLinCoeff_add_three (a b : ℤ) (u : ℕ → Fin 2) (n₀ s : ℕ) :
    periodLinCoeff a b u n₀ (s + 3) =
      let p := if u (n₀ + s + 1) = 0 then periodLinCoeff a b u n₀ (s + 2)
               else periodLinCoeff a b u n₀ (s + 1)
      let q := if u (n₀ + s + 1) = 0 then periodLinCoeff a b u n₀ (s + 1)
               else periodLinCoeff a b u n₀ s
      (a * p.1 + b * q.1, a * p.2 + b * q.2) := by
  rw [periodLinCoeff]

private lemma periodLinCoeff_congr (a b : ℤ) (u : ℕ → Fin 2) {n₀ n₁ : ℕ}
    (h : ∀ k ≥ 1, u (n₁ + k) = u (n₀ + k)) (s : ℕ) :
    periodLinCoeff a b u n₁ s = periodLinCoeff a b u n₀ s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | s + 3 =>
      rw [periodLinCoeff_add_three, periodLinCoeff_add_three]
      have hu : u (n₁ + s + 1) = u (n₀ + s + 1) := by
        simpa [Nat.add_assoc] using h (s + 1) (by omega)
      rw [hu, ih (s + 2) (by omega), ih (s + 1) (by omega), ih s (by omega)]

/-- Linear representation of `metaFib a b u (n₀ - 2 + s)` in terms of `metaFib a b u (n₀ - 1)`
and `metaFib a b u (n₀ - 2)` whenever `2 ≤ n₀` and `u n₀ = 0`. -/
theorem metaFib_eq_periodLinCoeff (a b : ℤ) (u : ℕ → Fin 2) {n₀ : ℕ}
    (hn₀ : 2 ≤ n₀) (hu₀ : u n₀ = 0) (s : ℕ) :
    metaFib a b u (n₀ - 2 + s) =
      (periodLinCoeff a b u n₀ s).1 * metaFib a b u (n₀ - 1) +
        (periodLinCoeff a b u n₀ s).2 * metaFib a b u (n₀ - 2) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 =>
      have h1 : n₀ - 2 + 1 = n₀ - 1 := by omega
      simp [h1]
    | 2 =>
      have h2 : n₀ - 2 + 2 = n₀ := by omega
      rw [h2, periodLinCoeff_two, metaFib_of_eq_zero a b u hn₀ hu₀]
    | s + 3 =>
      have hge3 : 3 ≤ n₀ - 2 + (s + 3) := by omega
      have hidx : n₀ - 2 + (s + 3) = n₀ + s + 1 := by omega
      rw [periodLinCoeff_add_three]
      have hfin : u (n₀ + s + 1) = 0 ∨ u (n₀ + s + 1) = 1 := by
        generalize u (n₀ + s + 1) = x
        fin_cases x <;> simp
      rcases hfin with hu | hu
      · have hstep := metaFib_of_eq_zero a b u (by omega : 2 ≤ n₀ - 2 + (s + 3)) (hidx ▸ hu)
        rw [hstep, show n₀ - 2 + (s + 3) - 1 = n₀ - 2 + (s + 2) by omega,
          show n₀ - 2 + (s + 3) - 2 = n₀ - 2 + (s + 1) by omega,
          ih (s + 2) (by omega), ih (s + 1) (by omega)]
        simp only [hu, ↓reduceIte]
        ring
      · have hstep := metaFib_of_eq_one a b u hge3 (hidx ▸ hu)
        have hne : u (n₀ + s + 1) ≠ 0 := by rw [hu]; decide
        rw [hstep, show n₀ - 2 + (s + 3) - 2 = n₀ - 2 + (s + 1) by omega,
          show n₀ - 2 + (s + 3) - 3 = n₀ - 2 + s by omega,
          ih (s + 1) (by omega), ih s (by omega)]
        simp only [hne, ↓reduceIte]
        ring

/-- The `2 × 2` integer matrix mapping `![f (n₀ - 1), f (n₀ - 2)]` to
`![f (n₀ - 2 + i + 1), f (n₀ - 2 + i)]`. -/
def periodPairMat (a b : ℤ) (u : ℕ → Fin 2) (n₀ i : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![(periodLinCoeff a b u n₀ (i + 1)).1, (periodLinCoeff a b u n₀ (i + 1)).2],
              ![(periodLinCoeff a b u n₀ i).1, (periodLinCoeff a b u n₀ i).2]]

/-- Definitional entry formula for `periodPairMat`. -/
theorem periodPairMat_def (a b : ℤ) (u : ℕ → Fin 2) (n₀ i : ℕ) :
    periodPairMat a b u n₀ i =
      Matrix.of ![![(periodLinCoeff a b u n₀ (i + 1)).1, (periodLinCoeff a b u n₀ (i + 1)).2],
                  ![(periodLinCoeff a b u n₀ i).1, (periodLinCoeff a b u n₀ i).2]] := by
  unfold periodPairMat; rfl

/-- The one-period `2 × 2` integer transition matrix across one period of length `l`. -/
def periodStepMat (a b : ℤ) (u : ℕ → Fin 2) (n₀ l : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  periodPairMat a b u n₀ l

/-- Definitional unfolding of `periodStepMat`. -/
theorem periodStepMat_def (a b : ℤ) (u : ℕ → Fin 2) (n₀ l : ℕ) :
    periodStepMat a b u n₀ l = periodPairMat a b u n₀ l := by
  unfold periodStepMat; rfl

private lemma u_add_mul_period {u : ℕ → Fin 2} {m l : ℕ} (hper : ∀ n ≥ m, u (n + l) = u n)
    {n : ℕ} (hn : m ≤ n) (j : ℕ) : u (n + j * l) = u n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) * l = n + j * l + l by ring, hper _ (by omega), ih]

private lemma periodPairMat_mulVec_metaFib (a b : ℤ) (u : ℕ → Fin 2) {n₀ : ℕ}
    (hn₀ : 2 ≤ n₀) (hu₀ : u n₀ = 0) (i : ℕ) :
    periodPairMat a b u n₀ i *ᵥ ![metaFib a b u (n₀ - 1), metaFib a b u (n₀ - 2)] =
      ![metaFib a b u (n₀ - 2 + i + 1), metaFib a b u (n₀ - 2 + i)] := by
  ext r
  fin_cases r
  · simp [periodPairMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      metaFib_eq_periodLinCoeff a b u hn₀ hu₀ (i + 1), Nat.add_assoc]
  · simp [periodPairMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      metaFib_eq_periodLinCoeff a b u hn₀ hu₀ i]

/-- Across an ultimately periodic shift sequence `u` of period `l` and preperiod `m`, the pair
`![f (t + j * l + 1), f (t + j * l)]` evolves as `(periodStepMat a b u (t + 2) l ^ j) *ᵥ v₀`. -/
theorem metaFib_pair_period_pow (a b : ℤ) {u : ℕ → Fin 2} {m l : ℕ}
    (hper : ∀ n ≥ m, u (n + l) = u n) {t : ℕ} (ht : m - 2 ≤ t) (hu₀ : u (t + 2) = 0) (j : ℕ) :
    ![metaFib a b u (t + j * l + 1), metaFib a b u (t + j * l)] =
      (periodStepMat a b u (t + 2) l ^ j) *ᵥ ![metaFib a b u (t + 1), metaFib a b u t] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn₀ : 2 ≤ t + 2 + j * l := by omega
    have hm_le : m ≤ t + 2 := by omega
    have huj : u (t + 2 + j * l) = 0 := by rw [u_add_mul_period hper hm_le j, hu₀]
    have hcongr : ∀ s, periodLinCoeff a b u (t + 2 + j * l) s = periodLinCoeff a b u (t + 2) s :=
      fun s ↦ periodLinCoeff_congr a b u (fun k _ ↦ by
        rw [show t + 2 + j * l + k = t + 2 + k + j * l by ring]
        exact u_add_mul_period hper (by omega) j) s
    have hmat_eq : periodStepMat a b u (t + 2) l = periodPairMat a b u (t + 2 + j * l) l := by
      simp only [periodStepMat_def, periodPairMat_def, hcongr]
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih, hmat_eq]
    have hstep := periodPairMat_mulVec_metaFib a b u hn₀ huj l
    simpa [show t + 2 + j * l - 1 = t + j * l + 1 by omega,
      show t + 2 + j * l - 2 = t + j * l by omega,
      show t + (j + 1) * l = t + j * l + l by ring,
      show t + (j + 1) * l + 1 = t + j * l + l + 1 by ring] using hstep.symm

/-- For every block index `j` and offset `i`, `![f (t + j * l + i + 1), f (t + j * l + i)]`
equals `periodPairMat a b u (t + 2) i *ᵥ (periodStepMat a b u (t + 2) l ^ j *ᵥ v₀)`. -/
theorem metaFib_pair_period_mod (a b : ℤ) {u : ℕ → Fin 2} {m l : ℕ}
    (hper : ∀ n ≥ m, u (n + l) = u n) {t : ℕ} (ht : m - 2 ≤ t) (hu₀ : u (t + 2) = 0)
    (j i : ℕ) :
    ![metaFib a b u (t + j * l + i + 1), metaFib a b u (t + j * l + i)] =
      periodPairMat a b u (t + 2) i *ᵥ
        ((periodStepMat a b u (t + 2) l ^ j) *ᵥ ![metaFib a b u (t + 1), metaFib a b u t]) := by
  have hn₀ : 2 ≤ t + 2 + j * l := by omega
  have hm_le : m ≤ t + 2 := by omega
  have huj : u (t + 2 + j * l) = 0 := by rw [u_add_mul_period hper hm_le j, hu₀]
  have hcongr : ∀ s, periodLinCoeff a b u (t + 2 + j * l) s = periodLinCoeff a b u (t + 2) s :=
    fun s ↦ periodLinCoeff_congr a b u (fun k _ ↦ by
      rw [show t + 2 + j * l + k = t + 2 + k + j * l by ring]
      exact u_add_mul_period hper (by omega) j) s
  have hmat_eq : periodPairMat a b u (t + 2) i = periodPairMat a b u (t + 2 + j * l) i := by
    simp only [periodPairMat_def, hcongr]
  rw [← metaFib_pair_period_pow a b hper ht hu₀ j, hmat_eq]
  have hstep := periodPairMat_mulVec_metaFib a b u hn₀ huj i
  simpa [show t + 2 + j * l - 1 = t + j * l + 1 by omega,
    show t + 2 + j * l - 2 = t + j * l by omega] using hstep.symm

/-! ### 2. Real/integer matrix identities and scaling/convergence helpers -/

/-- Cayley–Hamilton identity for a `2 × 2` matrix over a commutative ring. -/
theorem mat2_cayley_hamilton {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = (M 0 0 + M 1 1) • M -
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma projRatioSeq_eq_of_mul_real {f : ℕ → ℤ} {n p : ℕ} {c : ℝ} (hc : c ≠ 0)
    (h0 : (f (n + p) : ℝ) = c * (f n : ℝ))
    (h1 : (f (n + p + 1) : ℝ) = c * (f (n + 1) : ℝ)) :
    projRatioSeq f (n + p) = projRatioSeq f n := by
  rw [projRatioSeq_def, projRatioSeq_def]
  by_cases hfn : f n = 0
  · have hfn_r : (f n : ℝ) = 0 := by exact_mod_cast hfn
    have hfp : f (n + p) = 0 := by
      have : (f (n + p) : ℝ) = 0 := by rw [h0, hfn_r, mul_zero]
      exact_mod_cast this
    simp only [hfn, hfp, ↓reduceIte]
    by_cases hfn1 : f (n + 1) = 0
    · have hfn1_r : (f (n + 1) : ℝ) = 0 := by exact_mod_cast hfn1
      have hfp1 : f (n + p + 1) = 0 := by
        have : (f (n + p + 1) : ℝ) = 0 := by rw [h1, hfn1_r, mul_zero]
        exact_mod_cast this
      simp [hfn1, hfp1]
    · have hfp1 : f (n + p + 1) ≠ 0 := fun h ↦ by
        have h' : (f (n + p + 1) : ℝ) = 0 := by exact_mod_cast h
        rw [h1] at h'
        exact hfn1 (Int.cast_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc))
      simp [hfn1, hfp1]
  · have hfp : f (n + p) ≠ 0 := fun h ↦ by
      have h' : (f (n + p) : ℝ) = 0 := by exact_mod_cast h
      rw [h0] at h'
      exact hfn (Int.cast_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc))
    simp only [hfn, hfp, ↓reduceIte]
    congr 1
    rw [h1, h0]
    exact mul_div_mul_left _ _ hc

/-- Integer-to-real entry casting commutes with matrix powers. -/
theorem mat_map_cast_pow (M : Matrix (Fin 2) (Fin 2) ℤ) (j : ℕ) :
    (M ^ j).map (Int.cast : ℤ → ℝ) = (M.map (Int.cast : ℤ → ℝ)) ^ j := by
  induction j with
  | zero =>
    ext i k; fin_cases i <;> fin_cases k <;> simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Integer-to-real entry casting commutes with matrix-vector multiplication. -/
theorem mat_map_cast_mulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    (fun k ↦ ((A *ᵥ v) k : ℝ)) = A.map (Int.cast : ℤ → ℝ) *ᵥ (fun k ↦ (v k : ℝ)) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Eventual periodicity of `projRatioSeq (metaFib a b u)` from a real scalar step
relation on matrix powers. -/
theorem projRatioSeq_periodic_of_real_step {a b : ℤ} {u : ℕ → Fin 2} {m l t r : ℕ}
    (hl : 0 < l) (hper : ∀ n ≥ m, u (n + l) = u n) (ht : m - 2 ≤ t) (hu₀ : u (t + 2) = 0)
    {N_j : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hstep : ∀ j ≥ N_j,
      ((periodStepMat a b u (t + 2) l).map (Int.cast : ℤ → ℝ)) ^ (j + r) *ᵥ
        (fun k ↦ ((![metaFib a b u (t + 1), metaFib a b u t] k : ℤ) : ℝ)) =
      c • (((periodStepMat a b u (t + 2) l).map (Int.cast : ℤ → ℝ)) ^ j *ᵥ
        (fun k ↦ ((![metaFib a b u (t + 1), metaFib a b u t] k : ℤ) : ℝ)))) :
    ∀ n ≥ t + N_j * l,
      projRatioSeq (metaFib a b u) (n + r * l) = projRatioSeq (metaFib a b u) n := by
  intro n hn
  set f := metaFib a b u
  set M := periodStepMat a b u (t + 2) l
  set v₀ : Fin 2 → ℤ := ![f (t + 1), f t]
  have hval : ∀ k ≥ t + N_j * l, (f (k + r * l) : ℝ) = c * (f k : ℝ) := by
    intro k hk
    set j := (k - t) / l
    set i := (k - t) % l
    have hdecomp : k = t + j * l + i := by
      have hdm : l * j + i = k - t := Nat.div_add_mod (k - t) l
      have hmul : j * l = l * j := Nat.mul_comm j l
      omega
    have hj_ge : N_j ≤ j := (Nat.le_div_iff_mul_le hl).mpr (by omega)
    have hk1 := metaFib_pair_period_mod a b hper ht hu₀ j i
    have hk2 := metaFib_pair_period_mod a b hper ht hu₀ (j + r) i
    have hpair1 : (f k : ℝ) =
        ((periodPairMat a b u (t + 2) i).map (Int.cast : ℤ → ℝ) *ᵥ
          ((M.map (Int.cast : ℤ → ℝ)) ^ j *ᵥ (fun q ↦ (v₀ q : ℝ)))) 1 := by
      have h1' := congr_fun hk1 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
      dsimp only [f]
      rw [hdecomp, h1']
      have h1 := congr_fun (mat_map_cast_mulVec (periodPairMat a b u (t + 2) i) (M ^ j *ᵥ v₀)) 1
      rw [h1, mat_map_cast_mulVec, mat_map_cast_pow]
    have hpair2 : (f (k + r * l) : ℝ) =
        ((periodPairMat a b u (t + 2) i).map (Int.cast : ℤ → ℝ) *ᵥ
          ((M.map (Int.cast : ℤ → ℝ)) ^ (j + r) *ᵥ (fun q ↦ (v₀ q : ℝ)))) 1 := by
      have h2' := congr_fun hk2 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h2'
      dsimp only [f]
      rw [show k + r * l = t + (j + r) * l + i by rw [hdecomp]; ring, h2']
      have h1 := congr_fun
        (mat_map_cast_mulVec (periodPairMat a b u (t + 2) i) (M ^ (j + r) *ᵥ v₀)) 1
      rw [h1, mat_map_cast_mulVec, mat_map_cast_pow]
    rw [hpair2, hpair1, hstep j hj_ge, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact projRatioSeq_eq_of_mul_real hc (hval n hn)
    (by simpa [Nat.add_assoc, Nat.add_comm 1 (r * l)] using hval (n + 1) (by omega))

/-- Finiteness and cardinality bound `≤ l` for accumulation and Kepler sets when every
residue class modulo `l` converges in `OnePoint ℝ`. -/
theorem accPt_and_kepler_le_of_tendsto_mod {f : ℕ → ℤ} {t l : ℕ} (hl : 0 < l)
    (htend : ∀ i : Fin l, ∃ p : OnePoint ℝ,
      Filter.Tendsto (fun j ↦ projRatioSeq f (t + j * l + i.1)) Filter.atTop (𝓝 p)) :
    (accPtSetOnePoint (realSeqRatioSet f)).Finite ∧
      (accPtSetOnePoint (realSeqRatioSet f)).ncard ≤ l ∧
      (keplerSet f).Finite ∧ (keplerSet f).ncard ≤ l := by
  choose p hp using htend
  have hk := keplerSet_ncard_le_of_tendsto_mod hl hp
  let S_fin : Set ℝ := {x : ℝ | ∃ n < t, f n ≠ 0 ∧ x = (f (n + 1) : ℝ) / (f n : ℝ)}
  let S_tail : Fin l → Set ℝ := fun i ↦
    {x : ℝ | ∃ j : ℕ, f (t + j * l + i.1) ≠ 0 ∧
      x = (f (t + j * l + i.1 + 1) : ℝ) / (f (t + j * l + i.1) : ℝ)}
  have hunion : realSeqRatioSet f = S_fin ∪ ⋃ i : Fin l, S_tail i := by
    ext x
    simp only [mem_realSeqRatioSet_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
      S_fin, S_tail]
    constructor
    · rintro ⟨n, hfn, rfl⟩
      by_cases hlt : n < t
      · exact Or.inl ⟨n, hlt, hfn, rfl⟩
      · right
        set j := (n - t) / l
        set r := (n - t) % l
        have hr : r < l := Nat.mod_lt _ hl
        have hdecomp : t + j * l + r = n := by
          have hdm : l * j + r = n - t := Nat.div_add_mod (n - t) l
          have hmul : j * l = l * j := Nat.mul_comm j l
          omega
        exact ⟨⟨r, hr⟩, j, by rwa [hdecomp], by rw [hdecomp]⟩
    · rintro (⟨n, _, hfn, rfl⟩ | ⟨i, j, hfn, rfl⟩)
      · exact ⟨n, hfn, rfl⟩
      · exact ⟨t + j * l + i.1, hfn, rfl⟩
  have hS_fin : S_fin.Finite := by
    refine ((Set.finite_Iio t).image (fun n ↦ (f (n + 1) : ℝ) / (f n : ℝ))).subset ?_
    rintro x ⟨n, hn, _, rfl⟩
    exact ⟨n, hn, rfl⟩
  have htail_sub : ∀ i : Fin l, accPtSetOnePoint (S_tail i) ⊆ {p i} := fun i ↦
    accPtSetOnePoint_subset_singleton_of_tendsto (hp i) fun x ⟨j, hfn, hx⟩ ↦
      ⟨j, by rw [hx, projRatioSeq_of_ne_zero hfn]⟩
  have hacc_sub : accPtSetOnePoint (realSeqRatioSet f) ⊆ Set.range p := by
    rw [hunion, accPtSetOnePoint_union, accPtSetOnePoint_of_finite hS_fin, Set.empty_union,
      accPtSetOnePoint_iUnion_fin]
    rintro q hq
    rw [Set.mem_iUnion] at hq
    obtain ⟨i, hi⟩ := hq
    have hqi : q = p i := Set.mem_singleton_iff.mp (htail_sub i hi)
    exact ⟨i, hqi.symm⟩
  have hacc_fin : (accPtSetOnePoint (realSeqRatioSet f)).Finite :=
    (Set.finite_range p).subset hacc_sub
  have hacc_card : (accPtSetOnePoint (realSeqRatioSet f)).ncard ≤ l := by
    calc (accPtSetOnePoint (realSeqRatioSet f)).ncard
        ≤ (Set.range p).ncard := Set.ncard_le_ncard hacc_sub (Set.finite_range p)
      _ ≤ Nat.card (Fin l) := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)
      _ = l := Nat.card_fin l
  exact ⟨hacc_fin, hacc_card, hk.2.1, hk.2.2⟩

/-- Residue-class convergence of `projRatioSeq f` in `OnePoint ℝ` from rescaled numerator
and denominator limits. -/
theorem tendsto_mod_of_scaled {f : ℕ → ℤ} {t l i : ℕ}
    {scale num den : ℕ → ℝ} {L₁ L₂ : ℝ} (hL : L₁ ≠ 0 ∨ L₂ ≠ 0)
    (hscale : ∀ j, scale j ≠ 0)
    (hnum_eq : ∀ j, num j = (f (t + j * l + i + 1) : ℝ) / scale j)
    (hden_eq : ∀ j, den j = (f (t + j * l + i) : ℝ) / scale j)
    (hnum : Filter.Tendsto num Filter.atTop (𝓝 L₁))
    (hden : Filter.Tendsto den Filter.atTop (𝓝 L₂)) :
    ∃ p : OnePoint ℝ,
      Filter.Tendsto (fun j ↦ projRatioSeq f (t + j * l + i)) Filter.atTop (𝓝 p) := by
  refine ⟨if L₂ = 0 then (∞ : OnePoint ℝ) else (((L₁ / L₂ : ℝ) : OnePoint ℝ)), ?_⟩
  refine tendsto_projRatio_onePoint hL hnum hden (fun j hdj ↦ ?_) (fun j hdj hnj ↦ ?_)
  · have hf0 : f (t + j * l + i) ≠ 0 := by
      intro h0
      apply hdj
      rw [hden_eq j, show (f (t + j * l + i) : ℝ) = 0 by exact_mod_cast h0, zero_div]
    rw [projRatioSeq_of_ne_zero hf0, hnum_eq j, hden_eq j, div_div_div_cancel_right₀ (hscale j)]
  · have hf0 : f (t + j * l + i) = 0 := by
      rw [hden_eq j, div_eq_zero_iff] at hdj
      exact Int.cast_eq_zero.mp (hdj.resolve_right (hscale j))
    have hf1 : f (t + j * l + i + 1) ≠ 0 := by
      intro h0
      apply hnj
      rw [hnum_eq j, show (f (t + j * l + i + 1) : ℝ) = 0 by exact_mod_cast h0, zero_div]
    exact projRatioSeq_of_eq_zero_of_ne_zero hf0 hf1

/-- Constant tail and convergence in `OnePoint ℝ` along a residue class with geometric
scalar growth `μ ^ j`. -/
theorem tendsto_mod_of_geometric {f : ℕ → ℤ} {t l i : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    {u : Fin 2 → ℝ}
    (h0 : ∀ j : ℕ, (f (t + j * l + i) : ℝ) = μ ^ j * u 1)
    (h1 : ∀ j : ℕ, (f (t + j * l + i + 1) : ℝ) = μ ^ j * u 0) :
    ∃ p : OnePoint ℝ,
      Filter.Tendsto (fun j ↦ projRatioSeq f (t + j * l + i)) Filter.atTop (𝓝 p) := by
  have h00 : (f (t + i) : ℝ) = u 1 := by
    have := h0 0
    simpa [zero_mul, add_zero, pow_zero, one_mul] using this
  have h10 : (f (t + i + 1) : ℝ) = u 0 := by
    have := h1 0
    simpa [zero_mul, add_zero, pow_zero, one_mul] using this
  have hconst : ∀ j : ℕ, projRatioSeq f (t + j * l + i) = projRatioSeq f (t + i) := fun j ↦ by
    have hpow : μ ^ j ≠ 0 := pow_ne_zero j hμ
    have hs0 : (f (t + j * l + i) : ℝ) = μ ^ j * (f (t + i) : ℝ) := by rw [h0 j, h00]
    have hs1 : (f (t + j * l + i + 1) : ℝ) = μ ^ j * (f (t + i + 1) : ℝ) := by rw [h1 j, h10]
    have := projRatioSeq_eq_of_mul_real (f := f) (n := t + i) (p := j * l) hpow
      (by simpa [show t + i + j * l = t + j * l + i by ring] using hs0)
      (by simpa [show t + i + j * l + 1 = t + j * l + i + 1 by ring] using hs1)
    simpa [show t + i + j * l = t + j * l + i by ring] using this
  exact ⟨projRatioSeq f (t + i), Filter.Tendsto.congr (fun j ↦ (hconst j).symm) tendsto_const_nhds⟩

/-- Polar decomposition identities `‖z‖ * cos (arg z) = z.re` and
`‖z‖ * sin (arg z) = z.im`. -/
theorem complex_polar_re_im (z : ℂ) :
    ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  rw [Complex.exp_mul_I] at hre him
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add,
    Complex.add_im, Complex.cos_ofReal_im] at hre him
  exact ⟨hre, him⟩

/-! ### 3. Elliptic real matrix-power formula and density under irrational rotation -/

/-- Explicit trigonometric power formula for an elliptic `2 × 2` real matrix. -/
theorem mat2_elliptic_pow (M : Matrix (Fin 2) (Fin 2) ℝ) {τ δ r θ : ℝ}
    (hτ : M 0 0 + M 1 1 = τ) (hδ : M 0 0 * M 1 1 - M 0 1 * M 1 0 = δ)
    (hr : 0 < r) (hr2 : r ^ 2 = δ) (hcos : Real.cos θ = τ / (2 * r)) (hsin : Real.sin θ ≠ 0)
    (j : ℕ) :
    M ^ j = r ^ j • (Real.cos ((j : ℝ) * θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (Real.sin ((j : ℝ) * θ) / (r * Real.sin θ)) • (M - (τ / 2) • 1)) := by
  have hch : M ^ 2 = τ • M - δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← hτ, ← hδ]; exact mat2_cayley_hamilton M
  have hrcos : r * Real.cos θ = τ / 2 := by rw [hcos]; field_simp [hr.ne']
  have hM_mul : M * (M - (τ / 2) • 1) = (τ / 2) • M - δ • 1 := by
    rw [mul_sub, mul_smul_comm, mul_one, ← sq, hch]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  have hM_sub : M * (M - (τ / 2) • 1) =
      (τ / 2) • (M - (τ / 2) • 1) - (r ^ 2 * Real.sin θ ^ 2) • 1 := by
    rw [hM_mul]
    have hsin2 : r ^ 2 * Real.sin θ ^ 2 = δ - (τ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination r ^ 2 * hsc + hr2 - (r * Real.cos θ + τ / 2) * hrcos
    rw [hsin2]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ih, Matrix.mul_smul, mul_add, mul_smul_comm, mul_one, mul_smul_comm, hM_sub,
      pow_succ]
    set B : Matrix (Fin 2) (Fin 2) ℝ := M - (τ / 2) • 1
    have hM_eq : M = (τ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + B := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [B]
    have hrsin : r * Real.sin θ ≠ 0 := mul_ne_zero hr.ne' hsin
    have hcos_add : Real.cos (((j + 1 : ℕ) : ℝ) * θ) =
        Real.cos ((j : ℝ) * θ) * Real.cos θ - Real.sin ((j : ℝ) * θ) * Real.sin θ := by
      push_cast; rw [add_mul, one_mul, Real.cos_add]
    have hsin_add : Real.sin (((j + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((j : ℝ) * θ) * Real.cos θ + Real.cos ((j : ℝ) * θ) * Real.sin θ := by
      push_cast; rw [add_mul, one_mul, Real.sin_add]
    rw [hcos_add, hsin_add, hM_eq]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    have hc_eq : Real.cos ((j : ℝ) * θ) * (τ / 2) -
        Real.sin ((j : ℝ) * θ) / (r * Real.sin θ) * (r ^ 2 * Real.sin θ ^ 2) =
        r * (Real.cos ((j : ℝ) * θ) * Real.cos θ - Real.sin ((j : ℝ) * θ) * Real.sin θ) := by
      rw [← hrcos]; field_simp [hrsin]
    have hs_eq : Real.cos ((j : ℝ) * θ) +
        Real.sin ((j : ℝ) * θ) / (r * Real.sin θ) * (τ / 2) =
        r * ((Real.sin ((j : ℝ) * θ) * Real.cos θ + Real.cos ((j : ℝ) * θ) * Real.sin θ) /
          (r * Real.sin θ)) := by
      rw [← hrcos]; field_simp [hrsin]; ring
    linear_combination r ^ j * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b * hc_eq +
      r ^ j * B a b * hs_eq

end Papers.arxiv_2412_11319
