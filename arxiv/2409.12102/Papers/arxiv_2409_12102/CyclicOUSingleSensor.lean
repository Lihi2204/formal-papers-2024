module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SkewOuter
public import Papers.arxiv_2409_12102.AsymptoticBinomialSpectrum
public import Papers.arxiv_2409_12102.OUMatrixTheory

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Cyclic Ornstein–Uhlenbeck Process: Single-Propagation, Single-Sensor Regimes

Formalizes Chapter 4, Sections 4.2–4.3 (Theorems 4.3–4.7) of Vivek Kaushik, *Cyclicity Analysis of
the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), analyzing the lead matrix and leading
eigenvector of the cyclic OU process with one nonzero propagation coefficient `b_p` and noise in
one sensor `s`.

## Source correspondence and formalization notes

Corresponds to `Chapter4/ch4-cyclicouprocess.tex`
(`arXiv:2409.12102v1`, §§4.2–4.3, Theorems 4.3–4.7). In Theorem 4.7, relative to
`singleSensorSecondRegimeLimit N 1 ⟨N - 1, _⟩ 1`: (1) `j, k ≠ N` collapses `N = 2` to zero while
the `(0, 1)` entry is `-1 / 2`; (2) swapping the binomial terms reverses the `(u, v) = (2, 1)`
sign (`-1 / 2` vs `+1 / 2` at `N = 2`); (3) the dropped `(u, v) ≠ (2, 1)` tail is independent of
`ε`, not `O(ε)` (at `N = 3`, the `(1, 2)` entry is `-4 / 9`, differing from `-1 / 2` by `1 / 18`).
-/

public section
noncomputable section
namespace Papers.arxiv_2409_12102

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
open Filter Matrix Topology

/-! ### 1. Fourier Helpers and Theorem 4.3 -/

section SingleSensorExplicit

private lemma norm_fourierRoot (N : ℕ) (n : Fin N) : ‖fourierRoot N n‖ = 1 := by
  rw [fourierRoot_def, show 2 * (Real.pi : ℂ) * Complex.I * (n : ℕ) / (N : ℂ) =
    (((2 * Real.pi * (n : ℕ) / N : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma circulantMode_mul (N : ℕ) [NeZero N] (m n j k : Fin N) :
    circulantMode N m j * circulantMode N n k =
      (1 / N : ℂ) * (fourierRoot N m ^ (j : ℕ) * fourierRoot N n ^ (k : ℕ)) := by
  have hs : (1 / Real.sqrt N : ℂ) * (1 / Real.sqrt N : ℂ) = (1 / N : ℂ) := by
    rw [one_div, one_div, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_pos.mpr (NeZero.pos N)).le, Complex.ofReal_natCast]
  simp only [circulantMode_apply]; rw [← hs]; ring

private lemma fourierRoot_add (N : ℕ) [NeZero N] (m n : Fin N) :
    fourierRoot N (m + n) = fourierRoot N m * fourierRoot N n := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set k : ℕ := ((m : ℕ) + (n : ℕ)) / N
  have hmod : (((m + n : Fin N) : ℕ) : ℂ) = (m : ℕ) + (n : ℕ) - (N : ℂ) * k := by
    have h : (((m + n : Fin N) : ℕ) : ℂ) + (N : ℂ) * k = (m : ℕ) + (n : ℕ) := by
      exact_mod_cast (by simpa [Fin.val_add, k] using Nat.mod_add_div ((m : ℕ) + (n : ℕ)) N)
    linear_combination h
  rw [fourierRoot_def, fourierRoot_def, fourierRoot_def, ← Complex.exp_add, hmod,
    show 2 * Real.pi * Complex.I * ((m : ℕ) + (n : ℕ) - (N : ℂ) * k) / N =
      (2 * Real.pi * Complex.I * (m : ℕ) / N + 2 * Real.pi * Complex.I * (n : ℕ) / N) +
        ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN0]; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one]

private lemma fourierRoot_neg_pow_mul (N : ℕ) [NeZero N] (m n s : Fin N) :
    fourierRoot N (-m) ^ (s : ℕ) * fourierRoot N (-n) ^ (s : ℕ) =
      fourierRoot N (m + n) ^ (-(s : ℤ)) := by
  have hneg : ∀ x : Fin N, fourierRoot N (-x) = (fourierRoot N x)⁻¹ := fun x ↦ by
    rw [fourierRoot_neg, star_fourierRoot, fourierRoot_def, Complex.exp_neg]
  rw [hneg, hneg, inv_pow, inv_pow, ← mul_inv, ← mul_pow, ← fourierRoot_add,
    _root_.zpow_neg, zpow_natCast]

private lemma fourierRoot_zpow_mul (N : ℕ) (m : Fin N) (a b : ℤ) :
    fourierRoot N m ^ a * fourierRoot N m ^ b = fourierRoot N m ^ (a + b) := by
  rw [fourierRoot_def]
  exact (zpow_add₀ (Complex.exp_ne_zero _) a b).symm

private lemma isBigO_doubleSum_mul {N : ℕ} {l : Filter ℝ} {g : ℝ → ℝ} (c : ℂ)
    {f : Fin N → Fin N → ℝ → ℂ} (hf : ∀ m n, Asymptotics.IsBigO l (f m n) g) :
    Asymptotics.IsBigO l (fun ε ↦ c * ∑ m : Fin N, ∑ n : Fin N, f m n ε) g :=
  ((Asymptotics.IsBigO.sum fun m (_ : m ∈ Finset.univ) ↦
    Asymptotics.IsBigO.sum fun n (_ : n ∈ Finset.univ) ↦ hf m n).congr'
    (Eventually.of_forall fun _ ↦ by simp) EventuallyEq.rfl).const_mul_left c

/-- First row of a circulant friction matrix with one nonzero coefficient `bp` at `p : Fin N`. -/
def singlePropRow {N : ℕ} (p : Fin N) (bp : ℝ) : Fin N → ℝ := fun q ↦ if q = p then bp else 0
/-- Definitional unfolding of `singlePropRow`. -/
theorem singlePropRow_def {N : ℕ} (p : Fin N) (bp : ℝ) :
    singlePropRow p bp = fun q ↦ if q = p then bp else 0 := by rfl
@[simp, grind =] theorem singlePropRow_apply {N : ℕ} (p : Fin N) (bp : ℝ) (q : Fin N) :
    singlePropRow p bp q = if q = p then bp else 0 := by rfl
/-- Evaluating `singlePropRow p bp` at `p` yields `bp`. -/
theorem singlePropRow_apply_self {N : ℕ} (p : Fin N) (bp : ℝ) :
    singlePropRow p bp p = bp := by simp
/-- Evaluating `singlePropRow p bp` away from `p` yields `0`. -/
theorem singlePropRow_apply_ne {N : ℕ} (p : Fin N) (bp : ℝ) {q : Fin N}
    (hq : q ≠ p) : singlePropRow p bp q = 0 := by simp [hq]

/-- Non-vacuity witness: `diagonal (Pi.single s √(2 ds))` has diffusion `diagonal (Pi.single s ds)`.
-/
theorem exists_ouDiffusion_diagonal_single {N : ℕ} (s : Fin N) {ds : ℝ} (hds : 0 ≤ ds) :
    ∃ S : Matrix (Fin N) (Fin N) ℝ, ouDiffusion S = Matrix.diagonal (Pi.single s ds) := by
  refine ⟨Matrix.diagonal (Pi.single s (Real.sqrt (2 * ds))), ?_⟩
  ext i j; simp only [ouDiffusion_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.smul_apply, Matrix.diagonal_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with h1 h2
  · subst h1 h2; rw [Real.mul_self_sqrt (by linarith)]; ring
  · simp
  · simp

/-- **Theorem 4.3 (One Nonzero Propagation Coefficient, Noise in One Sensor Lead Matrix Explicit
Formula).** Explicit double Fourier sum formula for `Q(ε)` when `ouDiffusion S = diag(e_s ds)`. -/
theorem map_ofReal_ouLeadMatrix_singleProp_singleSensor {N M : ℕ} [NeZero N]
    {p : Fin N} (hp : p ≠ 0) {bp : ℝ} (hbp : bp ≤ 0) {ε : ℝ} (hε : 0 < ε)
    (s : Fin N) (ds : ℝ) {S : Matrix (Fin N) (Fin M) ℝ}
    (hD : ouDiffusion S = Matrix.diagonal (Pi.single s ds)) :
    (ouLeadMatrix (perturbedCirculantFriction (singlePropRow p bp) ε) S).map Complex.ofReal =
      ((ds * bp : ℂ) / N) • ∑ m : Fin N, ∑ n : Fin N,
        (((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
            fourierRoot N (m + n) ^ (-(s : ℤ))) /
          ((2 * ε : ℂ) + (bp : ℂ) *
            (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2))) •
          Matrix.vecMulVec (circulantMode N m) (circulantMode N n) := by
  have hB := isHurwitzStable_neg_perturbedCirculantFriction (b := singlePropRow p bp)
    (fun q _ ↦ by rw [singlePropRow_apply]; split_ifs <;> linarith) hε
  rw [perturbedCirculantFriction_def] at hB ⊢; rw [map_ofReal_ouLeadMatrix_rowCirculant hB S]
  have hpm : p ∈ Finset.univ.erase (0 : Fin N) := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
  set b' : Fin N → ℝ := Function.update (singlePropRow p bp) 0 (ε - bp)
  rw [show Function.update (singlePropRow p bp) 0
      (ε - ∑ q ∈ Finset.univ.erase 0, singlePropRow p bp q) = b' by
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ singlePropRow_apply_ne p bp hqp)
      (fun h ↦ absurd hpm h), singlePropRow_apply_self]]
  have hsb : ∀ f : Fin N → ℂ, ∑ q ∈ Finset.univ.erase (0 : Fin N), (b' q : ℂ) * f q =
      (bp : ℂ) * f p := fun f ↦ by
    rw [Finset.sum_eq_single p (fun q hq hqp ↦ by simp [b', (Finset.mem_erase.mp hq).1, hqp])
      (fun h ↦ absurd hpm h)]; simp [b', hp]
  have hmat : ∀ m n : Fin N, Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) *
        (ouDiffusion S).map Complex.ofReal *
        Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n) =
      (((ds : ℂ) / N) * fourierRoot N (m + n) ^ (-(s : ℤ))) •
        Matrix.vecMulVec (circulantMode N m) (circulantMode N n) := fun m n ↦ by
    rw [show (ouDiffusion S).map Complex.ofReal = Matrix.diagonal (Pi.single s (ds : ℂ)) by
      rw [hD]; ext a b; simp [Matrix.diagonal_apply, Pi.single_apply, apply_ite Complex.ofReal]]
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero, Finset.mem_univ, ↓reduceIte,
      Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq']
    have hc := circulantMode_mul N (-m) (-n) s s; rw [fourierRoot_neg_pow_mul] at hc
    linear_combination (ds : ℂ) * circulantMode N m i * circulantMode N n j * hc
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hsb, hsb, hmat m n, smul_smul, smul_smul]
  simp only [b', Function.update_self, Complex.ofReal_sub]; congr 1; ring

end SingleSensorExplicit

/-! ### 2. First Regime: Lead Matrix and Leading Eigenvector (Theorems 4.4–4.5) -/

section FirstRegime

/-- First-regime rank-2 asymptotic approximation `A(ε)` to the lead matrix (Theorem 4.4). -/
def singleSensorFirstRegimeApprox (N : ℕ) (p s : Fin N) (bp ds ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ if j = s - p ∧ k = s then ds * bp / (2 * ε)
    else if j = s ∧ k = s - p then -(ds * bp / (2 * ε)) else 0
/-- Definitional unfolding of `singleSensorFirstRegimeApprox`. -/
theorem singleSensorFirstRegimeApprox_def (N : ℕ) (p s : Fin N) (bp ds ε : ℝ) :
    singleSensorFirstRegimeApprox N p s bp ds ε = Matrix.of fun j k ↦
      if j = s - p ∧ k = s then ds * bp / (2 * ε)
      else if j = s ∧ k = s - p then -(ds * bp / (2 * ε)) else 0 := by rfl
@[simp, grind =] theorem singleSensorFirstRegimeApprox_apply (N : ℕ) (p s : Fin N) (bp ds ε : ℝ)
    (j k : Fin N) : singleSensorFirstRegimeApprox N p s bp ds ε j k =
      if j = s - p ∧ k = s then ds * bp / (2 * ε)
      else if j = s ∧ k = s - p then -(ds * bp / (2 * ε)) else 0 := by rfl

/-- When `p ≠ 0`, `singleSensorFirstRegimeApprox` equals a scaled `Matrix.skewOuter`. -/
theorem singleSensorFirstRegimeApprox_eq_smul_skewOuter {N : ℕ} [NeZero N] {p : Fin N}
    (hp : p ≠ 0) (s : Fin N) (bp ds ε : ℝ) :
    singleSensorFirstRegimeApprox N p s bp ds ε =
      (ds * bp / (2 * ε)) • Matrix.skewOuter (Pi.single (s - p) (1 : ℝ)) (Pi.single s (1 : ℝ)) := by
  have hsp : s - p ≠ s := fun h ↦ hp (by simpa using congrArg (s - ·) h)
  ext j k; simp only [singleSensorFirstRegimeApprox_apply, Matrix.smul_apply,
    Matrix.skewOuter_apply, Pi.single_apply, smul_eq_mul]
  by_cases hj1 : j = s - p <;> by_cases hk1 : k = s <;>
    by_cases hj2 : j = s <;> by_cases hk2 : k = s - p <;> simp_all [hsp.symm]

/-- When `p ≠ 0`, `singleSensorFirstRegimeApprox N p s bp ds ε` is skew-symmetric. -/
theorem transpose_singleSensorFirstRegimeApprox {N : ℕ} [NeZero N] {p : Fin N} (hp : p ≠ 0)
    (s : Fin N) (bp ds ε : ℝ) :
    (singleSensorFirstRegimeApprox N p s bp ds ε)ᵀ =
      -singleSensorFirstRegimeApprox N p s bp ds ε := by
  rw [singleSensorFirstRegimeApprox_eq_smul_skewOuter hp, Matrix.transpose_smul,
    Matrix.transpose_skewOuter, smul_neg]

private lemma int_dvd_add_sub_iff_eq_sub {N : ℕ} [NeZero N] (p j s : Fin N) :
    (N : ℤ) ∣ (p : ℤ) + (j : ℤ) - (s : ℤ) ↔ j = s - p := by
  rw [show (N : ℤ) ∣ (p : ℤ) + (j : ℤ) - (s : ℤ) ↔ (p : ℕ) + (j : ℕ) ≡ (s : ℕ) [MOD N] by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩,
        fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast at hk; linarith⟩⟩,
    Nat.ModEq, Nat.mod_eq_of_lt s.isLt]
  refine ⟨fun h ↦ eq_sub_of_add_eq (Fin.ext (by simpa [Fin.val_add, add_comm] using h)),
    fun h ↦ by subst h; have hv := congrArg Fin.val (sub_add_cancel s p)
               rw [Fin.val_add, add_comm] at hv; exact hv⟩

private lemma firstRegime_leading_sum {N : ℕ} [NeZero N] {p : Fin N} (hp : p ≠ 0)
    (s : Fin N) (bp ds ε : ℝ) (j k : Fin N) :
    ((ds * bp : ℂ) / (2 * ε * N ^ 2)) * ∑ m : Fin N, ∑ n : Fin N,
        ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
          fourierRoot N (m + n) ^ (-(s : ℤ))) *
        (fourierRoot N m ^ (j : ℕ) * fourierRoot N n ^ (k : ℕ)) =
      (singleSensorFirstRegimeApprox N p s bp ds ε j k : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsp : s - p ≠ s := fun h ↦ hp (by simpa using congrArg (s - ·) h)
  have hc : ∀ (x : Fin N) (a b : ℕ), fourierRoot N x ^ a * fourierRoot N x ^ b *
      fourierRoot N x ^ (-(s : ℤ)) = fourierRoot N x ^ ((a : ℤ) + (b : ℤ) - (s : ℤ)) :=
    fun x a b ↦ by rw [← zpow_natCast, ← zpow_natCast, fourierRoot_zpow_mul,
      fourierRoot_zpow_mul, ← sub_eq_add_neg]
  simp_rw [show ∀ m n : Fin N,
      ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
        fourierRoot N (m + n) ^ (-(s : ℤ))) *
      (fourierRoot N m ^ (j : ℕ) * fourierRoot N n ^ (k : ℕ)) =
      fourierRoot N m ^ ((p : ℤ) + (j : ℤ) - (s : ℤ)) *
          fourierRoot N n ^ (((0 : ℕ) : ℤ) + (k : ℤ) - (s : ℤ)) -
      fourierRoot N m ^ (((0 : ℕ) : ℤ) + (j : ℤ) - (s : ℤ)) *
          fourierRoot N n ^ ((p : ℤ) + (k : ℤ) - (s : ℤ)) by
    intro m n; rw [fourierRoot_add, mul_zpow, ← hc m p j, ← hc n 0 k, ← hc m 0 j, ← hc n p k,
      pow_zero]; ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show ∀ a b c d : ℂ, ((ds * bp : ℂ) / (2 * ε * N ^ 2)) * (a * b - c * d) =
      ((ds * bp : ℂ) / (2 * ε)) *
        (((1 / N : ℂ) * a) * ((1 / N : ℂ) * b) - ((1 / N : ℂ) * c) * ((1 / N : ℂ) * d)) by
    intro a b c d; field_simp [hN0]]
  simp only [sum_fourierRoot_zpow, show ((0 : ℕ) : ℤ) = ((0 : Fin N) : ℤ) from rfl,
    int_dvd_add_sub_iff_eq_sub, sub_zero, singleSensorFirstRegimeApprox_eq_smul_skewOuter hp,
    Matrix.smul_apply, Matrix.skewOuter_apply, Pi.single_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  by_cases hj1 : j = s - p <;> by_cases hk1 : k = s <;>
    by_cases hj2 : j = s <;> by_cases hk2 : k = s - p <;> simp_all [hsp.symm]

/-- **Theorem 4.4 (First Regime Lead Matrix Asymptotic Expansion).** As `ε → ∞`,
`Q(ε) - singleSensorFirstRegimeApprox N p s bp ds ε = O(1 / ε ^ 2)` entrywise. -/
theorem isMatrixBigOAtTop_singleSensor_firstRegime {N M : ℕ} [NeZero N]
    {p : Fin N} (hp : p ≠ 0) {bp : ℝ} (hbp : bp ≤ 0) (s : Fin N) (ds : ℝ)
    {S : Matrix (Fin N) (Fin M) ℝ} (hD : ouDiffusion S = Matrix.diagonal (Pi.single s ds)) :
    IsMatrixBigOAtTop
      (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction (singlePropRow p bp) ε) S -
        singleSensorFirstRegimeApprox N p s bp ds ε).map Complex.ofReal)
      (fun ε ↦ 1 / ε ^ 2) := by
  rw [isMatrixBigOAtTop_iff]; intro j k
  let num : Fin N → Fin N → ℂ := fun m n ↦
    ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
      fourierRoot N (m + n) ^ (-(s : ℤ))) * (fourierRoot N m ^ (j : ℕ) * fourierRoot N n ^ (k : ℕ))
  let z : Fin N → Fin N → ℂ := fun m n ↦
    (bp : ℂ) * (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)
  let term : Fin N → Fin N → ℝ → ℂ := fun m n ε ↦
    num m n * (1 / ((2 * ε : ℂ) + z m n) - 1 / (2 * ε : ℂ))
  have hpair : ∀ m n : Fin N, Asymptotics.IsBigO atTop (term m n) (fun ε ↦ 1 / ε ^ 2) :=
    fun m n ↦ by
      rw [Asymptotics.isBigO_iff]; refine ⟨‖num m n‖ * ‖z m n‖, ?_⟩
      filter_upwards [eventually_ge_atTop (‖z m n‖ + 1)] with ε hε_ge
      have hε : 0 < ε := by linarith [norm_nonneg (z m n)]
      have h2ε : ‖(2 * ε : ℂ)‖ = 2 * ε := by simp [Real.norm_eq_abs, abs_of_pos hε]
      have hdg : ε ≤ ‖(2 * ε : ℂ) + z m n‖ := by
        have ht := norm_add_le ((2 * ε : ℂ) + z m n) (-(z m n))
        rw [add_neg_cancel_right, norm_neg, h2ε] at ht; linarith
      have hdne : (2 * ε : ℂ) + z m n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hdg; linarith
      have hfr : ‖1 / ((2 * ε : ℂ) + z m n) - 1 / (2 * ε : ℂ)‖ ≤ ‖z m n‖ / ε ^ 2 := by
        rw [show 1 / ((2 * ε : ℂ) + z m n) - 1 / (2 * ε : ℂ) =
              -(z m n) / ((2 * ε : ℂ) * ((2 * ε : ℂ) + z m n)) by
            field_simp [hdne, Complex.ofReal_ne_zero.mpr hε.ne']; ring,
          norm_div, norm_neg, norm_mul (2 * (ε : ℂ)), h2ε]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by nlinarith)
      rw [show ‖1 / ε ^ 2‖ = 1 / ε ^ 2 by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]]
      simpa [term, norm_mul, div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_left hfr (norm_nonneg (num m n))
  refine (isBigO_doubleSum_mul ((ds * bp : ℂ) / (N : ℂ) ^ 2) hpair).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε; symm
  rw [Matrix.map_apply, Matrix.sub_apply, Complex.ofReal_sub]
  change (ouLeadMatrix (perturbedCirculantFriction (singlePropRow p bp) ε) S).map
      Complex.ofReal j k - (singleSensorFirstRegimeApprox N p s bp ds ε j k : ℂ) = _
  rw [congrFun (congrFun
      (map_ofReal_ouLeadMatrix_singleProp_singleSensor hp hbp hε s ds hD) j) k,
    ← firstRegime_leading_sum hp s bp ds ε j k]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, circulantMode_mul]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
    dsimp [num, z, term]; ring

/-- Asymptotic first-regime unit leading eigenvector `(i e_s + e_{s - p}) / √2` (Theorem 4.5). -/
def singleSensorFirstRegimeEigenvec (N : ℕ) (p s : Fin N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦
    (Complex.I * (if k = s then 1 else 0) + (if k = s - p then 1 else 0)) / (Real.sqrt 2 : ℂ)
/-- Definitional unfolding of `singleSensorFirstRegimeEigenvec`. -/
theorem singleSensorFirstRegimeEigenvec_def (N : ℕ) (p s : Fin N) :
    singleSensorFirstRegimeEigenvec N p s = WithLp.toLp 2 fun k : Fin N ↦
      (Complex.I * (if k = s then 1 else 0) + (if k = s - p then 1 else 0)) /
        (Real.sqrt 2 : ℂ) := by rfl
@[simp, grind =] theorem singleSensorFirstRegimeEigenvec_apply (N : ℕ) (p s k : Fin N) :
    singleSensorFirstRegimeEigenvec N p s k =
      (Complex.I * (if k = s then 1 else 0) + (if k = s - p then 1 else 0)) /
        (Real.sqrt 2 : ℂ) := by rfl

/-- When `p ≠ 0`, `singleSensorFirstRegimeEigenvec N p s` is a unit vector. -/
theorem norm_singleSensorFirstRegimeEigenvec {N : ℕ} [NeZero N] {p : Fin N} (hp : p ≠ 0)
    (s : Fin N) : ‖singleSensorFirstRegimeEigenvec N p s‖ = 1 := by
  have hsp : s - p ≠ s := fun h ↦ hp (by simpa using congrArg (s - ·) h)
  have hsq : ‖singleSensorFirstRegimeEigenvec N p s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ k : Fin N, ‖singleSensorFirstRegimeEigenvec N p s k‖ ^ 2 =
        (if k = s then (1 / 2 : ℝ) else 0) + (if k = s - p then (1 / 2 : ℝ) else 0) by
      intro k; rw [singleSensorFirstRegimeEigenvec_apply, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), div_pow,
        Real.sq_sqrt zero_le_two]
      by_cases hks : k = s <;> by_cases hksp : k = s - p <;> simp_all [hsp.symm],
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
  nlinarith [norm_nonneg (singleSensorFirstRegimeEigenvec N p s)]

/-- When `p ≠ 0`, `bp ≠ 0`, `ds ≠ 0`, `ε ≠ 0`, `singleSensorFirstRegimeApprox` has rank `2`. -/
theorem rank_singleSensorFirstRegimeApprox {N : ℕ} [NeZero N] {p : Fin N} (hp : p ≠ 0)
    (s : Fin N) {bp ds ε : ℝ} (hbp : bp ≠ 0) (hds : ds ≠ 0) (hε : ε ≠ 0) :
    (singleSensorFirstRegimeApprox N p s bp ds ε).rank = 2 := by
  have hsp : s - p ≠ s := fun h ↦ hp (by simpa using congrArg (s - ·) h)
  have hc : ds * bp / (2 * ε) ≠ 0 := div_ne_zero (mul_ne_zero hds hbp) (mul_ne_zero two_ne_zero hε)
  rw [singleSensorFirstRegimeApprox_eq_smul_skewOuter hp,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
    Matrix.rank_skewOuter_eq_two_iff]
  exact LinearIndependent.pair_iff.mpr fun c₁ c₂ hrel ↦
    ⟨by simpa [hsp, hsp.symm] using congrFun hrel (s - p),
     by simpa [hsp, hsp.symm] using congrFun hrel s⟩

/-- Exact complex eigenpair of `singleSensorFirstRegimeApprox` via
`Matrix.map_ofReal_skewOuter_mulVec_eigenvecPos`. -/
theorem map_ofReal_singleSensorFirstRegimeApprox_mulVec {N : ℕ} [NeZero N] {p : Fin N}
    (hp : p ≠ 0) (s : Fin N) (bp ds ε : ℝ) :
    (singleSensorFirstRegimeApprox N p s bp ds ε).map Complex.ofReal *ᵥ
        (singleSensorFirstRegimeEigenvec N p s).ofLp =
      (((ds * bp / (2 * ε) : ℝ) : ℂ) * Complex.I) •
        (singleSensorFirstRegimeEigenvec N p s).ofLp := by
  have hsp : s - p ≠ s := fun h ↦ hp (by simpa using congrArg (s - ·) h)
  let a : Fin N → ℝ := Pi.single (s - p) (1 : ℝ); let b : Fin N → ℝ := Pi.single s (1 : ℝ)
  have harea : Matrix.skewOuterGramArea a b = 1 := by
    rw [Matrix.skewOuterGramArea_def]; simp [a, b, dotProduct, Pi.single_apply, hsp.symm]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hv_eq : Matrix.skewOuterEigenvecPos a b =
      (Complex.I * (Real.sqrt 2 : ℂ)) • (singleSensorFirstRegimeEigenvec N p s).ofLp := by
    ext k; simp only [Matrix.skewOuterEigenvecPos_apply, harea, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, singleSensorFirstRegimeEigenvec_def, a, b, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsp.symm,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    field_simp [hsqrt2]
    by_cases hks : k = s <;> by_cases hksp : k = s - p <;>
      simp_all [hsp.symm]
  have heig := Matrix.map_ofReal_skewOuter_mulVec_eigenvecPos a b
  rw [harea, hv_eq, Matrix.mulVec_smul] at heig
  have heig0 : (Matrix.skewOuter a b).map Complex.ofReal *ᵥ
      (singleSensorFirstRegimeEigenvec N p s).ofLp =
      Complex.I • (singleSensorFirstRegimeEigenvec N p s).ofLp :=
    smul_right_injective _ (mul_ne_zero Complex.I_ne_zero hsqrt2) <| by
      simpa [smul_smul, mul_comm] using heig
  rw [show (singleSensorFirstRegimeApprox N p s bp ds ε).map Complex.ofReal =
        ((ds * bp / (2 * ε) : ℝ) : ℂ) • (Matrix.skewOuter a b).map Complex.ofReal by
      rw [singleSensorFirstRegimeApprox_eq_smul_skewOuter hp]; ext i j; simp [a, b],
    Matrix.smul_mulVec, heig0, smul_smul]

private lemma firstRegime_hermitian_top_eig {m : ℕ} {p : Fin (m + 2)} (hp : p ≠ 0)
    (s : Fin (m + 2)) {bp ds : ℝ} (hbp : bp < 0) (hds : 0 < ds) :
    let A₀ := singleSensorFirstRegimeApprox (m + 2) p s bp ds 1
    let hA₀ : A₀ᵀ = -A₀ := transpose_singleSensorFirstRegimeApprox hp s bp ds 1
    (isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 0 = -(ds * bp) / 2 ∧
      (isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 1 <
        (isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 0 := by
  intro A₀ hA₀
  set H₀ := Complex.I • A₀.map Complex.ofReal
  have hH₀ : H₀.IsHermitian := isHermitian_I_smul_map_ofReal hA₀
  set α : ℝ := -(ds * bp) / 2; have hα : 0 < α := by dsimp [α]; nlinarith
  let v₀ := singleSensorFirstRegimeEigenvec (m + 2) p s
  have hv₀_norm : ‖v₀‖ = 1 := norm_singleSensorFirstRegimeEigenvec hp s
  have hquad_le : ∀ x : EuclideanSpace ℂ (Fin (m + 2)),
      (⟪x, H₀.toEuclideanLin x⟫_ℂ).re ≤ α * ‖⟪v₀, x⟫_ℂ‖ ^ 2 := fun x ↦ by
    have hinner : ⟪v₀, x⟫_ℂ = (-Complex.I * x s + x (s - p)) / (Real.sqrt 2 : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [v₀, singleSensorFirstRegimeEigenvec_apply, Pi.star_apply, star_div₀, star_add,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal, apply_ite (starRingEnd ℂ),
        map_one, map_zero, mul_div_assoc', ← Finset.sum_div, mul_add, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hnv : ‖⟪v₀, x⟫_ℂ‖ ^ 2 =
        (((x s).im + (x (s - p)).re) ^ 2 + ((x (s - p)).im - (x s).re) ^ 2) / 2 := by
      rw [hinner, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), div_pow, Real.sq_sqrt zero_le_two,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hlhs : ⟪x, H₀.toEuclideanLin x⟫_ℂ =
        (-Complex.I * (α : ℂ)) * (x s * star (x (s - p)) - x (s - p) * star (x s)) := by
      let a : Fin (m + 2) → ℂ := Pi.single (s - p) 1; let b : Fin (m + 2) → ℂ := Pi.single s 1
      have hH : H₀ = (-Complex.I * (α : ℂ)) • Matrix.skewOuter a b := by
        dsimp [H₀, A₀, α]; rw [singleSensorFirstRegimeApprox_eq_smul_skewOuter hp]
        ext i j; simp [a, b, Matrix.skewOuter_apply, Pi.single_apply, apply_ite Complex.ofReal]
        ring
      rw [EuclideanSpace.inner_eq_star_dotProduct]; change (H₀ *ᵥ x.ofLp) ⬝ᵥ star x.ofLp = _
      rw [hH, Matrix.smul_mulVec, Matrix.skewOuter_mulVec, smul_dotProduct, sub_dotProduct,
        smul_dotProduct, smul_dotProduct]; simp [a, b, dotProduct, Pi.single_apply]
    rw [hlhs, hnv]; simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg hα.le (sq_nonneg ((x s).im - (x (s - p)).re)),
      mul_nonneg hα.le (sq_nonneg ((x s).re + (x (s - p)).im))]
  let b := hH₀.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 2))))
  have htop_re : ∀ k : Fin (Fintype.card (Fin (m + 2))),
      (⟪b (e k), H₀.toEuclideanLin (b (e k))⟫_ℂ).re = hH₀.eigenvalues₀ k := fun k ↦ by
    rw [hH₀.toEuclideanLin_eigenvectorBasis (e k), hH₀.eigenvalues_apply_equivOfCardEq k,
      inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 (e k)]; simp
  have hle_α : hH₀.eigenvalues₀ 0 ≤ α := by
    have h1 : ‖⟪v₀, b (e 0)⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm v₀ _).trans <| by
      rw [hv₀_norm, b.orthonormal.1 (e 0), mul_one]
    have hsq : ‖⟪v₀, b (e 0)⟫_ℂ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ⟪v₀, b (e 0)⟫_ℂ]
    rw [← htop_re 0]; exact (hquad_le (b (e 0))).trans (by nlinarith)
  have hge_α : α ≤ hH₀.eigenvalues₀ 0 := by
    have hv₀_eig : H₀.toEuclideanLin v₀ = (α : ℂ) • v₀ := by
      ext j; exact congrFun (by
        rw [show H₀ = Complex.I • A₀.map Complex.ofReal from rfl, Matrix.smul_mulVec,
          map_ofReal_singleSensorFirstRegimeApprox_mulVec hp s bp ds 1, smul_smul]; congr 1
        dsimp [α]; push_cast; linear_combination ((ds * bp / 2 : ℂ)) * Complex.I_sq :
        H₀ *ᵥ v₀.ofLp = (α : ℂ) • v₀.ofLp) j
    have hray : (⟪v₀, H₀.toEuclideanLin v₀⟫_ℂ).re ≤ hH₀.eigenvalues₀ 0 * ‖v₀‖ ^ 2 := by
      rw [show ⟪v₀, H₀.toEuclideanLin v₀⟫_ℂ =
            ∑ i : Fin (m + 2), (hH₀.eigenvalues i : ℂ) * (‖⟪b i, v₀⟫_ℂ‖ : ℂ) ^ 2 by
          conv_lhs => rw [(b.sum_repr' v₀).symm]
          exact hH₀.inner_toEuclideanLin_sum_smul_eigenvectorBasis fun i ↦ ⟪b i, v₀⟫_ℂ,
        Complex.re_sum, ← b.sum_sq_norm_inner_right v₀, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right (hH₀.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)
    rw [hv₀_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₀_norm] at hray; simpa using hray
  have heig0 : hH₀.eigenvalues₀ 0 = α := le_antisymm hle_α hge_α
  have he01 : e 0 ≠ e 1 := e.injective.ne fun h ↦ by
    have hv := congrArg Fin.val h; rw [Fin.val_zero] at hv
    have h1 : ((1 : Fin (Fintype.card (Fin (m + 2)))) : ℕ) = 1 := by
      change 1 % Fintype.card (Fin (m + 2)) = 1
      rw [Fintype.card_fin]; exact Nat.mod_eq_of_lt (by omega)
    omega
  have hu1_sq : ‖⟪v₀, b (e 1)⟫_ℂ‖ ^ 2 = 0 := by
    have hq0 := hquad_le (b (e 0)); rw [htop_re 0, heig0] at hq0
    have hpv := b.sum_sq_norm_inner_right v₀; rw [hv₀_norm, one_pow] at hpv
    have hbes : ‖⟪b (e 0), v₀⟫_ℂ‖ ^ 2 + ‖⟪b (e 1), v₀⟫_ℂ‖ ^ 2 ≤ 1 := by
      rw [← hpv]; simpa [Finset.sum_pair he01] using Finset.sum_le_univ_sum_of_nonneg
        (s := ({e 0, e 1} : Finset (Fin (m + 2)))) (f := fun i ↦ ‖⟪b i, v₀⟫_ℂ‖ ^ 2)
        fun _ ↦ sq_nonneg _
    rw [norm_inner_symm (b (e 0)) v₀, norm_inner_symm (b (e 1)) v₀] at hbes
    nlinarith [sq_nonneg ‖⟪v₀, b (e 1)⟫_ℂ‖]
  exact ⟨heig0, lt_of_le_of_lt
    (by rw [← htop_re 1]; exact (hquad_le (b (e 1))).trans (by rw [hu1_sq]; simp)) (heig0 ▸ hα)⟩

/-- **Theorem 4.5 (First Regime Leading Eigenvector Asymptotic Expansion).** Any family `u` of unit
leading eigenvectors of `Q(ε)` converges projectively (and directly when phase-aligned) to
`v₀ = (i e_s + e_{s - p}) / √2` as `ε → ∞`. -/
theorem tendsto_singleSensor_firstRegime_leading_eigenvector {m M : ℕ}
    {p : Fin (m + 2)} (hp : p ≠ 0) {bp : ℝ} (hbp : bp < 0) (s : Fin (m + 2)) {ds : ℝ} (hds : 0 < ds)
    {S : Matrix (Fin (m + 2)) (Fin M) ℝ} (hD : ouDiffusion S = Matrix.diagonal (Pi.single s ds))
    {u : ℝ → EuclideanSpace ℂ (Fin (m + 2))} (hu_norm : ∀ᶠ ε in atTop, ‖u ε‖ = 1)
    (hu_eig : ∀ᶠ ε in atTop,
      (Complex.I • (ouLeadMatrix (perturbedCirculantFriction (singlePropRow p bp) ε) S).map
          Complex.ofReal) *ᵥ (u ε).ofLp =
        ((isHermitian_I_smul_map_ofReal (transpose_ouLeadMatrix
            (perturbedCirculantFriction (singlePropRow p bp) ε) S)).eigenvalues₀ 0 : ℂ) •
          (u ε).ofLp) :
    let v₀ := singleSensorFirstRegimeEigenvec (m + 2) p s
    Tendsto (fun ε ↦ ε * (isHermitian_I_smul_map_ofReal (transpose_ouLeadMatrix
        (perturbedCirculantFriction (singlePropRow p bp) ε) S)).eigenvalues₀ 0)
      atTop (𝓝 (-(ds * bp) / 2)) ∧
      Tendsto (fun ε ↦ ‖u ε - ⟪v₀, u ε⟫_ℂ • v₀‖) atTop (𝓝 0) ∧
      ((∀ᶠ ε in atTop, 0 ≤ (⟪v₀, u ε⟫_ℂ).re ∧ (⟪v₀, u ε⟫_ℂ).im = 0) →
        Tendsto u atTop (𝓝 v₀)) := by
  intro v₀
  let Q := fun ε ↦ ouLeadMatrix (perturbedCirculantFriction (singlePropRow p bp) ε) S
  let A := singleSensorFirstRegimeApprox (m + 2) p s bp ds
  have hQ : ∀ ε, (Q ε)ᵀ = -Q ε := fun _ ↦ transpose_ouLeadMatrix _ S
  have hA₀ : (A 1)ᵀ = -A 1 := transpose_singleSensorFirstRegimeApprox hp s bp ds 1
  have hlim : Tendsto (fun ε ↦ ε • Q ε) atTop (𝓝 (A 1)) := by
    refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ ?_
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
      ((isMatrixBigOAtTop_singleSensor_firstRegime hp hbp.le s ds hD) j k)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_inv_atTop_zero.const_mul C))
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with ε hCε hε
    have hsc : ε * A ε j k = A 1 j k := by
      simp only [A, singleSensorFirstRegimeApprox_apply]
      split_ifs <;> first | (field_simp [hε.ne']; done) | simp
    change ‖((Q ε - A ε).map Complex.ofReal) j k‖ ≤ C * ‖1 / ε ^ 2‖ at hCε
    rw [Matrix.map_apply, Matrix.sub_apply, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / ε ^ 2)] at hCε
    rw [show (ε • Q ε) j k - A 1 j k = ε * (Q ε j k - A ε j k) by simp [mul_sub, hsc],
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε]
    calc _ ≤ ε * (C * (1 / ε ^ 2)) := mul_le_mul_of_nonneg_left hCε hε.le
      _ = C * ε⁻¹ := by field_simp [hε.ne']
  obtain ⟨heig0, hgap⟩ := firstRegime_hermitian_top_eig hp s hbp hds
  have hv₀_eig : (Complex.I • (A 1).map Complex.ofReal) *ᵥ v₀.ofLp =
      ((isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 0 : ℂ) • v₀.ofLp := by
    rw [heig0, Matrix.smul_mulVec, map_ofReal_singleSensorFirstRegimeApprox_mulVec hp s bp ds 1,
      smul_smul]; congr 1; push_cast; linear_combination ((ds * bp / 2 : ℂ)) * Complex.I_sq
  simpa only [heig0] using tendsto_skewSymm_leading_eigenvector_of_tendsto hQ hA₀
    (eventually_gt_atTop (0 : ℝ)) hlim hgap (norm_singleSensorFirstRegimeEigenvec hp s)
    hv₀_eig hu_norm hu_eig

end FirstRegime

/-! ### 3. Second Regime: Asymptotic Lead Matrix Limit (Theorem 4.6) -/

section SecondRegime

private lemma eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hnorm : ‖z‖ = 1) (hre : z.re = 1) :
    z = 1 := by
  have h := Complex.normSq_eq_norm_sq z; rw [hnorm, one_pow, Complex.normSq_apply] at h
  exact Complex.ext hre (by simp; nlinarith)

private lemma fourierRoot_pow_eq_one_iff {N : ℕ} [NeZero N] {p : Fin N}
    (hp : Nat.Coprime (p : ℕ) N) (m : Fin N) : fourierRoot N m ^ (p : ℕ) = 1 ↔ m = 0 := by
  refine ⟨fun h1 ↦ ?_, by rintro rfl; simp⟩
  rw [fourierRoot_def, ← Complex.exp_nat_mul] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul := congrArg (· * (N : ℂ)) hk
  rw [show ((p : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (m : ℕ) / N) * N =
        (2 * Real.pi * Complex.I) * ((((m : ℕ) * (p : ℕ) : ℕ) : ℤ) : ℂ) by
      push_cast; field_simp [hN0],
    show ((k : ℂ) * (2 * Real.pi * Complex.I)) * N =
        (2 * Real.pi * Complex.I) * ((k * N : ℤ) : ℂ) by push_cast; ring] at hmul
  have hint : (((m : ℕ) * (p : ℕ) : ℕ) : ℤ) = k * (N : ℤ) :=
    Int.cast_injective (mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hmul)
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt
    (hp.symm.dvd_of_dvd_mul_right (Int.ofNat_dvd.mp ⟨k, by linarith⟩)) m.isLt)

/-- Denominator vanishing characterization for Theorem 4.6: under `Nat.Coprime (p : ℕ) N`,
`fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) = 2 ↔ m = 0 ∧ n = 0`. -/
theorem fourierRoot_pow_add_eq_two_iff {N : ℕ} [NeZero N] {p : Fin N}
    (hp : Nat.Coprime (p : ℕ) N) (m n : Fin N) :
    fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) = 2 ↔ m = 0 ∧ n = 0 := by
  refine ⟨fun hsum ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have hnm : ‖fourierRoot N m ^ (p : ℕ)‖ = 1 := by rw [norm_pow, norm_fourierRoot, one_pow]
  have hnn : ‖fourierRoot N n ^ (p : ℕ)‖ = 1 := by rw [norm_pow, norm_fourierRoot, one_pow]
  have hre : (fourierRoot N m ^ (p : ℕ)).re + (fourierRoot N n ^ (p : ℕ)).re = 2 := by
    simpa using congrArg Complex.re hsum
  have hrm : (fourierRoot N m ^ (p : ℕ)).re ≤ 1 := hnm ▸ Complex.re_le_norm _
  have hrn : (fourierRoot N n ^ (p : ℕ)).re ≤ 1 := hnn ▸ Complex.re_le_norm _
  exact ⟨(fourierRoot_pow_eq_one_iff hp m).mp
      (eq_one_of_norm_eq_one_of_re_eq_one hnm (by linarith)),
    (fourierRoot_pow_eq_one_iff hp n).mp
      (eq_one_of_norm_eq_one_of_re_eq_one hnn (by linarith))⟩

/-- Second-regime (`ε → 0⁺`) asymptotic limit matrix (Theorem 4.6), `(0, 0)` summand set to `0`. -/
def singleSensorSecondRegimeLimit (N : ℕ) [NeZero N] (p s : Fin N) (ds : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((ds : ℂ) / N) • ∑ m : Fin N, ∑ n : Fin N,
    (if m = 0 ∧ n = 0 then (0 : ℂ)
     else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
         fourierRoot N (m + n) ^ (-(s : ℤ))) /
       (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) •
      Matrix.vecMulVec (circulantMode N m) (circulantMode N n)
/-- Definitional unfolding of `singleSensorSecondRegimeLimit`. -/
theorem singleSensorSecondRegimeLimit_def (N : ℕ) [NeZero N] (p s : Fin N) (ds : ℝ) :
    singleSensorSecondRegimeLimit N p s ds =
      ((ds : ℂ) / N) • ∑ m : Fin N, ∑ n : Fin N,
        (if m = 0 ∧ n = 0 then (0 : ℂ)
         else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
             fourierRoot N (m + n) ^ (-(s : ℤ))) /
           (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) •
          Matrix.vecMulVec (circulantMode N m) (circulantMode N n) := by rfl

private lemma singleSensorSecondRegimeLimit_apply (N : ℕ) [NeZero N] (p s : Fin N) (ds : ℝ)
    (j k : Fin N) : singleSensorSecondRegimeLimit N p s ds j k =
      ((ds : ℂ) / (N : ℂ) ^ 2) * ∑ m : Fin N, ∑ n : Fin N,
        (if m = 0 ∧ n = 0 then (0 : ℂ)
         else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
             fourierRoot N (m + n) ^ (-(s : ℤ))) /
           (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) *
          (fourierRoot N m ^ (j : ℕ) * fourierRoot N n ^ (k : ℕ)) := by
  rw [singleSensorSecondRegimeLimit_def]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum, circulantMode_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Theorem 4.6 (Second Regime Lead Matrix Asymptotic Formula).** Under `Nat.Coprime (p : ℕ) N`
and `bp < 0`, `Q(ε) - singleSensorSecondRegimeLimit N p s ds = O(ε)` as `ε → 0⁺`. -/
theorem isMatrixBigOZeroRight_singleSensor_secondRegime {N M : ℕ} [NeZero N]
    {p : Fin N} (hp : Nat.Coprime (p : ℕ) N) {bp : ℝ} (hbp : bp < 0) (s : Fin N) (ds : ℝ)
    {S : Matrix (Fin N) (Fin M) ℝ} (hD : ouDiffusion S = Matrix.diagonal (Pi.single s ds)) :
    IsMatrixBigOZeroRight
      (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction (singlePropRow p bp) ε) S).map
          Complex.ofReal - singleSensorSecondRegimeLimit N p s ds) (fun ε ↦ ε) := by
  rw [isMatrixBigOZeroRight_iff]; intro j k
  by_cases hp0 : p = 0
  · subst hp0; obtain rfl : N = 1 := by simpa using hp
    obtain rfl : j = k := Subsingleton.elim j k
    have hzero : ∀ ε : ℝ, ((ouLeadMatrix (perturbedCirculantFriction (singlePropRow 0 bp) ε) S).map
        Complex.ofReal - singleSensorSecondRegimeLimit 1 0 s ds) j j = 0 := fun ε ↦ by
      have h := congrFun (congrFun
        (transpose_ouLeadMatrix (perturbedCirculantFriction (singlePropRow 0 bp) ε) S) j) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simp [Matrix.sub_apply,
        show ouLeadMatrix (perturbedCirculantFriction (singlePropRow 0 bp) ε) S j j = 0 by linarith,
        singleSensorSecondRegimeLimit_def]
    simp_rw [hzero]; exact Asymptotics.isBigO_zero _ _
  · let num : Fin N → Fin N → ℂ := fun m n ↦
      (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) * fourierRoot N (m + n) ^ (-(s : ℤ))
    let den : Fin N → Fin N → ℂ := fun m n ↦
      fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2
    let term : Fin N → Fin N → ℝ → ℂ := fun m n ε ↦
      ((bp : ℂ) * num m n / ((2 * ε : ℂ) + (bp : ℂ) * den m n) -
        if m = 0 ∧ n = 0 then (0 : ℂ) else num m n / den m n) *
        (circulantMode N m j * circulantMode N n k)
    have hpair : ∀ m n : Fin N, Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (term m n) (fun ε ↦ ε) :=
      fun m n ↦ by
        by_cases h00 : m = 0 ∧ n = 0
        · rcases h00 with ⟨rfl, rfl⟩
          rw [show term 0 0 = 0 by ext ε; simp [term, num]]; exact Asymptotics.isBigO_zero _ _
        · have hd_ne : den m n ≠ 0 := fun h0 ↦ h00 ((fourierRoot_pow_add_eq_two_iff hp m n).mp
            (sub_eq_zero.mp h0))
          have hd_pos : 0 < ‖den m n‖ := norm_pos_iff.mpr hd_ne
          set r : ℝ := ‖(bp : ℂ) * den m n‖
          have hr_pos : 0 < r := norm_pos_iff.mpr
            (mul_ne_zero (Complex.ofReal_ne_zero.mpr hbp.ne) hd_ne)
          set c := num m n * (circulantMode N m j * circulantMode N n k)
          rw [Asymptotics.isBigO_iff]; refine ⟨4 * ‖c‖ / (‖den m n‖ * r), ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 4 by positivity)] with ε ⟨hεp, hεl⟩
          have h2ε : ‖(2 * ε : ℂ)‖ = 2 * ε := by simp [Real.norm_eq_abs, abs_of_pos hεp]
          have hdg : r / 2 ≤ ‖(2 * ε : ℂ) + (bp : ℂ) * den m n‖ := by
            have ht := norm_add_le ((2 * ε : ℂ) + (bp : ℂ) * den m n) (-(2 * ε : ℂ))
            rw [show (2 * ε : ℂ) + (bp : ℂ) * den m n + -(2 * ε : ℂ) = (bp : ℂ) * den m n by ring,
              norm_neg, h2ε] at ht; linarith
          have hdne : (2 * ε : ℂ) + (bp : ℂ) * den m n ≠ 0 := fun h0 ↦ by
            rw [h0, norm_zero] at hdg; linarith
          rw [show term m n ε = ((-2 * (ε : ℂ)) / (den m n * ((2 * ε : ℂ) + (bp : ℂ) * den m n)))
                * c by
              dsimp only [term, c]; simp only [h00, ↓reduceIte]; field_simp [hd_ne, hdne]; ring,
            norm_mul, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεp]
          have hfr : 2 * ε / (‖den m n‖ * ‖(2 * ε : ℂ) + (bp : ℂ) * den m n‖) ≤
              4 / (‖den m n‖ * r) * ε :=
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hdg hd_pos.le)).trans
              (by field_simp [hd_pos.ne', hr_pos.ne']; ring_nf; rfl)
          calc _ ≤ 4 / (‖den m n‖ * r) * ε * ‖c‖ := mul_le_mul_of_nonneg_right hfr (norm_nonneg c)
            _ = 4 * ‖c‖ / (‖den m n‖ * r) * ε := by ring
    refine (isBigO_doubleSum_mul ((ds : ℂ) / N) hpair).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Matrix.sub_apply, congrFun (congrFun
        (map_ofReal_ouLeadMatrix_singleProp_singleSensor hp0 hbp.le hε s ds hD) j) k,
      singleSensorSecondRegimeLimit_def]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      dsimp [term, num, den]; ring

end SecondRegime

/-! ### 4. Special Case `p = 1`, `s = N - 1`, Exact Series, and Theorem 4.7 Counterexamples -/

section SpecialCaseLastSensor

/-- Knuth binomial difference identity (§4.3): for `1 ≤ n`,
`choose (n - 1) k - (if k = 0 then 0 else choose (n - 1) (k - 1)) = ((n - 2 k) / n) * choose n k`.
-/
theorem choose_sub_one_sub_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((Nat.choose (n - 1) k : ℝ) -
        (if k = 0 then 0 else (Nat.choose (n - 1) (k - 1) : ℝ))) =
      (((n : ℝ) - 2 * (k : ℝ)) / (n : ℝ)) * (Nat.choose n k : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases k with
  | zero => simp [div_self hn0]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hpas : (Nat.choose n (m + 1) : ℝ) =
        (Nat.choose (n - 1) m : ℝ) + (Nat.choose (n - 1) (m + 1) : ℝ) := by
      exact_mod_cast (by conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.choose_succ_succ])
    have habs : (n : ℝ) * (Nat.choose (n - 1) m : ℝ) =
        (Nat.choose n (m + 1) : ℝ) * ((m : ℝ) + 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) m; rw [show (n - 1) + 1 = n by omega] at h
      exact_mod_cast h
    rw [div_mul_eq_mul_div, eq_div_iff hn0]; push_cast
    linear_combination -(n : ℝ) * hpas - 2 * habs

/-- The `r`-th term of the convergent binomial series for `singleSensorSecondRegimeLimit` (§4.3). -/
def singleSensorSecondRegimeTerm (N : ℕ) (j k : Fin N) (r : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (r + 1) * ∑ q ∈ Finset.range (r + 1), (Nat.choose r q : ℝ) *
    ((if ((r : ℤ) + (j : ℕ) + 1) ≡ (q : ℤ) [ZMOD N] ∧
          ((q : ℤ) + (k : ℕ) + 2) ≡ 0 [ZMOD N] then (1 : ℝ) else 0) -
     (if ((r : ℤ) + (j : ℕ) + 2) ≡ (q : ℤ) [ZMOD N] ∧
          ((q : ℤ) + (k : ℕ) + 1) ≡ 0 [ZMOD N] then (1 : ℝ) else 0))
/-- Definitional unfolding of `singleSensorSecondRegimeTerm`. -/
theorem singleSensorSecondRegimeTerm_def (N : ℕ) (j k : Fin N) (r : ℕ) :
    singleSensorSecondRegimeTerm N j k r =
      (1 / 2 : ℝ) ^ (r + 1) * ∑ q ∈ Finset.range (r + 1), (Nat.choose r q : ℝ) *
        ((if ((r : ℤ) + (j : ℕ) + 1) ≡ (q : ℤ) [ZMOD N] ∧
              ((q : ℤ) + (k : ℕ) + 2) ≡ 0 [ZMOD N] then (1 : ℝ) else 0) -
         (if ((r : ℤ) + (j : ℕ) + 2) ≡ (q : ℤ) [ZMOD N] ∧
              ((q : ℤ) + (k : ℕ) + 1) ≡ 0 [ZMOD N] then (1 : ℝ) else 0)) := by rfl

private lemma ite_mul_ite_complex (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℂ) else 0) * (if Q then (1 : ℂ) else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma norm_fourierRoot_add_div_two_lt_one {N : ℕ} [NeZero N] {m n : Fin N} (hmn : m ≠ n) :
    ‖(fourierRoot N m + fourierRoot N n) / 2‖ < 1 := by
  rw [norm_div, Complex.norm_ofNat, div_lt_one zero_lt_two]
  refine lt_of_le_of_ne
    ((norm_add_le _ _).trans (by rw [norm_fourierRoot, norm_fourierRoot]; norm_num))
    fun heq ↦ hmn ?_
  have hpn : ‖fourierRoot N m * star (fourierRoot N n)‖ = 1 := by
    rw [norm_mul, norm_star, norm_fourierRoot, norm_fourierRoot, mul_one]
  have hnsq : Complex.normSq (fourierRoot N m + fourierRoot N n) = 4 := by
    rw [Complex.normSq_eq_norm_sq, heq]; norm_num
  rw [Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    norm_fourierRoot, norm_fourierRoot, ← Complex.star_def] at hnsq
  have hdiff : fourierRoot N (m - n) = 1 := by
    rw [sub_eq_add_neg, fourierRoot_add, fourierRoot_neg,
      eq_one_of_norm_eq_one_of_re_eq_one hpn (by linarith)]
  by_cases hN1 : N = 1
  · subst hN1; exact Subsingleton.elim m n
  · have h1v : ((1 : Fin N) : ℕ) = 1 := by
      change 1 % N = 1; exact Nat.mod_eq_of_lt (by have := NeZero.pos N; omega)
    exact sub_eq_zero.mp ((fourierRoot_pow_eq_one_iff (by rw [h1v]; exact Nat.coprime_one_left N)
      (m - n)).mp (by rw [h1v, pow_one]; exact hdiff))

/-- **Exact full-series identity (§4.3).** For `2 ≤ N`, `singleSensorSecondRegimeTerm N j k` is
summable in `ℝ`, and its real sum cast to `ℂ` equals the `(j, k)` entry of
`singleSensorSecondRegimeLimit N 1 ⟨N - 1, _⟩ 1`. -/
theorem singleSensorSecondRegimeLimit_last_entry_eq_tsum {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (j k : Fin N) :
    Summable (singleSensorSecondRegimeTerm N j k) ∧
      singleSensorSecondRegimeLimit N 1 ⟨N - 1, by omega⟩ 1 j k =
        ((∑' r : ℕ, singleSensorSecondRegimeTerm N j k r : ℝ) : ℂ) := by
  have h1v : ((1 : Fin N) : ℕ) = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hs_pow : ∀ m n : Fin N, fourierRoot N (m + n) ^ (-((⟨N - 1, by omega⟩ : Fin N) : ℤ)) =
      fourierRoot N m * fourierRoot N n := fun m n ↦ by
    have hN1 : fourierRoot N (m + n) ^ (N : ℤ) = 1 := by rw [zpow_natCast, fourierRoot_pow_card]
    have hexp : (N : ℤ) + -((⟨N - 1, by omega⟩ : Fin N) : ℤ) = 1 := by
      change (N : ℤ) + -((N - 1 : ℕ) : ℤ) = 1; omega
    rw [← one_mul (fourierRoot N (m + n) ^ _), ← hN1, fourierRoot_zpow_mul, hexp, zpow_one,
      fourierRoot_add]
  let u : Fin N → Fin N → ℂ := fun m n ↦
    (fourierRoot N m - fourierRoot N n) * (fourierRoot N m * fourierRoot N n)
  let e : Fin N → Fin N → ℂ := fun m n ↦ fourierRoot N m ^ (j : ℕ) * fourierRoot N n ^ (k : ℕ)
  have hpair : ∀ m n : Fin N,
      HasSum (fun r : ℕ ↦ (-(1 / (2 * (N : ℂ) ^ 2))) * (u m n * e m n) *
          ((fourierRoot N m + fourierRoot N n) / 2) ^ r)
        (((1 : ℂ) / (N : ℂ) ^ 2) * ((if m = 0 ∧ n = 0 then (0 : ℂ)
          else u m n / (fourierRoot N m + fourierRoot N n - 2)) * e m n)) := fun m n ↦ by
    by_cases hmn : m = n
    · subst hmn
      rw [show (fun r : ℕ ↦ _) = 0 by ext r; simp [u],
        show ((1 : ℂ) / (N : ℂ) ^ 2) * _ = 0 by split_ifs <;> simp [u]]; exact hasSum_zero
    · have h00 : ¬ (m = 0 ∧ n = 0) := fun ⟨hm, hn⟩ ↦ hmn (hm.trans hn.symm)
      have hlt := norm_fourierRoot_add_div_two_lt_one hmn
      have hdne : fourierRoot N m + fourierRoot N n - 2 ≠ 0 := fun h0 ↦ by
        rw [sub_eq_zero.mp h0] at hlt; simp at hlt
      have hsub2 : 1 - (fourierRoot N m + fourierRoot N n) / 2 =
          -(fourierRoot N m + fourierRoot N n - 2) / 2 := by ring
      have hsc := (hasSum_geometric_of_norm_lt_one hlt).mul_left
        ((-(1 / (2 * (N : ℂ) ^ 2))) * (u m n * e m n))
      rwa [show (-(1 / (2 * (N : ℂ) ^ 2))) * (u m n * e m n) *
            (1 - (fourierRoot N m + fourierRoot N n) / 2)⁻¹ =
          ((1 : ℂ) / (N : ℂ) ^ 2) * ((if m = 0 ∧ n = 0 then (0 : ℂ)
            else u m n / (fourierRoot N m + fourierRoot N n - 2)) * e m n) by
        simp only [h00, ↓reduceIte, hsub2, inv_div]; field_simp [hN0, hdne]] at hsc
  have hterm_eq : ∀ r : ℕ,
      (∑ m : Fin N, ∑ n : Fin N, (-(1 / (2 * (N : ℂ) ^ 2))) * (u m n * e m n) *
          ((fourierRoot N m + fourierRoot N n) / 2) ^ r) =
      (singleSensorSecondRegimeTerm N j k r : ℂ) := fun r ↦ by
    let F : Fin N → Fin N → ℕ → ℂ := fun m n q ↦
      (1 / 2 : ℂ) ^ (r + 1) * (Nat.choose r q : ℂ) * ((1 / N : ℂ) * (1 / N : ℂ)) *
        (fourierRoot N m ^ (((r - q : ℕ) : ℤ) + (j : ℕ) + 1) *
            fourierRoot N n ^ ((q : ℤ) + (k : ℕ) + 2) -
          fourierRoot N m ^ (((r - q : ℕ) : ℤ) + (j : ℕ) + 2) *
            fourierRoot N n ^ ((q : ℤ) + (k : ℕ) + 1))
    have hcomm : ∀ m n : Fin N, (-(1 / (2 * (N : ℂ) ^ 2))) * (u m n * e m n) *
        ((fourierRoot N m + fourierRoot N n) / 2) ^ r = ∑ q ∈ Finset.range (r + 1), F m n q := by
      intro m n; rw [div_eq_mul_one_div (fourierRoot N m + fourierRoot N n), mul_pow,
        add_comm (fourierRoot N m), add_pow, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hzp : ∀ (x : Fin N) (a b : ℕ) (c : ℤ), fourierRoot N x ^ ((a : ℤ) + (b : ℤ) + c) =
          fourierRoot N x ^ a * fourierRoot N x ^ b * fourierRoot N x ^ c := fun x a b c ↦ by
        rw [← fourierRoot_zpow_mul, ← fourierRoot_zpow_mul, zpow_natCast, zpow_natCast]
      dsimp only [F, u, e]
      rw [hzp m (r - q) j 1, hzp m (r - q) j 2, hzp n q k 1, hzp n q k 2, pow_succ (1 / 2 : ℂ) r]
      simp only [zpow_one, show ∀ z : ℂ, z ^ (2 : ℤ) = z ^ 2 from fun _ ↦ rfl]
      field_simp [hN0]; ring
    simp_rw [hcomm]
    rw [show (∑ m : Fin N, ∑ n : Fin N, ∑ q ∈ Finset.range (r + 1), F m n q) =
        (1 / 2 : ℂ) ^ (r + 1) * ∑ q ∈ Finset.range (r + 1), (Nat.choose r q : ℂ) *
          (((1 / N : ℂ) * ∑ m : Fin N, fourierRoot N m ^ (((r - q : ℕ) : ℤ) + (j : ℕ) + 1)) *
            ((1 / N : ℂ) * ∑ n : Fin N, fourierRoot N n ^ ((q : ℤ) + (k : ℕ) + 2)) -
           ((1 / N : ℂ) * ∑ m : Fin N, fourierRoot N m ^ (((r - q : ℕ) : ℤ) + (j : ℕ) + 2)) *
            ((1 / N : ℂ) * ∑ n : Fin N, fourierRoot N n ^ ((q : ℤ) + (k : ℕ) + 1))) by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [F]; simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]; ring]
    simp_rw [sum_fourierRoot_zpow]; rw [singleSensorSecondRegimeTerm_def]
    push_cast; congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hsub : ((r - q : ℕ) : ℤ) = (r : ℤ) - (q : ℤ) :=
      Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
    have hd : ∀ c : ℤ, (N : ℤ) ∣ ((r - q : ℕ) : ℤ) + (j : ℕ) + c ↔
        ((r : ℤ) + (j : ℕ) + c) ≡ (q : ℤ) [ZMOD N] := fun c ↦ by
      rw [hsub, Int.modEq_iff_dvd]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by linarith⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by linarith⟩⟩
    have hdk : ∀ c : ℤ, (N : ℤ) ∣ (q : ℤ) + (k : ℕ) + c ↔
        ((q : ℤ) + (k : ℕ) + c) ≡ 0 [ZMOD N] := fun c ↦ by rw [Int.modEq_iff_dvd, zero_sub, dvd_neg]
    simp only [hd 1, hd 2, hdk 1, hdk 2, ite_mul_ite_complex, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero]
  have hhasC : HasSum (fun r : ℕ ↦ (singleSensorSecondRegimeTerm N j k r : ℂ))
      (singleSensorSecondRegimeLimit N 1 ⟨N - 1, by omega⟩ 1 j k) := by
    rw [singleSensorSecondRegimeLimit_apply]; simp only [Complex.ofReal_one, h1v, pow_one, hs_pow,
      Finset.mul_sum]
    simpa only [hterm_eq, u, e] using hasSum_sum (s := Finset.univ) fun m _ ↦
      hasSum_sum (s := Finset.univ) fun n _ ↦ hpair m n
  have hhasR : HasSum (singleSensorSecondRegimeTerm N j k)
      (singleSensorSecondRegimeLimit N 1 ⟨N - 1, by omega⟩ 1 j k).re := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hhasC
  have him0 : (singleSensorSecondRegimeLimit N 1 ⟨N - 1, by omega⟩ 1 j k).im = 0 := by
    have him := Complex.imCLM.hasSum hhasC
    simp only [Complex.imCLM_apply, Complex.ofReal_im] at him; exact him.unique hasSum_zero
  exact ⟨hhasR.summable, by rw [hhasR.tsum_eq]; exact Complex.ext rfl (by simp [him0])⟩

/-- The leading `(u = 2, v = 1)` series term at `r = 2 * N - 3 - j - k` equals
`-asymptoticBinomialSkew N j k` whenever `(j, k) ≠ (N - 1, N - 1)`. -/
theorem singleSensorSecondRegimeTerm_leading_eq_neg_asymptoticBinomialSkew {N : ℕ}
    {j k : Fin N} (hjk : ¬ (j.1 + 1 = N ∧ k.1 + 1 = N)) :
    singleSensorSecondRegimeTerm N j k (2 * N - 3 - j.1 - k.1) =
      -asymptoticBinomialSkew N j k := by
  set a : ℕ := N - 1 - j.1; set b : ℕ := N - 1 - k.1
  have hj_lt : j.1 < N := j.isLt; have hk_lt : k.1 < N := k.isLt
  have hab : 1 ≤ a + b := by omega
  rw [singleSensorSecondRegimeTerm_def, show 2 * N - 3 - j.1 - k.1 + 1 = a + b by omega,
    show 2 * N - 3 - j.1 - k.1 = a + b - 1 by omega]
  have hmod : ∀ m : ℕ, 0 < m → m < 2 * N → (((m : ℤ) ≡ 0 [ZMOD N]) ↔ m = N) := fun m hm1 hm2 ↦ by
    rw [Int.modEq_iff_dvd, zero_sub, dvd_neg, Int.ofNat_dvd]
    exact ⟨fun ⟨t, ht⟩ ↦ by have : t = 1 := by nlinarith
                            nlinarith, fun h ↦ by rw [h]⟩
  have hI1 : ∀ q ∈ Finset.range (a + b), (((a + b - 1 : ℕ) : ℤ) + (j : ℕ) + 1 ≡ (q : ℤ) [ZMOD N] ∧
      ((q : ℤ) + (k : ℕ) + 2) ≡ 0 [ZMOD N]) ↔ (b ≠ 0 ∧ q = b - 1) := fun q hq ↦ by
    have hq_lt : q < a + b := Finset.mem_range.mp hq
    rw [show ((q : ℤ) + (k : ℕ) + 2) ≡ 0 [ZMOD N] ↔ q + k.1 + 2 = N by
      simpa [Nat.cast_add] using hmod (q + k.1 + 2) (by omega) (by omega)]
    exact ⟨fun ⟨_, h2⟩ ↦ by omega, fun ⟨hb0, hqb⟩ ↦
      ⟨by rw [Int.modEq_iff_dvd]; exact ⟨-1, by omega⟩, by omega⟩⟩
  have hI2 : ∀ q ∈ Finset.range (a + b), (((a + b - 1 : ℕ) : ℤ) + (j : ℕ) + 2 ≡ (q : ℤ) [ZMOD N] ∧
      ((q : ℤ) + (k : ℕ) + 1) ≡ 0 [ZMOD N]) ↔ q = b := fun q hq ↦ by
    have hq_lt : q < a + b := Finset.mem_range.mp hq
    rw [show ((q : ℤ) + (k : ℕ) + 1) ≡ 0 [ZMOD N] ↔ q + k.1 + 1 = N by
      simpa [Nat.cast_add] using hmod (q + k.1 + 1) (by omega) (by omega)]
    exact ⟨fun ⟨_, h2⟩ ↦ by omega, fun hqb ↦
      ⟨by rw [Int.modEq_iff_dvd]; exact ⟨-1, by omega⟩, by omega⟩⟩
  rw [Finset.sum_congr rfl (g := fun q ↦
      (if b ≠ 0 ∧ q = b - 1 then (Nat.choose (a + b - 1) q : ℝ) else 0) -
      (if q = b then (Nat.choose (a + b - 1) q : ℝ) else 0)) fun q hq ↦ by
        simp only [hI1 q hq, hI2 q hq]; split_ifs <;> ring,
    Finset.sum_sub_distrib,
    show ∑ q ∈ Finset.range (a + b),
        (if b ≠ 0 ∧ q = b - 1 then (Nat.choose (a + b - 1) q : ℝ) else 0) =
        if b = 0 then 0 else (Nat.choose (a + b - 1) (b - 1) : ℝ) by
      by_cases hb0 : b = 0 <;> simp [hb0, show b - 1 < a + b by omega],
    show ∑ q ∈ Finset.range (a + b), (if q = b then (Nat.choose (a + b - 1) q : ℝ) else 0) =
        (Nat.choose (a + b - 1) b : ℝ) by
      simp only [Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hlt
      · rfl
      · exact_mod_cast (Nat.choose_eq_zero_of_lt (by omega)).symm,
    asymptoticBinomialSkew_apply, asymptoticBinomialEntry_def]
  change _ = -(if a + b = 0 then 0 else _); simp only [show a + b ≠ 0 by omega, ↓reduceIte]
  have hkn := choose_sub_one_sub_eq hab b; rw [Nat.cast_add] at hkn
  linear_combination -((1 / 2 : ℝ) ^ (a + b)) * hkn

/-- Exact evaluation at `N = 2`, `p = 1`, `s = 1`: `(0, 1)` entry equals `-1 / 2`. -/
theorem singleSensorSecondRegimeLimit_fin_two_apply :
    singleSensorSecondRegimeLimit 2 1 1 1 0 1 = -(1 / 2 : ℂ) := by
  have hω1 : fourierRoot 2 1 = -1 := by
    rw [fourierRoot_def]; simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rw [singleSensorSecondRegimeLimit_apply]
  simp only [Fin.sum_univ_two, Complex.ofReal_one, Nat.cast_ofNat]
  have hfin : (0 + 1 : Fin 2) = 1 ∧ (1 + 0 : Fin 2) = 1 ∧ (1 + 1 : Fin 2) = 0 ∧
      (1 : Fin 2) ≠ 0 := by decide
  simp only [hfin, and_self, true_and, and_true, ↓reduceIte, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, fourierRoot_zero, hω1]; norm_num

/-- Exact evaluation at `N = 3`, `p = 1`, `s = 2`: `(1, 2)` entry equals `-4 / 9`. -/
theorem singleSensorSecondRegimeLimit_fin_three_apply :
    singleSensorSecondRegimeLimit 3 1 2 1 1 2 = -(4 / 9 : ℂ) := by
  set ω : ℂ := fourierRoot 3 1; have hω3 : ω ^ 3 = 1 := fourierRoot_pow_card 3 1
  have hω_ne : ω ≠ 1 := fun h1 ↦ absurd
    ((fourierRoot_pow_eq_one_iff (by decide : Nat.Coprime ((1 : Fin 3) : ℕ) 3) 1).mp
      (by simpa [ω] using h1)) (by decide)
  have hcyc : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hω3 : (ω - 1) * (ω ^ 2 + ω + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hω_ne)
  have hω2 : fourierRoot 3 2 = ω ^ 2 := by
    rw [show (2 : Fin 3) = 1 + 1 by decide, fourierRoot_add, sq]
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h1 ↦ hω_ne (by linear_combination hω3 - ω * h1)
  have hs_zpow : ∀ x : Fin 3, fourierRoot 3 x ^ (-((2 : Fin 3) : ℤ)) = fourierRoot 3 x := fun x ↦ by
    have h3 : fourierRoot 3 x ^ (3 : ℤ) = 1 := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, fourierRoot_pow_card]
    rw [← one_mul (fourierRoot 3 x ^ _), ← h3, fourierRoot_zpow_mul]
    change fourierRoot 3 x ^ (1 : ℤ) = _; rw [zpow_one]
  have hc : ∀ z : ℂ, z ≠ 1 → (1 - z) * z / (1 + z - 2) = -z ∧ (z - 1) * z / (z + 1 - 2) = z :=
    fun z hz ↦ ⟨by rw [show (1 : ℂ) + z - 2 = z - 1 by ring]; field_simp [sub_ne_zero.mpr hz]; ring,
      by rw [show z + 1 - 2 = z - 1 by ring]; field_simp [sub_ne_zero.mpr hz]⟩
  rw [singleSensorSecondRegimeLimit_apply]
  simp only [Fin.sum_univ_three, Complex.ofReal_one, Nat.cast_ofNat, hs_zpow]
  have hfin : (0 + 1 : Fin 3) = 1 ∧ (0 + 2 : Fin 3) = 2 ∧ (1 + 0 : Fin 3) = 1 ∧
      (1 + 1 : Fin 3) = 2 ∧ (1 + 2 : Fin 3) = 0 ∧ (2 + 0 : Fin 3) = 2 ∧
      (2 + 1 : Fin 3) = 0 ∧ (2 + 2 : Fin 3) = 1 ∧ (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 := by decide
  simp only [hfin, and_self, true_and, and_true, ↓reduceIte, Fin.val_one, Fin.val_two, pow_one,
    one_pow, fourierRoot_zero, hω2, sub_self, zero_mul, zero_div, add_zero, zero_add]
  rw [(hc ω hω_ne).1, (hc ω hω_ne).2, (hc (ω ^ 2) hω2_ne1).1, (hc (ω ^ 2) hω2_ne1).2,
    show ω + ω ^ 2 - 2 = -3 by linear_combination hcyc,
    show ω ^ 2 + ω - 2 = -3 by linear_combination hcyc,
    show (ω ^ 2) ^ 2 = ω by linear_combination ω * hω3,
    show ω ^ 2 * ω ^ 2 = ω by linear_combination ω * hω3]
  linear_combination ((4 / 27 : ℂ) * ω - 8 / 27) * hω3 + (4 / 27 : ℂ) * hcyc

/-- If `Q(ε) - L = O(ε)` as `ε → 0⁺`, then `Q(ε) - M = O(ε)` fails whenever `L j k ≠ M j k`. -/
theorem not_isMatrixBigOZeroRight_of_ne_limit {N : ℕ}
    {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} {L M : Matrix (Fin N) (Fin N) ℂ}
    (hlim : IsMatrixBigOZeroRight (fun ε ↦ Q ε - L) (fun ε ↦ ε))
    {j k : Fin N} (hne : L j k ≠ M j k) :
    ¬ IsMatrixBigOZeroRight (fun ε ↦ Q ε - M) (fun ε ↦ ε) := fun hM ↦ by
  have hsub : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun _ : ℝ ↦ L j k - M j k) (fun ε ↦ ε) :=
    ((hM j k).sub (hlim j k)).congr' (Eventually.of_forall fun ε ↦ by simp [Matrix.sub_apply])
      EventuallyEq.rfl
  exact sub_ne_zero.mpr hne (tendsto_nhds_unique tendsto_const_nhds
    (hsub.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))

/-- **Concrete `N = 2` counterexample to literal Theorem 4.7 (`arXiv:2409.12102v1`).** The exact
`(0, 1)` limit entry is `-1 / 2`, whereas `asymptoticBinomialSkew 2 0 1 = 1 / 2` and
`asymptoticBinomialSkewLiteral 2 0 1 = 0`. -/
theorem singleSensorSecondRegime_fin_two_counterexample {M : ℕ}
    {S : Matrix (Fin 2) (Fin M) ℝ} (hD : ouDiffusion S = Matrix.diagonal (Pi.single 1 1)) :
    singleSensorSecondRegimeLimit 2 1 1 1 0 1 = -(1 / 2 : ℂ) ∧
      asymptoticBinomialSkew 2 0 1 = 1 / 2 ∧ asymptoticBinomialSkewLiteral 2 0 1 = 0 ∧
      ¬ IsMatrixBigOZeroRight (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction
          (singlePropRow 1 (-1)) ε) S).map Complex.ofReal -
          (asymptoticBinomialSkew 2).map Complex.ofReal) id ∧
      ¬ IsMatrixBigOZeroRight (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction
          (singlePropRow 1 (-1)) ε) S).map Complex.ofReal -
          (asymptoticBinomialSkewLiteral 2).map Complex.ofReal) id := by
  have hlim := isMatrixBigOZeroRight_singleSensor_secondRegime (p := (1 : Fin 2))
    (by decide) (by norm_num : (-1 : ℝ) < 0) (1 : Fin 2) (1 : ℝ) hD
  have hskew : asymptoticBinomialSkew 2 0 1 = 1 / 2 := by
    simp [asymptoticBinomialSkew_apply, asymptoticBinomialEntry_def]
  refine ⟨singleSensorSecondRegimeLimit_fin_two_apply, hskew, by simp, ?_, ?_⟩
  · exact not_isMatrixBigOZeroRight_of_ne_limit hlim (j := 0) (k := 1) <| by
      rw [singleSensorSecondRegimeLimit_fin_two_apply, Matrix.map_apply, hskew]; norm_num
  · exact not_isMatrixBigOZeroRight_of_ne_limit hlim (j := 0) (k := 1) <| by
      rw [singleSensorSecondRegimeLimit_fin_two_apply, Matrix.map_apply]; simp

/-- **Concrete `N = 3` counterexample to Theorem 4.7 (`arXiv:2409.12102v1`).** The exact `(1, 2)`
limit entry is `-4 / 9`, whereas `-asymptoticBinomialSkew 3 1 2 = -1 / 2`, so neither sign matches
`Q(ε)` up to `O(ε)`. -/
theorem singleSensorSecondRegime_fin_three_counterexample {M : ℕ}
    {S : Matrix (Fin 3) (Fin M) ℝ} (hD : ouDiffusion S = Matrix.diagonal (Pi.single 2 1)) :
    singleSensorSecondRegimeLimit 3 1 2 1 1 2 = -(4 / 9 : ℂ) ∧
      -asymptoticBinomialSkew 3 1 2 = -(1 / 2 : ℝ) ∧
      ¬ IsMatrixBigOZeroRight (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction
          (singlePropRow 1 (-1)) ε) S).map Complex.ofReal -
          (asymptoticBinomialSkew 3).map Complex.ofReal) id ∧
      ¬ IsMatrixBigOZeroRight (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction
          (singlePropRow 1 (-1)) ε) S).map Complex.ofReal +
          (asymptoticBinomialSkew 3).map Complex.ofReal) id := by
  have hlim := isMatrixBigOZeroRight_singleSensor_secondRegime (p := (1 : Fin 3))
    (by decide) (by norm_num : (-1 : ℝ) < 0) (2 : Fin 3) (1 : ℝ) hD
  have hskew : asymptoticBinomialSkew 3 1 2 = 1 / 2 := by
    simp [asymptoticBinomialSkew_apply, asymptoticBinomialEntry_def]
  refine ⟨singleSensorSecondRegimeLimit_fin_three_apply, by linarith, ?_, ?_⟩
  · exact not_isMatrixBigOZeroRight_of_ne_limit hlim (j := 1) (k := 2) <| by
      rw [singleSensorSecondRegimeLimit_fin_three_apply, Matrix.map_apply, hskew]; norm_num
  · have hneg := not_isMatrixBigOZeroRight_of_ne_limit hlim
      (M := -((asymptoticBinomialSkew 3).map Complex.ofReal)) (j := 1) (k := 2) <| by
        rw [singleSensorSecondRegimeLimit_fin_three_apply, Matrix.neg_apply, Matrix.map_apply,
          hskew]; norm_num
    change ¬ IsMatrixBigOZeroRight _ (fun ε ↦ ε); simpa only [sub_neg_eq_add] using hneg

end SpecialCaseLastSensor
end Papers.arxiv_2409_12102
