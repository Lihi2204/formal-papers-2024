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

public import Papers.arxiv_2409_12102.MatrixSpectralPrelim
public import Papers.arxiv_2409_12102.OUMatrixTheory

/-!
# Cyclic Ornstein–Uhlenbeck Process with Noise Injected into Multiple Sensors

This module formalizes Chapter 4, Section 4.4 (Theorems 4.10–4.11) of Vivek Kaushik, *Cyclicity
Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), analyzing the cyclic
Ornstein–Uhlenbeck lead matrix when a single propagation coefficient `b_p < 0` is nonzero and
independent, identical noise of intensity `d > 0` is injected into the last `L` sensors, as well
as its first-regime (`ε → ∞`) asymptotic expansion.

## Main declarations

- **Multi-sensor model and explicit lead matrix (Theorem 4.10)**: `lastSensor`,
  `multiSensorDiffDiag`, `multiSensorVolatility`, `ouDiffusion_multiSensorVolatility`,
  `map_ofReal_ouLeadMatrix_multiSensor`.
- **First regime asymptotic expansion (Theorem 4.11)**: `multiSensorFirstRegimeCoeff`,
  `multiSensorFirstRegimeApprox`, `transpose_multiSensorFirstRegimeCoeff`,
  `isMatrixBigOAtTop_ouLeadMatrix_multiSensor`, and `multiSensorFirstRegimeLiteral_counterexample`.

## Source correspondence

Corresponds to `Chapter4/ch4-cyclicouprocess.tex`
(`arXiv:2409.12102v1`), Section 4.4 (lines 620–680): Theorems 4.10–4.11.

## Formalization notes

- **Theorem 4.11, eq. (4.49)** (`arXiv:2409.12102v1`, lines 657–660): the entry formula wrote
  `k = ℓ` instead of `k = N - ℓ + 1` (the last `L` sensors, as used in its proof on line 665);
  disproved by `multiSensorFirstRegimeLiteral_counterexample` at `N = 3, L = 1, p = 1, b_p = -1,
  d = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
open Filter Matrix Topology

/-! ### 1. Multi-Sensor Setup and Explicit Lead Matrix (Theorem 4.10) -/

section ExplicitFormula

/-- The `ℓ`-th sensor from the end (0-indexed): `lastSensor hL ℓ = N - 1 - ℓ`, corresponding to
the paper's 1-indexed sensor `s = N - (ℓ + 1) + 1`. -/
def lastSensor {N L : ℕ} (hL : L ≤ N) (ℓ : Fin L) : Fin N :=
  ⟨N - 1 - (ℓ : ℕ), by omega⟩

/-- Definitional unfolding of `lastSensor`. -/
theorem lastSensor_def {N L : ℕ} (hL : L ≤ N) (ℓ : Fin L) :
    lastSensor hL ℓ = ⟨N - 1 - (ℓ : ℕ), by omega⟩ := by rfl

@[simp, grind =]
theorem lastSensor_val {N L : ℕ} (hL : L ≤ N) (ℓ : Fin L) :
    ((lastSensor hL ℓ : Fin N) : ℕ) = N - 1 - (ℓ : ℕ) := by rfl

/-- `lastSensor hL` is injective. -/
theorem lastSensor_injective {N L : ℕ} (hL : L ≤ N) : Function.Injective (lastSensor hL) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  simp only [lastSensor_val] at hval
  exact Fin.ext (by omega)

/-- Diagonal diffusion matrix placing equal noise variance `d` on the last `L` sensors
(`N - L ≤ j`) and `0` elsewhere. -/
def multiSensorDiffDiag (N L : ℕ) (d : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun j : Fin N ↦ if N - L ≤ (j : ℕ) then d else 0

/-- Definitional unfolding of `multiSensorDiffDiag`. -/
theorem multiSensorDiffDiag_def (N L : ℕ) (d : ℝ) :
    multiSensorDiffDiag N L d =
      Matrix.diagonal fun j : Fin N ↦ if N - L ≤ (j : ℕ) then d else 0 := by rfl

@[simp, grind =]
theorem multiSensorDiffDiag_apply (N L : ℕ) (d : ℝ) (i j : Fin N) :
    multiSensorDiffDiag N L d i j =
      if i = j then (if N - L ≤ (i : ℕ) then d else 0) else 0 := by
  simp [multiSensorDiffDiag_def, Matrix.diagonal_apply]

/-- Explicit diagonal volatility matrix realizing `multiSensorDiffDiag N L d` for `0 ≤ d`. -/
def multiSensorVolatility (N L : ℕ) (d : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun j : Fin N ↦ if N - L ≤ (j : ℕ) then Real.sqrt (2 * d) else 0

/-- Definitional unfolding of `multiSensorVolatility`. -/
theorem multiSensorVolatility_def (N L : ℕ) (d : ℝ) :
    multiSensorVolatility N L d =
      Matrix.diagonal fun j : Fin N ↦ if N - L ≤ (j : ℕ) then Real.sqrt (2 * d) else 0 := by
  rfl

@[simp, grind =]
theorem multiSensorVolatility_apply (N L : ℕ) (d : ℝ) (i j : Fin N) :
    multiSensorVolatility N L d i j =
      if i = j then (if N - L ≤ (i : ℕ) then Real.sqrt (2 * d) else 0) else 0 := by
  simp [multiSensorVolatility_def, Matrix.diagonal_apply]

/-- For `0 ≤ d`, `multiSensorVolatility N L d` has diffusion matrix `multiSensorDiffDiag N L d`. -/
theorem ouDiffusion_multiSensorVolatility {N L : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    ouDiffusion (multiSensorVolatility N L d) = multiSensorDiffDiag N L d := by
  ext i j
  rw [ouDiffusion_def, multiSensorVolatility_def, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, multiSensorDiffDiag_apply]
  split_ifs <;> [rw [Real.mul_self_sqrt (by linarith)]; skip; skip] <;> ring

private lemma fourierRoot_add (N : ℕ) [NeZero N] (a b : Fin N) :
    fourierRoot N (a + b) = fourierRoot N a * fourierRoot N b := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fourierRoot_def, fourierRoot_def, fourierRoot_def, ← Complex.exp_add]
  have hdiv : ((a + b : Fin N) : ℕ) + N * (((a : ℕ) + (b : ℕ)) / N) = (a : ℕ) + (b : ℕ) := by
    rw [Fin.val_add, add_comm, Nat.div_add_mod]
  have hcast : (((a : ℕ) : ℂ) + ((b : ℕ) : ℂ)) =
      (((a + b : Fin N) : ℕ) : ℂ) + (N : ℂ) * ((((a : ℕ) + (b : ℕ)) / N : ℕ) : ℂ) := by
    exact_mod_cast hdiv.symm
  have hexp : 2 * Real.pi * Complex.I * (a : ℕ) / N + 2 * Real.pi * Complex.I * (b : ℕ) / N =
      2 * Real.pi * Complex.I * ((a + b : Fin N) : ℕ) / N +
        ((((a : ℕ) + (b : ℕ)) / N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [show 2 * Real.pi * Complex.I * (a : ℕ) / N + 2 * Real.pi * Complex.I * (b : ℕ) / N =
        2 * Real.pi * Complex.I * (((a : ℕ) : ℂ) + ((b : ℕ) : ℂ)) / N by ring, hcast]
    field_simp [hN0]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma inv_sqrt_mul_inv_sqrt (N : ℕ) :
    (1 / Real.sqrt N : ℂ) * (1 / Real.sqrt N : ℂ) = 1 / (N : ℂ) := by
  rw [one_div, one_div, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]

private lemma fourierRoot_neg_pow_lastSensor {N L : ℕ} [NeZero N] (hL : L ≤ N)
    (m n : Fin N) (ℓ : Fin L) :
    fourierRoot N (-m) ^ ((lastSensor hL ℓ : Fin N) : ℕ) *
        fourierRoot N (-n) ^ ((lastSensor hL ℓ : Fin N) : ℕ) =
      fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fourierRoot_add, mul_pow, fourierRoot_neg, fourierRoot_neg, star_fourierRoot,
    star_fourierRoot, fourierRoot_def, fourierRoot_def, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  have hsub : ((lastSensor hL ℓ : Fin N) : ℕ) + ((ℓ : ℕ) + 1) = N := by
    simp only [lastSensor_val]; omega
  have hcast : (((lastSensor hL ℓ : Fin N) : ℕ) : ℂ) = (N : ℂ) - ((ℓ : ℕ) : ℂ) - 1 := by
    have h1 : (((lastSensor hL ℓ : Fin N) : ℕ) : ℂ) + (((ℓ : ℕ) : ℂ) + 1) = (N : ℂ) := by
      exact_mod_cast hsub
    linear_combination h1
  have hexp :
      (((lastSensor hL ℓ : Fin N) : ℕ) : ℂ) * -(2 * Real.pi * Complex.I * (m : ℕ) / N) +
          (((lastSensor hL ℓ : Fin N) : ℕ) : ℂ) * -(2 * Real.pi * Complex.I * (n : ℕ) / N) =
        (((ℓ : ℕ) + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (m : ℕ) / N) +
          (((ℓ : ℕ) + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (n : ℕ) / N) +
          ((-((m : ℕ) + (n : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]; push_cast; field_simp [hN0]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
    mul_one]

private lemma isHurwitzStable_neg_singleCoeffFriction {N : ℕ} [NeZero N] {p : Fin N}
    {b_p ε : ℝ} (hb_p : b_p ≤ 0) (hε : 0 < ε) :
    (-(perturbedCirculantFriction (Function.update (0 : Fin N → ℝ) p b_p) ε)).IsHurwitzStable := by
  refine isHurwitzStable_neg_perturbedCirculantFriction (fun q _ ↦ ?_) hε
  by_cases hqp : q = p
  · subst hqp; simpa using hb_p
  · simp [hqp]

private lemma vecMulVec_mul_diagonal_mul_vecMulVec {N : ℕ} (u₁ v₁ u₂ v₂ w : Fin N → ℂ) :
    Matrix.vecMulVec u₁ v₁ * Matrix.diagonal w * Matrix.vecMulVec u₂ v₂ =
      (∑ j : Fin N, w j * v₁ j * u₂ j) • Matrix.vecMulVec u₁ v₂ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]; ring
  · intro r _ hr; simp [hr.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma norm_fourierRoot (N : ℕ) (n : Fin N) : ‖fourierRoot N n‖ = 1 := by
  rw [fourierRoot_def, show 2 * Real.pi * Complex.I * (n : ℕ) / N =
      ((2 * Real.pi * (n : ℕ) / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **Theorem 4.10** (eq. 4.47): Explicit Fourier-mode formula for the complexified lead matrix
when a single propagation coefficient `b_p < 0` (`p ≠ 0`) is nonzero and noise of intensity `d`
is injected into the last `L` sensors (`L ≤ N`). -/
theorem map_ofReal_ouLeadMatrix_multiSensor {N M L : ℕ} [NeZero N]
    {p : Fin N} (hp0 : p ≠ 0) {b_p d ε : ℝ} (hb_p : b_p < 0) (hL : L ≤ N) (hε : 0 < ε)
    {S : Matrix (Fin N) (Fin M) ℝ} (hS : ouDiffusion S = multiSensorDiffDiag N L d) :
    (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map Complex.ofReal =
      (((b_p * d : ℝ) : ℂ) / N) •
        ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
          (((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
              fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1)) /
            (2 * (ε : ℂ) +
              (b_p : ℂ) * (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2))) •
            Matrix.vecMulVec (circulantMode N m) (circulantMode N n) := by
  have hB := isHurwitzStable_neg_singleCoeffFriction (p := p) hb_p.le hε
  rw [perturbedCirculantFriction_def] at hB ⊢
  rw [map_ofReal_ouLeadMatrix_rowCirculant hB S, hS]
  have hDmap : (multiSensorDiffDiag N L d).map Complex.ofReal =
      Matrix.diagonal fun j : Fin N ↦ if N - L ≤ (j : ℕ) then (d : ℂ) else 0 := by
    ext i j; simp only [Matrix.map_apply, multiSensorDiffDiag_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hsum0 : ∑ q ∈ Finset.univ.erase (0 : Fin N),
      Function.update (0 : Fin N → ℝ) p b_p q = b_p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro hp; exact absurd (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩) hp
  have hsqrt := inv_sqrt_mul_inv_sqrt N
  rw [hDmap, hsum0, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hnum : ∑ q ∈ Finset.univ.erase (0 : Fin N),
      ((Function.update (Function.update (0 : Fin N → ℝ) p b_p) 0 (ε - b_p) q : ℝ) : ℂ) *
        (fourierRoot N m ^ (q : ℕ) - fourierRoot N n ^ (q : ℕ)) =
      (b_p : ℂ) * (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) := by
    rw [Finset.sum_eq_single p]
    · simp [hp0]
    · intro q hq hqp; simp [hqp, (Finset.mem_erase.mp hq).1]
    · intro hp; exact absurd (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩) hp
  have hden :
      2 * ((Function.update (Function.update (0 : Fin N → ℝ) p b_p) 0 (ε - b_p) 0 : ℝ) : ℂ) +
        ∑ q ∈ Finset.univ.erase (0 : Fin N),
          ((Function.update (Function.update (0 : Fin N → ℝ) p b_p) 0 (ε - b_p) q : ℝ) : ℂ) *
            (fourierRoot N m ^ (q : ℕ) + fourierRoot N n ^ (q : ℕ)) =
        2 * (ε : ℂ) + (b_p : ℂ) * (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2) := by
    rw [Function.update_self, Finset.sum_eq_single p]
    · simp only [Function.update_of_ne hp0, Function.update_self, Complex.ofReal_sub]; ring
    · intro q hq hqp; simp [hqp, (Finset.mem_erase.mp hq).1]
    · intro hp; exact absurd (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩) hp
  have hdiag :
      ∑ j : Fin N, (if N - L ≤ (j : ℕ) then (d : ℂ) else 0) *
          circulantMode N (-m) j * circulantMode N (-n) j =
        ((d : ℂ) / N) * ∑ ℓ : Fin L, fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) := by
    rcases Nat.eq_zero_or_pos L with rfl | hL0
    · rw [Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (fun h ↦ by omega)]; simp]
      simp
    · have hsplit :
          ∑ j : Fin N, (if N - L ≤ (j : ℕ) then (d : ℂ) else 0) *
              circulantMode N (-m) j * circulantMode N (-n) j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - L ≤ (j : ℕ)),
              (d : ℂ) * circulantMode N (-m) j * circulantMode N (-n) j := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_nbij' (fun j ↦ ⟨(N - 1 - (j : ℕ)) % L, Nat.mod_lt _ hL0⟩) (lastSensor hL)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun ℓ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [lastSensor_val]; omega⟩)
        (fun j hj ↦ by
          have := (Finset.mem_filter.mp hj).2
          ext; simp [lastSensor_val, Nat.mod_eq_of_lt (show N - 1 - (j : ℕ) < L by omega)]; omega)
        (fun ℓ _ ↦ by
          ext; simp [lastSensor_val, Nat.mod_eq_of_lt (show N - 1 - (N - 1 - (ℓ : ℕ)) < L by omega)]
          omega)
        (fun j hj ↦ ?_)
      have hj' := (Finset.mem_filter.mp hj).2
      have hmod : (N - 1 - (j : ℕ)) % L = N - 1 - (j : ℕ) := Nat.mod_eq_of_lt (by omega)
      have hsub : lastSensor hL ⟨(N - 1 - (j : ℕ)) % L, Nat.mod_lt _ hL0⟩ = j := by
        ext; simp [lastSensor_val, hmod]; omega
      simp only [circulantMode_apply]
      have hpow := fourierRoot_neg_pow_lastSensor hL m n
        ⟨(N - 1 - (j : ℕ)) % L, Nat.mod_lt _ hL0⟩
      rw [hsub] at hpow
      calc (d : ℂ) * ((1 / ↑√↑N) * fourierRoot N (-m) ^ (j : ℕ)) *
              ((1 / ↑√↑N) * fourierRoot N (-n) ^ (j : ℕ))
          = (d : ℂ) * ((1 / ↑√↑N) * (1 / ↑√↑N)) *
              (fourierRoot N (-m) ^ (j : ℕ) * fourierRoot N (-n) ^ (j : ℕ)) := by ring
        _ = (d : ℂ) / ↑N * fourierRoot N (m + n) ^ ((N - 1 - (j : ℕ)) % L + 1) := by
              rw [hsqrt, hpow]; ring
  rw [hnum, hden, vecMulVec_mul_diagonal_mul_vecMulVec, hdiag, smul_smul]
  simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [smul_smul]; congr 1; rw [Complex.ofReal_mul]; ring

end ExplicitFormula

/-! ### 2. First Regime Asymptotic Expansion and Counterexample (Theorem 4.11) -/

section FirstRegimeAsymptotics

/-- The `ε`-scaled leading skew-symmetric matrix `A₀ = ε • A(ε)` in the first regime (`ε → ∞`)
of Theorem 4.11, with noise injected into the last `L` sensors `lastSensor hL ℓ`. -/
def multiSensorFirstRegimeCoeff (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k : Fin N ↦
    ∑ ℓ : Fin L,
      ((if j = lastSensor hL ℓ - p ∧ k = lastSensor hL ℓ then b_p * d / 2 else 0) -
       (if k = lastSensor hL ℓ - p ∧ j = lastSensor hL ℓ then b_p * d / 2 else 0))

/-- Definitional unfolding of `multiSensorFirstRegimeCoeff`. -/
theorem multiSensorFirstRegimeCoeff_def (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d : ℝ) :
    multiSensorFirstRegimeCoeff N L hL p b_p d =
      Matrix.of fun j k : Fin N ↦
        ∑ ℓ : Fin L,
          ((if j = lastSensor hL ℓ - p ∧ k = lastSensor hL ℓ then b_p * d / 2 else 0) -
           (if k = lastSensor hL ℓ - p ∧ j = lastSensor hL ℓ then b_p * d / 2 else 0)) := by rfl

@[simp, grind =]
theorem multiSensorFirstRegimeCoeff_apply (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d : ℝ)
    (j k : Fin N) :
    multiSensorFirstRegimeCoeff N L hL p b_p d j k =
      ∑ ℓ : Fin L,
        ((if j = lastSensor hL ℓ - p ∧ k = lastSensor hL ℓ then b_p * d / 2 else 0) -
         (if k = lastSensor hL ℓ - p ∧ j = lastSensor hL ℓ then b_p * d / 2 else 0)) := by rfl

/-- `multiSensorFirstRegimeCoeff` is skew-symmetric. -/
@[simp, grind =]
theorem transpose_multiSensorFirstRegimeCoeff (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d : ℝ) :
    (multiSensorFirstRegimeCoeff N L hL p b_p d)ᵀ =
      -multiSensorFirstRegimeCoeff N L hL p b_p d := by
  ext j k; simp [Matrix.transpose_apply, multiSensorFirstRegimeCoeff_apply]

/-- The first-regime leading approximation `A(ε) = ε⁻¹ • A₀` of Theorem 4.11 (repaired). -/
def multiSensorFirstRegimeApprox (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d ε : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ε⁻¹ • multiSensorFirstRegimeCoeff N L hL p b_p d

/-- Definitional unfolding of `multiSensorFirstRegimeApprox`. -/
theorem multiSensorFirstRegimeApprox_def (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d ε : ℝ) :
    multiSensorFirstRegimeApprox N L hL p b_p d ε =
      ε⁻¹ • multiSensorFirstRegimeCoeff N L hL p b_p d := by rfl

@[simp, grind =]
theorem multiSensorFirstRegimeApprox_apply (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d ε : ℝ)
    (j k : Fin N) :
    multiSensorFirstRegimeApprox N L hL p b_p d ε j k =
      ε⁻¹ * multiSensorFirstRegimeCoeff N L hL p b_p d j k := by rfl

/-- `multiSensorFirstRegimeApprox` is skew-symmetric. -/
@[simp, grind =]
theorem transpose_multiSensorFirstRegimeApprox (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d ε : ℝ) :
    (multiSensorFirstRegimeApprox N L hL p b_p d ε)ᵀ =
      -multiSensorFirstRegimeApprox N L hL p b_p d ε := by
  rw [multiSensorFirstRegimeApprox_def, Matrix.transpose_smul,
    transpose_multiSensorFirstRegimeCoeff, smul_neg]

private lemma int_dvd_iff_eq_lastSensor {N L : ℕ} (hL : L ≤ N) (k : Fin N) (ℓ : Fin L) :
    (N : ℤ) ∣ ((k : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ) ↔ k = lastSensor hL ℓ := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 : 1 ≤ ((k : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ) := by omega
    have h2 : ((k : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ) < 2 * (N : ℤ) := by
      have hk := k.isLt; have hℓ := ℓ.isLt; omega
    have hc1 : c = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [k.pos]
    rw [hc1, mul_one] at hc; ext; simp only [lastSensor_val]; omega
  · rintro rfl; exact ⟨1, by simp only [lastSensor_val]; omega⟩

private lemma int_dvd_iff_eq_lastSensor_sub {N L : ℕ} [NeZero N] (hL : L ≤ N)
    (p j : Fin N) (ℓ : Fin L) :
    (N : ℤ) ∣ ((p : ℕ) : ℤ) + ((j : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ) ↔
      j = lastSensor hL ℓ - p := by
  have hsub : ((lastSensor hL ℓ : Fin N) : ℕ) + ((ℓ : ℕ) + 1) = N := by
    simp only [lastSensor_val]; omega
  constructor
  · rintro ⟨c, hc⟩
    have hjp : ((j + p : Fin N) : ℕ) + N * (((j : ℕ) + (p : ℕ)) / N) = (j : ℕ) + (p : ℕ) := by
      rw [Fin.val_add, add_comm, Nat.div_add_mod]
    have hdiff : ((lastSensor hL ℓ : Fin N) : ℤ) - ((j + p : Fin N) : ℤ) =
        (N : ℤ) * (1 - c + (((j : ℕ) + (p : ℕ)) / N : ℤ)) := by
      have h1 : ((lastSensor hL ℓ : Fin N) : ℤ) + ((ℓ : ℕ) + 1 : ℤ) = N := by exact_mod_cast hsub
      have h2 : ((j + p : Fin N) : ℤ) + (N : ℤ) * (((j : ℕ) + (p : ℕ)) / N : ℤ) =
          (j : ℤ) + (p : ℤ) := by exact_mod_cast hjp
      linarith
    have hq0 : (1 - c + (((j : ℕ) + (p : ℕ)) / N : ℤ)) = 0 := by
      have hlt1 : ((lastSensor hL ℓ : Fin N) : ℤ) < N := Int.ofNat_lt.mpr (lastSensor hL ℓ).isLt
      have hlt2 : ((j + p : Fin N) : ℤ) < N := Int.ofNat_lt.mpr (j + p).isLt
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [NeZero.pos N]
    rw [hq0, mul_zero, sub_eq_zero] at hdiff
    exact eq_sub_of_add_eq (Fin.ext (Int.ofNat.inj hdiff.symm))
  · rintro rfl
    have hjp : ((lastSensor hL ℓ : Fin N) : ℕ) +
        N * (((lastSensor hL ℓ - p : Fin N).val + (p : ℕ)) / N) =
        (lastSensor hL ℓ - p : Fin N).val + (p : ℕ) := by
      have hval : ((lastSensor hL ℓ : Fin N) : ℕ) =
          ((lastSensor hL ℓ - p : Fin N).val + (p : ℕ)) % N := by
        rw [← Fin.val_add, sub_add_cancel]
      rw [hval, add_comm, Nat.div_add_mod]
    refine ⟨1 + (((lastSensor hL ℓ - p : Fin N).val + (p : ℕ)) / N : ℤ), ?_⟩
    have h1 : ((lastSensor hL ℓ : Fin N) : ℤ) + ((ℓ : ℕ) + 1 : ℤ) = N := by exact_mod_cast hsub
    have h2 : ((lastSensor hL ℓ : Fin N) : ℤ) +
        (N : ℤ) * (((lastSensor hL ℓ - p : Fin N).val + (p : ℕ)) / N : ℤ) =
        ((lastSensor hL ℓ - p : Fin N).val : ℤ) + (p : ℤ) := by exact_mod_cast hjp
    linarith

private lemma multiSensorFirstRegimeCoeff_map_ofReal {N L : ℕ} [NeZero N] (hL : L ≤ N)
    (p : Fin N) (b_p d : ℝ) :
    (multiSensorFirstRegimeCoeff N L hL p b_p d).map Complex.ofReal =
      (((b_p * d : ℝ) : ℂ) / (2 * N)) •
        ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
          ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
            fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1)) •
            Matrix.vecMulVec (circulantMode N m) (circulantMode N n) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt := inv_sqrt_mul_inv_sqrt N
  ext j k
  simp only [Matrix.map_apply, multiSensorFirstRegimeCoeff_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, circulantMode_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_sub]
  have hswap :
      ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
          (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
            fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
            ((1 / ↑√↑N) * fourierRoot N m ^ (j : ℕ) *
              ((1 / ↑√↑N) * fourierRoot N n ^ (k : ℕ))) =
        ∑ ℓ : Fin L, ∑ m : Fin N, ∑ n : Fin N,
          (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
            fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
            ((1 / ↑√↑N) * fourierRoot N m ^ (j : ℕ) *
              ((1 / ↑√↑N) * fourierRoot N n ^ (k : ℕ))) := by
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hne0 : ∀ r : Fin N, fourierRoot N r ≠ 0 := fun r ↦ by
    rw [fourierRoot_def]; exact Complex.exp_ne_zero _
  have hterm : ∀ m n : Fin N,
      (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
        fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
        ((1 / ↑√↑N) * fourierRoot N m ^ (j : ℕ) * ((1 / ↑√↑N) * fourierRoot N n ^ (k : ℕ))) =
      (1 / N : ℂ) *
        (fourierRoot N m ^ (((p : ℕ) : ℤ) + ((j : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ)) *
            fourierRoot N n ^ (((k : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ)) -
         fourierRoot N m ^ (((j : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ)) *
            fourierRoot N n ^ (((p : ℕ) : ℤ) + ((k : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ))) := by
    intro m n
    simp only [fourierRoot_add, mul_pow, zpow_add₀ (hne0 _), zpow_natCast, zpow_one]
    linear_combination
      ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
        (fourierRoot N m ^ ((ℓ : ℕ) + 1) * fourierRoot N n ^ ((ℓ : ℕ) + 1)) *
        fourierRoot N m ^ (j : ℕ) * fourierRoot N n ^ (k : ℕ)) * hsqrt
  have hinner :
      (∑ m : Fin N, ∑ n : Fin N,
          (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
            fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
            ((1 / ↑√↑N) * fourierRoot N m ^ (j : ℕ) *
              ((1 / ↑√↑N) * fourierRoot N n ^ (k : ℕ)))) =
        (N : ℂ) *
          (((1 / N : ℂ) * ∑ m : Fin N,
              fourierRoot N m ^ (((p : ℕ) : ℤ) + ((j : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ))) *
            ((1 / N : ℂ) * ∑ n : Fin N,
              fourierRoot N n ^ (((k : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ))) -
           ((1 / N : ℂ) * ∑ m : Fin N,
              fourierRoot N m ^ (((j : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ))) *
            ((1 / N : ℂ) * ∑ n : Fin N,
              fourierRoot N n ^ (((p : ℕ) : ℤ) + ((k : ℕ) : ℤ) + ((ℓ : ℕ) + 1 : ℤ)))) := by
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
    field_simp [hN0]
  have hmulN : (((b_p * d : ℝ) : ℂ) / (2 * N)) * (N : ℂ) = ((b_p * d / 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hN0]
  rw [hinner, ← mul_assoc, hmulN]
  simp only [sum_fourierRoot_zpow, int_dvd_iff_eq_lastSensor hL, int_dvd_iff_eq_lastSensor_sub hL]
  have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x : ℝ),
      ((if P ∧ Q then x else 0 : ℝ) : ℂ) =
        (x : ℂ) * ((if P then (1 : ℂ) else 0) * (if Q then (1 : ℂ) else 0)) := by
    intro P Q _ _ x; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  rw [hite, hite]; ring

private lemma isBigO_atTop_inv_two_mul_add_sub (x : ℂ) :
    Asymptotics.IsBigO atTop (fun ε : ℝ ↦ (2 * (ε : ℂ) + x)⁻¹ - (2 * (ε : ℂ))⁻¹)
      (fun ε : ℝ ↦ 1 / ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖x‖ / 2, Filter.eventually_atTop.mpr ⟨‖x‖ + 1, fun ε hε ↦ ?_⟩⟩
  have hε_pos : 0 < ε := by linarith [norm_nonneg x]
  have hden_ge : ε ≤ ‖2 * (ε : ℂ) + x‖ := by
    have h2ε : ‖2 * (ε : ℂ)‖ = 2 * ε := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hrev := norm_sub_norm_le (2 * (ε : ℂ)) (-x)
    rw [sub_neg_eq_add, norm_neg, h2ε] at hrev; linarith
  have hden_ne : 2 * (ε : ℂ) + x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hden_ge; linarith
  have h2ε_ne : (2 * (ε : ℂ)) ≠ 0 := by simp [Complex.ofReal_ne_zero.mpr hε_pos.ne']
  rw [show (2 * (ε : ℂ) + x)⁻¹ - (2 * (ε : ℂ))⁻¹ =
      (-x) / ((2 * (ε : ℂ) + x) * (2 * (ε : ℂ))) by field_simp [hden_ne, h2ε_ne]; ring,
    norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε_pos, abs_of_pos (by positivity)]
  calc ‖x‖ / (‖2 * (ε : ℂ) + x‖ * (2 * ε))
      ≤ ‖x‖ / (2 * ε ^ 2) := div_le_div_of_nonneg_left (norm_nonneg x) (by positivity)
        (by nlinarith)
    _ = ‖x‖ / 2 * (1 / ε ^ 2) := by ring

/-- **Theorem 4.11** (repaired eqs. 4.48–4.49): In the first regime (`ε → ∞`),
`ouLeadMatrix (B ε) S - multiSensorFirstRegimeApprox N L hL p b_p d ε = O(1 / ε²)` entrywise. -/
theorem isMatrixBigOAtTop_ouLeadMatrix_multiSensor {N M L : ℕ} [NeZero N]
    {p : Fin N} (hp0 : p ≠ 0) {b_p d : ℝ} (hb_p : b_p < 0) (hL : L ≤ N)
    {S : Matrix (Fin N) (Fin M) ℝ} (hS : ouDiffusion S = multiSensorDiffDiag N L d) :
    IsMatrixBigOAtTop
      (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map
          Complex.ofReal -
        (multiSensorFirstRegimeApprox N L hL p b_p d ε).map Complex.ofReal)
      (fun ε ↦ 1 / ε ^ 2) := by
  intro j k
  have heq :
      (fun ε : ℝ ↦ ((ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map
          Complex.ofReal - (multiSensorFirstRegimeApprox N L hL p b_p d ε).map
          Complex.ofReal) j k) =ᶠ[atTop]
      fun ε : ℝ ↦ (((b_p * d : ℝ) : ℂ) / N) *
        ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
          ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
            fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
            (circulantMode N m j * circulantMode N n k)) *
          ((2 * (ε : ℂ) +
              (b_p : ℂ) * (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2))⁻¹ -
            (2 * (ε : ℂ))⁻¹) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    have hmap : (multiSensorFirstRegimeApprox N L hL p b_p d ε).map Complex.ofReal =
        ((ε : ℂ)⁻¹) • (multiSensorFirstRegimeCoeff N L hL p b_p d).map Complex.ofReal := by
      ext a b; simp [multiSensorFirstRegimeApprox_apply]
    rw [map_ofReal_ouLeadMatrix_multiSensor hp0 hb_p hL hε hS, hmap,
      multiSensorFirstRegimeCoeff_map_ofReal hL p b_p d]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hsum :
      Asymptotics.IsBigO atTop
        (fun ε : ℝ ↦ (((b_p * d : ℝ) : ℂ) / N) *
          ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
            ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
              fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
              (circulantMode N m j * circulantMode N n k)) *
            ((2 * (ε : ℂ) +
                (b_p : ℂ) * (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2))⁻¹ -
              (2 * (ε : ℂ))⁻¹))
        (fun ε : ℝ ↦ 1 / ε ^ 2) := by
    simpa using
      (Asymptotics.IsBigO.sum (s := Finset.univ) fun (m : Fin N) _ ↦
        Asymptotics.IsBigO.sum (s := Finset.univ) fun (n : Fin N) _ ↦
          Asymptotics.IsBigO.sum (s := Finset.univ) fun (ℓ : Fin L) _ ↦
            ((isBigO_atTop_inv_two_mul_add_sub
              ((b_p : ℂ) * (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)))
              |>.const_mul_left
              ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
                fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
                (circulantMode N m j * circulantMode N n k)))).const_mul_left
        (((b_p * d : ℝ) : ℂ) / N)
  exact hsum.congr' heq.symm EventuallyEq.rfl

/-- Literal entry formula of eq. (4.49) (`arXiv:2409.12102v1`, lines 657–660), which places
`k = ℓ` (0-indexed `0, ..., L - 1`) instead of `k = N - ℓ + 1` (`lastSensor hL ℓ`). -/
def multiSensorFirstRegimeLiteral (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d ε : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k : Fin N ↦
    ∑ ℓ : Fin L,
      ((if j = ⟨(ℓ : ℕ), by omega⟩ - p ∧ k = ⟨(ℓ : ℕ), by omega⟩ then b_p * d / (2 * ε) else 0) -
       (if k = ⟨(ℓ : ℕ), by omega⟩ - p ∧ j = ⟨(ℓ : ℕ), by omega⟩ then b_p * d / (2 * ε) else 0))

/-- Definitional unfolding of `multiSensorFirstRegimeLiteral`. -/
theorem multiSensorFirstRegimeLiteral_def (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d ε : ℝ) :
    multiSensorFirstRegimeLiteral N L hL p b_p d ε =
      Matrix.of fun j k : Fin N ↦
        ∑ ℓ : Fin L,
          ((if j = ⟨(ℓ : ℕ), by omega⟩ - p ∧ k = ⟨(ℓ : ℕ), by omega⟩
            then b_p * d / (2 * ε) else 0) -
           (if k = ⟨(ℓ : ℕ), by omega⟩ - p ∧ j = ⟨(ℓ : ℕ), by omega⟩
            then b_p * d / (2 * ε) else 0)) := by rfl

@[simp, grind =]
theorem multiSensorFirstRegimeLiteral_apply (N L : ℕ) (hL : L ≤ N) (p : Fin N) (b_p d ε : ℝ)
    (j k : Fin N) :
    multiSensorFirstRegimeLiteral N L hL p b_p d ε j k =
      ∑ ℓ : Fin L,
        ((if j = ⟨(ℓ : ℕ), by omega⟩ - p ∧ k = ⟨(ℓ : ℕ), by omega⟩
          then b_p * d / (2 * ε) else 0) -
         (if k = ⟨(ℓ : ℕ), by omega⟩ - p ∧ j = ⟨(ℓ : ℕ), by omega⟩
          then b_p * d / (2 * ε) else 0)) := by rfl

/-- Counterexample to literal eq. (4.49) (`arXiv:2409.12102v1`, lines 657–660): for `N = 3`,
`L = 1`, `p = 1`, `b_p = -1`, `d = 1`, and `S = multiSensorVolatility 3 1 1`, the true leading
coefficient has `(1, 2)`-entry `-1/2` and `(2, 0)`-entry `0`, whereas literal eq. (4.49) has
`(1, 2)`-entry `0` and `(2, 0)`-entry `-1/(2ε)`, and fails the `O(1/ε²)` asymptotic bound. -/
theorem multiSensorFirstRegimeLiteral_counterexample :
    ouDiffusion (multiSensorVolatility 3 1 1) = multiSensorDiffDiag 3 1 1 ∧
      multiSensorFirstRegimeCoeff 3 1 (by omega) 1 (-1) 1 1 2 = -1 / 2 ∧
      multiSensorFirstRegimeCoeff 3 1 (by omega) 1 (-1) 1 2 0 = 0 ∧
      (∀ ε : ℝ, multiSensorFirstRegimeLiteral 3 1 (by omega) 1 (-1) 1 ε 1 2 = 0) ∧
      (∀ ε : ℝ, multiSensorFirstRegimeLiteral 3 1 (by omega) 1 (-1) 1 ε 2 0 = -1 / (2 * ε)) ∧
      ¬ IsMatrixBigOAtTop
          (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 3) (-1)) ε)
              (multiSensorVolatility 3 1 1)).map Complex.ofReal -
            (multiSensorFirstRegimeLiteral 3 1 (by omega) 1 (-1) 1 ε).map Complex.ofReal)
          (fun ε ↦ 1 / ε ^ 2) := by
  have hS : ouDiffusion (multiSensorVolatility 3 1 1) = multiSensorDiffDiag 3 1 1 :=
    ouDiffusion_multiSensorVolatility (by norm_num)
  have hlast0 : lastSensor (by omega : 1 ≤ 3) 0 = 2 := by ext; simp [lastSensor_val]
  have htrue12 : multiSensorFirstRegimeCoeff 3 1 (by omega) 1 (-1) 1 1 2 = -1 / 2 := by
    rw [multiSensorFirstRegimeCoeff_apply, Fin.sum_univ_one, hlast0]
    split_ifs with h1 h2
    · exfalso; revert h2; decide
    · norm_num
    · exfalso; revert h1; decide
    · exfalso; revert h1; decide
  have htrue20 : multiSensorFirstRegimeCoeff 3 1 (by omega) 1 (-1) 1 2 0 = 0 := by
    simp [multiSensorFirstRegimeCoeff_apply, hlast0]
  have hlit12 : ∀ ε : ℝ, multiSensorFirstRegimeLiteral 3 1 (by omega) 1 (-1) 1 ε 1 2 = 0 := by
    intro ε; simp [multiSensorFirstRegimeLiteral_apply]
  have hlit20 : ∀ ε : ℝ,
      multiSensorFirstRegimeLiteral 3 1 (by omega) 1 (-1) 1 ε 2 0 = -1 / (2 * ε) := by
    intro ε
    rw [multiSensorFirstRegimeLiteral_apply, Fin.sum_univ_one]
    split_ifs with h1 h2
    · exfalso; revert h2; decide
    · ring
    · exfalso; revert h1; decide
    · exfalso; revert h1; decide
  refine ⟨hS, htrue12, htrue20, hlit12, hlit20, fun hbad ↦ ?_⟩
  have hgood := isMatrixBigOAtTop_ouLeadMatrix_multiSensor (N := 3) (L := 1) (p := 1) (b_p := -1)
    (d := 1) (by decide) (by norm_num) (by omega) hS 1 2
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp ((hbad 1 2).sub hgood)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hC
  let ε : ℝ := max (max R 1) (2 * |C| + 1)
  have hε_pos : 0 < ε := by
    have : 1 ≤ ε := le_trans (le_max_right R 1) (le_max_left _ _); linarith
  have hbound := hR ε (le_trans (le_max_left R 1) (le_max_left _ _))
  have hval :
      (((ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 3) (-1)) ε)
          (multiSensorVolatility 3 1 1)).map Complex.ofReal -
        (multiSensorFirstRegimeLiteral 3 1 (by omega) 1 (-1) 1 ε).map Complex.ofReal) 1 2 -
      ((ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 3) (-1)) ε)
          (multiSensorVolatility 3 1 1)).map Complex.ofReal -
        (multiSensorFirstRegimeApprox 3 1 (by omega) 1 (-1) 1 ε).map Complex.ofReal) 1 2) =
      ((-1 / (2 * ε) : ℝ) : ℂ) := by
    simp only [Matrix.sub_apply, Matrix.map_apply, multiSensorFirstRegimeApprox_apply, htrue12,
      hlit12, Complex.ofReal_zero, sub_zero]
    push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity)),
    abs_of_pos (by positivity : 0 < 1 / ε ^ 2)] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ 2 * ε ^ 2)
  rw [show -(-1 / (2 * ε)) * (2 * ε ^ 2) = ε by field_simp [hε_pos.ne'],
    show C * (1 / ε ^ 2) * (2 * ε ^ 2) = 2 * C by field_simp [hε_pos.ne']] at hmul
  linarith [le_abs_self C, le_max_right (max R 1) (2 * |C| + 1)]

end FirstRegimeAsymptotics

end Papers.arxiv_2409_12102
