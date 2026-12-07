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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2409_12102.MatrixSpectralPrelim
public import Papers.arxiv_2409_12102.OUMatrixTheory

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Cyclic Ornstein–Uhlenbeck Process with Noise Injected into All Sensors

This module formalizes Chapter 4, Section 4.5 (Theorems 4.14–4.16) of Vivek Kaushik, *Cyclicity
Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), analyzing the cyclic
Ornstein–Uhlenbeck lead matrix when a single propagation coefficient `b_p < 0` (`gcd(p, N) = 1`)
is nonzero and independent, identical noise is injected into all `N` sensors (`ouDiffusion S = 1`).

## Main declarations

- **Explicit lead matrix and circulant structure (Theorem 4.14)**: `allSensorVolatility`,
  `ouDiffusion_allSensorVolatility`, `allSensorLeadCoeff`, `map_ofReal_ouLeadMatrix_allSensor`,
  `exists_rowCirculant_ouLeadMatrix_allSensor`.
- **Second regime spectrum and leading eigenpair (Theorem 4.15)**:
  `map_ofReal_ouLeadMatrix_allSensor_mulVec_circulantMode`,
  `I_smul_ouLeadMatrix_allSensor_mulVec_circulantMode`,
  `tendsto_neg_allSensorLeadCoeff_zeroRight`, `tendsto_norm_allSensorLeadEig_zeroRight`,
  `cot_pi_div_pos`, `cot_pi_div_lt_of_ne_one`, `abs_cot_pi_div_lt_of_ne_one_neg_one`,
  `existsUnique_mul_eq_one_of_coprime`, `eventually_leading_eigenpair_allSensor`.
- **Cyclic order of leading eigenvector phases (Theorem 4.16)**: `argIco`, `coprime_of_mul_eq_one`,
  `cyclicOrderPerm`, `mul_cyclicOrderPerm`, `cyclicOrderPerm_succ_sub`,
  `circulantMode_cyclicOrderPerm`, `argIco_circulantMode_cyclicOrderPerm`,
  `strictMono_argIco_circulantMode_cyclicOrderPerm`, `cyclicOrderPermConj`,
  `strictMono_argIco_circulantMode_neg_cyclicOrderPermConj`, and
  `cyclicOrderPermLiteral_counterexample`.

## Source correspondence

Corresponds to `Chapter4/ch4-cyclicouprocess.tex`
(`arXiv:2409.12102v1`), Section 4.5 (lines 798–968): Theorems 4.14–4.16.

## Formalization notes

- **Theorem 4.16** (`arXiv:2409.12102v1`, line 922): the theorem statement wrote
  `σ(n) ≡ N - (n - 1)(p - 1) mod N` instead of `σ(n) ≡ 1 + (n - 1)(p - 1) mod N` (derived in its
  proof on lines 928–958 via `q(σ(n) - 1) ≡ n - 1 mod N` and `σ(n + 1) - σ(n) ≡ p - 1 mod N`);
  disproved by `cyclicOrderPermLiteral_counterexample` at `N = 3, p = 1, q = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
open Filter Matrix Topology

/-! ### 1. All-Sensor Setup and Explicit Circulant Lead Matrix (Theorem 4.14) -/

section AllSensorExplicit

/-- Explicit diagonal volatility matrix `√2 • 1` realizing the identity diffusion matrix `D = 1`.
-/
def allSensorVolatility (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Real.sqrt 2 • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional unfolding of `allSensorVolatility`. -/
theorem allSensorVolatility_def (N : ℕ) :
    allSensorVolatility N = Real.sqrt 2 • (1 : Matrix (Fin N) (Fin N) ℝ) := by rfl

@[simp, grind =]
theorem ouDiffusion_allSensorVolatility (N : ℕ) :
    ouDiffusion (allSensorVolatility N) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [ouDiffusion_def, allSensorVolatility_def, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, smul_smul, mul_assoc,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Real spectral coefficient `b_p * sin(2π n p / N) / (ε - 2 b_p sin²(π n p / N))` appearing in
Theorem 4.14 (eq. 4.58) and Theorem 4.15. -/
def allSensorLeadCoeff (N : ℕ) (p : Fin N) (b_p ε : ℝ) (n : Fin N) : ℝ :=
  b_p * Real.sin (2 * Real.pi * (n : ℕ) * (p : ℕ) / N) /
    (ε - 2 * b_p * Real.sin (Real.pi * (n : ℕ) * (p : ℕ) / N) ^ 2)

/-- Definitional unfolding of `allSensorLeadCoeff`. -/
theorem allSensorLeadCoeff_def (N : ℕ) (p : Fin N) (b_p ε : ℝ) (n : Fin N) :
    allSensorLeadCoeff N p b_p ε n =
      b_p * Real.sin (2 * Real.pi * (n : ℕ) * (p : ℕ) / N) /
        (ε - 2 * b_p * Real.sin (Real.pi * (n : ℕ) * (p : ℕ) / N) ^ 2) := by rfl

@[simp, grind =]
theorem allSensorLeadCoeff_zero (N : ℕ) [NeZero N] (p : Fin N) (b_p ε : ℝ) :
    allSensorLeadCoeff N p b_p ε 0 = 0 := by
  simp [allSensorLeadCoeff_def]

/-- Oddness of `allSensorLeadCoeff` under negation in `Fin N`. -/
@[simp, grind =]
theorem allSensorLeadCoeff_neg (N : ℕ) [NeZero N] (p : Fin N) (b_p ε : ℝ) (n : Fin N) :
    allSensorLeadCoeff N p b_p ε (-n) = -allSensorLeadCoeff N p b_p ε n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : 0 < (n : ℕ) := Nat.pos_of_ne_zero fun h ↦ hn (Fin.ext h)
    have hval : ((-n : Fin N) : ℕ) = N - (n : ℕ) := by
      rw [Fin.val_neg']; simp [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos N) hn_pos)]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [allSensorLeadCoeff_def, allSensorLeadCoeff_def, hval, Nat.cast_sub n.isLt.le]
    have hsin2 : Real.sin (2 * Real.pi * ((N : ℝ) - (n : ℕ)) * (p : ℕ) / N) =
        -Real.sin (2 * Real.pi * (n : ℕ) * (p : ℕ) / N) := by
      rw [show 2 * Real.pi * ((N : ℝ) - (n : ℕ)) * (p : ℕ) / N =
          -(2 * Real.pi * (n : ℕ) * (p : ℕ) / N) + ((p : ℕ) : ℝ) * (2 * Real.pi) by
          field_simp [hN0]; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    have hsin1_sq : Real.sin (Real.pi * ((N : ℝ) - (n : ℕ)) * (p : ℕ) / N) ^ 2 =
        Real.sin (Real.pi * (n : ℕ) * (p : ℕ) / N) ^ 2 := by
      rw [show Real.pi * ((N : ℝ) - (n : ℕ)) * (p : ℕ) / N =
          -(Real.pi * (n : ℕ) * (p : ℕ) / N) + ((p : ℕ) : ℝ) * Real.pi by
          field_simp [hN0]; ring, Real.sin_add_nat_mul_pi, mul_pow, Real.sin_neg, neg_sq,
        show ((-1 : ℝ) ^ (p : ℕ)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
        one_mul]
    rw [hsin2, hsin1_sq]; ring

private lemma isHurwitzStable_neg_singleCoeffFriction_all {N : ℕ} [NeZero N] {p : Fin N}
    {b_p ε : ℝ} (hb_p : b_p ≤ 0) (hε : 0 < ε) :
    (-(perturbedCirculantFriction (Function.update (0 : Fin N → ℝ) p b_p) ε)).IsHurwitzStable := by
  refine isHurwitzStable_neg_perturbedCirculantFriction (fun q _ ↦ ?_) hε
  by_cases hqp : q = p
  · subst hqp; simpa using hb_p
  · simp [hqp]

private lemma fourierRoot_mul (N : ℕ) [NeZero N] (a b : Fin N) :
    fourierRoot N (a * b) = fourierRoot N a ^ (b : ℕ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fourierRoot_def, fourierRoot_def, ← Complex.exp_nat_mul]
  have hdiv : ((a * b : Fin N) : ℕ) + N * (((a : ℕ) * (b : ℕ)) / N) = (a : ℕ) * (b : ℕ) := by
    rw [Fin.val_mul, add_comm, Nat.div_add_mod]
  have hcast : (((a : ℕ) : ℂ) * ((b : ℕ) : ℂ)) =
      (((a * b : Fin N) : ℕ) : ℂ) + (N : ℂ) * ((((a : ℕ) * (b : ℕ)) / N : ℕ) : ℂ) := by
    exact_mod_cast hdiv.symm
  have hexp : ((b : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (a : ℕ) / N) =
      2 * Real.pi * Complex.I * ((a * b : Fin N) : ℕ) / N +
        ((((a : ℕ) * (b : ℕ)) / N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [show ((b : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (a : ℕ) / N) =
        2 * Real.pi * Complex.I * (((a : ℕ) : ℂ) * ((b : ℕ) : ℂ)) / N by ring, hcast]
    field_simp [hN0]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- **Theorem 4.14 (eq. 4.58)**: Explicit Fourier-mode formula for the complexified lead matrix
when a single propagation coefficient `b_p < 0` (`p ≠ 0`) is nonzero and `ouDiffusion S = 1`. -/
theorem map_ofReal_ouLeadMatrix_allSensor {N M : ℕ} [NeZero N]
    {p : Fin N} (hp0 : p ≠ 0) {b_p ε : ℝ} (hb_p : b_p < 0) (hε : 0 < ε)
    {S : Matrix (Fin N) (Fin M) ℝ} (hS : ouDiffusion S = 1) :
    (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map Complex.ofReal =
      (-Complex.I) • ∑ n : Fin N,
        (allSensorLeadCoeff N p b_p ε n : ℂ) •
          Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n) := by
  have hB := isHurwitzStable_neg_singleCoeffFriction_all (p := p) hb_p.le hε
  rw [perturbedCirculantFriction_def] at hB ⊢
  rw [map_ofReal_ouLeadMatrix_rowCirculant hB S, hS, Matrix.map_one Complex.ofReal (by simp)
    (by simp)]
  have hsum0 : ∑ q ∈ Finset.univ.erase (0 : Fin N),
      Function.update (0 : Fin N → ℝ) p b_p q = b_p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro hp; exact absurd (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩) hp
  rw [hsum0, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcollapse : ∀ m : Fin N,
      Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) * (1 : Matrix _ _ ℂ) *
          Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n) =
        if m = -n then Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n) else 0 := by
    intro m
    rw [Matrix.mul_one, Matrix.vecMulVec_mul_vecMulVec, ← star_circulantMode,
      star_circulantMode_dotProduct]
    split_ifs with hmn <;> [subst hmn; skip] <;> simp
  simp_rw [hcollapse, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [smul_smul]; congr 1
  have hnum : ∑ q ∈ Finset.univ.erase (0 : Fin N),
      ((Function.update (Function.update (0 : Fin N → ℝ) p b_p) 0 (ε - b_p) q : ℝ) : ℂ) *
        (fourierRoot N (-n) ^ (q : ℕ) - fourierRoot N n ^ (q : ℕ)) =
      (b_p : ℂ) * (fourierRoot N (-n) ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) := by
    rw [Finset.sum_eq_single p]
    · simp [hp0]
    · intro q hq hqp; simp [hqp, (Finset.mem_erase.mp hq).1]
    · intro hp; exact absurd (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩) hp
  have hden :
      2 * ((Function.update (Function.update (0 : Fin N → ℝ) p b_p) 0 (ε - b_p) 0 : ℝ) : ℂ) +
        ∑ q ∈ Finset.univ.erase (0 : Fin N),
          ((Function.update (Function.update (0 : Fin N → ℝ) p b_p) 0 (ε - b_p) q : ℝ) : ℂ) *
            (fourierRoot N (-n) ^ (q : ℕ) + fourierRoot N n ^ (q : ℕ)) =
        2 * (ε : ℂ) +
          (b_p : ℂ) * (fourierRoot N (-n) ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2) := by
    rw [Function.update_self, Finset.sum_eq_single p]
    · simp only [Function.update_of_ne hp0, Function.update_self, Complex.ofReal_sub]; ring
    · intro q hq hqp; simp [hqp, (Finset.mem_erase.mp hq).1]
    · intro hp; exact absurd (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩) hp
  rw [hnum, hden, allSensorLeadCoeff_def]
  set θ : ℝ := 2 * Real.pi * (n : ℕ) * (p : ℕ) / N
  set α : ℝ := Real.pi * (n : ℕ) * (p : ℕ) / N
  have hexp_pos : fourierRoot N n ^ (p : ℕ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [fourierRoot_def, ← Complex.exp_nat_mul]; congr 1; dsimp [θ]; push_cast; ring
  have hexp_neg : fourierRoot N (-n) ^ (p : ℕ) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [fourierRoot_neg, star_fourierRoot, ← Complex.exp_nat_mul]
    congr 1; dsimp [θ]; push_cast; ring
  have hden_eq : 2 * (ε : ℂ) +
      (b_p : ℂ) * (((Real.cos (-θ) : ℂ) + (Real.sin (-θ) : ℂ) * Complex.I) +
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) - 2) =
      2 * ((ε : ℂ) - 2 * (b_p : ℂ) * (Real.sin α : ℂ) ^ 2) := by
    rw [Real.cos_neg, Real.sin_neg, show θ = 2 * α by dsimp [θ, α]; ring,
      Real.cos_two_mul', Real.cos_sq']
    push_cast; ring
  have hnum_eq : (b_p : ℂ) * (((Real.cos (-θ) : ℂ) + (Real.sin (-θ) : ℂ) * Complex.I) -
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) =
      -2 * Complex.I * (b_p : ℂ) * (Real.sin (2 * α) : ℂ) := by
    rw [Real.cos_neg, Real.sin_neg, show θ = 2 * α by dsimp [θ, α]; ring]
    push_cast; ring
  rw [hexp_pos, hexp_neg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hnum_eq, hden_eq,
    show θ = 2 * α by dsimp [θ, α]; ring]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  have hden_pos : 0 < ε - 2 * b_p * Real.sin α ^ 2 := by
    have : 0 ≤ -b_p * Real.sin α ^ 2 := mul_nonneg (by linarith) (sq_nonneg _); linarith
  have hden_ne : ((ε : ℂ) - 2 * (b_p : ℂ) * (Real.sin α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  field_simp [hden_ne]

/-- **Theorem 4.14 (circulant property)**: When a single propagation coefficient `b_p < 0`
(`p ≠ 0`) is nonzero and `ouDiffusion S = 1`, `ouLeadMatrix (B ε) S` is row-circulant for every
`ε > 0`. -/
theorem exists_rowCirculant_ouLeadMatrix_allSensor {N M : ℕ} [NeZero N]
    {p : Fin N} (hp0 : p ≠ 0) {b_p ε : ℝ} (hb_p : b_p < 0) (hε : 0 < ε)
    {S : Matrix (Fin N) (Fin M) ℝ} (hS : ouDiffusion S = 1) :
    ∃ c : Fin N → ℝ,
      ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S =
        Matrix.rowCirculant c := by
  set Q := ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S
  refine ⟨Q 0, ?_⟩
  ext i j; rw [rowCirculant_apply]; apply Complex.ofReal_injective
  change (Q.map Complex.ofReal) i j = (Q.map Complex.ofReal) 0 (j - i)
  rw [map_ofReal_ouLeadMatrix_allSensor hp0 hb_p hε hS]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, circulantMode_apply,
    smul_eq_mul, Fin.val_zero, pow_zero, mul_one]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpow : fourierRoot N (-n) ^ (i : ℕ) * fourierRoot N n ^ (j : ℕ) =
      fourierRoot N n ^ ((j - i : Fin N) : ℕ) := by
    rw [← fourierRoot_mul, ← fourierRoot_mul, ← fourierRoot_mul, fourierRoot_def,
      fourierRoot_def, fourierRoot_def, ← Complex.exp_add]
    have hkey : (-n) * i + n * j = n * (j - i) := by
      open scoped Fin.CommRing in ring
    have hdiv : ((n * (j - i) : Fin N) : ℕ) +
        N * (((((-n) * i : Fin N) : ℕ) + ((n * j : Fin N) : ℕ)) / N) =
        (((-n) * i : Fin N) : ℕ) + ((n * j : Fin N) : ℕ) := by
      rw [← hkey, Fin.val_add, add_comm, Nat.div_add_mod]
    have hcast : (((((-n) * i : Fin N) : ℕ) : ℂ) + (((n * j : Fin N) : ℕ) : ℂ)) =
        (((n * (j - i) : Fin N) : ℕ) : ℂ) +
          (N : ℂ) * ((((((-n) * i : Fin N) : ℕ) + ((n * j : Fin N) : ℕ)) / N : ℕ) : ℂ) := by
      exact_mod_cast hdiv.symm
    have hexp : 2 * Real.pi * Complex.I * (((-n) * i : Fin N) : ℕ) / N +
          2 * Real.pi * Complex.I * ((n * j : Fin N) : ℕ) / N =
        2 * Real.pi * Complex.I * ((n * (j - i) : Fin N) : ℕ) / N +
          ((((((-n) * i : Fin N) : ℕ) + ((n * j : Fin N) : ℕ)) / N : ℕ) : ℂ) *
            (2 * Real.pi * Complex.I) := by
      rw [show 2 * Real.pi * Complex.I * (((-n) * i : Fin N) : ℕ) / N +
            2 * Real.pi * Complex.I * ((n * j : Fin N) : ℕ) / N =
          2 * Real.pi * Complex.I *
            (((((-n) * i : Fin N) : ℕ) : ℂ) + (((n * j : Fin N) : ℕ) : ℂ)) / N by ring, hcast]
      field_simp [hN0]
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  linear_combination ((1 / Real.sqrt N : ℂ) * (1 / Real.sqrt N : ℂ)) * hpow

end AllSensorExplicit

/-! ### 2. Second Regime Spectrum and Leading Eigenpair (Theorem 4.15) -/

section AllSensorSecondRegime

/-- **Theorem 4.15 (exact eigenpairs of `Q(ε)`)**: For every `ε > 0` and every `q : Fin N`,
`circulantMode N q` is an eigenvector of `(ouLeadMatrix (B ε) S).map Complex.ofReal` with
eigenvalue `I * allSensorLeadCoeff N p b_p ε q`. -/
theorem map_ofReal_ouLeadMatrix_allSensor_mulVec_circulantMode {N M : ℕ} [NeZero N]
    {p : Fin N} (hp0 : p ≠ 0) {b_p ε : ℝ} (hb_p : b_p < 0) (hε : 0 < ε)
    {S : Matrix (Fin N) (Fin M) ℝ} (hS : ouDiffusion S = 1) (q : Fin N) :
    (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map Complex.ofReal *ᵥ
        circulantMode N q =
      (Complex.I * (allSensorLeadCoeff N p b_p ε q : ℂ)) • circulantMode N q := by
  rw [map_ofReal_ouLeadMatrix_allSensor hp0 hb_p hε hS, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have hterm : ∀ n : Fin N,
      ((allSensorLeadCoeff N p b_p ε n : ℂ) •
          Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n)) *ᵥ circulantMode N q =
        if n = -q then (allSensorLeadCoeff N p b_p ε (-q) : ℂ) • circulantMode N q else 0 := by
    intro n
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    have hdot : circulantMode N n ⬝ᵥ circulantMode N q = if -n = q then 1 else 0 := by
      have hstar : star (circulantMode N (-n)) = circulantMode N n := by
        rw [star_circulantMode, neg_neg]
      rw [← hstar, star_circulantMode_dotProduct]
    rw [hdot]
    by_cases hnq : n = -q
    · subst hnq; simp
    · simp [hnq, show -n ≠ q from fun h ↦ hnq (by rw [← h, neg_neg])]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, allSensorLeadCoeff_neg,
    Complex.ofReal_neg, smul_smul]
  congr 1; ring

/-- Corresponding Hermitian eigenpair of `Complex.I • (ouLeadMatrix (B ε) S).map Complex.ofReal`:
real eigenvalue `-allSensorLeadCoeff N p b_p ε q`. -/
theorem I_smul_ouLeadMatrix_allSensor_mulVec_circulantMode {N M : ℕ} [NeZero N]
    {p : Fin N} (hp0 : p ≠ 0) {b_p ε : ℝ} (hb_p : b_p < 0) (hε : 0 < ε)
    {S : Matrix (Fin N) (Fin M) ℝ} (hS : ouDiffusion S = 1) (q : Fin N) :
    (Complex.I • (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map
        Complex.ofReal) *ᵥ circulantMode N q =
      ((-allSensorLeadCoeff N p b_p ε q : ℝ) : ℂ) • circulantMode N q := by
  rw [Matrix.smul_mulVec,
    map_ofReal_ouLeadMatrix_allSensor_mulVec_circulantMode hp0 hb_p hε hS q, smul_smul]
  congr 1; rw [Complex.ofReal_neg]
  linear_combination (allSensorLeadCoeff N p b_p ε q : ℂ) * Complex.I_sq

private lemma sin_pi_mul_ne_zero_of_coprime {N : ℕ} [NeZero N] {p q : Fin N}
    (hcop : Nat.Coprime (p : ℕ) N) (hq : q ≠ 0) :
    Real.sin (Real.pi * (q : ℕ) * (p : ℕ) / N) ≠ 0 := by
  rw [ne_eq, Real.sin_eq_zero_iff]; rintro ⟨k, hk⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : (((q : ℕ) * (p : ℕ) : ℤ) : ℝ) * Real.pi = ((k * N : ℤ) : ℝ) * Real.pi := by
    have h1 := congrArg (· * (N : ℝ)) hk
    push_cast; have h2 : Real.pi * ↑(q : ℕ) * ↑(p : ℕ) / ↑N * ↑N =
        ↑(q : ℕ) * ↑(p : ℕ) * Real.pi := by field_simp [hN0]
    linarith
  have hint : ((q : ℕ) * (p : ℕ) : ℤ) = k * N :=
    Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.pi_ne_zero hmul)
  have hdvd : N ∣ (q : ℕ) * (p : ℕ) := Int.ofNat_dvd.mp ⟨k, by push_cast; linarith⟩
  exact hq (Fin.ext (Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_right hdvd) q.isLt))

/-- Limit of `-allSensorLeadCoeff N p b_p ε q` as `ε → 0⁺` equals `Real.cot (π q p / N)` for
`q ≠ 0` and `Nat.Coprime (p : ℕ) N`. -/
theorem tendsto_neg_allSensorLeadCoeff_zeroRight {N : ℕ} [NeZero N] {p q : Fin N}
    (hcop : Nat.Coprime (p : ℕ) N) {b_p : ℝ} (hb_p : b_p < 0) (hq : q ≠ 0) :
    Tendsto (fun ε : ℝ ↦ -allSensorLeadCoeff N p b_p ε q) (𝓝[>] 0)
      (𝓝 (Real.cot (Real.pi * (q : ℕ) * (p : ℕ) / N))) := by
  set α : ℝ := Real.pi * (q : ℕ) * (p : ℕ) / N
  have hsin : Real.sin α ≠ 0 := sin_pi_mul_ne_zero_of_coprime hcop hq
  have hden0 : (0 : ℝ) - 2 * b_p * Real.sin α ^ 2 ≠ 0 := by
    have hsq : 0 < Real.sin α ^ 2 := sq_pos_of_ne_zero hsin; nlinarith
  have hlim_val : -(b_p * Real.sin (2 * α) / (0 - 2 * b_p * Real.sin α ^ 2)) = Real.cot α := by
    rw [Real.cot_eq_cos_div_sin, Real.sin_two_mul]; field_simp [hb_p.ne, hsin]; ring
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ -(b_p * Real.sin (2 * α) / (ε - 2 * b_p * Real.sin α ^ 2))) 0 :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hden0).neg
  have htend : Tendsto
      (fun ε : ℝ ↦ -(b_p * Real.sin (2 * α) / (ε - 2 * b_p * Real.sin α ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.cot α)) := by
    rw [← hlim_val]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr fun ε ↦ ?_
  rw [allSensorLeadCoeff_def, show 2 * α = 2 * Real.pi * (q : ℕ) * (p : ℕ) / N by dsimp [α]; ring]

/-- **Theorem 4.15 (eigenvalue modulus limit)**: For `q ≠ 0` and `Nat.Coprime (p : ℕ) N`,
`‖I * allSensorLeadCoeff N p b_p ε q‖ → |Real.cot (π q p / N)|` as `ε → 0⁺`. -/
theorem tendsto_norm_allSensorLeadEig_zeroRight {N : ℕ} [NeZero N] {p q : Fin N}
    (hcop : Nat.Coprime (p : ℕ) N) {b_p : ℝ} (hb_p : b_p < 0) (hq : q ≠ 0) :
    Tendsto (fun ε : ℝ ↦ ‖Complex.I * (allSensorLeadCoeff N p b_p ε q : ℂ)‖) (𝓝[>] 0)
      (𝓝 |Real.cot (Real.pi * (q : ℕ) * (p : ℕ) / N)|) := by
  refine (tendsto_neg_allSensorLeadCoeff_zeroRight hcop hb_p hq).abs.congr fun ε ↦ ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]

private lemma cot_strictAnti_Ioo {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβπ : β < Real.pi) :
    Real.cot β < Real.cot α := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ← sub_pos]
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (hαβ.trans hβπ)
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα0.trans hαβ) hβπ
  have hs_sub : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [show Real.cos α / Real.sin α - Real.cos β / Real.sin β =
      Real.sin (β - α) / (Real.sin α * Real.sin β) by
    rw [Real.sin_sub]; field_simp [hsα.ne', hsβ.ne']]
  exact div_pos hs_sub (mul_pos hsα hsβ)

/-- For `3 ≤ N`, `Real.cot (π / N)` is strictly positive. -/
theorem cot_pi_div_pos {N : ℕ} (hN : 3 ≤ N) : 0 < Real.cot (Real.pi / N) := by
  rw [Real.cot_eq_cos_div_sin]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  refine div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hNpos],
    by rw [div_lt_div_iff₀ hNpos (by norm_num)]; nlinarith [Real.pi_pos]⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos]))

/-- For `3 ≤ N` and `u : Fin N` with `u ≠ 0` and `u ≠ 1`,
`Real.cot (π * u / N) < Real.cot (π / N)`. -/
theorem cot_pi_div_lt_of_ne_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) {u : Fin N}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    Real.cot (Real.pi * (u : ℕ) / N) < Real.cot (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu_ge2 : 2 ≤ (u : ℕ) := by
    have hne0 : (u : ℕ) ≠ 0 := fun h ↦ hu0 (Fin.ext h)
    have hne1 : (u : ℕ) ≠ 1 := fun h ↦ hu1 (Fin.ext (by
      rw [h]; change 1 = 1 % N; exact (Nat.mod_eq_of_lt (by omega)).symm))
    omega
  refine cot_strictAnti_Ioo (by positivity) ?_ ?_
  · have h2 : (1 : ℝ) < (u : ℕ) := by exact_mod_cast (show 1 < (u : ℕ) by omega)
    rw [div_lt_div_iff_of_pos_right hNpos]; nlinarith [Real.pi_pos]
  · have hlt : ((u : ℕ) : ℝ) < N := by exact_mod_cast u.isLt
    rw [div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos]

/-- For `3 ≤ N` and `u : Fin N` with `u ≠ 0`, `u ≠ 1`, `u ≠ -1`,
`|Real.cot (π * u / N)| < Real.cot (π / N)`. -/
theorem abs_cot_pi_div_lt_of_ne_one_neg_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) {u : Fin N}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    |Real.cot (Real.pi * (u : ℕ) / N)| < Real.cot (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu_lt : (u : ℕ) < N - 1 := by
    have hne : (u : ℕ) ≠ N - 1 := fun h ↦ hum1 <| by
      ext; rw [h, Fin.val_neg']
      have h1v : ((1 : Fin N) : ℕ) = 1 := by
        change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [h1v, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [abs_lt]
  refine ⟨?_, cot_pi_div_lt_of_ne_one hN hu0 hu1⟩
  have hneg : -Real.cot (Real.pi / N) = Real.cot (Real.pi * ((N - 1 : ℕ) : ℝ) / N) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ← neg_div, ← Real.cos_pi_sub,
      ← Real.sin_pi_sub]
    congr 2 <;>
      (rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]; field_simp [hNpos.ne'])
  rw [hneg]
  refine cot_strictAnti_Ioo ?_ ?_ ?_
  · have : (0 : ℝ) < (u : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
    positivity
  · have hlt : ((u : ℕ) : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hu_lt
    rw [div_lt_div_iff_of_pos_right hNpos]; nlinarith [Real.pi_pos]
  · have hlt : ((N - 1 : ℕ) : ℝ) < N := by exact_mod_cast (show N - 1 < N by omega)
    rw [div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos]

/-- Under `Nat.Coprime (p : ℕ) N`, there is a unique `q : Fin N` satisfying `q * p = 1`. -/
theorem existsUnique_mul_eq_one_of_coprime {N : ℕ} [NeZero N] {p : Fin N}
    (hcop : Nat.Coprime (p : ℕ) N) :
    ∃! q : Fin N, q * p = 1 := by
  open scoped Fin.CommRing in
  let q : Fin N := (Nat.gcdA (p : ℕ) N : Fin N)
  have hqp : q * p = 1 := by
    have hbez : (p : ℤ) * Nat.gcdA (p : ℕ) N + (N : ℤ) * Nat.gcdB (p : ℕ) N = 1 := by
      have h := Nat.gcd_eq_gcd_ab (p : ℕ) N
      rw [hcop.gcd_eq_one] at h; exact_mod_cast h.symm
    have hcast := congrArg (Int.cast (R := Fin N)) hbez
    have hN0 : ((N : ℤ) : Fin N) = 0 := by rw [Int.cast_natCast, Fin.natCast_self]
    have hpcast : (((p : ℕ) : ℤ) : Fin N) = p := by rw [Int.cast_natCast, Fin.cast_val_eq_self]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one, hN0, zero_mul, add_zero, hpcast] at hcast
    rw [mul_comm] at hcast; exact hcast
  refine ⟨q, hqp, fun q' hq' ↦ ?_⟩
  open scoped Fin.CommRing in
  calc q' = q' * (q * p) := by rw [hqp, mul_one]
    _ = (q' * p) * q := by ring
    _ = q := by rw [hq', one_mul]

private lemma cot_mul_eq_cot_fin_mul {N : ℕ} [NeZero N] (r p : Fin N) :
    Real.cot (Real.pi * (r : ℕ) * (p : ℕ) / N) =
      Real.cot (Real.pi * ((r * p : Fin N) : ℕ) / N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : ((r * p : Fin N) : ℕ) + N * (((r : ℕ) * (p : ℕ)) / N) = (r : ℕ) * (p : ℕ) := by
    rw [Fin.val_mul, add_comm, Nat.div_add_mod]
  have hcast : ((r : ℕ) : ℝ) * ((p : ℕ) : ℝ) =
      ((r * p : Fin N) : ℕ) + (N : ℝ) * ((((r : ℕ) * (p : ℕ)) / N : ℕ) : ℝ) := by
    exact_mod_cast hdiv.symm
  have harg : Real.pi * (r : ℕ) * (p : ℕ) / N =
      Real.pi * ((r * p : Fin N) : ℕ) / N + ((((r : ℕ) * (p : ℕ)) / N : ℕ) : ℝ) * Real.pi := by
    rw [show Real.pi * (r : ℕ) * (p : ℕ) / N =
        Real.pi * (((r : ℕ) : ℝ) * ((p : ℕ) : ℝ)) / N by ring, hcast]
    field_simp [hN0]
  rw [harg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  have hne : ((-1 : ℝ) ^ (((r : ℕ) * (p : ℕ)) / N)) ≠ 0 := by positivity
  field_simp [hne]

private lemma hermitian_eigenvalues₀_of_orthonormalBasis_all {m : ℕ}
    {H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hH : H.IsHermitian)
    (b : OrthonormalBasis (Fin (m + 2)) ℂ (EuclideanSpace ℂ (Fin (m + 2))))
    (μ : Fin (m + 2) → ℝ) (hb : ∀ i, H.toEuclideanLin (b i) = (μ i : ℂ) • b i)
    (j₀ : Fin (m + 2)) (hstrict : ∀ i, i ≠ j₀ → μ i < μ j₀) :
    hH.eigenvalues₀ 0 = μ j₀ ∧ hH.eigenvalues₀ 1 < μ j₀ := by
  have hne_s : (Finset.univ.erase j₀ : Finset (Fin (m + 2))).Nonempty :=
    ⟨j₀ + 1, Finset.mem_erase.mpr ⟨fun h ↦ by simp at h, Finset.mem_univ _⟩⟩
  obtain ⟨j₁, hj₁_mem, hj₁_max⟩ := (Finset.univ.erase j₀).exists_max_image μ hne_s
  let c₁ : ℝ := μ j₁
  have hc₁ : c₁ < μ j₀ := hstrict j₁ (Finset.mem_erase.mp hj₁_mem).1
  have hμ_le : ∀ i, i ≠ j₀ → μ i ≤ c₁ := fun i hi ↦
    hj₁_max i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hquad_b : ∀ x : EuclideanSpace ℂ (Fin (m + 2)),
      (⟪x, H.toEuclideanLin x⟫_ℂ).re = ∑ i : Fin (m + 2), μ i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := fun x ↦ by
    have hTx : H.toEuclideanLin x = ∑ i, ((μ i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
      conv_lhs => rw [(b.sum_repr' x).symm]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hb i, smul_smul, mul_comm]
    rw [hTx, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_assoc, ← inner_conj_symm x (b i), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 2))))
  let u₀ := hH.eigenvectorBasis (e 0)
  let u₁ := hH.eigenvectorBasis (e 1)
  have hu_eig : ∀ k : Fin (Fintype.card (Fin (m + 2))),
      H.toEuclideanLin (hH.eigenvectorBasis (e k)) =
        (hH.eigenvalues₀ k : ℂ) • hH.eigenvectorBasis (e k) := fun k ↦ by
    rw [hH.toEuclideanLin_eigenvectorBasis (e k), Matrix.IsHermitian.eigenvalues,
      e.symm_apply_apply k]; rfl
  have htop : hH.eigenvalues₀ 0 = μ j₀ := by
    refine le_antisymm ?_ ?_
    · have h1 : (⟪u₀, H.toEuclideanLin u₀⟫_ℂ).re = hH.eigenvalues₀ 0 := by
        rw [hu_eig 0, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hH.eigenvectorBasis.orthonormal.1 (e 0)]; simp
      rw [← h1, hquad_b u₀]
      calc ∑ i, μ i * ‖⟪b i, u₀⟫_ℂ‖ ^ 2
          ≤ ∑ i, μ j₀ * ‖⟪b i, u₀⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (by
                by_cases hi : i = j₀
                · subst hi; exact le_rfl
                · exact (hμ_le i hi).trans hc₁.le)
              (sq_nonneg _)
        _ = μ j₀ := by
            rw [← Finset.mul_sum, b.sum_sq_norm_inner_right u₀,
              hH.eigenvectorBasis.orthonormal.1 (e 0), one_pow, mul_one]
    · have hq : ⟪b j₀, H.toEuclideanLin (b j₀)⟫_ℂ =
          ∑ i, (hH.eigenvalues i : ℂ) * (‖⟪hH.eigenvectorBasis i, b j₀⟫_ℂ‖ : ℂ) ^ 2 := by
        conv_lhs => rw [(hH.eigenvectorBasis.sum_repr' (b j₀)).symm]
        exact hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis _
      have h1 : (⟪b j₀, H.toEuclideanLin (b j₀)⟫_ℂ).re = μ j₀ := by
        rw [hb j₀, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j₀]; simp
      rw [← h1, hq, Complex.re_sum]
      calc ∑ i, ((hH.eigenvalues i : ℂ) * (‖⟪hH.eigenvectorBasis i, b j₀⟫_ℂ‖ : ℂ) ^ 2).re
          ≤ ∑ i, hH.eigenvalues₀ 0 * ‖⟪hH.eigenvectorBasis i, b j₀⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
              exact mul_le_mul_of_nonneg_right (hH.eigenvalues₀_antitone (Fin.zero_le _))
                (sq_nonneg _)
        _ = hH.eigenvalues₀ 0 := by
            rw [← Finset.mul_sum, hH.eigenvectorBasis.sum_sq_norm_inner_right (b j₀),
              b.orthonormal.1 j₀, one_pow, mul_one]
  refine ⟨htop, lt_of_le_of_lt ?_ hc₁⟩
  have he01 : e 0 ≠ e 1 := fun heq ↦ by
    have h01 := congrArg Fin.val (e.injective heq)
    have h1v : ((1 : Fin (Fintype.card (Fin (m + 2)))) : ℕ) = 1 := by
      change 1 % Fintype.card (Fin (m + 2)) = 1
      rw [Fintype.card_fin]; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_zero, h1v] at h01; exact Nat.zero_ne_one h01
  have horth : ⟪u₀, u₁⟫_ℂ = 0 := hH.eigenvectorBasis.orthonormal.2 he01
  have hu0n : ‖u₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e 0)
  have hu1n : ‖u₁‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e 1)
  have hcombine : ∀ α β : ℂ, ⟪b j₀, α • u₀ + β • u₁⟫_ℂ = 0 →
      (α ≠ 0 ∨ β ≠ 0) → hH.eigenvalues₀ 1 ≤ c₁ := fun α β hzero hne ↦ by
    set x : EuclideanSpace ℂ (Fin (m + 2)) := α • u₀ + β • u₁
    have hnorm_sq : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      dsimp [x]
      have h0 : ⟪α • u₀, β • u₁⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, horth]; simp
      simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, norm_smul, norm_smul,
        hu0n, hu1n, mul_one, mul_one]
    have hx_pos : 0 < ‖x‖ ^ 2 := by
      rw [hnorm_sq]; rcases hne with hα | hβ
      · linarith [sq_pos_of_pos (norm_pos_iff.mpr hα), sq_nonneg ‖β‖]
      · linarith [sq_pos_of_pos (norm_pos_iff.mpr hβ), sq_nonneg ‖α‖]
    have hlo : hH.eigenvalues₀ 1 * ‖x‖ ^ 2 ≤ (⟪x, H.toEuclideanLin x⟫_ℂ).re := by
      have hTx : H.toEuclideanLin x =
          (α * (hH.eigenvalues₀ 0 : ℂ)) • u₀ + (β * (hH.eigenvalues₀ 1 : ℂ)) • u₁ := by
        dsimp [x]; rw [map_add, map_smul, map_smul, hu_eig 0, hu_eig 1, smul_smul, smul_smul]
      have hre : (⟪x, H.toEuclideanLin x⟫_ℂ).re =
          hH.eigenvalues₀ 0 * ‖α‖ ^ 2 + hH.eigenvalues₀ 1 * ‖β‖ ^ 2 := by
        rw [hTx]; dsimp [x]
        have hu10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, horth, hu10,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu0n, hu1n]
        simp only [mul_zero, add_zero, zero_add, Complex.add_re, map_one, one_pow, mul_one]
        have ht : ∀ (r : ℝ) (z : ℂ),
            ((starRingEnd ℂ) z * (z * (r : ℂ))).re = r * ‖z‖ ^ 2 := fun r z ↦ by
          rw [show (starRingEnd ℂ) z * (z * (r : ℂ)) = (r : ℂ) * (z * (starRingEnd ℂ) z) by ring,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [ht, ht]
      rw [hre, hnorm_sq]
      nlinarith [hH.eigenvalues₀_antitone (Fin.zero_le (1 : Fin (Fintype.card (Fin (m + 2))))),
        sq_nonneg ‖α‖]
    have hhi : (⟪x, H.toEuclideanLin x⟫_ℂ).re ≤ c₁ * ‖x‖ ^ 2 := by
      rw [hquad_b x, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i = j₀
      · subst hi; simp [x, hzero]
      · exact mul_le_mul_of_nonneg_right (hμ_le i hi) (sq_nonneg _)
    nlinarith
  by_cases h1 : ⟪b j₀, u₁⟫_ℂ = 0
  · exact hcombine 0 1 (by simp [h1]) (Or.inr one_ne_zero)
  · exact hcombine ⟪b j₀, u₁⟫_ℂ (-⟪b j₀, u₀⟫_ℂ)
      (by rw [inner_add_right, inner_smul_right, inner_smul_right]; ring) (Or.inl h1)

private lemma hermitian_leading_eig_of_circulantMode {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {μ : Fin N → ℝ}
    (heig : ∀ r : Fin N, H *ᵥ circulantMode N r = (μ r : ℂ) • circulantMode N r)
    {q : Fin N} (hlt : ∀ r : Fin N, r ≠ q → μ r < μ q) :
    hH.eigenvalues₀ ⟨0, by simp [NeZero.pos N]⟩ = μ q ∧
      hH.eigenvalues₀ ⟨1, by simp; omega⟩ < μ q ∧
      (∀ u : EuclideanSpace ℂ (Fin N),
        H *ᵥ u.ofLp = (μ q : ℂ) • u.ofLp →
        u = ⟪circulantModeEuclidean N q, u⟫_ℂ • circulantModeEuclidean N q) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  have hb_eig : ∀ r : Fin (m + 2),
      H.toEuclideanLin (circulantModeBasis (m + 2) r) =
        (μ r : ℂ) • circulantModeBasis (m + 2) r := by
    intro r
    have hr := heig r
    rw [← circulantModeEuclidean_ofLp, ← coe_circulantModeBasis] at hr
    ext j; exact congrFun hr j
  obtain ⟨heig0, heig1⟩ := hermitian_eigenvalues₀_of_orthonormalBasis_all hH
    (circulantModeBasis (m + 2)) μ hb_eig q hlt
  have h0eq : (⟨0, by simp [NeZero.pos (m + 2)]⟩ : Fin (Fintype.card (Fin (m + 2)))) = 0 :=
    Fin.ext rfl
  have h1eq : (⟨1, by simp⟩ : Fin (Fintype.card (Fin (m + 2)))) = 1 := by
    ext; simp only [Fin.val_one']; rw [Fintype.card_fin]; exact (Nat.mod_eq_of_lt (by omega)).symm
  refine ⟨by rwa [h0eq], by rwa [h1eq], fun u hu ↦ ?_⟩
  have hsym : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hTu : H.toEuclideanLin u = (μ q : ℂ) • u := by ext j; exact congrFun hu j
  have horth : ∀ r : Fin (m + 2), r ≠ q → ⟪circulantModeBasis (m + 2) r, u⟫_ℂ = 0 := fun r hr ↦ by
    have h1 := hsym (circulantModeBasis (m + 2) r) u
    rw [hb_eig r, hTu, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have hne : (μ r : ℂ) - (μ q : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hlt r hr).ne)
    exact (mul_eq_zero.mp (by rw [sub_mul, h1, sub_self])).resolve_left hne
  have hrepr := ((circulantModeBasis (m + 2)).sum_repr' u).symm
  rw [Finset.sum_eq_single q (fun r _ hr ↦ by rw [horth r hr, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ q) h)] at hrepr
  simpa [coe_circulantModeBasis] using hrepr

private lemma eventually_allSensorLeadCoeff_strictMax {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {p q : Fin N} (hcop : Nat.Coprime (p : ℕ) N) (hqp : q * p = 1)
    {b_p : ℝ} (hb_p : b_p < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < -allSensorLeadCoeff N p b_p ε q ∧
      (∀ r : Fin N, r ≠ q →
        -allSensorLeadCoeff N p b_p ε r < -allSensorLeadCoeff N p b_p ε q) ∧
      (∀ r : Fin N, r ≠ q → r ≠ -q →
        ‖Complex.I * (allSensorLeadCoeff N p b_p ε r : ℂ)‖ <
          ‖Complex.I * (allSensorLeadCoeff N p b_p ε q : ℂ)‖) := by
  have h1v : ((1 : Fin N) : ℕ) = 1 := by
    change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
  have hq0 : q ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hqp
    have hv := congrArg Fin.val hqp; rw [Fin.val_zero, h1v] at hv; exact Nat.zero_ne_one hv
  have hmul_cancel : ∀ r c : Fin N, r * p = c → r = c * q := fun r c hrc ↦ by
    open scoped Fin.CommRing in
    calc r = r * (q * p) := by rw [hqp, mul_one]
      _ = (r * p) * q := by ring
      _ = c * q := by rw [hrc]
  have hlim_q : Tendsto (fun ε : ℝ ↦ -allSensorLeadCoeff N p b_p ε q) (𝓝[>] 0)
      (𝓝 (Real.cot (Real.pi / N))) := by
    have h := tendsto_neg_allSensorLeadCoeff_zeroRight hcop hb_p hq0
    rw [cot_mul_eq_cot_fin_mul q p, hqp, h1v] at h
    simpa only [Nat.cast_one, mul_one] using h
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -allSensorLeadCoeff N p b_p ε q :=
    hlim_q.eventually (lt_mem_nhds (cot_pi_div_pos hN))
  have hall_r : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ r : Fin N, r ≠ q →
        -allSensorLeadCoeff N p b_p ε r < -allSensorLeadCoeff N p b_p ε q := by
    rw [eventually_all]; intro r
    by_cases hrq : r = q
    · exact Eventually.of_forall fun _ h ↦ absurd hrq h
    · by_cases hr0 : r = 0
      · subst hr0; filter_upwards [hpos_ev] with ε hε _; simpa [allSensorLeadCoeff_zero] using hε
      · have hrp0 : r * p ≠ 0 := fun h0 ↦ hr0 (by simpa using hmul_cancel r 0 h0)
        have hrp1 : r * p ≠ 1 := fun h1 ↦ hrq (by simpa using hmul_cancel r 1 h1)
        have hlim_r := tendsto_neg_allSensorLeadCoeff_zeroRight hcop hb_p hr0
        rw [cot_mul_eq_cot_fin_mul r p] at hlim_r
        filter_upwards [hlim_r.eventually_lt hlim_q (cot_pi_div_lt_of_ne_one hN hrp0 hrp1)]
          with ε hε _
        exact hε
  have hall_nr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ r : Fin N, r ≠ q → r ≠ -q →
        ‖Complex.I * (allSensorLeadCoeff N p b_p ε r : ℂ)‖ <
          ‖Complex.I * (allSensorLeadCoeff N p b_p ε q : ℂ)‖ := by
    have hlim_nq : Tendsto
        (fun ε : ℝ ↦ ‖Complex.I * (allSensorLeadCoeff N p b_p ε q : ℂ)‖) (𝓝[>] 0)
        (𝓝 (Real.cot (Real.pi / N))) := by
      have h := hlim_q.abs; rw [abs_of_pos (cot_pi_div_pos hN)] at h
      exact h.congr fun ε ↦ by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    rw [eventually_all]; intro r
    by_cases hrq : r = q
    · exact Eventually.of_forall fun _ h _ ↦ absurd hrq h
    · by_cases hrnq : r = -q
      · exact Eventually.of_forall fun _ _ h ↦ absurd hrnq h
      · by_cases hr0 : r = 0
        · subst hr0; filter_upwards [hpos_ev] with ε hε _ _
          simp only [allSensorLeadCoeff_zero, Complex.ofReal_zero, mul_zero, norm_zero, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          linarith [neg_le_abs (allSensorLeadCoeff N p b_p ε q)]
        · have hrp0 : r * p ≠ 0 := fun h0 ↦ hr0 (by simpa using hmul_cancel r 0 h0)
          have hrp1 : r * p ≠ 1 := fun h1 ↦ hrq (by simpa using hmul_cancel r 1 h1)
          have hrpm1 : r * p ≠ -1 := fun hm1 ↦ hrnq (by simpa using hmul_cancel r (-1) hm1)
          have hlim_nr := tendsto_norm_allSensorLeadEig_zeroRight hcop hb_p hr0
          rw [cot_mul_eq_cot_fin_mul r p] at hlim_nr
          filter_upwards [hlim_nr.eventually_lt hlim_nq
            (abs_cot_pi_div_lt_of_ne_one_neg_one hN hrp0 hrp1 hrpm1)] with ε hε _ _
          exact hε
  filter_upwards [hpos_ev, hall_r, hall_nr] with ε hpos hlt hnlt
  exact ⟨hpos, hlt, hnlt⟩

/-- **Theorem 4.15 (second regime leading eigenpair)**: For `3 ≤ N`, `p ≠ 0`,
`Nat.Coprime (p : ℕ) N`, `b_p < 0`, `ouDiffusion S = 1`, and `q : Fin N` with `q * p = 1`, for all
sufficiently small `ε > 0`, `-allSensorLeadCoeff N p b_p ε q > 0` is the unique strictly largest
eigenvalue of `Complex.I • (Q ε).map Complex.ofReal`, `{q, -q}` achieves the unique strict maximum
modulus among eigenvalues of `Q ε`, and every top eigenvector of `I • Q ε` is a scalar multiple of
`circulantModeEuclidean N q`. -/
theorem eventually_leading_eigenpair_allSensor {N M : ℕ} [NeZero N] (hN : 3 ≤ N)
    {p q : Fin N} (hp0 : p ≠ 0) (hcop : Nat.Coprime (p : ℕ) N) (hqp : q * p = 1)
    {b_p : ℝ} (hb_p : b_p < 0) {S : Matrix (Fin N) (Fin M) ℝ} (hS : ouDiffusion S = 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < -allSensorLeadCoeff N p b_p ε q ∧
      (∀ r : Fin N, r ≠ q →
        -allSensorLeadCoeff N p b_p ε r < -allSensorLeadCoeff N p b_p ε q) ∧
      (∀ r : Fin N, r ≠ q → r ≠ -q →
        ‖Complex.I * (allSensorLeadCoeff N p b_p ε r : ℂ)‖ <
          ‖Complex.I * (allSensorLeadCoeff N p b_p ε q : ℂ)‖) ∧
      (isHermitian_I_smul_map_ofReal (transpose_ouLeadMatrix
        (perturbedCirculantFriction (Function.update 0 p b_p) ε) S)).eigenvalues₀
          ⟨0, by simp [NeZero.pos N]⟩ = -allSensorLeadCoeff N p b_p ε q ∧
      (isHermitian_I_smul_map_ofReal (transpose_ouLeadMatrix
        (perturbedCirculantFriction (Function.update 0 p b_p) ε) S)).eigenvalues₀
          ⟨1, by simp; omega⟩ < -allSensorLeadCoeff N p b_p ε q ∧
      (∀ u : EuclideanSpace ℂ (Fin N),
        (Complex.I • (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map
          Complex.ofReal) *ᵥ u.ofLp =
          ((-allSensorLeadCoeff N p b_p ε q : ℝ) : ℂ) • u.ofLp →
        u = ⟪circulantModeEuclidean N q, u⟫_ℂ • circulantModeEuclidean N q) := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_allSensorLeadCoeff_strictMax hN hcop hqp hb_p] with ε (hε : 0 < ε) ⟨hpos, hlt, hnlt⟩
  obtain ⟨heig0, heig1, huniq⟩ := hermitian_leading_eig_of_circulantMode (by omega)
    (isHermitian_I_smul_map_ofReal (transpose_ouLeadMatrix _ S))
    (I_smul_ouLeadMatrix_allSensor_mulVec_circulantMode hp0 hb_p hε hS) hlt
  exact ⟨hpos, hlt, hnlt, heig0, heig1, huniq⟩

/-- **Sharpness of `3 ≤ N` in Theorem 4.15** (`arXiv:2409.12102v1`, §4.5, lines 800, 888–890):
at `N = 2`, `p = 2` (0-indexed `p = 1`, `q = 1`), the standing assumptions `1 < p ≤ N` and
`gcd(p - 1, N) = 1` hold (`Nat.Coprime 1 2`), yet `allSensorLeadCoeff 2 1 b_p ε' r = 0` for all
`r : Fin 2` and `ε' : ℝ`, so `Q(ε) = 0` identically for every `b_p < 0`, `ε > 0`, and
`ouDiffusion S = 1`. In particular, neither a strictly positive leading eigenvalue nor a unique
leading eigenvector `w_q` exists at `N = 2`. -/
theorem allSensor_fin_two_counterexample {M : ℕ} {b_p ε : ℝ} (hb_p : b_p < 0) (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin M) ℝ} (hS : ouDiffusion S = 1) :
    Nat.Coprime ((1 : Fin 2) : ℕ) 2 ∧
    (1 : Fin 2) * (1 : Fin 2) = 1 ∧
    (∀ r : Fin 2, ∀ ε' : ℝ, allSensorLeadCoeff 2 1 b_p ε' r = 0) ∧
    ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 2) b_p) ε) S = 0 ∧
    ¬ (0 < -allSensorLeadCoeff 2 1 b_p ε 1) ∧
    (Complex.I • (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 2) b_p) ε)
      S).map Complex.ofReal) *ᵥ (circulantModeEuclidean 2 0).ofLp =
      ((-allSensorLeadCoeff 2 1 b_p ε 1 : ℝ) : ℂ) • (circulantModeEuclidean 2 0).ofLp ∧
    circulantModeEuclidean 2 0 ≠
      ⟪circulantModeEuclidean 2 1, circulantModeEuclidean 2 0⟫_ℂ • circulantModeEuclidean 2 1 := by
  have hcop : Nat.Coprime ((1 : Fin 2) : ℕ) 2 := by decide
  have hqp : (1 : Fin 2) * (1 : Fin 2) = 1 := by decide
  have hcoeff : ∀ r : Fin 2, ∀ ε' : ℝ, allSensorLeadCoeff 2 1 b_p ε' r = 0 := by
    intro r ε'
    fin_cases r
    · exact allSensorLeadCoeff_zero 2 1 b_p ε'
    · rw [allSensorLeadCoeff_def]
      simp
  have hQ0 : ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 2) b_p) ε) S =
      0 := by
    ext i j
    apply Complex.ofReal_injective
    change ((ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 2) b_p) ε)
      S).map Complex.ofReal) i j = 0
    rw [map_ofReal_ouLeadMatrix_allSensor (by decide : (1 : Fin 2) ≠ 0) hb_p hε hS]
    simp [hcoeff]
  have hnpos : ¬ (0 < -allSensorLeadCoeff 2 1 b_p ε 1) := by
    rw [hcoeff 1 ε]; norm_num
  have heig0 :
      (Complex.I • (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 2) b_p) ε)
        S).map Complex.ofReal) *ᵥ (circulantModeEuclidean 2 0).ofLp =
        ((-allSensorLeadCoeff 2 1 b_p ε 1 : ℝ) : ℂ) • (circulantModeEuclidean 2 0).ofLp := by
    rw [hQ0, hcoeff 1 ε]; simp
  have hne : circulantModeEuclidean 2 0 ≠
      ⟪circulantModeEuclidean 2 1, circulantModeEuclidean 2 0⟫_ℂ •
        circulantModeEuclidean 2 1 := by
    have horth : ⟪circulantModeEuclidean 2 1, circulantModeEuclidean 2 0⟫_ℂ = 0 :=
      (orthonormal_circulantModeEuclidean 2).2 (by decide)
    rw [horth, zero_smul]
    intro h0
    have hn := (orthonormal_circulantModeEuclidean 2).1 (0 : Fin 2)
    rw [h0, norm_zero] at hn
    exact one_ne_zero hn.symm
  exact ⟨hcop, hqp, hcoeff, hQ0, hnpos, heig0, hne⟩

end AllSensorSecondRegime

/-! ### 3. Cyclic Order of Component Phases and Counterexample (Theorem 4.16) -/

section CyclicOrder

/-- Principal argument in `[0, 2π)` obtained by shifting negative values of `Complex.arg` by
`2π`. -/
def argIco (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

/-- Definitional unfolding of `argIco`. -/
theorem argIco_def (z : ℂ) :
    argIco z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := by rfl

/-- `argIco z` always lies in `[0, 2π)`. -/
theorem argIco_mem_Ico (z : ℂ) : argIco z ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [argIco_def, Set.mem_Ico]
  have hlo := Complex.neg_pi_lt_arg z; have hhi := Complex.arg_le_pi z
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · push Not at h; exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- For `0 < r` and `θ ∈ [0, 2π)`, `argIco (r * exp (θ * I)) = θ`. -/
theorem argIco_ofReal_mul_exp_mul_I {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 ≤ θ)
    (hθ2 : θ < 2 * Real.pi) :
    argIco ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [argIco_def, Complex.arg_real_mul _ hr]
  by_cases hπ : θ ≤ Real.pi
  · have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hπ⟩
    rw [harg]; simp [hθ0]
  · push Not at hπ
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [show (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          (θ : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ - 2 * Real.pi := by
      rw [hexp, Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [Real.pi_pos]⟩
    rw [harg, ite_eq_right (fun h ↦ by linarith)]; ring

/-- If `q * p = 1` in `Fin N`, then `Nat.Coprime (q : ℕ) N` (first step of Theorem 4.16). -/
theorem coprime_of_mul_eq_one {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) :
    Nat.Coprime (q : ℕ) N := by
  by_cases hN1 : N = 1
  · subst hN1; exact Nat.coprime_one_right _
  · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
    have hval := congrArg Fin.val hqp
    have h1v : ((1 : Fin N) : ℕ) = 1 := by
      change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_mul, h1v] at hval
    have hdiv : 1 + N * (((q : ℕ) * (p : ℕ)) / N) = (q : ℕ) * (p : ℕ) := by
      rw [← hval, add_comm, Nat.div_add_mod]
    refine Nat.coprime_of_dvd fun d hd hq hdN ↦ hd.not_dvd_one <|
      (Nat.dvd_add_left (dvd_mul_of_dvd_left hdN _)).mp (hdiv.symm ▸ dvd_mul_of_dvd_left hq _)

/-- Repaired cyclic order permutation `σ(n) = n * p` on `Fin N` (matching 1-indexed
`σ(n) ≡ 1 + (n - 1)(p - 1) mod N`) derived in the proof of Theorem 4.16 (lines 928–958). -/
def cyclicOrderPerm {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) : Equiv.Perm (Fin N) where
  toFun := fun n ↦ n * p
  invFun := fun k ↦ k * q
  left_inv := fun n ↦ by
    open scoped Fin.CommRing in
    calc n * p * q = n * (q * p) := by ring
      _ = n := by rw [hqp, mul_one]
  right_inv := fun k ↦ by
    open scoped Fin.CommRing in
    calc k * q * p = k * (q * p) := by ring
      _ = k := by rw [hqp, mul_one]

/-- Definitional unfolding of `cyclicOrderPerm`. -/
theorem cyclicOrderPerm_def {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) :
    (cyclicOrderPerm hqp : Fin N → Fin N) = fun n ↦ n * p := by rfl

@[simp, grind =]
theorem cyclicOrderPerm_apply {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) (n : Fin N) :
    cyclicOrderPerm hqp n = n * p := by rfl

@[simp, grind =]
theorem cyclicOrderPerm_symm_apply {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) (k : Fin N) :
    (cyclicOrderPerm hqp).symm k = k * q := by rfl

/-- Congruence identity eq. (4.60): `q * σ(n) = n` in `Fin N`. -/
theorem mul_cyclicOrderPerm {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) (n : Fin N) :
    q * cyclicOrderPerm hqp n = n := by
  open scoped Fin.CommRing in
  calc q * (n * p) = n * (q * p) := by ring
    _ = n := by rw [hqp, mul_one]

/-- Constant-step cyclic shift identity eq. (4.61): `σ(n + 1) - σ(n) = p` in `Fin N`. -/
theorem cyclicOrderPerm_succ_sub {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) (n : Fin N) :
    cyclicOrderPerm hqp (n + 1) - cyclicOrderPerm hqp n = p := by
  open scoped Fin.CommRing in
  simp only [cyclicOrderPerm_apply]; ring

/-- **Theorem 4.16 (repaired component evaluation)**:
`circulantMode N q (cyclicOrderPerm hqp n) = (1 / √N) * fourierRoot N n`. -/
theorem circulantMode_cyclicOrderPerm {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1)
    (n : Fin N) :
    circulantMode N q (cyclicOrderPerm hqp n) = (1 / Real.sqrt N : ℂ) * fourierRoot N n := by
  rw [circulantMode_apply, ← fourierRoot_mul, mul_cyclicOrderPerm]

/-- **Theorem 4.16 (exact principal argument in `[0, 2π)`)**:
`argIco (circulantMode N q (cyclicOrderPerm hqp n)) = 2π * n / N`. -/
theorem argIco_circulantMode_cyclicOrderPerm {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1)
    (n : Fin N) :
    argIco (circulantMode N q (cyclicOrderPerm hqp n)) = 2 * Real.pi * (n : ℕ) / N := by
  rw [circulantMode_cyclicOrderPerm, fourierRoot_def,
    show (1 / Real.sqrt N : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℕ) / N) =
      (((1 / Real.sqrt N : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℕ) / N : ℝ) : ℂ) * Complex.I)) by
      push_cast; congr 2; ring]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine argIco_ofReal_mul_exp_mul_I (by positivity) (by positivity) ?_
  have hn : ((n : ℕ) : ℝ) < N := Nat.cast_lt.mpr n.isLt
  rw [div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos]

/-- **Theorem 4.16 (strictly increasing principal arguments)**: `cyclicOrderPerm hqp` sorts the
components of `circulantMode N q` in strictly increasing order of principal argument in `[0, 2π)`.
-/
theorem strictMono_argIco_circulantMode_cyclicOrderPerm {N : ℕ} [NeZero N] {p q : Fin N}
    (hqp : q * p = 1) :
    StrictMono fun n : Fin N ↦ argIco (circulantMode N q (cyclicOrderPerm hqp n)) := by
  intro a b hab
  dsimp only
  rw [argIco_circulantMode_cyclicOrderPerm, argIco_circulantMode_cyclicOrderPerm]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlt : ((a : ℕ) : ℝ) < (b : ℕ) := Nat.cast_lt.mpr hab
  rw [div_lt_div_iff_of_pos_right hNpos]; nlinarith [Real.pi_pos]

/-- Conjugate cyclic order permutation `σ'(n) = -(n * p)` sorting the component phases of the
conjugate leading eigenvector `circulantMode N (-q)` in strictly increasing order. -/
def cyclicOrderPermConj {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) :
    Equiv.Perm (Fin N) where
  toFun := fun n ↦ -(n * p)
  invFun := fun k ↦ -(k * q)
  left_inv := fun n ↦ by
    open scoped Fin.CommRing in
    calc -(-(n * p) * q) = n * (q * p) := by ring
      _ = n := by rw [hqp, mul_one]
  right_inv := fun k ↦ by
    open scoped Fin.CommRing in
    calc -(-(k * q) * p) = k * (q * p) := by ring
      _ = k := by rw [hqp, mul_one]

/-- Definitional unfolding of `cyclicOrderPermConj`. -/
theorem cyclicOrderPermConj_def {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) :
    (cyclicOrderPermConj hqp : Fin N → Fin N) = fun n ↦ -(n * p) := by rfl

@[simp, grind =]
theorem cyclicOrderPermConj_apply {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) (n : Fin N) :
    cyclicOrderPermConj hqp n = -(n * p) := by rfl

/-- Component evaluation of `circulantMode N (-q)` under `cyclicOrderPermConj hqp`. -/
theorem circulantMode_neg_cyclicOrderPermConj {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1)
    (n : Fin N) :
    circulantMode N (-q) (cyclicOrderPermConj hqp n) = (1 / Real.sqrt N : ℂ) * fourierRoot N n := by
  rw [circulantMode_apply, cyclicOrderPermConj_apply, ← fourierRoot_mul]
  have hmul : (-q) * (-(n * p)) = n := by
    open scoped Fin.CommRing in
    calc (-q) * (-(n * p)) = n * (q * p) := by ring
      _ = n := by rw [hqp, mul_one]
  rw [hmul]

/-- `cyclicOrderPermConj hqp` sorts the component phases of `circulantMode N (-q)` in strictly
increasing order in `[0, 2π)`. -/
theorem strictMono_argIco_circulantMode_neg_cyclicOrderPermConj {N : ℕ} [NeZero N] {p q : Fin N}
    (hqp : q * p = 1) :
    StrictMono fun n : Fin N ↦ argIco (circulantMode N (-q) (cyclicOrderPermConj hqp n)) := by
  have heq : ∀ n : Fin N, argIco (circulantMode N (-q) (cyclicOrderPermConj hqp n)) =
      argIco (circulantMode N q (cyclicOrderPerm hqp n)) := fun n ↦ by
    rw [circulantMode_neg_cyclicOrderPermConj, circulantMode_cyclicOrderPerm]
  simp_rw [heq]; exact strictMono_argIco_circulantMode_cyclicOrderPerm hqp

/-- Literal permutation stated in Theorem 4.16 (`arXiv:2409.12102v1`, line 922): 1-indexed
`σ_lit(n) ≡ N - (n - 1)(p - 1) mod N`, which in 0-indexed `Fin N` is `-(n * p) - 1`. -/
def cyclicOrderPermLiteral {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) :
    Equiv.Perm (Fin N) where
  toFun := fun n ↦ -(n * p) - 1
  invFun := fun k ↦ -((k + 1) * q)
  left_inv := fun n ↦ by
    open scoped Fin.CommRing in
    calc -((-(n * p) - 1 + 1) * q) = n * (q * p) := by ring
      _ = n := by rw [hqp, mul_one]
  right_inv := fun k ↦ by
    open scoped Fin.CommRing in
    calc -(-((k + 1) * q) * p) - 1 = (k + 1) * (q * p) - 1 := by ring
      _ = k := by rw [hqp, mul_one, add_sub_cancel_right]

/-- Definitional unfolding of `cyclicOrderPermLiteral`. -/
theorem cyclicOrderPermLiteral_def {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1) :
    (cyclicOrderPermLiteral hqp : Fin N → Fin N) = fun n ↦ -(n * p) - 1 := by rfl

@[simp, grind =]
theorem cyclicOrderPermLiteral_apply {N : ℕ} [NeZero N] {p q : Fin N} (hqp : q * p = 1)
    (n : Fin N) :
    cyclicOrderPermLiteral hqp n = -(n * p) - 1 := by rfl

/-- Counterexample to literal Theorem 4.16 (`arXiv:2409.12102v1`, line 922): at `N = 3`, `p = 1`,
`q = 1`, `cyclicOrderPermLiteral` sends `(0, 1, 2) ↦ (2, 1, 0)`, yielding strictly decreasing
principal arguments `(4π/3, 2π/3, 0)` for `circulantMode 3 1`, and is not a cyclic shift of
`cyclicOrderPerm`. -/
theorem cyclicOrderPermLiteral_counterexample :
    let hqp : (1 : Fin 3) * (1 : Fin 3) = 1 := by decide
    argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp 0)) = 4 * Real.pi / 3 ∧
      argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp 1)) = 2 * Real.pi / 3 ∧
      argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp 2)) = 0 ∧
      StrictAnti (fun n : Fin 3 ↦ argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp n))) ∧
      ¬ StrictMono (fun n : Fin 3 ↦ argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp n))) ∧
      ¬ ∃ d : Fin 3, ∀ n : Fin 3,
          cyclicOrderPermLiteral hqp n = cyclicOrderPerm hqp (n + d) := by
  have hqp : (1 : Fin 3) * (1 : Fin 3) = 1 := by decide
  have h0 : cyclicOrderPermLiteral hqp 0 = 2 := by rw [cyclicOrderPermLiteral_apply]; decide
  have h1 : cyclicOrderPermLiteral hqp 1 = 1 := by rw [cyclicOrderPermLiteral_apply]; decide
  have h2 : cyclicOrderPermLiteral hqp 2 = 0 := by rw [cyclicOrderPermLiteral_apply]; decide
  have harg : ∀ k : Fin 3, argIco (circulantMode 3 1 k) = 2 * Real.pi * (k : ℕ) / 3 := fun k ↦ by
    have hk : k = cyclicOrderPerm hqp k := by simp [cyclicOrderPerm_apply]
    conv_lhs => rw [hk]
    exact argIco_circulantMode_cyclicOrderPerm hqp k
  have ha0 : argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp 0)) = 4 * Real.pi / 3 := by
    rw [h0, harg]; norm_num; ring
  have ha1 : argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp 1)) = 2 * Real.pi / 3 := by
    rw [h1, harg]; norm_num
  have ha2 : argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp 2)) = 0 := by
    rw [h2, harg]; norm_num
  have hanti : StrictAnti
      (fun n : Fin 3 ↦ argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp n))) := by
    intro a b hab; dsimp only
    fin_cases a <;> fin_cases b <;> simp_all <;> linarith [Real.pi_pos]
  have hnotmono : ¬ StrictMono
      (fun n : Fin 3 ↦ argIco (circulantMode 3 1 (cyclicOrderPermLiteral hqp n))) := by
    intro hm; have hlt := hm (show (0 : Fin 3) < 1 by decide); dsimp only at hlt
    rw [ha0, ha1] at hlt; linarith [Real.pi_pos]
  have hnotshift : ¬ ∃ d : Fin 3, ∀ n : Fin 3,
      cyclicOrderPermLiteral hqp n = cyclicOrderPerm hqp (n + d) := by
    rintro ⟨d, hd⟩
    fin_cases d
    · have := hd 0; rw [cyclicOrderPermLiteral_apply, cyclicOrderPerm_apply] at this
      exact absurd this (by decide)
    · have := hd 0; rw [cyclicOrderPermLiteral_apply, cyclicOrderPerm_apply] at this
      exact absurd this (by decide)
    · have := hd 1; rw [cyclicOrderPermLiteral_apply, cyclicOrderPerm_apply] at this
      exact absurd this (by decide)
  exact ⟨ha0, ha1, ha2, hanti, hnotmono, hnotshift⟩

end CyclicOrder

end Papers.arxiv_2409_12102
