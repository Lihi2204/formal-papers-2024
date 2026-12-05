module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenghua Tong, Yongyong Cai, "Positivity
   preserving and mass conservative projection method for the Poisson-Nernst-Planck equation",
   arXiv:2403.04291, https://arxiv.org/abs/2403.04291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04291.Grid
public import Papers.arxiv_2403_04291.Continuous
public import Papers.arxiv_2403_04291.Projection
public import Papers.arxiv_2403_04291.SchemeL2
public import Papers.arxiv_2403_04291.SchemeH1
public import Papers.arxiv_2403_04291.ErrorL2
public import Papers.arxiv_2403_04291.ErrorH1

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity and Active-Constraint Witnesses for the PNP System and Projection Schemes

Constructive non-vacuity witnesses for the continuous 2D periodic Poisson–Nernst–Planck (PNP)
system, the CNFDP and CNFDP2 convergence theorems (`theorem_main_l2_convergence`,
`remark_l2_additional_estimates`, `theorem_main_h1_convergence`), the discrete $L^2$ and $H^1$
positivity-preserving mass-conservative projections (`l2Proj`, `h1Proj`), and the discrete
CNFDP/CNFDP2 solution sequences (`cnfdpSeq`, `cnfdp2Seq`), verified under standard Lean axioms.

## Main declarations

* `witnessDensity`, `witnessPotential`: non-constant, time-varying smooth periodic exact PNP
  solution $p(t, x, y) = n(t, x, y) = 2 + e^{-4\pi^2 t}\cos(2\pi x)$, $\phi \equiv 0$ on
  $[0, 1]^2 \times [0, 1]$.
* `witnessDensity_pos`, `witnessDensity_nonconstant`, `witnessDensity_smooth`,
  `witnessPotential_smooth`, `witnessDensity_initial_mass`, `witness_isPeriodicPNPSolution`.
* `witness_satisfies_theorem_main_l2_convergence`,
  `witness_satisfies_remark_l2_additional_estimates`,
  `witness_satisfies_theorem_main_h1_convergence`.
* `vNeg`, `vNeg_mass`, `l2Proj_vNeg_ne`, `l2ProjMultiplier_vNeg_eq`,
  `l2ProjMultiplier_vNeg_pos`, `h1Proj_vNeg_ne`, `h1ProjMultiplier_vNeg_pos`: active-constraint
  projection witnesses with strictly positive mass Lagrange multipliers.
* `witnessInitGrid_nonconstant`, `witnessInitGrid_mass`, `witness_existsUnique_cnfdp_solution`,
  `witness_existsUnique_cnfdp2_solution`: discrete scheme instantiations on non-constant positive
  initial grid data.

## Source correspondence

Non-vacuity and active-constraint instantiations of the definitions and theorems formalized from
`arXiv:2403.04291` (`PNP_mp_arxiv.tex`): Sections 1, 2.2, 3, and 4.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2403_04291

/-! ### 1. Non-Constant Time-Varying Smooth Periodic Exact PNP Solution -/

section ContinuousWitness

/-- Non-constant, time-varying smooth 1-periodic positive density
$p(t, x, y) = 2 + e^{-4\pi^2 t} \cos(2\pi x)$ solving the heat equation $\partial_t p = \Delta p$.
-/
noncomputable def witnessDensity (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  2 + Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * q.1)

/-- Zero electric potential $\phi(t, x, y) = 0$ paired with equal ion densities $p = n$. -/
def witnessPotential (_t : ℝ) (_q : ℝ × ℝ) : ℝ := 0

theorem witnessDensity_def :
    witnessDensity =
      fun t q ↦ 2 + Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * q.1) := by rfl

@[simp] theorem witnessDensity_apply (t : ℝ) (q : ℝ × ℝ) :
    witnessDensity t q = 2 + Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * q.1) := by
  rfl

theorem witnessPotential_def : witnessPotential = fun _ _ ↦ (0 : ℝ) := by rfl

@[simp] theorem witnessPotential_apply (t : ℝ) (q : ℝ × ℝ) : witnessPotential t q = 0 := by rfl

/-- The witness density is strictly positive (in fact $\ge 1$) for all $t \ge 0$ and
$q \in \mathbb{R}^2$. -/
theorem witnessDensity_pos (t : ℝ) (ht : 0 ≤ t) (q : ℝ × ℝ) : 0 < witnessDensity t q := by
  rw [witnessDensity_apply]
  have hexp_pos : 0 < Real.exp (-(4 * Real.pi ^ 2) * t) := Real.exp_pos _
  have hexp_le : Real.exp (-(4 * Real.pi ^ 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg Real.pi])
  have hcos : -1 ≤ Real.cos (2 * Real.pi * q.1) := Real.neg_one_le_cos _
  nlinarith [mul_le_mul_of_nonneg_left hcos hexp_pos.le]

/-- The witness density is genuinely non-constant in both space and time. -/
theorem witnessDensity_nonconstant :
    witnessDensity 0 (0, 0) ≠ witnessDensity 0 (1 / 2, 0) ∧
      witnessDensity 0 (0, 0) ≠ witnessDensity 1 (0, 0) := by
  constructor
  · simp only [witnessDensity_apply, mul_zero, Real.exp_zero, one_mul, Real.cos_zero]
    have hcos : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    rw [hcos]; norm_num
  · simp only [witnessDensity_apply, mul_zero, Real.exp_zero, Real.cos_zero, mul_one]
    have hlt : Real.exp (-(4 * Real.pi ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith

/-- Regularity $p \in C^3([0, 1]; C^5_p([0, 1]^2))$ for `witnessDensity`. -/
theorem witnessDensity_smooth : IsPeriodicTimeSpaceSmooth 1 1 3 5 witnessDensity := by
  have hf : ContDiffOn ℝ 3 (fun t : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2) * t)) (Set.Icc 0 1) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hg : ContDiff ℝ 5 (fun q : ℝ × ℝ ↦ Real.cos (2 * Real.pi * q.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hper : IsBiPeriodic 1 (fun q : ℝ × ℝ ↦ Real.cos (2 * Real.pi * q.1)) :=
    ⟨fun q ↦ by
      dsimp only
      rw [show 2 * Real.pi * (q.1 + 1) = 2 * Real.pi * q.1 + 2 * Real.pi by ring,
        Real.cos_add_two_pi],
     fun _ ↦ rfl⟩
  simpa only [witnessDensity_def] using
    isPeriodicTimeSpaceSmooth_const_add_mul (L := 1) (T := 1) (kt := 3) (ks := 5) 2 zero_lt_one
      hf hg hper

/-- Regularity $\phi \in C^3([0, 1]; C^5_p([0, 1]^2))$ for `witnessPotential`. -/
theorem witnessPotential_smooth : IsPeriodicTimeSpaceSmooth 1 1 3 5 witnessPotential := by
  have h := isPeriodicTimeSpaceSmooth_const_add_mul (L := 1) (T := 1) (kt := 3) (ks := 5) 0
    zero_lt_one (f := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ (0 : ℝ)) contDiffOn_const contDiff_const
    (isBiPeriodic_const 1 0)
  simpa only [witnessPotential_def, mul_zero, add_zero] using h

/-- Exact initial mass $\int_{[0, 1]^2} p(0, x, y)\,dx\,dy = 2$ for `witnessDensity`. -/
theorem witnessDensity_initial_mass : squareIntegral 0 0 1 (witnessDensity 0) = 2 := by
  have hcos_int : ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) = 0 := by
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h1
      simpa [mul_div_cancel_right₀ _ hpi] using h2.div_const (2 * Real.pi)
    have hcont : Continuous (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp [Real.sin_two_pi]
  have hadd : squareIntegral 0 0 1 (witnessDensity 0) =
      squareIntegral 0 0 1 (fun _ ↦ (2 : ℝ)) +
        squareIntegral 0 0 1 (fun q ↦ Real.cos (2 * Real.pi * q.1)) := by
    have heq : witnessDensity 0 = fun q ↦ (2 : ℝ) + Real.cos (2 * Real.pi * q.1) := by
      ext q; simp [witnessDensity_apply]
    rw [heq]
    exact squareIntegral_add 0 0 1 continuous_const
      (Real.continuous_cos.comp (continuous_const.mul continuous_fst))
  rw [hadd, squareIntegral_const, squareIntegral_def]
  simp [hcos_int]

private lemma partialT_witnessDensity {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (q : ℝ × ℝ) :
    partialT 1 1 witnessDensity t q =
      -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * q.1) := by
  rw [partialT_one]
  have hlin : HasDerivAt (fun s : ℝ ↦ -(4 * Real.pi ^ 2) * s) (-(4 * Real.pi ^ 2)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2))
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2) * s))
      (Real.exp (-(4 * Real.pi ^ 2) * t) * -(4 * Real.pi ^ 2)) t :=
    (Real.hasDerivAt_exp _).comp t hlin
  have hfull : HasDerivAt (fun s : ℝ ↦ witnessDensity s q)
      (-(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) *
        Real.cos (2 * Real.pi * q.1)) t := by
    have hadd := (hexp.mul_const (Real.cos (2 * Real.pi * q.1))).const_add (2 : ℝ)
    have hval : Real.exp (-(4 * Real.pi ^ 2) * t) * -(4 * Real.pi ^ 2) *
        Real.cos (2 * Real.pi * q.1) =
        -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) *
          Real.cos (2 * Real.pi * q.1) := by ring
    rw [hval] at hadd
    exact hadd
  exact hfull.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma partialX_one_witnessDensity (t : ℝ) (q : ℝ × ℝ) :
    partialX 1 (witnessDensity t) q =
      -(2 * Real.pi) * Real.exp (-(4 * Real.pi ^ 2) * t) * Real.sin (2 * Real.pi * q.1) := by
  rw [partialX_one]
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) q.1 := by
    simpa using (hasDerivAt_id q.1).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * x))
      (-Real.sin (2 * Real.pi * q.1) * (2 * Real.pi)) q.1 :=
    (Real.hasDerivAt_cos _).comp q.1 hlin
  have hfull : HasDerivAt (fun x : ℝ ↦ witnessDensity t (x, q.2))
      (-(2 * Real.pi) * Real.exp (-(4 * Real.pi ^ 2) * t) *
        Real.sin (2 * Real.pi * q.1)) q.1 := by
    have hadd := (hcos.const_mul (Real.exp (-(4 * Real.pi ^ 2) * t))).const_add (2 : ℝ)
    have hval : Real.exp (-(4 * Real.pi ^ 2) * t) * (-Real.sin (2 * Real.pi * q.1) *
        (2 * Real.pi)) =
        -(2 * Real.pi) * Real.exp (-(4 * Real.pi ^ 2) * t) *
          Real.sin (2 * Real.pi * q.1) := by ring
    rw [hval] at hadd
    exact hadd
  exact hfull.deriv

private lemma laplacian2D_witnessDensity (t : ℝ) (q : ℝ × ℝ) :
    laplacian2D (witnessDensity t) q =
      -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * q.1) := by
  rw [laplacian2D_def, partialX_succ, partialX_one, partialY_succ, partialY_one]
  have hy1 : (fun y : ℝ ↦ partialY 1 (witnessDensity t) (q.1, y)) = fun _ ↦ (0 : ℝ) := by
    ext y; rw [partialY_one]
    exact (hasDerivAt_const y (witnessDensity t (q.1, y))).deriv
  have hy2 : deriv (fun y : ℝ ↦ partialY 1 (witnessDensity t) (q.1, y)) q.2 = 0 := by
    rw [hy1, deriv_const]
  have hx1 : (fun x : ℝ ↦ partialX 1 (witnessDensity t) (x, q.2)) = fun x ↦
      -(2 * Real.pi) * Real.exp (-(4 * Real.pi ^ 2) * t) * Real.sin (2 * Real.pi * x) := by
    ext x; exact partialX_one_witnessDensity t (x, q.2)
  have hx2 : deriv (fun x : ℝ ↦ partialX 1 (witnessDensity t) (x, q.2)) q.1 =
      -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * q.1) := by
    rw [hx1]
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) q.1 := by
      simpa using (hasDerivAt_id q.1).const_mul (2 * Real.pi)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x))
        (Real.cos (2 * Real.pi * q.1) * (2 * Real.pi)) q.1 :=
      (Real.hasDerivAt_sin _).comp q.1 hlin
    have hmul := hsin.const_mul (-(2 * Real.pi) * Real.exp (-(4 * Real.pi ^ 2) * t))
    have hval : -(2 * Real.pi) * Real.exp (-(4 * Real.pi ^ 2) * t) *
        (Real.cos (2 * Real.pi * q.1) * (2 * Real.pi)) =
        -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) *
          Real.cos (2 * Real.pi * q.1) := by ring
    rw [hval] at hmul
    exact hmul.deriv
  rw [hx2, hy2, add_zero]

private lemma partialX_one_witnessPotential (t : ℝ) (q : ℝ × ℝ) :
    partialX 1 (witnessPotential t) q = 0 := by
  rw [partialX_one]; exact (hasDerivAt_const q.1 (0 : ℝ)).deriv

private lemma partialY_one_witnessPotential (t : ℝ) (q : ℝ × ℝ) :
    partialY 1 (witnessPotential t) q = 0 := by
  rw [partialY_one]; exact (hasDerivAt_const q.2 (0 : ℝ)).deriv

private lemma laplacian2D_witnessPotential (t : ℝ) (q : ℝ × ℝ) :
    laplacian2D (witnessPotential t) q = 0 := by
  rw [laplacian2D_def, partialX_succ, partialX_one, partialY_succ, partialY_one]
  simp only [partialX_one_witnessPotential, partialY_one_witnessPotential, deriv_const, add_zero]

private lemma divGrad2D_witnessPotential (w : ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    divGrad2D w (witnessPotential t) q = 0 := by
  rw [divGrad2D_def]
  simp only [partialX_one_witnessPotential, partialY_one_witnessPotential, mul_zero, deriv_const,
    add_zero]

/-- `(witnessDensity, witnessDensity, witnessPotential)` is an exact periodic PNP solution on
$[0, 1]^2 \times [0, 1]$. -/
theorem witness_isPeriodicPNPSolution :
    IsPeriodicPNPSolution 0 0 1 1 witnessDensity witnessDensity witnessPotential := by
  refine ⟨fun t ht q ↦ ⟨(witnessDensity_pos t ht.1 q).le, (witnessDensity_pos t ht.1 q).le⟩,
    ⟨by rw [witnessDensity_initial_mass]; norm_num, rfl⟩,
    fun t _ ↦ by simpa only [witnessPotential_def] using squareIntegral_zero 0 0 1,
    fun t ht q ↦ ?_⟩
  rw [partialT_witnessDensity ht q, laplacian2D_witnessDensity t q,
    laplacian2D_witnessPotential t q, divGrad2D_witnessPotential (witnessDensity t) t q]
  refine ⟨by ring, by ring, by ring⟩

/-- Non-vacuity instantiation of Theorem 3.1 (`theorem_main_l2_convergence`) on the non-constant
time-varying smooth periodic PNP solution `(witnessDensity, witnessDensity, witnessPotential)`. -/
theorem witness_satisfies_theorem_main_l2_convergence :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize 1 N < h₀ → τ ≤ 1 * meshSize 1 N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ 1 →
        let seq := cnfdpSeq 1 N τ (interpGrid 0 0 1 N (witnessDensity 0))
          (interpGrid 0 0 1 N (witnessDensity 0))
        l2Norm 1 N (interpGrid 0 0 1 N (witnessDensity ((k : ℝ) * τ)) - (seq k).p) +
          l2Norm 1 N (interpGrid 0 0 1 N (witnessDensity ((k : ℝ) * τ)) - (seq k).n) +
          gradL2Norm 1 N (interpGrid 0 0 1 N (witnessPotential ((k : ℝ) * τ)) - (seq k).phi) ≤
          C * (τ ^ 2 + (meshSize 1 N) ^ 2) :=
  theorem_main_l2_convergence zero_lt_one zero_lt_one zero_lt_one witness_isPeriodicPNPSolution
    (witnessDensity_smooth.mono le_rfl (by omega))
    (witnessDensity_smooth.mono le_rfl (by omega))
    (witnessPotential_smooth.mono le_rfl (by omega))

/-- Non-vacuity instantiation of Remark 3.5 (`remark_l2_additional_estimates`) on the non-constant
time-varying smooth periodic PNP solution `(witnessDensity, witnessDensity, witnessPotential)`. -/
theorem witness_satisfies_remark_l2_additional_estimates :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize 1 N < h₀ → τ ≤ 1 * meshSize 1 N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ 1 →
        let seq := cnfdpSeq 1 N τ (interpGrid 0 0 1 N (witnessDensity 0))
          (interpGrid 0 0 1 N (witnessDensity 0))
        l2Norm 1 N (laplacianH 1 N
            (interpGrid 0 0 1 N (witnessPotential ((k : ℝ) * τ)) - (seq k).phi)) ≤
            C * (τ ^ 2 + (meshSize 1 N) ^ 2) ∧
        lInfNorm N (interpGrid 0 0 1 N (witnessPotential ((k : ℝ) * τ)) - (seq k).phi) ≤
            C * (τ ^ 2 + (meshSize 1 N) ^ 2) ∧
        l2Norm 1 N (interpGrid 0 0 1 N (witnessDensity ((k : ℝ) * τ)) - (seq k).pTilde) +
            l2Norm 1 N (interpGrid 0 0 1 N (witnessDensity ((k : ℝ) * τ)) - (seq k).nTilde) ≤
            C * (τ ^ 2 + (meshSize 1 N) ^ 2) :=
  remark_l2_additional_estimates zero_lt_one zero_lt_one zero_lt_one witness_isPeriodicPNPSolution
    (witnessDensity_smooth.mono le_rfl (by omega))
    (witnessDensity_smooth.mono le_rfl (by omega))
    (witnessPotential_smooth.mono le_rfl (by omega))

/-- Non-vacuity instantiation of Theorem 4.4 (`theorem_main_h1_convergence`) on the non-constant
time-varying smooth periodic PNP solution `(witnessDensity, witnessDensity, witnessPotential)`. -/
theorem witness_satisfies_theorem_main_h1_convergence :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize 1 N < h₀ → τ ≤ 1 * meshSize 1 N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ 1 →
        let seq := cnfdp2Seq 1 N τ (interpGrid 0 0 1 N (witnessDensity 0))
          (interpGrid 0 0 1 N (witnessDensity 0))
        h1Norm 1 N (interpGrid 0 0 1 N (witnessDensity ((k : ℝ) * τ)) - (seq k).p) +
          h1Norm 1 N (interpGrid 0 0 1 N (witnessDensity ((k : ℝ) * τ)) - (seq k).n) +
          gradH1Norm 1 N (interpGrid 0 0 1 N (witnessPotential ((k : ℝ) * τ)) - (seq k).phi) ≤
          C * (τ ^ 2 + (meshSize 1 N) ^ 2) :=
  theorem_main_h1_convergence zero_lt_one zero_lt_one zero_lt_one witness_isPeriodicPNPSolution
    witnessDensity_smooth witnessDensity_smooth witnessPotential_smooth

end ContinuousWitness

/-! ### 2. Active-Constraint Discrete Projection and Scheme Witnesses -/

section DiscreteWitness

/-- Discrete $2 \times 2$ periodic grid function with total mass $1$ and a negative entry at
$(0, 0)$: `vNeg (0, 0) = -1` and `vNeg p = 5 / 3` for `p ≠ (0, 0)`. -/
noncomputable def vNeg : GridFun 2 := fun p ↦ if p = (0, 0) then -1 else 5 / 3

theorem vNeg_def : vNeg = fun p : ZMod 2 × ZMod 2 ↦ if p = (0, 0) then -1 else 5 / 3 := by rfl

@[simp] theorem vNeg_apply (p : ZMod 2 × ZMod 2) :
    vNeg p = if p = (0, 0) then -1 else 5 / 3 := by rfl

private lemma sum_zmod2_prod (f : ZMod 2 × ZMod 2 → ℝ) :
    ∑ p : ZMod 2 × ZMod 2, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  change (∑ j : Fin 2, ∑ i : Fin 2, f (j, i)) = _
  simp only [Fin.sum_univ_two]
  have h0 : (0 : Fin 2) = (0 : ZMod 2) := rfl
  have h1 : (1 : Fin 2) = (1 : ZMod 2) := rfl
  rw [h0, h1]
  ring

/-- The active-constraint witness grid function `vNeg` has exact discrete mass $1$ on
$[0, 1]^2$ with $N = 2$. -/
theorem vNeg_mass : l2Inner 1 2 vNeg (constOne 2) = 1 := by
  rw [l2Inner_def, dotProduct, meshSize_def]
  simp only [constOne_apply, mul_one]
  rw [sum_zmod2_prod]
  simp only [vNeg_apply]
  have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
  have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) := by decide
  have h11 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
  simp only [↓reduceIte, h01, h10, h11]
  norm_num

/-- The discrete $L^2$ projection strictly modifies `vNeg` (active positivity constraint). -/
theorem l2Proj_vNeg_ne : l2Proj 1 2 1 vNeg ≠ vNeg := by
  intro heq
  have h0 := congrFun heq (0, 0)
  have hnn := l2Proj_nonneg 1 2 1 vNeg (0, 0)
  rw [h0, vNeg_apply] at hnn
  norm_num at hnn

/-- Exact value of the $L^2$ projection mass multiplier for `vNeg`: $\xi = 1 / 3$. -/
theorem l2ProjMultiplier_vNeg_eq : l2ProjMultiplier 1 2 1 vNeg = 1 / 3 := by
  have hroot : waterFillMass 1 2 1 vNeg (1 / 3) = 0 := by
    rw [waterFillMass_def, l2Inner_def, dotProduct, meshSize_def]
    simp only [constOne_apply, mul_one]
    rw [sum_zmod2_prod]
    simp only [vNeg_apply]
    have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) := by decide
    have h11 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
    simp only [↓reduceIte, h01, h10, h11]
    norm_num
  exact (existsUnique_waterFillMass_eq_zero (L := 1) (N := 2) (M₀ := 1)
    zero_lt_one zero_lt_one vNeg).unique
    (l2ProjMultiplier_spec zero_lt_one zero_lt_one vNeg) hroot

/-- The discrete $L^2$ projection produces a strictly positive mass multiplier $\xi > 0$ on
`vNeg`. -/
theorem l2ProjMultiplier_vNeg_pos : 0 < l2ProjMultiplier 1 2 1 vNeg := by
  rw [l2ProjMultiplier_vNeg_eq]; norm_num

/-- The discrete $H^1$ projection strictly modifies `vNeg` (active positivity constraint). -/
theorem h1Proj_vNeg_ne : h1Proj 1 2 1 vNeg ≠ vNeg := by
  intro heq
  have h0 := congrFun heq (0, 0)
  have hnn := h1Proj_nonneg (L := 1) (N := 2) (M₀ := 1) zero_lt_one zero_lt_one vNeg (0, 0)
  rw [h0, vNeg_apply] at hnn
  norm_num at hnn

/-- The discrete $H^1$ projection produces a strictly positive mass multiplier $\xi > 0$ on
`vNeg`. -/
theorem h1ProjMultiplier_vNeg_pos : 0 < h1ProjMultiplier 1 2 1 vNeg := by
  have hnn : 0 ≤ h1ProjMultiplier 1 2 1 vNeg :=
    h1ProjMultiplier_nonneg_of_mass zero_lt_one zero_lt_one vNeg_mass
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    have hxi0 : h1ProjMultiplier 1 2 1 vNeg = 0 := hzero.symm
    have hlam_mass : l2Inner 1 2 (h1ProjDual 1 2 1 vNeg) (constOne 2) = 0 := by
      have hm := h1ProjMultiplier_eq_of_mass zero_lt_one zero_lt_one vNeg_mass
      rw [hxi0, one_pow, div_one] at hm
      exact hm.symm
    have hlam_sum : ∑ p : ZMod 2 × ZMod 2, h1ProjDual 1 2 1 vNeg p = 0 := by
      rw [l2Inner_def, dotProduct] at hlam_mass
      simp only [constOne_apply, mul_one] at hlam_mass
      have hh : (meshSize 1 2) ^ 2 ≠ 0 := pow_ne_zero 2 (meshSize_ne_zero zero_lt_one)
      exact (mul_eq_zero.mp hlam_mass).resolve_left hh
    have hlam_zero : h1ProjDual 1 2 1 vNeg = 0 := by
      ext p
      have hnonneg : ∀ q ∈ (Finset.univ : Finset (ZMod 2 × ZMod 2)),
          0 ≤ h1ProjDual 1 2 1 vNeg q := fun q _ ↦
        h1ProjDual_nonneg zero_lt_one zero_lt_one vNeg q
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hlam_sum p (Finset.mem_univ p)
    have hkkt := h1Proj_kkt_eq (L := 1) (N := 2) (M₀ := 1) zero_lt_one zero_lt_one vNeg
    rw [hlam_zero, hxi0, add_zero, zero_smul, sub_zero] at hkkt
    set u := h1Proj 1 2 1 vNeg
    have hdiff_op : (u - vNeg) - laplacianH 1 2 (u - vNeg) = 0 := by
      rw [laplacianH_sub]
      ext p
      have hp := congrFun hkkt p
      simp only [Pi.sub_apply, Pi.zero_apply] at hp ⊢
      linarith
    have hnorm0 : h1Norm 1 2 (u - vNeg) ^ 2 = 0 := by
      rw [h1Norm_sq, h1Inner_eq_l2Inner_sub_laplacianH, hdiff_op, l2Inner_zero_left]
    have hu_eq : u = vNeg :=
      sub_eq_zero.mp ((h1Norm_eq_zero_iff zero_lt_one (u - vNeg)).mp (sq_eq_zero_iff.mp hnorm0))
    exact h1Proj_vNeg_ne hu_eq

/-- The $2 \times 2$ nodal interpolation of `witnessDensity 0` is non-constant on the grid. -/
theorem witnessInitGrid_nonconstant :
    interpGrid 0 0 1 2 (witnessDensity 0) (0, 0) ≠
      interpGrid 0 0 1 2 (witnessDensity 0) (0, 1) := by
  simp only [interpGrid_apply, witnessDensity_apply, gridPoint_fst, meshSize_def, zero_add,
    mul_zero, Real.exp_zero, one_mul, Nat.cast_ofNat]
  have hv0 : ((0 : ZMod 2).val : ℝ) = 0 := by simp
  have hv1 : ((1 : ZMod 2).val : ℝ) = 1 := by
    have : (1 : ZMod 2).val = 1 := rfl
    rw [this, Nat.cast_one]
  rw [hv0, hv1]
  have hcos : Real.cos (2 * Real.pi * (1 * (1 / (2 : ℝ)))) = -1 := by
    rw [show 2 * Real.pi * (1 * (1 / (2 : ℝ))) = Real.pi by ring, Real.cos_pi]
  rw [zero_mul, mul_zero, Real.cos_zero, hcos]
  norm_num

/-- Exact discrete mass of the non-constant $2 \times 2$ initial grid data
`interpGrid 0 0 1 2 (witnessDensity 0)`. -/
theorem witnessInitGrid_mass :
    l2Inner 1 2 (interpGrid 0 0 1 2 (witnessDensity 0)) (constOne 2) = 2 := by
  rw [l2Inner_def, dotProduct, meshSize_def]
  simp only [constOne_apply, mul_one]
  rw [sum_zmod2_prod]
  simp only [interpGrid_apply, witnessDensity_apply, gridPoint_fst, meshSize_def, zero_add,
    mul_zero, Real.exp_zero, one_mul, Nat.cast_ofNat]
  have hv0 : ((0 : ZMod 2).val : ℝ) = 0 := by simp
  have hv1 : ((1 : ZMod 2).val : ℝ) = 1 := by
    have : (1 : ZMod 2).val = 1 := rfl
    rw [this, Nat.cast_one]
  rw [hv0, hv1]
  have hcos : Real.cos (2 * Real.pi * (1 * (1 / (2 : ℝ)))) = -1 := by
    rw [show 2 * Real.pi * (1 * (1 / (2 : ℝ))) = Real.pi by ring, Real.cos_pi]
  rw [zero_mul, mul_zero, Real.cos_zero, hcos]
  norm_num

/-- Instantiation of `existsUnique_cnfdp_solution` on non-constant strictly positive initial
grid data (`N = 2`, `L = 1`, `τ = 1 / 4`, `p0 = interpGrid 0 0 1 2 (witnessDensity 0)`). -/
theorem witness_existsUnique_cnfdp_solution :
    ∃! seq : ℕ → CNFDPIterate 2,
      IsCNFDPSolution 1 2 (1 / 4)
        (interpGrid 0 0 1 2 (witnessDensity 0))
        (interpGrid 0 0 1 2 (witnessDensity 0)) seq := by
  have hp0 : 0 < l2Inner 1 2 (interpGrid 0 0 1 2 (witnessDensity 0)) (constOne 2) := by
    rw [witnessInitGrid_mass]; norm_num
  exact existsUnique_cnfdp_solution zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hp0 hp0

/-- Instantiation of `existsUnique_cnfdp2_solution` on non-constant strictly positive initial
grid data (`N = 2`, `L = 1`, `τ = 1 / 4`, `p0 = interpGrid 0 0 1 2 (witnessDensity 0)`). -/
theorem witness_existsUnique_cnfdp2_solution :
    ∃! seq : ℕ → CNFDP2Iterate 2,
      IsCNFDP2Solution 1 2 (1 / 4)
        (interpGrid 0 0 1 2 (witnessDensity 0))
        (interpGrid 0 0 1 2 (witnessDensity 0)) seq := by
  have hp0 : 0 < l2Inner 1 2 (interpGrid 0 0 1 2 (witnessDensity 0)) (constOne 2) := by
    rw [witnessInitGrid_mass]; norm_num
  exact existsUnique_cnfdp2_solution zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hp0 hp0

end DiscreteWitness

end Papers.arxiv_2403_04291
