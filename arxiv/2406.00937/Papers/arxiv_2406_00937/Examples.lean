module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Stochastic
   Variance-Reduced Forward-Reflected-Backward Splitting Methods for Nonmonotone Generalized
   Equations", arXiv:2406.00937, https://arxiv.org/abs/2406.00937. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00937.Defs
public import Papers.arxiv_2406_00937.Estimators
public import Papers.arxiv_2406_00937.VFRConvergence
public import Papers.arxiv_2406_00937.VFRBSConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Examples, Errata Counterexamples, and Non-Vacuity Witnesses

This module formalizes Appendix A.2 of Quoc Tran-Dinh (ICML 2025, `arXiv:2406.00937`) together
with concrete counterexamples for every recorded erratum and joint non-vacuity witnesses for the
main convergence theorems (`theorem_3_1_vfr_convergence` and `theorem_4_1_vfrbs_convergence`):

1. **Appendix A.2 (nonmonotone linear example and repair)**:
   `printedAppA2G`, `repairedAppA2G`, `appA2T`, disproof that the printed symmetric matrix is
   positive semidefinite or yields a co-hypomonotone sum (`appendixA2_printed_G_not_psd`,
   `appendixA2_printed_not_cohypomonotone`), and full verification of the skew-symmetric repair
   (`appendixA2_repaired_skew_inner_zero`, `appendixA2_repaired_norm_sub`,
   `appendixA2_repaired_nonmonotone`, `appendixA2_repaired_cohypomonotone`).
2. **Errata counterexamples**:
   - `counterexample_cor_3_3_eta_and_const`: concrete SAGA parameters `n = 1000, b = 100, γ = 3/4`
     disproving the printed stepsize lower-bound constant `0.1494` and residual constant `489`.
   - `counterexample_thm_4_1_theta2_extra_R0Sq`: deterministic VFRBS instance on `ℝ` satisfying
     all Theorem 4.1 hypotheses where the printed `Θ̂₂` with extra `R̂₀²` fails at `K = 1`.
   - `counterexample_lemma_B2_saga_coupled`: coupled-batch SAGA process on `ℕ → Fin 12` with
     `n = 12, b = 11, γ = 3/4`, conditionally uniform mini-batches at every step, and standard
     SAGA table updates violating the decoupled Lemma B.2 recurrence at `k = 3`.
   - `counterexample_floor_cube_complexity`: `n = 2, b = 1, p = 2^(-1/3)` showing `b = ⌊n^(2/3)⌋`
     breaks the exact `b = n^(2/3)` complexity identities.
3. **Joint non-vacuity witnesses**:
   - `exists_nontrivial_vfr_theorem_3_1_witness`: genuinely nonmonotone (`κ > 0`), genuinely
     stochastic (`Stilde 1 false ≠ Stilde 1 true`, `Δ 1 > 0`), heterogeneous (`G 0 ≠ G 1`)
     two-component planar witness satisfying all hypotheses of `theorem_3_1_vfr_convergence`.
   - `exists_nontrivial_vfrbs_theorem_4_1_witness`: genuinely nonmonotone (`κ > 0`), genuinely
     stochastic, heterogeneous planar witness with nontrivial maximally monotone `T` (`v 0 ≠ 0`)
     satisfying all hypotheses of `theorem_4_1_vfrbs_convergence`.

All proofs use standard Lean axioms only and live inside `namespace Papers.arxiv_2406_00937`.
-/

public section

namespace Papers.arxiv_2406_00937

open Finset MeasureTheory MonotoneOperator ProbabilityTheory Set
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### Section 1: Appendix A.2 Nonmonotone Example and Repair -/

section AppendixA2

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

private lemma inner_euclid2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- The printed symmetric matrix operator $x \mapsto (x_1, x_0)$ from Appendix A.2. -/
def printedAppA2G (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 0]

/-- Definitional expansion of `printedAppA2G`. -/
theorem printedAppA2G_def :
    printedAppA2G = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 1, x 0] := by rfl

/-- First coordinate of `printedAppA2G`. -/
@[simp]
theorem printedAppA2G_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    printedAppA2G x 0 = x 1 := by rfl

/-- Second coordinate of `printedAppA2G`. -/
@[simp]
theorem printedAppA2G_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    printedAppA2G x 1 = x 0 := by rfl

/-- The repaired skew-symmetric matrix operator $x \mapsto (x_1, -x_0)$ for Appendix A.2. -/
def repairedAppA2G (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -x 0]

/-- Definitional expansion of `repairedAppA2G`. -/
theorem repairedAppA2G_def :
    repairedAppA2G = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 1, -x 0] := by rfl

/-- First coordinate of `repairedAppA2G`. -/
@[simp]
theorem repairedAppA2G_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    repairedAppA2G x 0 = x 1 := by rfl

/-- Second coordinate of `repairedAppA2G`. -/
@[simp]
theorem repairedAppA2G_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    repairedAppA2G x 1 = -x 0 := by rfl

/-- The negative-semidefinite operator $T_\varepsilon(x) = (-\varepsilon x_0, 0)$ from
Appendix A.2. -/
def appA2T (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-ε * x 0, 0]

/-- Definitional expansion of `appA2T`. -/
theorem appA2T_def (ε : ℝ) :
    appA2T ε = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-ε * x 0, 0] := by rfl

/-- First coordinate of `appA2T`. -/
@[simp]
theorem appA2T_apply_zero (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    appA2T ε x 0 = -ε * x 0 := by rfl

/-- Second coordinate of `appA2T`. -/
@[simp]
theorem appA2T_apply_one (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    appA2T ε x 1 = 0 := by rfl

/-- Erratum witness for Appendix A.2: the printed symmetric matrix
$\begin{bmatrix}0 & 1 \\ 1 & 0\end{bmatrix}$ is indefinite, not positive semidefinite. -/
theorem appendixA2_printed_G_not_psd :
    ∃ x : EuclideanSpace ℝ (Fin 2), ⟪printedAppA2G x, x⟫_ℝ < 0 := by
  refine ⟨WithLp.toLp 2 ![1, -1], ?_⟩
  rw [inner_euclid2]
  simp only [printedAppA2G_apply_zero, printedAppA2G_apply_one]
  change (-1 : ℝ) * 1 + 1 * (-1) < 0
  norm_num

/-- Erratum witness for Appendix A.2: for any $\varepsilon > 0$ with
$\varepsilon^2 < 1/2$, the printed sum `printedAppA2G + appA2T ε` is not
$\varepsilon$-co-hypomonotone. -/
theorem appendixA2_printed_not_cohypomonotone {ε : ℝ} (hε : 0 < ε) (hε2 : ε ^ 2 < 1 / 2) :
    ¬ IsSetCohypomonotone ε (ofFun (fun x ↦ printedAppA2G x + appA2T ε x)) := by
  intro hco
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, -(1 - ε ^ 2)]
  have hle := (isSetCohypomonotone_iff.mp hco) (x := x) (y := 0) rfl rfl
  dsimp only at hle
  have hzero : printedAppA2G 0 + appA2T ε 0 = 0 := by ext i; fin_cases i <;> simp
  rw [hzero, sub_zero, sub_zero, norm_sq_euclid2, inner_euclid2] at hle
  have hx0 : x 0 = ε := rfl
  have hx1 : x 1 = -(1 - ε ^ 2) := rfl
  simp only [PiLp.add_apply, printedAppA2G_apply_zero, printedAppA2G_apply_one,
    appA2T_apply_zero, appA2T_apply_one, hx0, hx1, add_zero] at hle
  have hval : (-(1 - ε ^ 2) + -ε * ε) * ε + ε * -(1 - ε ^ 2) +
      ε * ((-(1 - ε ^ 2) + -ε * ε) ^ 2 + ε ^ 2) = ε * (2 * ε ^ 2 - 1) := by ring
  nlinarith

/-- The repaired skew-symmetric matrix operator `repairedAppA2G` is orthogonal to its input:
$\langle \mathbf{G} x, x \rangle = 0$ for all $x \in \mathbb{R}^2$. -/
theorem appendixA2_repaired_skew_inner_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪repairedAppA2G x, x⟫_ℝ = 0 := by
  rw [inner_euclid2]
  simp only [repairedAppA2G_apply_zero, repairedAppA2G_apply_one]
  ring

/-- The repaired skew-symmetric operator `repairedAppA2G` is an isometry ($L = 1$):
$\|\mathbf{G} x - \mathbf{G} y\| = \|x - y\|$. -/
theorem appendixA2_repaired_norm_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖repairedAppA2G x - repairedAppA2G y‖ = ‖x - y‖ := by
  have hsq : ‖repairedAppA2G x - repairedAppA2G y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [norm_sq_euclid2, norm_sq_euclid2]
    simp only [PiLp.sub_apply, repairedAppA2G_apply_zero, repairedAppA2G_apply_one]
    ring
  nlinarith [norm_nonneg (repairedAppA2G x - repairedAppA2G y), norm_nonneg (x - y)]

/-- For any $\varepsilon > 0$, the repaired sum `repairedAppA2G + appA2T ε` is nonmonotone. -/
theorem appendixA2_repaired_nonmonotone {ε : ℝ} (hε : 0 < ε) :
    ¬ IsSetMonotone (ofFun (fun x ↦ repairedAppA2G x + appA2T ε x)) := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hle := (isSetMonotone_iff.mp hmono) (x := x) (y := 0) rfl rfl
  dsimp only at hle
  have hzero : repairedAppA2G 0 + appA2T ε 0 = 0 := by ext i; fin_cases i <;> simp
  rw [hzero, sub_zero, sub_zero, inner_euclid2] at hle
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  simp only [PiLp.add_apply, repairedAppA2G_apply_zero, repairedAppA2G_apply_one,
    appA2T_apply_zero, appA2T_apply_one, hx0, hx1] at hle
  linarith

/-- For any $\varepsilon > 0$, the repaired sum `repairedAppA2G + appA2T ε` is
$\varepsilon$-co-hypomonotone and satisfies the $\varepsilon$-weak Minty condition at $0$. -/
theorem appendixA2_repaired_cohypomonotone {ε : ℝ} (hε : 0 < ε) :
    IsSetCohypomonotone ε (ofFun (fun x ↦ repairedAppA2G x + appA2T ε x)) ∧
    IsWeakMintyAt ε (ofFun (fun x ↦ repairedAppA2G x + appA2T ε x)) 0 := by
  have hco : IsSetCohypomonotone ε (ofFun (fun x ↦ repairedAppA2G x + appA2T ε x)) := by
    rw [isSetCohypomonotone_iff]
    rintro x y _ _ rfl rfl
    rw [norm_sq_euclid2, inner_euclid2]
    simp only [PiLp.sub_apply, PiLp.add_apply, repairedAppA2G_apply_zero,
      repairedAppA2G_apply_one, appA2T_apply_zero, appA2T_apply_one, add_zero]
    have hid : ((x 1 + -ε * x 0 - (y 1 + -ε * y 0)) * (x 0 - y 0) +
        (-x 0 - -y 0) * (x 1 - y 1)) +
        ε * ((x 1 + -ε * x 0 - (y 1 + -ε * y 0)) ^ 2 + (-x 0 - -y 0) ^ 2) =
        ε * ((x 1 - y 1) - ε * (x 0 - y 0)) ^ 2 := by ring
    nlinarith [sq_nonneg ((x 1 - y 1) - ε * (x 0 - y 0))]
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      zeroSet (ofFun (fun x ↦ repairedAppA2G x + appA2T ε x)) := by
    rw [mem_zeroSet_iff, mem_ofFun_iff]; ext i; fin_cases i <;> simp
  exact ⟨hco, hco.isWeakMintyAt hzero⟩

end AppendixA2

/-! ### Section 2: Compiling Errata Counterexamples -/

section ErrataCounterexamples

/-- Erratum counterexample for Corollary 3.3:
at `n = 1000`, `b = 100`, `γ = 3 / 4`, `L = 1`, we have `1 ≤ b` and `b^3 ≤ n^2`, yet the exact
SAGA stepsize `(L √M)⁻¹` is strictly smaller than the printed lower bound `0.1494 b^(3/2)/(n L)`
and the exact residual prefactor `(32/3)(1 + M)` strictly exceeds the printed `489 n^2 / b^3`. -/
theorem counterexample_cor_3_3_eta_and_const :
    (1 ≤ (100 : ℕ) ∧ ((100 : ℕ) : ℝ) ^ 3 ≤ ((1000 : ℕ) : ℝ) ^ 2) ∧
    (1 / ((1 : ℝ) * Real.sqrt (vfrM (3 / 4) (sagaRho 1000 100) (sagaC 1000 100)
        (sagaChat (3 / 4) 1000 100))) <
      0.1494 * ((100 : ℝ) * Real.sqrt 100) / ((1000 : ℝ) * (1 : ℝ))) ∧
    ((32 / 3 : ℝ) * (1 + vfrM (3 / 4) (sagaRho 1000 100) (sagaC 1000 100)
        (sagaChat (3 / 4) 1000 100)) >
      489 * (1000 : ℝ) ^ 2 / (100 : ℝ) ^ 3) := by
  have hM : vfrM (3 / 4) (sagaRho 1000 100) (sagaC 1000 100)
      (sagaChat (3 / 4) 1000 100) = 109826 / 2400 := by
    rw [vfrM_def, sagaRho_def, sagaC_def, sagaChat_def]; norm_num
  have hsq100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨by omega, by norm_num⟩, ?_, ?_⟩
  · rw [hM, hsq100, one_mul, mul_one, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (1 : ℝ) ^ 2 < (0.1494 * (100 * 10) / 1000 * Real.sqrt (109826 / 2400)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hrhs : 0 ≤ 0.1494 * (100 * 10) / 1000 * Real.sqrt (109826 / 2400) := by positivity
    nlinarith
  · rw [hM]; norm_num

/-- Erratum counterexample for Theorem 4.1: a concrete deterministic VFRBS
instance on `H = ℝ`, `Ω = Unit`, `μ = Measure.dirac ()`, `n = 1`, `G _ x = x` (`L = 1`),
`T = ofFun 0`, `κ = 0`, `γ = 3 / 4`, `η = 1 / 3`, `x 0 _ = 1 / 1000` satisfies every hypothesis of
`theorem_4_1_vfrbs_convergence`, yet at `K = 1` the printed bound carrying an extraneous `R̂₀²`
factor inside `Θ̂₂` fails strictly. -/
theorem counterexample_thm_4_1_theta2_extra_R0Sq :
    ∃ (G : Fin 1 → ℝ → ℝ) (T : ℝ → Set ℝ) (x v Stilde : ℕ → Unit → ℝ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)),
      IsAveragedLipschitz G 1 ∧
      IsMaximalMonotone T ∧
      IsWeakMintyAt 0 (opAdd (ofFun (finiteSumOp G)) T) 0 ∧
      IsVFRBSTrajectory (finiteSumOp G) T (3 / 4) (1 / 3) x v Stilde ∧
      IsUnbiasedVREstimator G (3 / 4) ℱ (Measure.dirac ()) x Stilde 1 0 0 (fun _ ↦ 0) ∧
      (0 : ℝ) < 1 / 3 ∧
      (1 / 3 : ℝ) < 1 / (1 * Real.sqrt (vfrbsM (3 / 4) 1 0 0)) ∧
      (∀ j, StronglyMeasurable[ℱ j] (x j)) ∧
      (∀ j, StronglyMeasurable[ℱ j] (v j)) ∧
      (∀ j, MemLp (x j) 2 (Measure.dirac ())) ∧
      (∀ j, MemLp (v j) 2 (Measure.dirac ())) ∧
      let R0Sq := vfrbsR0Sq (finiteSumOp G) 0 (3 / 4) (1 / 3) x v (Measure.dirac ())
      ((4 * (3 * (3 / 4 : ℝ) - 1) * R0Sq /
          ((1 - 3 / 4) * (1 - vfrbsM (3 / 4) 1 0 0 * 1 ^ 2 * (1 / 3) ^ 2))) * R0Sq) /
          (1 + 1 : ℝ) <
        ((1 + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range 2,
          ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂(Measure.dirac ())) := by
  let G : Fin 1 → ℝ → ℝ := fun _ t ↦ t
  let T : ℝ → Set ℝ := ofFun (0 : ℝ → ℝ)
  let pairSeq : ℕ → ℝ × ℝ := Nat.rec (1 / 1000, 1 / 1000) fun _ p ↦
    (p.1 - (1 / 3 : ℝ) * (p.1 - (3 / 4 : ℝ) * p.2), p.1)
  let x : ℕ → Unit → ℝ := fun k _ ↦ (pairSeq k).1
  let v : ℕ → Unit → ℝ := fun _ _ ↦ 0
  let Stilde : ℕ → Unit → ℝ := fun k ω ↦ frq (finiteSumOp G) (3 / 4) x k ω
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ inferInstance, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  have hG_sum : ∀ t : ℝ, finiteSumOp G t = t := fun t ↦ by simp [finiteSumOp_apply, G]
  have hpair_snd : ∀ k : ℕ, (pairSeq k).2 = (pairSeq (k - 1)).1 := fun k ↦ by
    cases k <;> rfl
  have hG_lip : IsAveragedLipschitz G 1 :=
    isAveragedLipschitz_iff.mpr ⟨by norm_num, fun a b ↦ by simp [G]⟩
  have hWM : IsWeakMintyAt 0 (opAdd (ofFun (finiteSumOp G)) T) 0 := by
    rw [isWeakMintyAt_iff]
    rintro a u hu
    rcases mem_opAdd_iff.mp hu with ⟨_, ha, w, hw, rfl⟩
    rw [mem_ofFun_iff] at ha hw; subst ha; subst hw
    simp only [hG_sum, Pi.zero_apply, add_zero, sub_zero, neg_zero, zero_mul,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hVFRBS : IsVFRBSTrajectory (finiteSumOp G) T (3 / 4) (1 / 3) x v Stilde := by
    rw [isVFRBSTrajectory_iff]
    refine ⟨fun ω ↦ by dsimp only [Stilde]; rw [frq_zero], fun _ _ ↦ rfl, fun k ω ↦ ?_⟩
    have hstep : x (k + 1) ω = x k ω - (1 / 3 : ℝ) * (x k ω - (3 / 4 : ℝ) * seqPrev x k ω) := by
      rw [seqPrev_def]; dsimp only [x]
      change (pairSeq k).1 - (1 / 3 : ℝ) * ((pairSeq k).1 - (3 / 4 : ℝ) * (pairSeq k).2) = _
      rw [hpair_snd k]
    simp only [Stilde, frq_apply, hG_sum, v, smul_eq_mul, mul_zero, sub_zero]; exact hstep
  have hVR : IsUnbiasedVREstimator G (3 / 4) ℱ (Measure.dirac ()) x Stilde 1 0 0 (fun _ ↦ 0) :=
    { hρ_pos := by norm_num, hρ_le := le_rfl, hC_nonneg := le_rfl, hChat_nonneg := le_rfl
      hΔ_nonneg := fun _ ↦ le_rfl
      hErr_L2 := fun _ ↦ by simp only [Stilde, sub_self]; exact memLp_const (0 : ℝ)
      hunbiased := fun _ ↦ by
        simp only [Stilde, sub_self]
        exact Filter.Eventually.of_forall fun _ ↦ by simp
      hvar := fun _ ↦ by simp [Stilde]
      hrec := fun _ ↦ by simp }
  have hM : vfrbsM (3 / 4) 1 0 0 = 9 / 4 := by rw [vfrbsM_def]; norm_num
  have hη_hi : (1 / 3 : ℝ) < 1 / (1 * Real.sqrt (vfrbsM (3 / 4) 1 0 0)) := by
    rw [hM, one_mul, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨G, T, x, v, Stilde, ℱ, hG_lip, isMaximalMonotone_zero, hWM, hVFRBS, hVR,
    by norm_num, hη_hi, fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ memLp_const _, fun _ ↦ memLp_const _, ?_⟩
  dsimp only
  have hx0 : x 0 () = 1 / 1000 := rfl
  have hx1 : x 1 () = 1 / 1000 - (1 / 3 : ℝ) * (1 / 1000 - (3 / 4 : ℝ) * (1 / 1000)) := rfl
  have hR0 : vfrbsR0Sq (finiteSumOp G) 0 (3 / 4) (1 / 3) x v (Measure.dirac ()) =
      (1 + (3 / 4 : ℝ) ^ 2 * (1 / 3) ^ 2) * (1 / 1000 : ℝ) ^ 2 := by
    rw [vfrbsR0Sq_apply, integral_dirac, integral_dirac, hG_sum, hx0]
    simp only [v, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]; ring
  rw [hR0, hM, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [integral_dirac, seqPrev_zero, seqPrev_succ, sub_self, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_add, hx0, hx1, Real.norm_eq_abs, sq_abs]
  norm_num

/-! #### Coupled-batch SAGA counterexample on `ℕ → Fin 12` -/

private noncomputable def sagaFin12Prob : Measure (Fin 12) :=
  (12 : ENNReal)⁻¹ • Measure.count

private lemma sagaFin12Prob_isProb : IsProbabilityMeasure sagaFin12Prob := by
  constructor
  simp only [sagaFin12Prob, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def sagaTent (c t : ℝ) : ℝ := max 0 (1 - 2 * |t - c|)

private lemma sagaTent_zero_of_abs_ge_one {c t : ℝ} (h : 1 ≤ |t - c|) : sagaTent c t = 0 := by
  simp only [sagaTent, max_eq_left_iff]; linarith

private lemma sagaTent_lipschitz (c t₁ t₂ : ℝ) :
    |sagaTent c t₁ - sagaTent c t₂| ≤ 2 * |t₁ - t₂| := by
  have h1 : |max (0 : ℝ) (1 - 2 * |t₁ - c|) - max 0 (1 - 2 * |t₂ - c|)| ≤
      |(1 - 2 * |t₁ - c|) - (1 - 2 * |t₂ - c|)| := by
    simpa [max_comm] using abs_max_sub_max_le_abs (1 - 2 * |t₁ - c|) (1 - 2 * |t₂ - c|) (0 : ℝ)
  have h2 : |(1 - 2 * |t₁ - c|) - (1 - 2 * |t₂ - c|)| = 2 * |(|t₁ - c| - |t₂ - c|)| := by
    rw [show (1 - 2 * |t₁ - c|) - (1 - 2 * |t₂ - c|) = (-2) * (|t₁ - c| - |t₂ - c|) by ring,
      abs_mul]; norm_num
  have h3 : |(|t₁ - c| - |t₂ - c|)| ≤ |t₁ - t₂| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (t₁ - c) (t₂ - c)
  dsimp only [sagaTent]; linarith

private lemma sagaTent_nat_eq {m n : ℕ} :
    sagaTent (m : ℝ) (n : ℝ) = if n = m then 1 else 0 := by
  by_cases h : n = m
  · subst h; simp [sagaTent]
  · simp only [h, ↓reduceIte]
    refine sagaTent_zero_of_abs_ge_one ?_
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]; linarith
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith

private def sagaCounterG (i : Fin 12) (t : ℝ) : ℝ :=
  944 - 944 * sagaTent 0 t - 136 * sagaTent ((i.1 + 2 : ℕ) : ℝ) t +
    ∑ j : Fin 12, (if j = i then (313 : ℝ) else -136) *
      sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t

private lemma sagaCounterG_eval_nat (i : Fin 12) (m : ℕ) :
    sagaCounterG i (m : ℝ) =
      944 - (if m = 0 then 944 else 0) - (if m = i.1 + 2 then 136 else 0) +
      ∑ j : Fin 12,
        (if m = 14 + 12 * i.1 + j.1 then (if j = i then (313 : ℝ) else -136) else 0) := by
  dsimp only [sagaCounterG]
  have h0 : sagaTent 0 (m : ℝ) = if m = 0 then 1 else 0 := by
    simpa using sagaTent_nat_eq (m := 0) (n := m)
  simp only [h0, sagaTent_nat_eq, mul_ite, mul_one, mul_zero]

private lemma sagaCounterG_lipschitz (i : Fin 12) (t₁ t₂ : ℝ) :
    |sagaCounterG i t₁ - sagaCounterG i t₂| ≤ 10000 * |t₁ - t₂| := by
  have hsum_sub :
      (∑ j : Fin 12, (if j = i then (313 : ℝ) else -136) *
          sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₁) -
      (∑ j : Fin 12, (if j = i then (313 : ℝ) else -136) *
          sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₂) =
      ∑ j : Fin 12, (if j = i then (313 : ℝ) else -136) *
        (sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₁ -
          sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₂) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  have hrew : sagaCounterG i t₁ - sagaCounterG i t₂ =
      -944 * (sagaTent 0 t₁ - sagaTent 0 t₂) -
      136 * (sagaTent ((i.1 + 2 : ℕ) : ℝ) t₁ - sagaTent ((i.1 + 2 : ℕ) : ℝ) t₂) +
      ∑ j : Fin 12, (if j = i then (313 : ℝ) else -136) *
        (sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₁ -
          sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₂) := by
    dsimp only [sagaCounterG]; rw [← hsum_sub]; ring
  rw [hrew]
  have htri1 := abs_add_le
    (-944 * (sagaTent 0 t₁ - sagaTent 0 t₂) -
      136 * (sagaTent ((i.1 + 2 : ℕ) : ℝ) t₁ - sagaTent ((i.1 + 2 : ℕ) : ℝ) t₂))
    (∑ j : Fin 12, (if j = i then (313 : ℝ) else -136) *
      (sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₁ -
        sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₂))
  have htri2 := abs_sub (-944 * (sagaTent 0 t₁ - sagaTent 0 t₂))
    (136 * (sagaTent ((i.1 + 2 : ℕ) : ℝ) t₁ - sagaTent ((i.1 + 2 : ℕ) : ℝ) t₂))
  have ha : |-944 * (sagaTent 0 t₁ - sagaTent 0 t₂)| ≤ 1888 * |t₁ - t₂| := by
    rw [abs_mul, show |(-944 : ℝ)| = 944 by norm_num]; linarith [sagaTent_lipschitz 0 t₁ t₂]
  have hb : |136 * (sagaTent ((i.1 + 2 : ℕ) : ℝ) t₁ - sagaTent ((i.1 + 2 : ℕ) : ℝ) t₂)| ≤
      272 * |t₁ - t₂| := by
    rw [abs_mul, show |(136 : ℝ)| = 136 by norm_num]
    linarith [sagaTent_lipschitz ((i.1 + 2 : ℕ) : ℝ) t₁ t₂]
  have hc : |∑ j : Fin 12, (if j = i then (313 : ℝ) else -136) *
      (sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₁ -
        sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₂)| ≤ 7512 * |t₁ - t₂| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ j : Fin 12, |(if j = i then (313 : ℝ) else -136) *
        (sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₁ -
          sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₂)| ≤
        ∑ _j : Fin 12, (626 * |t₁ - t₂|) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      have hcoeff : |(if j = i then (313 : ℝ) else -136)| ≤ 313 := by split_ifs <;> norm_num
      have hlip := sagaTent_lipschitz ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₁ t₂
      nlinarith [abs_nonneg (t₁ - t₂), abs_nonneg (sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₁ -
        sagaTent ((14 + 12 * i.1 + j.1 : ℕ) : ℝ) t₂)]
    refine hle.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith [abs_nonneg (t₁ - t₂)]

/-- Erratum counterexample for Lemma B.2: when the SAGA table update reuses
the same mini-batch `B k` that determines `x^{k+1}` (coupled-batch SAGA), the decoupled Lemma B.2
recurrence fails strictly at `n = 12, b = 11, γ = 3 / 4, k = 3`, even though `G` is globally
Lipschitz, `B k` is conditionally uniform given `ℱ k` for every `k : ℕ`, `table` follows the
exact SAGA table update rule from `table 0 i = G i (x 0)`, and all iterates/tables are adapted
and square-integrable. -/
theorem counterexample_lemma_B2_saga_coupled :
    ∃ (μ : Measure (ℕ → Fin 12)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 12)))
      (G : Fin 12 → ℝ → ℝ) (x : ℕ → (ℕ → Fin 12) → ℝ)
      (table : ℕ → Fin 12 → (ℕ → Fin 12) → ℝ)
      (B : ℕ → (ℕ → Fin 12) → Finset (Fin 12)),
      IsAveragedLipschitz G 10000 ∧
      (∀ k, IsCondUniformMiniBatch (ℱ k) μ 11 (B k)) ∧
      sagaTableUpdate G x table B ∧
      (∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω))) ∧
      (∀ k i, StronglyMeasurable[ℱ k] (table k i)) ∧
      (∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) ∧
      sagaDelta G (3 / 4) x table 11 μ 3 >
        (1 - (11 : ℝ) / (2 * 12)) * sagaDelta G (3 / 4) x table 11 μ 2 +
        ((2 * ((12 : ℝ) - 11) * (2 * 12 + 11) + 11 ^ 2) / (12 * 11 ^ 2)) *
          avgSqIncrement G x μ 3 +
        (2 * ((12 : ℝ) - 11) * (2 * 12 + 11) * (3 / 4 : ℝ) ^ 2 / (12 * 11 ^ 2)) *
          avgSqIncrement G x μ 2 := by
  have : IsProbabilityMeasure sagaFin12Prob := sagaFin12Prob_isProb
  let μ : Measure (ℕ → Fin 12) := Measure.infinitePi (fun _ : ℕ ↦ sagaFin12Prob)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 12)) :=
    { seq := fun k ↦ MeasurableSpace.comap (fun ω : ℕ → Fin 12 ↦ (Finset.range k).restrict ω)
        inferInstance
      mono' := fun j k hjk ↦ by
        dsimp only
        have hsub : Finset.range j ⊆ Finset.range k := Finset.range_mono hjk
        have hcomp : (fun ω : ℕ → Fin 12 ↦ (Finset.range j).restrict ω) =
            Finset.restrict₂ hsub ∘ (fun ω : ℕ → Fin 12 ↦ (Finset.range k).restrict ω) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ hsub).comap_le
      le' := fun k ↦ (Finset.measurable_restrict (Finset.range k)).comap_le }
  let B : ℕ → (ℕ → Fin 12) → Finset (Fin 12) := fun k ω ↦ Finset.univ.erase (ω k)
  let x : ℕ → (ℕ → Fin 12) → ℝ := fun k ω ↦
    match k with
    | 0 => ((0 : ℕ) : ℝ)
    | 1 => ((1 : ℕ) : ℝ)
    | 2 => (((ω 1).1 + 2 : ℕ) : ℝ)
    | _ + 3 => ((14 + 12 * (ω 1).1 + (ω 2).1 : ℕ) : ℝ)
  let table : ℕ → Fin 12 → (ℕ → Fin 12) → ℝ :=
    Nat.rec (fun i ω ↦ sagaCounterG i (x 0 ω)) fun k prev i ω ↦
      if i ∈ B k ω then sagaCounterG i (x k ω) else prev i ω
  have hG0 : ∀ i : Fin 12, sagaCounterG i ((0 : ℕ) : ℝ) = 0 := fun i ↦ by
    rw [sagaCounterG_eval_nat]
    have hsum : ∀ j : Fin 12, (0 : ℕ) ≠ 14 + 12 * i.1 + j.1 := fun _ ↦ by omega
    simp [hsum]
  have hG1 : ∀ i : Fin 12, sagaCounterG i ((1 : ℕ) : ℝ) = 944 := fun i ↦ by
    rw [sagaCounterG_eval_nat]
    have hsum : ∀ j : Fin 12, (1 : ℕ) ≠ 14 + 12 * i.1 + j.1 := fun _ ↦ by omega
    simp [hsum]
  have hG2 : ∀ i j₁ : Fin 12, sagaCounterG i ((j₁.1 + 2 : ℕ) : ℝ) =
      if j₁ = i then 808 else 944 := fun i j₁ ↦ by
    rw [sagaCounterG_eval_nat]
    have h0 : j₁.1 + 2 ≠ 0 := by omega
    have hsum : ∀ j : Fin 12, j₁.1 + 2 ≠ 14 + 12 * i.1 + j.1 := fun _ ↦ by omega
    simp only [h0, hsum, ↓reduceIte, sub_zero, Finset.sum_const_zero, add_zero]
    by_cases h : j₁ = i
    · subst h; norm_num
    · have hne : j₁.1 ≠ i.1 := fun heq ↦ h (Fin.ext heq)
      simp [h, hne]
  have hG3 : ∀ i j₁ j₂ : Fin 12, sagaCounterG i ((14 + 12 * j₁.1 + j₂.1 : ℕ) : ℝ) =
      if j₁ = i then (if j₂ = i then 1257 else 808) else 944 := fun i j₁ j₂ ↦ by
    rw [sagaCounterG_eval_nat]
    have h0 : 14 + 12 * j₁.1 + j₂.1 ≠ 0 := by omega
    have h2 : 14 + 12 * j₁.1 + j₂.1 ≠ i.1 + 2 := by omega
    simp only [h0, h2, ↓reduceIte, sub_zero]
    by_cases h1 : j₁ = i
    · subst h1
      rw [Finset.sum_eq_single j₂]
      · by_cases h2' : j₂ = j₁ <;> simp [h2'] <;> norm_num
      · intro j _ hne
        have hne' : j₂.1 ≠ j.1 := fun heq ↦ hne (Fin.ext heq).symm
        simp [hne']
      · intro hnot; exact (hnot (Finset.mem_univ j₂)).elim
    · have hsum : ∀ j : Fin 12, 14 + 12 * j₁.1 + j₂.1 ≠ 14 + 12 * i.1 + j.1 := fun j heq ↦
        h1 (Fin.ext (by omega))
      simp [h1, hsum]
  have hG_lip : IsAveragedLipschitz sagaCounterG 10000 := by
    rw [isAveragedLipschitz_iff]
    refine ⟨by norm_num, fun a b ↦ ?_⟩
    have hsum : ∑ i : Fin 12, ‖sagaCounterG i a - sagaCounterG i b‖ ^ 2 ≤
        ∑ _i : Fin 12, (10000 ^ 2 * ‖a - b‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs]
      have h := sagaCounterG_lipschitz i a b
      nlinarith [abs_nonneg (sagaCounterG i a - sagaCounterG i b), abs_nonneg (a - b)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcast : ((12 : ℕ) : ℝ) = 12 := by norm_num
    rw [hcast] at hsum ⊢; linarith
  have hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ 11 (B k) := by
    intro k
    rw [isCondUniformMiniBatch_iff]
    refine ⟨fun ω ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [B]⟩,
      fun B0 hB0 ↦ ?_⟩
    rw [Finset.mem_powersetCard] at hB0
    have hcompl_card : (Finset.univ \ B0).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB0.2]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl_card
    have hB0_eq : B0 = Finset.univ.erase j := by
      ext a; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro ha hEq; subst hEq
        exact (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self a)).2 ha
      · intro hne; by_contra hnot
        exact hne (Finset.mem_singleton.mp (hj ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hnot⟩))
    have hpre : B k ⁻¹' {B0} = (fun ω : ℕ → Fin 12 ↦ ω k) ⁻¹' {j} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, B, hB0_eq]
      constructor
      · intro heq; by_contra hne
        have hmem : ω k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← heq] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
      · intro heq; rw [heq]
    rw [hpre]
    have hmeas_k : Measurable (fun ω : ℕ → Fin 12 ↦ ω k) := measurable_pi_apply k
    refine ⟨hmeas_k (measurableSet_singleton j), fun s hs ↦ ?_⟩
    rcases hs with ⟨S, hS, rfl⟩
    have hiIndep : iIndepFun (fun i (ω : ℕ → Fin 12) ↦ ω i) μ :=
      iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
    have hind_pair := hiIndep.indepFun_finset (Finset.range k) {k}
      (Finset.disjoint_singleton_right.mpr (by simp)) (fun i ↦ measurable_pi_apply i)
    have hind : IndepFun (fun ω : ℕ → Fin 12 ↦ (Finset.range k).restrict ω)
        (fun ω : ℕ → Fin 12 ↦ ω k) μ :=
      hind_pair.comp (φ := id)
        (ψ := fun f : ({k} : Finset ℕ) → Fin 12 ↦ f ⟨k, Finset.mem_singleton_self k⟩)
        measurable_id (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ)))
    have hmul := hind.measure_inter_preimage_eq_mul S {j} hS (measurableSet_singleton j)
    have hprob_j : μ ((fun ω : ℕ → Fin 12 ↦ ω k) ⁻¹' {j}) = (12 : ENNReal)⁻¹ := by
      rw [← Measure.map_apply hmeas_k (measurableSet_singleton j),
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ sagaFin12Prob) k]
      simp [sagaFin12Prob]
    have hchoose : Nat.choose 12 11 = 12 := by decide
    rw [hmul, hprob_j, hchoose, mul_comm]; norm_cast
  have htab : sagaTableUpdate sagaCounterG x table B :=
    sagaTableUpdate_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hmeas_coord : ∀ {k j : ℕ}, j < k → Measurable[ℱ k] (fun ω : ℕ → Fin 12 ↦ ω j) := by
    intro k j hjk
    let idx : Finset.range k := ⟨j, Finset.mem_range.mpr hjk⟩
    have hcomp : (fun ω : ℕ → Fin 12 ↦ ω j) =
        (fun f : (Finset.range k) → Fin 12 ↦ f idx) ∘
          (fun ω : ℕ → Fin 12 ↦ (Finset.range k).restrict ω) := rfl
    rw [hcomp]
    exact (measurable_pi_apply idx).comp (Measurable.of_comap_le le_rfl)
  have hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k) := by
    intro k
    match k with
    | 0 => exact stronglyMeasurable_const
    | 1 => exact stronglyMeasurable_const
    | 2 =>
      have hm1 := hmeas_coord (k := 2) (j := 1) (by omega)
      have hfn : x 2 = (fun a : Fin 12 ↦ ((a.1 + 2 : ℕ) : ℝ)) ∘ (fun ω : ℕ → Fin 12 ↦ ω 1) := rfl
      rw [hfn]; exact (Measurable.of_discrete.comp hm1).stronglyMeasurable
    | m + 3 =>
      have hpair : Measurable[ℱ (m + 3)] (fun ω : ℕ → Fin 12 ↦ (ω 1, ω 2)) :=
        (hmeas_coord (k := m + 3) (j := 1) (by omega)).prodMk
          (hmeas_coord (k := m + 3) (j := 2) (by omega))
      have hfn : x (m + 3) =
          (fun p : Fin 12 × Fin 12 ↦ ((14 + 12 * p.1.1 + p.2.1 : ℕ) : ℝ)) ∘
            (fun ω : ℕ → Fin 12 ↦ (ω 1, ω 2)) := rfl
      rw [hfn]; exact (Measurable.of_discrete.comp hpair).stronglyMeasurable
  have hG_cont : ∀ i : Fin 12, Continuous (sagaCounterG i) := fun i ↦
    (LipschitzWith.of_dist_le_mul (K := 10000) fun a b ↦ by
      simpa [Real.dist_eq] using sagaCounterG_lipschitz i a b).continuous
  have hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ sagaCounterG i (x k ω)) :=
    fun k i ↦ (hG_cont i).comp_stronglyMeasurable (hx_sm k)
  have htab_sm : ∀ k i, StronglyMeasurable[ℱ k] (table k i) := by
    intro k i
    induction k with
    | zero => exact hGx_sm 0 i
    | succ k ih =>
      have hmem : MeasurableSet[ℱ (k + 1)] {ω : ℕ → Fin 12 | i ∈ B k ω} := by
        have heq : {ω : ℕ → Fin 12 | i ∈ B k ω} = (fun ω : ℕ → Fin 12 ↦ ω k) ⁻¹' {i}ᶜ := by
          ext ω; simp [B, ne_comm]
        rw [heq]
        exact (hmeas_coord (k := k + 1) (j := k) (Nat.lt_succ_self k))
          (measurableSet_singleton i).compl
      exact StronglyMeasurable.ite hmem ((hGx_sm k i).mono (ℱ.mono (Nat.le_succ k)))
        (ih.mono (ℱ.mono (Nat.le_succ k)))
  have hGx_L2 : ∀ k i, MemLp (fun ω ↦ sagaCounterG i (x k ω)) 2 μ := by
    intro k i
    refine MemLp.of_bound ((hGx_sm k i).mono (ℱ.le k)).aestronglyMeasurable 1257
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    match k with
    | 0 => dsimp only [x]; rw [hG0]; norm_num
    | 1 => dsimp only [x]; rw [hG1]; norm_num
    | 2 => dsimp only [x]; rw [hG2]; split_ifs <;> norm_num
    | _ + 3 => dsimp only [x]; rw [hG3]; split_ifs <;> norm_num
  have hint_pair : ∀ f : Fin 12 × Fin 12 → ℝ,
      ∫ ω, f (ω 1, ω 2) ∂μ = (144 : ℝ)⁻¹ * ∑ p : Fin 12 × Fin 12, f p := by
    intro f
    have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ sagaFin12Prob)
      (i := 1) (j := 2) (by decide)
    have hmeas : Measurable (fun ω : ℕ → Fin 12 ↦ (ω 1, ω 2)) :=
      (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
    rw [← integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      hmap, integral_fintype Integrable.of_finite]
    have hprod_pt : ∀ p : Fin 12 × Fin 12,
        (sagaFin12Prob.prod sagaFin12Prob).real {p} = (144 : ℝ)⁻¹ := fun p ↦ by
      have hsing : ({p} : Set (Fin 12 × Fin 12)) = {p.1} ×ˢ {p.2} := by ext q; simp [Prod.ext_iff]
      rw [Measure.real, hsing, Measure.prod_prod]
      simp [sagaFin12Prob]; norm_num
    simp only [hprod_pt, smul_eq_mul, ← Finset.mul_sum]
  have htab1 : ∀ i ω, table 1 i ω = 0 := fun i ω ↦ by
    change (if i ∈ B 0 ω then sagaCounterG i (x 0 ω) else sagaCounterG i (x 0 ω)) = 0
    dsimp only [x]; rw [hG0]; simp
  have htab2 : ∀ i ω, table 2 i ω = if ω 1 = i then 0 else 944 := fun i ω ↦ by
    change (if i ∈ B 1 ω then sagaCounterG i (x 1 ω) else table 1 i ω) = _
    rw [htab1, show x 1 ω = ((1 : ℕ) : ℝ) from rfl, hG1]
    by_cases h : ω 1 = i
    · simp [B, h]
    · simp [B, h, Ne.symm h]
  have htab3 : ∀ i ω, table 3 i ω =
      if ω 2 = i then (if ω 1 = i then 0 else 944)
      else (if ω 1 = i then 808 else 944) := fun i ω ↦ by
    change (if i ∈ B 2 ω then sagaCounterG i (x 2 ω) else table 2 i ω) = _
    rw [htab2, show x 2 ω = (((ω 1).1 + 2 : ℕ) : ℝ) from rfl, hG2]
    by_cases h : ω 2 = i
    · simp [B, h]
    · simp [B, h, Ne.symm h]
  have hsum_eq_i : ∀ (i : Fin 12) (c : ℝ),
      ∑ p : Fin 12 × Fin 12, (if p.1 = i then c else (0 : ℝ)) = 12 * c := fun i c ↦ by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin 12,
        (∑ _b : Fin 12, if a = i then c else (0 : ℝ)) = if a = i then 12 * c else 0 := fun a ↦ by
      by_cases h : a = i <;> simp [h]
    simp [hinner]
  have hsum_eq_ii : ∀ (i : Fin 12) (c : ℝ),
      ∑ p : Fin 12 × Fin 12, (if p.1 = i ∧ p.2 = i then c else (0 : ℝ)) = c := fun i c ↦ by
    rw [Finset.sum_eq_single (i, i)]
    · simp
    · intro p _ hne; simp [show ¬ (p.1 = i ∧ p.2 = i) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
    · intro hnot; exact (hnot (Finset.mem_univ (i, i))).elim
  have hΔ2 : sagaDelta sagaCounterG (3 / 4) x table 11 μ 2 = 100 ^ 2 / (12 * 11) := by
    rw [sagaDelta_apply]
    have hterm : ∀ i : Fin 12,
        ∫ ω, ‖sagaCounterG i (x 2 ω) - (3 / 4 : ℝ) • sagaCounterG i (seqPrev x 2 ω) -
            (1 - 3 / 4 : ℝ) • table 2 i ω‖ ^ 2 ∂μ = (12 : ℝ)⁻¹ * 100 ^ 2 := fun i ↦ by
      have hfn : (fun ω : ℕ → Fin 12 ↦
          ‖sagaCounterG i (x 2 ω) - (3 / 4 : ℝ) • sagaCounterG i (seqPrev x 2 ω) -
            (1 - 3 / 4 : ℝ) • table 2 i ω‖ ^ 2) =
          fun ω ↦ (if ω 1 = i then (100 : ℝ) ^ 2 else 0) := by
        ext ω; simp only [seqPrev_succ, htab2, show x 2 ω = (((ω 1).1 + 2 : ℕ) : ℝ) from rfl,
          show x 1 ω = ((1 : ℕ) : ℝ) from rfl, hG2, hG1, smul_eq_mul]
        by_cases h : ω 1 = i <;> simp [h] <;> norm_num
      rw [hfn, hint_pair (fun p : Fin 12 × Fin 12 ↦ if p.1 = i then (100 : ℝ) ^ 2 else 0),
        hsum_eq_i]; norm_num
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hU2 : avgSqIncrement sagaCounterG x μ 2 = 136 ^ 2 / 12 := by
    rw [avgSqIncrement_apply]
    have hterm : ∀ i : Fin 12,
        ∫ ω, ‖sagaCounterG i (x 2 ω) - sagaCounterG i (seqPrev x 2 ω)‖ ^ 2 ∂μ =
          (12 : ℝ)⁻¹ * 136 ^ 2 := fun i ↦ by
      have hfn : (fun ω : ℕ → Fin 12 ↦
          ‖sagaCounterG i (x 2 ω) - sagaCounterG i (seqPrev x 2 ω)‖ ^ 2) =
          fun ω ↦ (if ω 1 = i then (136 : ℝ) ^ 2 else 0) := by
        ext ω; simp only [seqPrev_succ, show x 2 ω = (((ω 1).1 + 2 : ℕ) : ℝ) from rfl,
          show x 1 ω = ((1 : ℕ) : ℝ) from rfl, hG2, hG1]
        by_cases h : ω 1 = i <;> simp [h]; norm_num
      rw [hfn, hint_pair (fun p : Fin 12 × Fin 12 ↦ if p.1 = i then (136 : ℝ) ^ 2 else 0),
        hsum_eq_i]; norm_num
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hΔ3 : sagaDelta sagaCounterG (3 / 4) x table 11 μ 3 = 651 ^ 2 / (144 * 11) := by
    rw [sagaDelta_apply]
    have hterm : ∀ i : Fin 12,
        ∫ ω, ‖sagaCounterG i (x 3 ω) - (3 / 4 : ℝ) • sagaCounterG i (seqPrev x 3 ω) -
            (1 - 3 / 4 : ℝ) • table 3 i ω‖ ^ 2 ∂μ = (144 : ℝ)⁻¹ * 651 ^ 2 := fun i ↦ by
      have hfn : (fun ω : ℕ → Fin 12 ↦
          ‖sagaCounterG i (x 3 ω) - (3 / 4 : ℝ) • sagaCounterG i (seqPrev x 3 ω) -
            (1 - 3 / 4 : ℝ) • table 3 i ω‖ ^ 2) =
          fun ω ↦ (if ω 1 = i ∧ ω 2 = i then (651 : ℝ) ^ 2 else 0) := by
        ext ω; simp only [seqPrev_succ, htab3,
          show x 3 ω = ((14 + 12 * (ω 1).1 + (ω 2).1 : ℕ) : ℝ) from rfl,
          show x 2 ω = (((ω 1).1 + 2 : ℕ) : ℝ) from rfl, hG3, hG2, smul_eq_mul]
        by_cases h1 : ω 1 = i <;> by_cases h2 : ω 2 = i <;> simp [h1, h2] <;> norm_num
      rw [hfn, hint_pair (fun p : Fin 12 × Fin 12 ↦
        if p.1 = i ∧ p.2 = i then (651 : ℝ) ^ 2 else 0), hsum_eq_ii]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hU3 : avgSqIncrement sagaCounterG x μ 3 = 449 ^ 2 / 144 := by
    rw [avgSqIncrement_apply]
    have hterm : ∀ i : Fin 12,
        ∫ ω, ‖sagaCounterG i (x 3 ω) - sagaCounterG i (seqPrev x 3 ω)‖ ^ 2 ∂μ =
          (144 : ℝ)⁻¹ * 449 ^ 2 := fun i ↦ by
      have hfn : (fun ω : ℕ → Fin 12 ↦
          ‖sagaCounterG i (x 3 ω) - sagaCounterG i (seqPrev x 3 ω)‖ ^ 2) =
          fun ω ↦ (if ω 1 = i ∧ ω 2 = i then (449 : ℝ) ^ 2 else 0) := by
        ext ω; simp only [seqPrev_succ,
          show x 3 ω = ((14 + 12 * (ω 1).1 + (ω 2).1 : ℕ) : ℝ) from rfl,
          show x 2 ω = (((ω 1).1 + 2 : ℕ) : ℝ) from rfl, hG3, hG2]
        by_cases h1 : ω 1 = i <;> by_cases h2 : ω 2 = i <;> simp [h1, h2]; norm_num
      rw [hfn, hint_pair (fun p : Fin 12 × Fin 12 ↦
        if p.1 = i ∧ p.2 = i then (449 : ℝ) ^ 2 else 0), hsum_eq_ii]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine ⟨μ, inferInstance, ℱ, sagaCounterG, x, table, B, hG_lip, hB, htab, hGx_sm, htab_sm,
    hGx_L2, ?_⟩
  rw [hΔ3, hΔ2, hU3, hU2]; norm_num

/-- Erratum counterexample for the floor-rounded batch choice $b = \lfloor n^{2/3} \rfloor$:
at $n = 2$, $b = \lfloor 2^{2/3} \rfloor = 1$, and $p = 2^{-1/3}$, we have $b p^2 < 1$ while both
the SVRG per-iteration factor $n/(bp) + 3/p^2$ and the SAGA factor $3 n^2 / b^2$ strictly exceed
the exact-cube values $4 \cdot 2^{2/3}$ and $3 \cdot 2^{2/3}$. -/
theorem counterexample_floor_cube_complexity :
    let p : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
    (1 = Nat.floor ((2 : ℝ) ^ (2 / 3 : ℝ))) ∧
    ((1 : ℝ) * p ^ 2 < 1) ∧
    ((2 : ℝ) / ((1 : ℝ) * p) + 3 / p ^ 2 > 4 * (2 : ℝ) ^ (2 / 3 : ℝ)) ∧
    (3 * (2 : ℝ) ^ 2 / (1 : ℝ) ^ 2 > 3 * (2 : ℝ) ^ (2 / 3 : ℝ)) := by
  intro p
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h223_pos : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos h2_pos _
  have h223_cube : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2_pos.le]; norm_num
  have h223_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
    nlinarith [sq_nonneg ((2 : ℝ) ^ (2 / 3 : ℝ) - 1)]
  have h223_lt2 : (2 : ℝ) ^ (2 / 3 : ℝ) < 2 := by
    by_contra h; push Not at h
    have : (2 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    linarith
  have hp_sq : p ^ 2 = ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
    dsimp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2_pos.le, ← Real.rpow_neg h2_pos.le]
    congr 1; norm_num
  have h213_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h2_pos _
  have h213_cube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2_pos.le]; norm_num
  have hp_inv : p⁻¹ = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [p]; rw [← Real.rpow_neg h2_pos.le]; congr 1; norm_num
  have h213_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
    by_contra h; push Not at h
    have : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h213_pos.le h 3
    linarith
  have h213_lt2 : (2 : ℝ) ^ (1 / 3 : ℝ) < 2 := by
    by_contra h; push Not at h
    have : (2 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    linarith
  have h223_eq : (2 : ℝ) ^ (2 / 3 : ℝ) = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2_pos.le]; congr 1; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((Nat.floor_eq_iff h223_pos.le).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩).symm
  · rw [one_mul, hp_sq, inv_lt_one₀ h223_pos]
    by_contra h; push Not at h
    have : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h223_pos.le h 3
    linarith
  · rw [one_mul, div_eq_mul_inv (2 : ℝ), hp_inv, div_eq_mul_inv (3 : ℝ), hp_sq, inv_inv, h223_eq]
    nlinarith [sq_nonneg ((2 : ℝ) ^ (1 / 3 : ℝ) - 1)]
  · norm_num; linarith

end ErrataCounterexamples

/-! ### Section 3: Joint Non-Vacuity Witnesses for Theorems 3.1 and 4.1 -/

section NonVacuityWitnesses

private noncomputable def fairCoin : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.count

private lemma fairCoin_isProb : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [fairCoin, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma stronglyMeasurable_bool {E : Type*} [TopologicalSpace E] (f : Bool → E) :
    StronglyMeasurable f := by
  have h : f = fun b : Bool ↦ if b ∈ ({true} : Set Bool) then f true else f false := by
    ext b; cases b <;> simp
  rw [h]
  exact StronglyMeasurable.ite (measurableSet_singleton true) stronglyMeasurable_const
    stronglyMeasurable_const

private lemma memLp_fairCoin {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    MemLp f 2 fairCoin := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  exact MemLp.of_bound (stronglyMeasurable_bool f).aestronglyMeasurable (max ‖f false‖ ‖f true‖)
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)

private lemma integral_fairCoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂fairCoin = (1 / 2 : ℝ) • (f false + f true) := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hpt : ∀ b : Bool, fairCoin.real {b} = (1 / 2 : ℝ) := fun b ↦ by
    simp [fairCoin, Measure.real]
  simp only [hpt, smul_add, add_comm]

private lemma condExp_bot_fairCoin_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Bool → E} (hsum : f false + f true = 0) :
    fairCoin[f | ⊥] =ᵐ[fairCoin] 0 := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  rw [condExp_bot']
  refine Filter.Eventually.of_forall fun _ ↦ by simp [integral_fairCoin, hsum]

private noncomputable def witnessG (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then planarSpiralOp (-1 / 1000 + 1 / 10) 1 x
  else planarSpiralOp (-1 / 1000 - 1 / 10) 1 x

private lemma witnessG_finiteSumOp (x : EuclideanSpace ℝ (Fin 2)) :
    finiteSumOp witnessG x = planarSpiralOp (-1 / 1000) 1 x := by
  rw [finiteSumOp_apply, Fin.sum_univ_two]
  ext i; fin_cases i <;>
    simp [witnessG, planarSpiralOp_apply_zero, planarSpiralOp_apply_one] <;> ring

private lemma witnessG_finiteSumOp_zero : finiteSumOp witnessG 0 = 0 := by
  rw [witnessG_finiteSumOp, planarSpiralOp_zero]

private lemma witnessG_zero_ne_one : witnessG 0 ≠ witnessG 1 := by
  intro h
  have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
    f (WithLp.toLp 2 ![1, 0]) 0) h
  simp only [witnessG, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    planarSpiralOp_apply_zero] at h1
  change (-1 / 1000 + 1 / 10) * (1 : ℝ) - 1 * 0 = (-1 / 1000 - 1 / 10) * 1 - 1 * 0 at h1
  norm_num at h1

private lemma witnessG_isAveragedLipschitz : IsAveragedLipschitz witnessG 2 := by
  rw [isAveragedLipschitz_iff]
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simp only [witnessG, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    ← planarSpiralOp_sub, norm_sq_planarSpiralOp]
  nlinarith [sq_nonneg ‖x - y‖]

private def boolFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := fun k ↦ if k ≤ 1 then ⊥ else inferInstance
  mono' := fun j k hjk ↦ by
    by_cases hj : j ≤ 1 <;> by_cases hk : k ≤ 1
    · simp [hj, hk]
    · simp [hj, hk]
    · omega
    · simp [hj, hk]
  le' := fun k ↦ by
    split_ifs
    · exact bot_le
    · exact le_rfl

private lemma boolFiltration_stronglyMeasurable {E : Type*} [TopologicalSpace E]
    {z : ℕ → Bool → E} {z0 z1 : E} (hz0 : ∀ ω, z 0 ω = z0) (hz1 : ∀ ω, z 1 ω = z1) :
    ∀ k, StronglyMeasurable[boolFiltration k] (z k) := by
  intro k
  cases k with
  | zero =>
    rw [show z 0 = fun _ ↦ z0 from funext hz0]; exact stronglyMeasurable_const
  | succ m =>
    cases m with
    | zero =>
      rw [show z 1 = fun _ ↦ z1 from funext hz1]; exact stronglyMeasurable_const
    | succ m' =>
      have hfl : boolFiltration (m' + 2) = (inferInstance : MeasurableSpace Bool) := by
        simp [boolFiltration]
      rw [hfl]; exact stronglyMeasurable_bool (z (m' + 2))

/-- Shared unbiased VR estimator verification for the planar fair-coin witnesses. -/
private lemma witness_isUnbiasedVREstimator {γ : ℝ}
    {x : ℕ → Bool → EuclideanSpace ℝ (Fin 2)} {x0 x1 : EuclideanSpace ℝ (Fin 2)}
    (hx0 : ∀ ω, x 0 ω = x0) (hx1 : ∀ ω, x 1 ω = x1) :
    let e1 : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      if ω then -(1 / 10 : ℝ) • (x1 - x0) else (1 / 10 : ℝ) • (x1 - x0)
    let Stilde : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
      if k = 1 then frq (finiteSumOp witnessG) γ x 1 ω + e1 ω
      else frq (finiteSumOp witnessG) γ x k ω
    let Δ : ℕ → ℝ := fun k ↦ if k = 1 then (1 / 10 : ℝ) ^ 2 * ‖x1 - x0‖ ^ 2 else 0
    IsUnbiasedVREstimator witnessG γ boolFiltration fairCoin x Stilde (1 / 2) 1 0 Δ := by
  intro e1 Stilde Δ
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  refine
    { hρ_pos := by norm_num
      hρ_le := by norm_num
      hC_nonneg := by norm_num
      hChat_nonneg := le_rfl
      hΔ_nonneg := fun k ↦ by dsimp only [Δ]; split_ifs <;> positivity
      hErr_L2 := fun _ ↦ memLp_fairCoin _
      hunbiased := fun k ↦ by
        by_cases hk : k = 1
        · subst hk
          have herr : (fun ω ↦ Stilde 1 ω - frq (finiteSumOp witnessG) γ x 1 ω) = e1 := by
            ext ω; simp [Stilde]
          rw [herr]; exact condExp_bot_fairCoin_eq_zero (by simp [e1])
        · have herr : (fun ω ↦ Stilde k ω - frq (finiteSumOp witnessG) γ x k ω) =
              fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
            ext ω; simp [Stilde, hk]
          rw [herr]; exact Filter.Eventually.of_forall fun _ ↦ by simp
      hvar := fun k ↦ by
        by_cases hk : k = 1
        · subst hk
          have herr : (fun ω ↦ ‖Stilde 1 ω - frq (finiteSumOp witnessG) γ x 1 ω‖ ^ 2) =
              fun ω ↦ ‖e1 ω‖ ^ 2 := by ext ω; simp [Stilde]
          rw [herr, integral_fairCoin]
          simp only [Δ, ↓reduceIte, e1, Bool.false_eq_true, norm_neg, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10), mul_pow, smul_eq_mul]
          linarith
        · have herr : (fun ω ↦ ‖Stilde k ω - frq (finiteSumOp witnessG) γ x k ω‖ ^ 2) =
              fun _ ↦ (0 : ℝ) := by ext ω; simp [Stilde, hk]
          rw [herr, integral_zero]; simp [Δ, hk]
      hrec := fun k ↦ by
        by_cases hk : k = 1
        · subst hk
          simp only [Δ, realSeqPrev_succ, avgSqIncrement_zero, mul_zero, add_zero, ↓reduceIte,
            Nat.zero_ne_one, one_mul, zero_add]
          rw [avgSqIncrement_apply, Fin.sum_univ_two]
          simp only [seqPrev_succ, hx1, hx0, integral_fairCoin, witnessG, ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ← planarSpiralOp_sub, norm_sq_planarSpiralOp,
            smul_eq_mul]
          norm_num; nlinarith [sq_nonneg ‖x1 - x0‖]
        · have h1 : 0 ≤ (1 - (1 / 2 : ℝ)) * realSeqPrev Δ k := by
            cases k with
            | zero => simp
            | succ m =>
              rw [realSeqPrev_succ]
              refine mul_nonneg (by norm_num) ?_
              dsimp only [Δ]; split_ifs <;> positivity
          have h2 : 0 ≤ (1 : ℝ) * avgSqIncrement witnessG x fairCoin k := by
            rw [one_mul]; exact avgSqIncrement_nonneg _ _ _ _
          have h3 : (0 : ℝ) * realSeqPrev (avgSqIncrement witnessG x fairCoin) k = 0 := zero_mul _
          have hΔk : Δ k = 0 := by simp [Δ, hk]
          rw [hΔk, h3]; linarith }

/-- Joint non-vacuity witness for `theorem_3_1_vfr_convergence`: on `H = EuclideanSpace ℝ (Fin 2)`
with `n = 2` heterogeneous components (`G 0 ≠ G 1`), a genuinely nonmonotone (`κ = 1/1000 > 0`)
finite-sum operator `finiteSumOp G = planarSpiralOp (-1/1000) 1`, and a genuinely stochastic
fair-coin VFR trajectory (`Stilde 1 false ≠ Stilde 1 true`, `Δ 1 > 0`, `x 0 ≠ 0`), all hypotheses
of Theorem 3.1 hold simultaneously and yield its concrete non-vacuous convergence bounds. -/
theorem exists_nontrivial_vfr_theorem_3_1_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x Stilde : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (L κ γ η ρ C Chat : ℝ) (Δ : ℕ → ℝ),
      G 0 ≠ G 1 ∧
      0 < L ∧ 0 < κ ∧ 1 / 2 < γ ∧ γ < 1 ∧
      IsAveragedLipschitz G L ∧
      ¬ IsSetMonotone (ofFun (finiteSumOp G)) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (ofFun (finiteSumOp G)) ∧
      IsWeakMintyAt κ (ofFun (finiteSumOp G)) 0 ∧
      x 0 false ≠ 0 ∧
      Stilde 1 false ≠ Stilde 1 true ∧
      0 < Δ 1 ∧
      IsVFRTrajectory (finiteSumOp G) γ η x Stilde ∧
      IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ ∧
      (∀ k, StronglyMeasurable[ℱ k] (x k)) ∧
      (∀ k, MemLp (x k) 2 μ) ∧
      0 < η ∧
      8 * κ / (2 * γ - 1) ≤ η ∧
      η < 1 / (L * Real.sqrt (vfrM γ ρ C Chat)) ∧
      L * κ ≤ vfrDelta γ ρ C Chat ∧
      ∀ K : ℕ,
        let M := vfrM γ ρ C Chat
        let R0Sq := ∫ ω, ‖x 0 ω - 0‖ ^ 2 ∂μ
        ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
            vfrTheta1 γ L η * R0Sq / (K + 1 : ℝ)) ∧
        ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ ≤
            vfrTheta2 γ M L η * R0Sq / (K + 1 : ℝ)) := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  let L : ℝ := 2; let κ : ℝ := 1 / 1000; let γ : ℝ := 3 / 4; let η : ℝ := 1 / 20
  let ρ : ℝ := 1 / 2; let C : ℝ := 1; let Chat : ℝ := 0
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := finiteSumOp witnessG
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x1 : EuclideanSpace ℝ (Fin 2) := x0 - η • ((1 - γ) • F x0)
  let e1 : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    if ω then -(1 / 10 : ℝ) • (x1 - x0) else (1 / 10 : ℝ) • (x1 - x0)
  let stepPair : ℕ → Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (fun _ ↦ (x0, x0)) fun k prev ω ↦
      match k with
      | 0 => (x1, x0)
      | 1 => (x1 - η • (F x1 - γ • F x0 + e1 ω), x1)
      | _ + 2 =>
        let cur := (prev ω).1; let prv := (prev ω).2
        (cur - η • (F cur - γ • F prv), cur)
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ (stepPair k ω).1
  let Stilde : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    if k = 1 then frq F γ x 1 ω + e1 ω else frq F γ x k ω
  let Δ : ℕ → ℝ := fun k ↦ if k = 1 then (1 / 10 : ℝ) ^ 2 * ‖x1 - x0‖ ^ 2 else 0
  have hpair_snd : ∀ k ω, (stepPair k ω).2 = seqPrev x k ω := fun k ω ↦ by
    cases k with
    | zero => rw [seqPrev_zero]; rfl
    | succ m =>
      rw [seqPrev_succ]; cases m with
      | zero => rfl
      | succ m' => cases m' <;> rfl
  have hx0_eq : ∀ ω, x 0 ω = x0 := fun _ ↦ rfl
  have hx1_eq : ∀ ω, x 1 ω = x1 := fun _ ↦ rfl
  have hF_nonmono : ¬ IsSetMonotone (ofFun F) := by
    rw [show F = planarSpiralOp (-1 / 1000) 1 from funext witnessG_finiteSumOp]
    exact not_isSetMonotone_planarSpiralOp (b := 1) (by norm_num)
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (ofFun F) := by
    rw [mem_zeroSet_iff, mem_ofFun_iff]; exact witnessG_finiteSumOp_zero.symm
  have hWM : IsWeakMintyAt κ (ofFun F) 0 := by
    have heq : F = planarSpiralOp (-1 / 1000) 1 := funext witnessG_finiteSumOp
    rw [heq]
    have hco := isSetCohypomonotone_planarSpiralOp (a := -1 / 1000) (b := 1) (by norm_num)
    exact (hco.mono (by dsimp only [κ]; norm_num)).isWeakMintyAt (by rwa [← heq])
  have hx0_ne : x 0 false ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    change (1 : ℝ) = 0 at h0; norm_num at h0
  have hx1_sub_x0_ne : x1 - x0 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp only [x1, x0, F, witnessG_finiteSumOp, PiLp.sub_apply, PiLp.smul_apply,
      planarSpiralOp_apply_one, smul_eq_mul, PiLp.zero_apply] at h1
    change (0 - (1 / 20 : ℝ) * ((1 - 3 / 4) * (1 * 1 + -1 / 1000 * 0))) - 0 = 0 at h1
    norm_num at h1
  have hSt1_ne : Stilde 1 false ≠ Stilde 1 true := fun h ↦ by
    have hfrq : frq F γ x 1 false = frq F γ x 1 true := by
      simp [frq_apply, seqPrev_succ, hx0_eq, hx1_eq]
    simp only [Stilde, ↓reduceIte, hfrq] at h
    have heq : e1 false = e1 true := add_left_cancel h
    simp only [e1, Bool.false_eq_true, ↓reduceIte] at heq
    have h2 : (2 / 10 : ℝ) • (x1 - x0) = 0 := by
      have : (1 / 10 : ℝ) • (x1 - x0) - -(1 / 10 : ℝ) • (x1 - x0) = 0 := sub_eq_zero.mpr heq
      convert this using 1; module
    exact hx1_sub_x0_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hΔ1_pos : 0 < Δ 1 := by
    simp only [Δ, ↓reduceIte]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hx1_sub_x0_ne))
  have hVFR : IsVFRTrajectory F γ η x Stilde := by
    rw [isVFRTrajectory_iff]
    refine ⟨fun ω ↦ by
        dsimp only [Stilde]
        rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), frq_zero],
      fun k ω ↦ ?_⟩
    cases k with
    | zero =>
      dsimp only [Stilde]
      rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), frq_zero, hx0_eq]
    | succ k =>
      cases k with
      | zero =>
        simp only [Stilde, ↓reduceIte, frq_apply, seqPrev_succ, hx0_eq, hx1_eq, x, stepPair]
      | succ m =>
        have hstep : x (m + 3) ω = (stepPair (m + 2) ω).1 -
            η • (F (stepPair (m + 2) ω).1 - γ • F (stepPair (m + 2) ω).2) := rfl
        have hSt : Stilde (m + 2) ω = F (x (m + 2) ω) - γ • F (seqPrev x (m + 2) ω) := by
          simp [Stilde, frq_apply]
        rw [hstep, hSt, hpair_snd (m + 2) ω]
  have hVR : IsUnbiasedVREstimator witnessG γ boolFiltration fairCoin x Stilde ρ C Chat Δ :=
    witness_isUnbiasedVREstimator hx0_eq hx1_eq
  have hx_sm : ∀ k, StronglyMeasurable[boolFiltration k] (x k) :=
    boolFiltration_stronglyMeasurable hx0_eq hx1_eq
  have hM : vfrM γ ρ C Chat = 233 / 24 := by
    dsimp only [γ, ρ, C, Chat]; rw [vfrM_def]; norm_num
  have hη_lo : 8 * κ / (2 * γ - 1) ≤ η := by dsimp only [κ, γ, η]; norm_num
  have hη_hi : η < 1 / (L * Real.sqrt (vfrM γ ρ C Chat)) := by
    rw [hM]; dsimp only [L, η]
    rw [lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))]
    have hsq : ((1 / 20 : ℝ) * (2 * Real.sqrt (233 / 24))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlhs : 0 ≤ (1 / 20 : ℝ) * (2 * Real.sqrt (233 / 24)) := by positivity
    nlinarith
  have hLκ : L * κ ≤ vfrDelta γ ρ C Chat :=
    (vfr_stepsize_lower_le_upper_iff (by dsimp only [γ]; norm_num) hVR.hρ_pos
      hVR.hC_nonneg hVR.hChat_nonneg (by dsimp only [L]; norm_num)).mpr (hη_lo.trans hη_hi.le)
  refine ⟨fairCoin, inferInstance, boolFiltration, witnessG, x, Stilde, L, κ, γ, η, ρ, C, Chat, Δ,
    witnessG_zero_ne_one, by norm_num, by norm_num, by norm_num, by norm_num,
    witnessG_isAveragedLipschitz, hF_nonmono, hzero, hWM, hx0_ne, hSt1_ne, hΔ1_pos,
    hVFR, hVR, hx_sm, fun _ ↦ memLp_fairCoin _, by norm_num, hη_lo, hη_hi, hLκ, fun K ↦ ?_⟩
  have hthm := theorem_3_1_vfr_convergence (by omega : 0 < 2) (by norm_num)
    witnessG_isAveragedLipschitz hzero hWM (by norm_num) (by norm_num) hVFR hVR hx_sm
    (fun _ ↦ memLp_fairCoin _) (by norm_num) hη_lo hη_hi.le K
  exact ⟨hthm.1, hthm.2.2 hη_hi⟩

private noncomputable def witnessTfun (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 10 : ℝ) * x 0, 0]

private lemma witnessTfun_isMaximalMonotone : IsMaximalMonotone (ofFun witnessTfun) := by
  have hmono : IsMonotoneOperator witnessTfun := fun x y ↦ by
    rw [inner_euclid2]
    simp only [PiLp.sub_apply, witnessTfun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_self]
    nlinarith [sq_nonneg (x 0 - y 0)]
  have hcont : Continuous witnessTfun := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖witnessTfun x - witnessTfun y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sq_euclid2, norm_sq_euclid2]
      simp only [PiLp.sub_apply, witnessTfun, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_self]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    nlinarith [norm_nonneg (witnessTfun x - witnessTfun y), norm_nonneg (x - y)]
  exact isMaximalMonotone_ofFun_of_continuous hmono hcont

/-- Joint non-vacuity witness for `theorem_4_1_vfrbs_convergence`: on `H = EuclideanSpace ℝ (Fin 2)`
with `n = 2` heterogeneous components (`G 0 ≠ G 1`), nontrivial maximally monotone `T`
(`x ↦ (x₀/10, 0)`), genuinely nonmonotone composite `G + T` satisfying the `κ`-weak Minty condition
with `κ = 1/500 > 0`, and a genuinely stochastic fair-coin VFRBS trajectory (`x 0 ≠ 0`, `v 0 ≠ 0`,
`Stilde 1 false ≠ Stilde 1 true`, `Δ 1 > 0`), all hypotheses of Theorem 4.1 hold simultaneously and
yield its concrete non-vacuous convergence bounds. -/
theorem exists_nontrivial_vfrbs_theorem_4_1_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (x v Stilde : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (L κ γ η ρ C Chat : ℝ) (Δ : ℕ → ℝ),
      G 0 ≠ G 1 ∧
      0 < L ∧ 0 < κ ∧ 1 / 2 < γ ∧ γ < 1 ∧
      IsAveragedLipschitz G L ∧
      IsMaximalMonotone T ∧
      ¬ IsSetMonotone (opAdd (ofFun (finiteSumOp G)) T) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun (finiteSumOp G)) T) ∧
      IsWeakMintyAt κ (opAdd (ofFun (finiteSumOp G)) T) 0 ∧
      x 0 false ≠ 0 ∧
      v 0 false ≠ 0 ∧
      Stilde 1 false ≠ Stilde 1 true ∧
      0 < Δ 1 ∧
      IsVFRBSTrajectory (finiteSumOp G) T γ η x v Stilde ∧
      IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ ∧
      (3 * γ - 1) * κ / (γ * (2 * γ - 1)) < η ∧
      η < 1 / (L * Real.sqrt (vfrbsM γ ρ C Chat)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (x k)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (v k)) ∧
      (∀ k, MemLp (x k) 2 μ) ∧
      (∀ k, MemLp (v k) 2 μ) ∧
      ∀ K : ℕ,
        ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω, ‖finiteSumOp G (x k ω) + v k ω‖ ^ 2 ∂μ ≤
          vfrbsTheta1 γ κ η * vfrbsR0Sq (finiteSumOp G) 0 γ η x v μ /
            (η ^ 2 * (K + 1 : ℝ))) ∧
        ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ ≤
          vfrbsTheta2 γ (vfrbsM γ ρ C Chat) L η *
            vfrbsR0Sq (finiteSumOp G) 0 γ η x v μ / (K + 1 : ℝ)) := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  let L : ℝ := 2; let κ : ℝ := 1 / 500; let γ : ℝ := 3 / 4; let η : ℝ := 1 / 20
  let ρ : ℝ := 1 / 2; let C : ℝ := 1; let Chat : ℝ := 0
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := finiteSumOp witnessG
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun witnessTfun
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
    WithLp.toLp 2 ![u 0 / (1 + γ * η * (1 / 10)), u 1]
  have hJ_spec : ∀ u : EuclideanSpace ℝ (Fin 2), J u + (γ * η) • witnessTfun (J u) = u := by
    intro u; ext i; fin_cases i
    · change u 0 / (1 + γ * η * (1 / 10)) +
          γ * η * ((1 / 10 : ℝ) * (u 0 / (1 + γ * η * (1 / 10)))) = u 0
      have hden : (1 : ℝ) + γ * η * (1 / 10) ≠ 0 := by dsimp only [γ, η]; norm_num
      field_simp [hden]; ring
    · simp [J, witnessTfun]
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x1 : EuclideanSpace ℝ (Fin 2) :=
    J (x0 - η • ((1 - γ) • F x0) + (η * (2 * γ - 1)) • witnessTfun x0)
  let e1 : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    if ω then -(1 / 10 : ℝ) • (x1 - x0) else (1 / 10 : ℝ) • (x1 - x0)
  let stepPair : ℕ → Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (fun _ ↦ (x0, x0)) fun k prev ω ↦
      match k with
      | 0 => (x1, x0)
      | 1 => (J (x1 - η • (F x1 - γ • F x0 + e1 ω) + (η * (2 * γ - 1)) • witnessTfun x1), x1)
      | _ + 2 =>
        let cur := (prev ω).1; let prv := (prev ω).2
        (J (cur - η • (F cur - γ • F prv) + (η * (2 * γ - 1)) • witnessTfun cur), cur)
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ (stepPair k ω).1
  let v : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ witnessTfun (x k ω)
  let Stilde : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    if k = 1 then frq F γ x 1 ω + e1 ω else frq F γ x k ω
  let Δ : ℕ → ℝ := fun k ↦ if k = 1 then (1 / 10 : ℝ) ^ 2 * ‖x1 - x0‖ ^ 2 else 0
  have hpair_snd : ∀ k ω, (stepPair k ω).2 = seqPrev x k ω := fun k ω ↦ by
    cases k with
    | zero => rw [seqPrev_zero]; rfl
    | succ m =>
      rw [seqPrev_succ]; cases m with
      | zero => rfl
      | succ m' => cases m' <;> rfl
  have hx0_eq : ∀ ω, x 0 ω = x0 := fun _ ↦ rfl
  have hx1_eq : ∀ ω, x 1 ω = x1 := fun _ ↦ rfl
  have hF0 : F 0 = 0 := witnessG_finiteSumOp_zero
  have hT0 : witnessTfun 0 = 0 := by ext i; fin_cases i <;> simp [witnessTfun]
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun F) T) := by
    rw [mem_zeroSet_iff]
    exact mem_opAdd_iff.mpr ⟨F 0, rfl, witnessTfun 0, rfl, by rw [hF0, hT0, add_zero]⟩
  have hnonmono : ¬ IsSetMonotone (opAdd (ofFun F) T) := by
    intro hmono
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hy_mem : F y + witnessTfun y ∈ opAdd (ofFun F) T y :=
      mem_opAdd_iff.mpr ⟨F y, rfl, witnessTfun y, rfl, rfl⟩
    have hle := (isSetMonotone_iff.mp hmono) hy_mem (mem_zeroSet_iff.mp hzero)
    rw [sub_zero, sub_zero, inner_euclid2] at hle
    simp only [y, F, witnessG_finiteSumOp, witnessTfun, PiLp.add_apply,
      planarSpiralOp_apply_zero, planarSpiralOp_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    norm_num at hle
  have hWM : IsWeakMintyAt κ (opAdd (ofFun F) T) 0 := by
    rw [isWeakMintyAt_iff]
    rintro z u hu
    rcases mem_opAdd_iff.mp hu with ⟨_, hz, w, hw, rfl⟩
    rw [mem_ofFun_iff] at hz hw; subst hz; subst hw
    rw [sub_zero, norm_sq_euclid2, inner_euclid2]
    simp only [F, witnessG_finiteSumOp, witnessTfun, PiLp.add_apply,
      planarSpiralOp_apply_zero, planarSpiralOp_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, κ]
    set a0 : ℝ := z 0; set a1 : ℝ := z 1
    have hquad : ((-1 / 1000 * a0 - 1 * a1 + 1 / 10 * a0) * a0 +
        (1 * a0 + -1 / 1000 * a1) * a1) +
        (1 / 500 : ℝ) * ((-1 / 1000 * a0 - 1 * a1 + 1 / 10 * a0) ^ 2 +
          (1 * a0 + -1 / 1000 * a1) ^ 2) =
        (1000002 / 1000000000 : ℝ) * (a1 - (200000 / 1000002 : ℝ) * a0) ^ 2 +
        (101019602 / 1000000000 - (4 / 10000) ^ 2 / (4 * (1000002 / 1000000000)) : ℝ) *
          a0 ^ 2 := by ring
    have hc1 : (0 : ℝ) ≤ 1000002 / 1000000000 := by norm_num
    have hc2 : (0 : ℝ) ≤ 101019602 / 1000000000 -
        (4 / 10000) ^ 2 / (4 * (1000002 / 1000000000)) := by norm_num
    nlinarith [sq_nonneg (a1 - (200000 / 1000002 : ℝ) * a0), sq_nonneg a0]
  have hx0_ne : x 0 false ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    change (1 : ℝ) = 0 at h0; norm_num at h0
  have hv0_ne : v 0 false ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [v, hx0_eq, witnessTfun, x0, Matrix.cons_val_zero, PiLp.zero_apply] at h0
    norm_num at h0
  have hx1_sub_x0_ne : x1 - x0 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp only [x1, x0, J, F, witnessG_finiteSumOp, witnessTfun, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, planarSpiralOp_apply_one, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply, mul_zero, add_zero, γ, η] at h1
    norm_num at h1
  have hSt1_ne : Stilde 1 false ≠ Stilde 1 true := fun h ↦ by
    have hfrq : frq F γ x 1 false = frq F γ x 1 true := by
      simp [frq_apply, seqPrev_succ, hx0_eq, hx1_eq]
    simp only [Stilde, ↓reduceIte, hfrq] at h
    have heq : e1 false = e1 true := add_left_cancel h
    simp only [e1, Bool.false_eq_true, ↓reduceIte] at heq
    have h2 : (2 / 10 : ℝ) • (x1 - x0) = 0 := by
      have : (1 / 10 : ℝ) • (x1 - x0) - -(1 / 10 : ℝ) • (x1 - x0) = 0 := sub_eq_zero.mpr heq
      convert this using 1; module
    exact hx1_sub_x0_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hΔ1_pos : 0 < Δ 1 := by
    simp only [Δ, ↓reduceIte]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hx1_sub_x0_ne))
  have hVFRBS : IsVFRBSTrajectory F T γ η x v Stilde := by
    rw [isVFRBSTrajectory_iff]
    refine ⟨fun ω ↦ by
        dsimp only [Stilde]
        rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), frq_zero],
      fun _ _ ↦ rfl, fun k ω ↦ ?_⟩
    have hfromJ : ∀ u : EuclideanSpace ℝ (Fin 2),
        x (k + 1) ω = J u →
        u = x k ω - η • Stilde k ω + (η * (2 * γ - 1)) • v k ω →
        x (k + 1) ω = x k ω - η • Stilde k ω -
          η • (γ • v (k + 1) ω - (2 * γ - 1) • v k ω) := by
      intro u hxeq hueq
      have hspec := hJ_spec u
      rw [← hxeq, hueq] at hspec
      have hv_eq : witnessTfun (x (k + 1) ω) = v (k + 1) ω := rfl
      rw [hv_eq] at hspec
      rw [eq_sub_of_add_eq hspec]; module
    cases k with
    | zero =>
      refine hfromJ _ rfl ?_
      dsimp only [Stilde, v]; rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), frq_zero, hx0_eq]
    | succ k =>
      cases k with
      | zero =>
        refine hfromJ _ rfl ?_
        simp [Stilde, frq_apply, seqPrev_succ, hx0_eq, hx1_eq, v]
      | succ m =>
        have hstep : x (m + 3) ω =
            J ((stepPair (m + 2) ω).1 - η • (F (stepPair (m + 2) ω).1 -
                γ • F (stepPair (m + 2) ω).2) +
              (η * (2 * γ - 1)) • witnessTfun (stepPair (m + 2) ω).1) := rfl
        refine hfromJ _ hstep ?_
        have hSt : Stilde (m + 2) ω = F (x (m + 2) ω) - γ • F (seqPrev x (m + 2) ω) := by
          simp [Stilde, frq_apply]
        rw [hSt, hpair_snd (m + 2) ω]
  have hVR : IsUnbiasedVREstimator witnessG γ boolFiltration fairCoin x Stilde ρ C Chat Δ :=
    witness_isUnbiasedVREstimator hx0_eq hx1_eq
  have hx_sm : ∀ k, StronglyMeasurable[boolFiltration k] (x k) :=
    boolFiltration_stronglyMeasurable hx0_eq hx1_eq
  have hv_sm : ∀ k, StronglyMeasurable[boolFiltration k] (v k) :=
    boolFiltration_stronglyMeasurable (z0 := witnessTfun x0) (z1 := witnessTfun x1)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hM : vfrbsM γ ρ C Chat = 105 / 4 := by
    dsimp only [γ, ρ, C, Chat]; rw [vfrbsM_def]; norm_num
  have hη_lo : (3 * γ - 1) * κ / (γ * (2 * γ - 1)) < η := by dsimp only [γ, κ, η]; norm_num
  have hη_hi : η < 1 / (L * Real.sqrt (vfrbsM γ ρ C Chat)) := by
    rw [hM]; dsimp only [L, η]
    rw [lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))]
    have hsq : ((1 / 20 : ℝ) * (2 * Real.sqrt (105 / 4))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlhs : 0 ≤ (1 / 20 : ℝ) * (2 * Real.sqrt (105 / 4)) := by positivity
    nlinarith
  refine ⟨fairCoin, inferInstance, boolFiltration, witnessG, T, x, v, Stilde, L, κ, γ, η, ρ, C,
    Chat, Δ, witnessG_zero_ne_one, by norm_num, by norm_num, by norm_num, by norm_num,
    witnessG_isAveragedLipschitz, witnessTfun_isMaximalMonotone, hnonmono, hzero, hWM,
    hx0_ne, hv0_ne, hSt1_ne, hΔ1_pos, hVFRBS, hVR, hη_lo, hη_hi, hx_sm, hv_sm,
    fun _ ↦ memLp_fairCoin _, fun _ ↦ memLp_fairCoin _, fun K ↦ ?_⟩
  have hthm := theorem_4_1_vfrbs_convergence (by omega : 0 < 2) (by norm_num)
    witnessG_isAveragedLipschitz (by norm_num) hWM (by norm_num) (by norm_num)
    hVFRBS hVR hη_lo hη_hi.le hx_sm hv_sm (fun _ ↦ memLp_fairCoin _) (fun _ ↦ memLp_fairCoin _) K
  exact ⟨hthm.1, hthm.2.2 hη_hi⟩

end NonVacuityWitnesses

end Papers.arxiv_2406_00937
