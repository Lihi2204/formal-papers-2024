module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v1),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import PaperLib.Probability.Concentration.HansonWright.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import TauCeti.Probability.Moments.Basic

/-!
# Decoupling and Gaussian Comparison Engine for High-Dimensional Hanson-Wright

Core algebraic, logarithmic, Gaussian quadratic-form, and Bourgain selector-decoupling lemmas
supporting the high-dimensional Hanson-Wright inequalities (`sections/hanson-wright.tex`,
`appendix/general-hdhw.tex`) in Yingru Li, *"Simple, unified analysis of Johnson-Lindenstrauss with
applications"* (`arXiv:2402.10232v1`):

1. **Hadamard setup**: `hadamardMat`, `vecQuadFormOffDiag_neg`, `vecQuadForm_eq_diag_add_offDiag`.
2. **Logarithmic bounds & Gaussian quadratic-form MGF**: `neg_half_log_one_sub_le_of_endpoint`,
   `neg_half_log_one_sub_le_three_fourths`, `neg_half_log_one_sub_le_nine_sixteenths`.
3. **Bourgain selector decoupling and block-wise MGF bound**:
   `l2_opNorm_blockRestrict_hadamard_le`, `mgf_vecQuadFormOffDiag_hadamard_le_of_block_le`.

## Source correspondence
* `sections/hanson-wright.tex`: Steps 1-5 (`\label{eq:def-S}`, `\label{eq:reduce-gaussian}`).
* `appendix/general-hdhw.tex`: Steps 1-5 (`\label{eq:def-S-g}`, `\label{eq:reduce-gaussian-g}`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2402_10232

/-! ### 1. Hadamard matrix and quadratic-form algebraic helpers -/

/-- Coordinatewise Hadamard-scaled matrix `A^b_k(i, j) = A i j * b i k * b j k`. -/
@[expose]
def hadamardMat {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i j * b i k * b j k

/-- Definitional unfolding of `hadamardMat`. -/
lemma hadamardMat_def {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) :
    hadamardMat b A k = Matrix.of fun i j ↦ A i j * b i k * b j k := rfl

/-- Entry evaluation of `hadamardMat`. -/
@[simp, grind =] lemma hadamardMat_apply {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) (i j : Fin n) :
    hadamardMat b A k i j = A i j * b i k * b j k := rfl

/-- Negating `A` negates `hadamardMat`. -/
@[simp] lemma hadamardMat_neg {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) :
    hadamardMat b (-A) k = -hadamardMat b A k := by ext i j; simp [hadamardMat_apply]

/-- When all scaling vectors `b i` are the all-ones vector, `hadamardMat b A k = A`. -/
@[simp] lemma hadamardMat_one (m n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) :
    hadamardMat (fun _ : Fin n ↦ WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))) A k = A := by
  ext i j; simp [hadamardMat_apply]

/-- Negating `A` negates `vecQuadFormOffDiag`. -/
@[simp] lemma vecQuadFormOffDiag_neg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (X : ι → EuclideanSpace ℝ κ) :
    vecQuadFormOffDiag (-A) X = -vecQuadFormOffDiag A X := by
  simp only [vecQuadFormOffDiag_def, Matrix.neg_apply, neg_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j <;> simp [hij]

/-- Splitting the full inner-product quadratic form into its diagonal and off-diagonal parts. -/
theorem vecQuadForm_eq_diag_add_offDiag {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (X : ι → EuclideanSpace ℝ κ) :
    ∑ i : ι, ∑ j : ι, A i j * ⟪X i, X j⟫_ℝ =
      (∑ i : ι, A i i * ‖X i‖ ^ 2) + vecQuadFormOffDiag A X := by
  rw [vecQuadFormOffDiag_def, show (∑ i : ι, A i i * ‖X i‖ ^ 2) =
      ∑ i : ι, ∑ j : ι, if i = j then A i j * ⟪X i, X j⟫_ℝ else 0 from
    Finset.sum_congr rfl fun i _ ↦ by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij]

/-! ### 2. Elementary logarithmic bounds and Gaussian quadratic-form MGF -/

/-- **Endpoint-to-interval bound for `-1/2 * log (1 - z)`** on `[0, z₀]`. -/
lemma neg_half_log_one_sub_le_of_endpoint {z0 c_log : ℝ} (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hend : 1 / (1 - z0) ≤ Real.exp (2 * c_log * z0)) {z : ℝ} (hz : z ∈ Set.Icc 0 z0) :
    -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z := by
  have h1z0 : 0 < 1 - z0 := sub_pos.mpr hz0_lt
  have hlog_end : -Real.log (1 - z0) ≤ 2 * c_log * z0 := by
    rw [← Real.log_inv, ← one_div]; exact (Real.log_le_iff_le_exp (by positivity)).mpr hend
  set t : ℝ := z / z0
  have ht0 : 0 ≤ t := div_nonneg hz.1 hz0_pos.le
  have hineq := strictConcaveOn_log_Ioi.concaveOn.neg.2 (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr h1z0) (sub_nonneg.mpr ((div_le_one hz0_pos).mpr hz.2)) ht0 (by ring)
  simp only [Pi.neg_apply, smul_eq_mul, Real.log_one, neg_zero, mul_zero, zero_add] at hineq
  rw [show (1 - t) * (1 : ℝ) + t * (1 - z0) = 1 - z by
    dsimp [t]; field_simp [hz0_pos.ne']; ring] at hineq
  have hle : -Real.log (1 - z) ≤ 2 * c_log * z := calc
    -Real.log (1 - z) ≤ t * (-Real.log (1 - z0)) := hineq
    _ ≤ t * (2 * c_log * z0) := mul_le_mul_of_nonneg_left hlog_end ht0
    _ = 2 * c_log * z := by dsimp [t]; field_simp [hz0_pos.ne']
  linarith

private lemma neg_half_log_one_sub_le_of_cubic {z0 c_log : ℝ} (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hc : 0 ≤ c_log) (hpoly : 1 / (1 - z0) ≤ 1 + (2 * c_log * z0) +
      (2 * c_log * z0) ^ 2 / 2 + (2 * c_log * z0) ^ 3 / 6)
    {z : ℝ} (hz : z ∈ Set.Icc 0 z0) : -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z := by
  refine neg_half_log_one_sub_le_of_endpoint hz0_pos hz0_lt ?_ hz
  have hsum := Real.sum_le_exp_of_nonneg (x := 2 * c_log * z0) (by positivity) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_succ,
    Nat.mul_succ] at hsum; linarith

/-- Elementary logarithmic bound for `z₀ = 9 / 16` and `c_log = 3 / 4`. -/
lemma neg_half_log_one_sub_le_three_fourths {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (9 / 16)) :
    -(1 / 2 : ℝ) * Real.log (1 - z) ≤ (3 / 4 : ℝ) * z :=
  neg_half_log_one_sub_le_of_cubic (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz

/-- Tightened elementary logarithmic bound for `z₀ = 21 / 100` and `c_log = 9 / 16`. -/
lemma neg_half_log_one_sub_le_nine_sixteenths {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (21 / 100)) :
    -(1 / 2 : ℝ) * Real.log (1 - z) ≤ (9 / 16 : ℝ) * z :=
  neg_half_log_one_sub_le_of_cubic (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz

private lemma ofReal_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) P)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ Real.exp (f ω)) P ∧ ∫ ω, Real.exp (f ω) ∂P ≤ C := by
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) P := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp (ofReal_integral_exp hint ▸ hle)⟩

private lemma lintegral_linear_gaussian {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ENNReal.ofReal (Real.exp ((∑ p : ι, c p ^ 2) / 2)) =
      ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (∑ p : ι, c p * g p))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (p : ι) (g : ι → ℝ) ↦ g p) γ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hcomp : iIndepFun (fun (p : ι) (g : ι → ℝ) ↦ c p * g p) γ :=
    hind.comp (fun p u ↦ c p * u) fun _ ↦ by fun_prop
  have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun hcomp (s := Finset.univ)
    (fun p _ ↦ (hasSubgaussianMGF_of_hasLaw_gaussianReal ⟨(measurable_pi_apply p).aemeasurable,
      (measurePreserving_eval _ p).map_eq⟩).const_mul (c p))
  rw [← ofReal_integral_exp (by simpa [one_mul] using hsum_sg.integrable_exp_mul 1)]; congr 1
  rw [show ∫ g : ι → ℝ, Real.exp (∑ p : ι, c p * g p) ∂γ =
      mgf (fun g : ι → ℝ ↦ ∑ p : ι, c p * g p) γ 1 by simp [mgf],
    hcomp.mgf_sum_of_aemeasurable (fun p _ ↦ ((measurable_pi_apply p).const_mul _).aemeasurable),
    Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mgf_const_mul, ← mgf_id_map (measurable_pi_apply p).aemeasurable,
    (measurePreserving_eval _ p).map_eq, mgf_id_gaussianReal]; simp [mul_one, mul_comm]

private lemma lintegral_gaussian_quadForm_psd_of_log_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {s z0 c_log : ℝ} (hs : 0 ≤ s) (hz0_lt : z0 < 1)
    (hB : 2 * s * ‖B‖ ^ 2 ≤ z0)
    (hlog : ∀ z ∈ Set.Icc 0 z0, -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z) :
    ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (s * ∑ p : ι, (∑ q : ι, B p q * g q) ^ 2))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (2 * c_log * s * ∑ p : ι, ∑ q : ι, B p q ^ 2)) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  by_cases hne : IsEmpty ι
  · simp
  set M := Bᵀ * B
  have hM_psd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hM_herm := hM_psd.isHermitian
  have hM_eig_le (k : ι) : hM_herm.eigenvalues k ≤ ‖B‖ ^ 2 := by
    have h1 := norm_le_pi_norm hM_herm.eigenvalues k
    rwa [← hM_herm.l2_opNorm_eq_norm_eigenvalues, show ‖M‖ = ‖B‖ ^ 2 by
      simpa [M, sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose_mul_self B, Real.norm_eq_abs,
      abs_of_nonneg (hM_psd.eigenvalues_nonneg k)] at h1
  have hM_mem (k : ι) : 2 * s * hM_herm.eigenvalues k ∈ Set.Icc 0 z0 :=
    ⟨mul_nonneg (by positivity) (hM_psd.eigenvalues_nonneg k),
      (mul_le_mul_of_nonneg_left (hM_eig_le k) (by positivity)).trans hB⟩
  have hM_lt (k : ι) : 2 * s * hM_herm.eigenvalues k < 1 := (hM_mem k).2.trans_lt hz0_lt
  have hstd : stdGaussian (EuclideanSpace ℝ ι) = γ.map (WithLp.toLp 2) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)]
    congr 1; funext g; ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hquad_eq (g : ι → ℝ) : ∑ p : ι, (∑ q : ι, B p q * g q) ^ 2 =
      ⟪WithLp.toLp 2 g, M.toEuclideanLin (WithLp.toLp 2 g)⟫_ℝ := by
    simp only [M, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hint_std : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (s * ⟪x, M.toEuclideanLin x⟫_ℝ)) (γ.map (WithLp.toLp 2)) :=
    hstd ▸ (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
      hM_herm s).mpr hM_lt
  rw [← ofReal_integral_exp (by simp_rw [hquad_eq]; exact (integrable_map_measure
    hint_std.aestronglyMeasurable hmeas_toLp.aemeasurable).mp hint_std)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htr : ∑ k : ι, hM_herm.eigenvalues k = ∑ p : ι, ∑ q : ι, B p q ^ 2 := by
    have h1 := hM_herm.trace_eq_sum_eigenvalues; simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← h1]; simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      sq]; exact Finset.sum_comm
  calc ∫ g : ι → ℝ, Real.exp (s * ∑ p : ι, (∑ q : ι, B p q * g q) ^ 2) ∂γ
      = ∏ k : ι, (1 - 2 * s * hM_herm.eigenvalues k) ^ (-1 / 2 : ℝ) := by
        simp_rw [hquad_eq]; rw [← TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hM_herm
          hM_lt, mgf, hstd, integral_map hmeas_toLp.aemeasurable (by fun_prop)]
    _ = Real.exp (∑ k : ι, -(1 / 2 : ℝ) * Real.log (1 - 2 * s * hM_herm.eigenvalues k)) := by
        rw [Real.exp_sum]; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Real.rpow_def_of_pos (sub_pos.mpr (hM_lt k))]; congr 1; ring
    _ ≤ Real.exp (∑ k : ι, c_log * (2 * s * hM_herm.eigenvalues k)) :=
        Real.exp_le_exp.mpr (Finset.sum_le_sum fun k _ ↦ hlog _ (hM_mem k))
    _ = Real.exp (2 * c_log * s * ∑ p : ι, ∑ q : ι, B p q ^ 2) := by
        congr 1; rw [← htr, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 3. Bourgain selector decoupling and block-wise MGF engine -/

section DecouplingEngine

variable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {P : Measure Ω}

private lemma aemeasurable_of_isSubgaussianVecK {X : Ω → EuclideanSpace ℝ (Fin m)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) : AEMeasurable X P := by
  have hcoord : AEMeasurable (fun ω (j : Fin m) ↦ X ω j) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hX.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable
  rw [show X = fun ω ↦ WithLp.toLp 2 (fun j ↦ X ω j) from rfl]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp_aemeasurable hcoord

/-- Restriction identity summing indicator entries over `Λ × Λᶜ`. -/
lemma sum_ite_mem_compl {n : ℕ} (Λ : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) =
      ∑ i ∈ Λ, ∑ j ∈ Λᶜ, f i j := by
  calc ∑ i : Fin n, ∑ j : Fin n, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0)
      = ∑ i : Fin n, if i ∈ Λ then ∑ j : Fin n, (if j ∈ Λᶜ then f i j else 0) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i ∈ Λ
          · simp only [hi, true_and, ↓reduceIte]
          · simp [hi]
    _ = ∑ i ∈ Λ, ∑ j ∈ Λᶜ, f i j := by
        simp_rw [← Finset.sum_filter]
        rw [show Finset.univ.filter (fun i : Fin n ↦ i ∈ Λ) = Λ by ext; simp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show Finset.univ.filter (fun j : Fin n ↦ j ∈ Λᶜ) = Λᶜ by ext; simp]

private lemma four_mul_sum_selector_finset_eq_card {i j : Fin n} (hij : i ≠ j) :
    4 * (∑ Λ : Finset (Fin n), if i ∈ Λ ∧ j ∈ Λᶜ then (1 : ℝ) else 0) =
      (Fintype.card (Finset (Fin n)) : ℝ) := by
  let flip (k : Fin n) : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨(symmDiff · {k}), (symmDiff · {k}), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hfl (p q : Finset (Fin n) → Prop) [DecidablePred p] [DecidablePred q] (k : Fin n)
      (h : ∀ Λ, p (flip k Λ) ↔ q Λ) :
      (∑ Λ : Finset (Fin n), if p Λ then (1 : ℝ) else 0) =
        ∑ Λ : Finset (Fin n), if q Λ then 1 else 0 := by
    rw [← Equiv.sum_comp (flip k)]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [h]
  have hff := hfl (fun Λ ↦ i ∉ Λ ∧ j ∉ Λ) (fun Λ ↦ i ∈ Λ ∧ j ∉ Λ) i
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij.symm]
  have htt := hfl (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ) (fun Λ ↦ i ∈ Λ ∧ j ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij]
  have hft := (hfl (fun Λ ↦ i ∉ Λ ∧ j ∈ Λ) (fun Λ ↦ i ∉ Λ ∧ j ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij]).trans hff
  simp only [Finset.mem_compl]
  calc 4 * (∑ Λ : Finset (Fin n), if i ∈ Λ ∧ j ∉ Λ then (1 : ℝ) else 0)
      = ∑ Λ : Finset (Fin n), ((if i ∈ Λ ∧ j ∉ Λ then (1 : ℝ) else 0) +
          (if i ∉ Λ ∧ j ∉ Λ then 1 else 0) +
          (if i ∈ Λ ∧ j ∈ Λ then 1 else 0) + (if i ∉ Λ ∧ j ∈ Λ then 1 else 0)) := by
        simp_rw [Finset.sum_add_distrib]; rw [hff, htt, hft]; ring
    _ = (Fintype.card (Finset (Fin n)) : ℝ) := by
        rw [show (Fintype.card (Finset (Fin n)) : ℝ) = ∑ _Λ : Finset (Fin n), (1 : ℝ) by simp]
        exact Finset.sum_congr rfl fun Λ _ ↦ by
          by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ <;> simp [hi, hj]

private lemma exp_vecQuadFormOffDiag_le_avg (A : Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    Real.exp (lam * vecQuadFormOffDiag A Y) ≤ (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ *
      ∑ Λ : Finset (Fin n), Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * ⟪Y i, Y j⟫_ℝ) := by
  have hc : (0 : ℝ) < (Fintype.card (Finset (Fin n)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : vecQuadFormOffDiag A Y = (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ *
      ∑ Λ : Finset (Fin n), 4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * ⟪Y i, Y j⟫_ℝ := by
    rw [eq_inv_mul_iff_mul_eq₀ hc.ne', vecQuadFormOffDiag_def, Finset.mul_sum,
      show (∑ Λ : Finset (Fin n), 4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * ⟪Y i, Y j⟫_ℝ) =
        ∑ Λ : Finset (Fin n), ∑ i : Fin n, ∑ j : Fin n,
          4 * (if i ∈ Λ ∧ j ∈ Λᶜ then A i j * ⟪Y i, Y j⟫_ℝ else 0) from
        Finset.sum_congr rfl fun Λ _ ↦ by
          rw [← sum_ite_mem_compl Λ (fun i j ↦ A i j * ⟪Y i, Y j⟫_ℝ), Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      rw [← four_mul_sum_selector_finset_eq_card hij, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun Λ _ ↦ by by_cases h : i ∈ Λ ∧ j ∈ Λᶜ <;> simp [h]
  rw [havg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hj := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Finset (Fin n))))
    (w := fun _ ↦ (Fintype.card (Finset (Fin n)) : ℝ)⁻¹)
    (p := fun Λ ↦ 4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * ⟪Y i, Y j⟫_ℝ)
    (fun _ _ ↦ by positivity) (by simp) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  exact (le_of_eq (congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring))).trans hj

private lemma l2_opNorm_blockDiagonal_le (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {L : ℝ} (hL_nonneg : 0 ≤ L) (hL : ∀ k, ‖M k‖ ≤ L) :
    ‖Matrix.of (fun (p q : Fin m × Fin n) ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0)‖ ≤ L := by
  set M_big : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hL_nonneg fun x ↦
    le_of_sq_le_sq ?_ (mul_nonneg hL_nonneg (norm_nonneg x))
  have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M_big) x‖ ^ 2 =
      ∑ k : Fin m, ‖WithLp.toLp 2 (M k *ᵥ (fun j ↦ x (k, j)))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [M_big, Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Real.norm_eq_abs, sq_abs]
    congr 1; rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [Ne.symm hk']) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hxsq : ‖x‖ ^ 2 = ∑ k : Fin m, ‖WithLp.toLp 2 (fun j : Fin n ↦ x (k, j))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
  rw [hsq, mul_pow, hxsq, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  have hksq := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec (M k) (WithLp.toLp 2 (fun j : Fin n ↦ x (k, j)))) 2
  rw [mul_pow] at hksq
  exact hksq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL k) 2)
    (sq_nonneg _))

private lemma l2_opNorm_blockRestrict_le (M : Matrix (Fin n) (Fin n) ℝ) (Λ : Finset (Fin n)) :
    ‖Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then M i j else 0)‖ ≤ ‖M‖ := by
  let d (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i : Fin n ↦ if i ∈ S then 1 else 0
  have hd (S : Finset (Fin n)) : ‖d S‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; split_ifs <;> norm_num
  rw [show Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then M i j else 0) =
      d Λ * M * d Λᶜ by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, d, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq']; by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λᶜ <;> simp [hi, hj]]
  refine ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans ?_
  calc (‖d Λ‖ * ‖M‖) * ‖d Λᶜ‖ ≤ (1 * ‖M‖) * 1 := by gcongr; exacts [hd Λ, hd Λᶜ]
    _ = ‖M‖ := by ring

/-- Operator norm of any `(Λ, Λᶜ)` block restriction of `hadamardMat b A k` is bounded by both
`‖hadamardMat b A k‖` and `‖(hadamardMat b A k).offDiagPart‖`. -/
lemma l2_opNorm_blockRestrict_hadamard_le {m n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) (Λ : Finset (Fin n)) :
    ‖Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then hadamardMat b A k i j else 0)‖ ≤
      min ‖hadamardMat b A k‖ ‖(hadamardMat b A k).offDiagPart‖ := by
  refine le_min (l2_opNorm_blockRestrict_le (hadamardMat b A k) Λ) ?_
  rw [show Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then hadamardMat b A k i j else 0) =
      Matrix.of (fun i j : Fin n ↦
        if i ∈ Λ ∧ j ∈ Λᶜ then (hadamardMat b A k).offDiagPart i j else 0) by
    ext i j; simp only [Matrix.of_apply]; split_ifs with h
    · exact (Matrix.offDiagPart_apply_of_ne _
        (ne_of_mem_of_not_mem h.1 (Finset.mem_compl.mp h.2))).symm
    · rfl]
  exact l2_opNorm_blockRestrict_le (hadamardMat b A k).offDiagPart Λ

private lemma lintegral_exp_sum_inner_le {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    {K : Fin n → ℝ≥0} (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (u : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i : Fin n, ⟪u i, X i ω⟫_ℝ)) ∂P ≤
      ENNReal.ofReal (Real.exp ((∑ i : Fin n, ‖u i‖ ^ 2 * (K i : ℝ) ^ 2) / 2)) := by
  have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun (hindep.comp (fun i x ↦ ⟪u i, x⟫_ℝ)
    fun i ↦ (innerSL ℝ (u i)).continuous.measurable) (s := Finset.univ)
    (fun i _ ↦ (hX i).hasSubgaussianMGF_inner (u i))
  have hmgf := hsum_sg.mgf_le 1
  simp only [mgf, one_mul, one_pow, mul_one, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow,
    coe_nnNorm] at hmgf
  rw [← ofReal_integral_exp (by simpa [one_mul] using hsum_sg.integrable_exp_mul 1)]
  exact ENNReal.ofReal_le_ofReal hmgf

section BlockEngine
variable {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}

private lemma decoupled_hadamard_exp_bound_of_block_le (hindep : iIndepFun X P)
    (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P) (hKmax : ∀ i, K i ≤ Kmax)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin n) ℝ)
    (Λ : Finset (Fin n)) {lam z0 c_log L_block F_block : ℝ} (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hL_nonneg : 0 ≤ L_block)
    (hlog : ∀ z ∈ Set.Icc 0 z0, -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z)
    (hB_op : ∀ k : Fin m,
      ‖Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then hadamardMat b A k i j else 0)‖ ≤
        L_block)
    (hB_frob : ∑ k : Fin m, ∑ i ∈ Λ, ∑ j ∈ Λᶜ, hadamardMat b A k i j ^ 2 ≤ F_block)
    (hlam : 4 * (Kmax : ℝ) ^ 2 * L_block * |lam| ≤ Real.sqrt z0) :
    Integrable (fun p : Ω × Ω ↦ Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
        ⟪WithLp.toLp 2 (fun k ↦ b i k * X i p.1 k),
          WithLp.toLp 2 (fun k ↦ b j k * X j p.2 k)⟫_ℝ)) (P.prod P) ∧
      ∫ p : Ω × Ω, Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
          ⟪WithLp.toLp 2 (fun k ↦ b i k * X i p.1 k),
            WithLp.toLp 2 (fun k ↦ b j k * X j p.2 k)⟫_ℝ) ∂(P.prod P) ≤
        Real.exp (16 * c_log * lam ^ 2 * ((Kmax : ℝ) ^ 4 * F_block)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let B (k : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then hadamardMat b A k i j else 0
  let M (k : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (K i : ℝ) * B k i j * (K j : ℝ)
  let M_big : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0
  set γ : Measure ((Fin m × Fin n) → ℝ) := Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1
  have hc_log_nonneg : 0 ≤ c_log := by
    have h1 := hlog z0 ⟨hz0_pos.le, le_rfl⟩
    have hlog_neg : Real.log (1 - z0) < 0 := Real.log_neg (by linarith) (by linarith)
    nlinarith
  have hmeas_X (i : Fin n) : AEMeasurable (X i) P := aemeasurable_of_isSubgaussianVecK (hX i)
  have hmeas_coord (i : Fin n) (k : Fin m) : AEMeasurable (fun ω ↦ X i ω k) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).measurable.comp_aemeasurable (hmeas_X i)
  have hinner_eq (ω₁ ω₂ : Ω) : 4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
        ⟪WithLp.toLp 2 (fun k ↦ b i k * X i ω₁ k),
          WithLp.toLp 2 (fun k ↦ b j k * X j ω₂ k)⟫_ℝ =
      ∑ j : Fin n, ⟪WithLp.toLp 2 (fun k ↦ 4 * lam * ∑ i : Fin n, B k i j * X i ω₁ k),
        X j ω₂⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; rw [Finset.mul_sum]
    calc ∑ i ∈ Λ, 4 * lam * ∑ j ∈ Λᶜ, A i j * ∑ k : Fin m, (b j k * X j ω₂ k) * (b i k * X i ω₁ k)
        = ∑ i ∈ Λ, ∑ j ∈ Λᶜ, ∑ k : Fin m,
            4 * lam * (A i j * b i k * b j k) * X i ω₁ k * X j ω₂ k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j ∈ Λᶜ, ∑ i ∈ Λ, ∑ k : Fin m,
            4 * lam * hadamardMat b A k i j * X i ω₁ k * X j ω₂ k := by rw [Finset.sum_comm]; rfl
      _ = ∑ j : Fin n, ∑ k : Fin m,
            X j ω₂ k * (4 * lam * ∑ i : Fin n, B k i j * X i ω₁ k) := by
          rw [← Finset.univ_inter Λᶜ, ← Finset.sum_ite_mem]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : j ∈ Λᶜ
          · simp only [hj, ↓reduceIte]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
            rw [← Finset.univ_inter Λ, ← Finset.sum_ite_mem]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ Λ
            · simp only [hi, hj, and_self, ↓reduceIte, B, Matrix.of_apply]; ring
            · simp only [hi, false_and, ↓reduceIte, B, Matrix.of_apply, zero_mul, mul_zero]
          · simp only [hj, ↓reduceIte]
            refine (Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ (mul_eq_zero_of_right _
              (Finset.sum_eq_zero fun i _ ↦ ?_))).symm
            simp only [hj, and_false, ↓reduceIte, B, Matrix.of_apply, zero_mul]
  have hmeas_prod : AEMeasurable (fun p : Ω × Ω ↦ Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
      A i j * ⟪WithLp.toLp 2 (fun k ↦ b i k * X i p.1 k),
        WithLp.toLp 2 (fun k ↦ b j k * X j p.2 k)⟫_ℝ)) (P.prod P) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine ((Finset.aemeasurable_fun_sum Λ fun i _ ↦ Finset.aemeasurable_fun_sum Λᶜ fun j _ ↦
      (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        (((hmeas_coord j k).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).const_mul (b j k)).mul
          (((hmeas_coord i k).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).const_mul (b i k))).const_mul
        (A i j)).const_mul _).exp
  refine integrable_and_integral_exp_of_lintegral_le (Real.exp_nonneg _) hmeas_prod ?_
  rw [lintegral_prod _ hmeas_prod.ennreal_ofReal]
  have hinner (ω₁ : Ω) :
      ∫⁻ ω₂, ENNReal.ofReal (Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
          ⟪WithLp.toLp 2 (fun k ↦ b i k * X i ω₁ k),
            WithLp.toLp 2 (fun k ↦ b j k * X j ω₂ k)⟫_ℝ)) ∂P ≤
        ∫⁻ g : (Fin m × Fin n) → ℝ, ENNReal.ofReal (Real.exp (∑ i : Fin n,
          ⟪WithLp.toLp 2 (fun k ↦ 4 * lam * ∑ j : Fin n, B k i j * (K j : ℝ) * g (k, j)),
            X i ω₁⟫_ℝ)) ∂γ := by
    simp_rw [hinner_eq ω₁]
    let u (j : Fin n) : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun k ↦ 4 * lam * ∑ i : Fin n, B k i j * X i ω₁ k)
    let c (p : Fin m × Fin n) : ℝ := 4 * lam * (K p.2 : ℝ) * ∑ i : Fin n, B p.1 i p.2 * X i ω₁ p.1
    have hcsum : (∑ j : Fin n, ‖u j‖ ^ 2 * (K j : ℝ) ^ 2) / 2 =
        (∑ p : Fin m × Fin n, c p ^ 2) / 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [u, c, Real.norm_eq_abs, sq_abs]; ring
    refine (lintegral_exp_sum_inner_le hindep hX u).trans ?_
    rw [hcsum, lintegral_linear_gaussian c]; refine le_of_eq (lintegral_congr fun g ↦ ?_); congr 2
    simp only [c, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ p : Fin m × Fin n,
          (4 * lam * (K p.2 : ℝ) * ∑ i : Fin n, B p.1 i p.2 * X i ω₁ p.1) * g p
        = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            4 * lam * (K j : ℝ) * B k i j * X i ω₁ k * g (k, j) := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, ∑ k : Fin m,
            X i ω₁ k * (4 * lam * ∑ j : Fin n, B k i j * (K j : ℝ) * g (k, j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmeas_swap : AEMeasurable (fun p : Ω × ((Fin m × Fin n) → ℝ) ↦ ENNReal.ofReal (Real.exp
      (∑ i : Fin n, ⟪WithLp.toLp 2 (fun k ↦ 4 * lam * ∑ j : Fin n, B k i j * (K j : ℝ) *
        p.2 (k, j)), X i p.1⟫_ℝ))) (P.prod γ) :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        ((hmeas_coord i k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (by fun_prop : Measurable fun p : Ω × ((Fin m × Fin n) → ℝ) ↦
            4 * lam * ∑ j : Fin n, B k i j * (K j : ℝ) *
              p.2 (k, j)).aemeasurable).exp).ennreal_ofReal
  have hM_op (k : Fin m) : ‖M k‖ ≤ (Kmax : ℝ) ^ 2 * L_block := by
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i : Fin n ↦ (K i : ℝ)
    have hD : ‖D‖ ≤ (Kmax : ℝ) := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg Kmax.coe_nonneg]
      intro i; rw [Real.norm_of_nonneg (K i).coe_nonneg]; exact hKmax i
    rw [show M k = D * B k * D by ext i j; simp [M, D, Matrix.mul_apply, Matrix.diagonal_apply]]
    exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans
      (calc (‖D‖ * ‖B k‖) * ‖D‖ ≤ ((Kmax : ℝ) * L_block) * (Kmax : ℝ) := by gcongr; exact hB_op k
        _ = (Kmax : ℝ) ^ 2 * L_block := by ring)
  have hMbig_op : ‖M_big‖ ≤ (Kmax : ℝ) ^ 2 * L_block :=
    l2_opNorm_blockDiagonal_le M (by positivity) hM_op
  have hMbig_2s : 2 * (8 * lam ^ 2) * ‖M_big‖ ^ 2 ≤ z0 := by
    have h2 := pow_le_pow_left₀ (by positivity) hlam 2; rw [Real.sq_sqrt hz0_pos.le] at h2
    calc 2 * (8 * lam ^ 2) * ‖M_big‖ ^ 2
        ≤ 2 * (8 * lam ^ 2) * ((Kmax : ℝ) ^ 2 * L_block) ^ 2 := by gcongr
      _ = (4 * (Kmax : ℝ) ^ 2 * L_block * |lam|) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
      _ ≤ z0 := h2
  have hMbig_frob : ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, M_big p q ^ 2 ≤
      (Kmax : ℝ) ^ 4 * F_block := by
    rw [Fintype.sum_prod_type]
    have hinner_frob (k : Fin m) :
        ∑ i : Fin n, ∑ q : Fin m × Fin n, M_big (k, i) q ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, M k i j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k
        (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [M_big, hk'.symm])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [M_big]
    simp_rw [hinner_frob]
    refine (?_ : _ ≤ (Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
        hadamardMat b A k i j ^ 2).trans (mul_le_mul_of_nonneg_left hB_frob (by positivity))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← sum_ite_mem_compl Λ (fun i j ↦ hadamardMat b A k i j ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [M, Matrix.of_apply, B, Finset.mem_compl]; split_ifs with h
    · have hKi : (K i : ℝ) ≤ (Kmax : ℝ) := hKmax i
      have hKj : (K j : ℝ) ≤ (Kmax : ℝ) := hKmax j
      rw [show ((K i : ℝ) * hadamardMat b A k i j * (K j : ℝ)) ^ 2 =
          ((K i : ℝ) * (K j : ℝ)) ^ 2 * hadamardMat b A k i j ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hKK : (K i : ℝ) * (K j : ℝ) ≤ (Kmax : ℝ) ^ 2 := by
        nlinarith [(K i).coe_nonneg, (K j).coe_nonneg]
      simpa [mul_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity) hKK 2
    · simp
  calc ∫⁻ ω₁, ∫⁻ ω₂, ENNReal.ofReal (Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
          ⟪WithLp.toLp 2 (fun k ↦ b i k * X i ω₁ k),
            WithLp.toLp 2 (fun k ↦ b j k * X j ω₂ k)⟫_ℝ)) ∂P ∂P
      ≤ ∫⁻ g : (Fin m × Fin n) → ℝ, ∫⁻ ω₁, ENNReal.ofReal (Real.exp (∑ i : Fin n,
          ⟪WithLp.toLp 2 (fun k ↦ 4 * lam * ∑ j : Fin n, B k i j * (K j : ℝ) * g (k, j)),
            X i ω₁⟫_ℝ)) ∂P ∂γ :=
        (lintegral_mono hinner).trans_eq (lintegral_lintegral_swap hmeas_swap)
    _ ≤ ∫⁻ g : (Fin m × Fin n) → ℝ, ENNReal.ofReal (Real.exp ((8 * lam ^ 2) *
          ∑ p : Fin m × Fin n, (∑ q : Fin m × Fin n, M_big p q * g q) ^ 2)) ∂γ :=
        lintegral_mono fun g ↦ (lintegral_exp_sum_inner_le hindep hX _).trans_eq (by
          congr 2; rw [Finset.sum_div, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [Real.norm_eq_abs, sq_abs]
          rw [show ∑ q : Fin m × Fin n, M_big (k, i) q * g q = ∑ j : Fin n, M k i j * g (k, j) by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single k
              (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [M_big, hk'.symm])
              (fun hk ↦ absurd (Finset.mem_univ k) hk)]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [M_big],
            show ∑ j : Fin n, M k i j * g (k, j) =
                (K i : ℝ) * ∑ j : Fin n, B k i j * (K j : ℝ) * g (k, j) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                simp only [M, Matrix.of_apply]; ring]; ring)
    _ ≤ ENNReal.ofReal (Real.exp (2 * c_log * (8 * lam ^ 2) *
          ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, M_big p q ^ 2)) :=
        lintegral_gaussian_quadForm_psd_of_log_le M_big (by positivity) hz0_lt hMbig_2s hlog
    _ ≤ ENNReal.ofReal (Real.exp (16 * c_log * lam ^ 2 * ((Kmax : ℝ) ^ 4 * F_block))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
          rw [show 2 * c_log * (8 * lam ^ 2) = 16 * c_log * lam ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hMbig_frob (by positivity)))

private lemma selector_coupled_eq_decoupled_hadamard (hindep : iIndepFun X P)
    (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P) (hKmax : ∀ i, K i ≤ Kmax)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin n) ℝ)
    (Λ : Finset (Fin n)) {lam z0 c_log L_block F_block : ℝ} (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hL_nonneg : 0 ≤ L_block)
    (hlog : ∀ z ∈ Set.Icc 0 z0, -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z)
    (hB_op : ∀ k : Fin m,
      ‖Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then hadamardMat b A k i j else 0)‖ ≤
        L_block)
    (hB_frob : ∑ k : Fin m, ∑ i ∈ Λ, ∑ j ∈ Λᶜ, hadamardMat b A k i j ^ 2 ≤ F_block)
    (hlam : 4 * (Kmax : ℝ) ^ 2 * L_block * |lam| ≤ Real.sqrt z0) :
    Integrable (fun ω ↦ Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
        ⟪WithLp.toLp 2 (fun k ↦ b i k * X i ω k),
          WithLp.toLp 2 (fun k ↦ b j k * X j ω k)⟫_ℝ)) P ∧
      ∫ ω, Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
          ⟪WithLp.toLp 2 (fun k ↦ b i k * X i ω k),
            WithLp.toLp 2 (fun k ↦ b j k * X j ω k)⟫_ℝ) ∂P =
        ∫ p : Ω × Ω, Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
          ⟪WithLp.toLp 2 (fun k ↦ b i k * X i p.1 k),
            WithLp.toLp 2 (fun k ↦ b j k * X j p.2 k)⟫_ℝ) ∂(P.prod P) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Λ' : Finset (Fin n) := Λᶜ
  have hmeas_X (i : Fin n) : AEMeasurable (X i) P := aemeasurable_of_isSubgaussianVecK (hX i)
  have hm (S : Finset (Fin n)) : AEMeasurable (fun ω (i : S) ↦ X i.1 ω) P :=
    AEMeasurable.of_eval fun i ↦ hmeas_X i.1
  let φ : (Λ → EuclideanSpace ℝ (Fin m)) × (Λ' → EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun uv ↦ Real.exp (4 * lam * ∑ i : Λ, ∑ j : Λ', A i.1 j.1 *
      ⟪WithLp.toLp 2 (fun k ↦ b i.1 k * uv.1 i k),
        WithLp.toLp 2 (fun k ↦ b j.1 k * uv.2 j k)⟫_ℝ)
  have hφ_meas : Measurable φ := by
    simp only [φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact (by fun_prop : Continuous fun uv :
      (Λ → EuclideanSpace ℝ (Fin m)) × (Λ' → EuclideanSpace ℝ (Fin m)) ↦
        Real.exp (4 * lam * ∑ i : Λ, ∑ j : Λ', A i.1 j.1 *
          ∑ k : Fin m, (b j.1 k * uv.2 j k) * (b i.1 k * uv.1 i k))).measurable
  have hid : IdentDistrib (φ ∘ fun ω ↦ (fun i : Λ ↦ X i.1 ω, fun j : Λ' ↦ X j.1 ω))
      (φ ∘ fun p : Ω × Ω ↦ (fun i : Λ ↦ X i.1 p.1, fun j : Λ' ↦ X j.1 p.2)) P (P.prod P) :=
    IdentDistrib.comp ⟨(hm Λ).prodMk (hm Λ'),
      ((hm Λ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        ((hm Λ').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd), by
      rw [(hindep.indepFun_finset₀ Λ Λ' disjoint_compl_right hmeas_X).map_prod_eq_prod_map_map
          (hm Λ) (hm Λ'),
        Measure.map_prod_map_of_aemeasurable _ _ (hm Λ) (hm Λ')]; rfl⟩ hφ_meas
  have hsum (u v : Fin n → EuclideanSpace ℝ (Fin m)) :
      φ (fun i : Λ ↦ u i.1, fun j : Λ' ↦ v j.1) =
        Real.exp (4 * lam * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
          ⟪WithLp.toLp 2 (fun k ↦ b i k * u i k),
            WithLp.toLp 2 (fun k ↦ b j k * v j k)⟫_ℝ) := by
    change Real.exp (4 * lam * ∑ i : Λ, ∑ j : Λ', A i.1 j.1 *
        ⟪WithLp.toLp 2 (fun k ↦ b i.1 k * u i.1 k),
          WithLp.toLp 2 (fun k ↦ b j.1 k * v j.1 k)⟫_ℝ) = _
    congr 2
    calc ∑ i : Λ, ∑ j : Λ', A i.1 j.1 *
          ⟪WithLp.toLp 2 (fun k ↦ b i.1 k * u i.1 k),
            WithLp.toLp 2 (fun k ↦ b j.1 k * v j.1 k)⟫_ℝ
        = ∑ i : Λ, ∑ j ∈ Λ', A i.1 j *
          ⟪WithLp.toLp 2 (fun k ↦ b i.1 k * u i.1 k),
            WithLp.toLp 2 (fun k ↦ b j k * v j k)⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort Λ' (fun j ↦ A i.1 j *
            ⟪WithLp.toLp 2 (fun k ↦ b i.1 k * u i.1 k),
              WithLp.toLp 2 (fun k ↦ b j k * v j k)⟫_ℝ)
      _ = ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j *
          ⟪WithLp.toLp 2 (fun k ↦ b i k * u i k),
            WithLp.toLp 2 (fun k ↦ b j k * v j k)⟫_ℝ :=
          Finset.sum_coe_sort Λ (fun i ↦ ∑ j ∈ Λᶜ, A i j *
            ⟪WithLp.toLp 2 (fun k ↦ b i k * u i k),
              WithLp.toLp 2 (fun k ↦ b j k * v j k)⟫_ℝ)
  rw [show (φ ∘ fun ω ↦ (fun i : Λ ↦ X i.1 ω, fun j : Λ' ↦ X j.1 ω)) = _ from
      funext fun ω ↦ hsum (X · ω) (X · ω),
    show (φ ∘ fun p : Ω × Ω ↦ (fun i : Λ ↦ X i.1 p.1, fun j : Λ' ↦ X j.1 p.2)) = _ from
      funext fun p ↦ hsum (X · p.1) (X · p.2)] at hid
  have hdec := decoupled_hadamard_exp_bound_of_block_le hindep hX hKmax b A Λ hz0_pos hz0_lt
    hL_nonneg hlog hB_op hB_frob hlam
  exact ⟨hid.integrable_iff.mpr hdec.1, hid.integral_eq⟩

/-- **Block-wise Hadamard HDHW MGF engine** via Bourgain selector decoupling and Gaussian
comparison under uniform `(Λ, Λᶜ)` operator-norm and Frobenius block bounds. -/
theorem mgf_vecQuadFormOffDiag_hadamard_le_of_block_le (hindep : iIndepFun X P)
    (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P) (hKmax : ∀ i, K i ≤ Kmax)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin n) ℝ)
    {lam z0 c_log L_block F_block : ℝ} (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hL_nonneg : 0 ≤ L_block)
    (hlog : ∀ z ∈ Set.Icc 0 z0, -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z)
    (hB_op : ∀ (Λ : Finset (Fin n)) (k : Fin m),
      ‖Matrix.of (fun i j : Fin n ↦ if i ∈ Λ ∧ j ∈ Λᶜ then hadamardMat b A k i j else 0)‖ ≤
        L_block)
    (hB_frob : ∀ Λ : Finset (Fin n),
      ∑ k : Fin m, ∑ i ∈ Λ, ∑ j ∈ Λᶜ, hadamardMat b A k i j ^ 2 ≤ F_block)
    (hlam : 4 * (Kmax : ℝ) ^ 2 * L_block * |lam| ≤ Real.sqrt z0) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag A
          (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))) ∂P ≤
        Real.exp (16 * c_log * lam ^ 2 * ((Kmax : ℝ) ^ 4 * F_block)) := by
  have hc : (0 : ℝ) < (Fintype.card (Finset (Fin n)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmeas_X (i : Fin n) : AEMeasurable (X i) P := aemeasurable_of_isSubgaussianVecK (hX i)
  have hmeas_coord (i : Fin n) (k : Fin m) : AEMeasurable (fun ω ↦ X i ω k) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).measurable.comp_aemeasurable (hmeas_X i)
  have hmeas_S : AEMeasurable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A
      (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)))) P := by
    simp_rw [vecQuadFormOffDiag_def]
    refine ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_).const_mul lam).exp
    by_cases hij : i = j
    · subst hij; simp [aemeasurable_const]
    · simp only [hij, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        ((hmeas_coord j k).const_mul (b j k)).mul
          ((hmeas_coord i k).const_mul (b i k))).const_mul (A i j)
  have hdec (Λ : Finset (Fin n)) := decoupled_hadamard_exp_bound_of_block_le hindep hX hKmax b A Λ
    hz0_pos hz0_lt hL_nonneg hlog (hB_op Λ) (hB_frob Λ) hlam
  have hcoup (Λ : Finset (Fin n)) := selector_coupled_eq_decoupled_hadamard hindep hX hKmax b A Λ
    hz0_pos hz0_lt hL_nonneg hlog (hB_op Λ) (hB_frob Λ) hlam
  have hint_S : Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A
      (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)))) P :=
    Integrable.mono' ((integrable_finsetSum Finset.univ fun Λ _ ↦ (hcoup Λ).1).const_mul _)
      hmeas_S.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact exp_vecQuadFormOffDiag_le_avg A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))
          lam)
  refine ⟨hint_S, ?_⟩
  have havg_le : ∫ ω, Real.exp (lam * vecQuadFormOffDiag A
      (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))) ∂P ≤
      (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ * ∑ _Λ : Finset (Fin n),
        Real.exp (16 * c_log * lam ^ 2 * ((Kmax : ℝ) ^ 4 * F_block)) := by
    refine (integral_mono hint_S
      ((integrable_finsetSum Finset.univ fun Λ _ ↦ (hcoup Λ).1).const_mul _)
      (fun ω ↦ exp_vecQuadFormOffDiag_le_avg A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)) lam)).trans ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun Λ _ ↦ (hcoup Λ).1]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Λ _ ↦ (hcoup Λ).2.symm ▸ (hdec Λ).2)
      (by positivity)
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc.ne'] using havg_le

end BlockEngine
end DecouplingEngine

end Papers.arxiv_2402_10232
