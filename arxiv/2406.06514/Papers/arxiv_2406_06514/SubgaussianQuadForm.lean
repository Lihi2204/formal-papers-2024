module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v1),
   https://arxiv.org/abs/2406.06514v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Subgaussian Quadratic Form Concentration (Hsu–Kakade–Zhang Tail)

Self-contained spectral identities and Hsu–Kakade–Zhang quadratic-form concentration inequality
for subgaussian random vectors on `EuclideanSpace ℝ (Fin N)`, built directly on `Mathlib` and
`TauCeti` under standard Lean axioms for the frequentist RKHS confidence bounds of
`arXiv:2406.06514v1`.

## Main declarations

* `Papers.arxiv_2406_06514.norm_toLp_mulVec_sq`
* `Papers.arxiv_2406_06514.hermitian_norm_eigenvalues_eq_l2_opNorm`
* `Papers.arxiv_2406_06514.hermitian_sum_sq_eigenvalues_eq_trace_sq`
* `Papers.arxiv_2406_06514.hasSubgaussianMGF_inner_of_iIndepFun`
* `Papers.arxiv_2406_06514.quadForm_measureReal_gt_le_of_hasSubgaussianMGF`
-/

public section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2406_06514

/-! ### 1. Matrix Spectral and Quadratic-Form Identities -/

/-- Squared Euclidean norm of `A *ᵥ x` as the quadratic form `x ⬝ᵥ ((Aᵀ * A) *ᵥ x)`. -/
lemma norm_toLp_mulVec_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x)
  calc (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
      = (x ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ x) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := (Matrix.dotProduct_mulVec x Aᵀ (A *ᵥ x)).symm
    _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by rw [Matrix.mulVec_mulVec]

/-- For a real symmetric matrix `B`, the supremum norm of its eigenvalues equals its `L²`
operator norm `‖B‖`. -/
lemma hermitian_norm_eigenvalues_eq_l2_opNorm {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsHermitian) :
    ‖hB.eigenvalues‖ = ‖B‖ :=
  hB.l2_opNorm_eq_norm_eigenvalues.symm

/-- For a real symmetric matrix `B`, the sum of squared eigenvalues equals `(B ^ 2).trace`. -/
lemma hermitian_sum_sq_eigenvalues_eq_trace_sq {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsHermitian) :
    ∑ i : Fin N, hB.eigenvalues i ^ 2 = (B ^ 2).trace := by
  let U : Matrix (Fin N) (Fin N) ℝ := hB.eigenvectorUnitary
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal hB.eigenvalues
  have hB_eq : B = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hUU : star U * U = 1 := hB.eigenvectorUnitary.2.1
  have hB2 : B ^ 2 = U * (D * D) * star U := by
    calc B ^ 2 = B * B := sq B
      _ = (U * D * star U) * (U * D * star U) := by rw [hB_eq]
      _ = U * (D * ((star U * U) * D)) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.one_mul]
  have htr : (B ^ 2).trace = (D * D).trace := by
    rw [hB2, Matrix.trace_mul_comm (U * (D * D)) (star U), ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [htr]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]

/-! ### 2. Subgaussian Linear Projections of Independent Coordinates -/

/-- Any linear projection `ω ↦ ⟪α, (ε · ω)⟫_ℝ` of independent `c`-subgaussian coordinates is
`(‖α‖₊ ^ 2 * c)`-subgaussian. -/
theorem hasSubgaussianMGF_inner_of_iIndepFun {Ω : Type*} {N : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : Fin N → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ε P) {c : ℝ≥0}
    (hε : ∀ i, ProbabilityTheory.HasSubgaussianMGF (ε i) c P)
    (α : EuclideanSpace ℝ (Fin N)) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun ω ↦ ⟪α, (WithLp.toLp 2 fun i ↦ ε i ω : EuclideanSpace ℝ (Fin N))⟫_ℝ)
      (‖α‖₊ ^ 2 * c) P := by
  have hinner :
      (fun ω ↦ ⟪α, (WithLp.toLp 2 fun i ↦ ε i ω : EuclideanSpace ℝ (Fin N))⟫_ℝ) =
        fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)), (fun j ω ↦ α.ofLp j * ε j ω) i ω := by
    funext ω
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hindep' : ProbabilityTheory.iIndepFun (fun i ω ↦ α.ofLp i * ε i ω) P :=
    hindep.comp (fun i x ↦ α.ofLp i * x) fun _ ↦ measurable_const.mul measurable_id
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ α.ofLp i * ε i ω)
        (NNReal.mk (α.ofLp i ^ 2) (sq_nonneg _) * c) P := fun i _ ↦ (hε i).const_mul (α.ofLp i)
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hindep' hterm
  have hparam : (∑ i : Fin N, NNReal.mk (α.ofLp i ^ 2) (sq_nonneg _) * c) = ‖α‖₊ ^ 2 * c := by
    apply NNReal.coe_injective
    push_cast
    rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hinner, ← hparam]
  exact hsum

/-! ### 3. Hsu–Kakade–Zhang Subgaussian Quadratic-Form Tail Bound -/

private lemma neg_half_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -(1 / 2 : ℝ) * Real.log (1 - u) ≤ u / 2 + u ^ 2 / (4 * (1 - u)) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x - 1 / 2 + (1 / 2 : ℝ) * (1 - x)⁻¹ + Real.log (1 - x)
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f ((1 / 2 : ℝ) * ((1 - x)⁻¹ - 1) ^ 2) x := fun x hx ↦ by
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have hinv : HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹) ((1 - x) ^ 2)⁻¹ x := by
      have h := hsub.inv h1x
      convert h using 1
      field_simp [h1x]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - x)⁻¹) x := by
      have h := hsub.log h1x
      convert h using 1
      field_simp [h1x]
    have hlin : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y - 1 / 2) (1 / 2 : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)
    have hcomb := (hlin.add (hinv.const_mul (1 / 2 : ℝ))).add hlog
    convert hcomb using 1
    field_simp [h1x]
    ring
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      positivity
  have h0u : f 0 ≤ f u := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  have h1u : 1 - u ≠ 0 := by linarith
  have hfu : f u = u + u ^ 2 / (2 * (1 - u)) + Real.log (1 - u) := by
    dsimp [f]
    field_simp [h1u]
    ring
  have hdiv : u ^ 2 / (4 * (1 - u)) = (u ^ 2 / (2 * (1 - u))) / 2 := by
    rw [div_div, show 2 * (1 - u) * 2 = 4 * (1 - u) by ring]
  rw [hf0, hfu] at h0u
  linarith

private lemma aemeasurable_of_hasSubgaussianMGF_inner {Ω : Type*} {N : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EuclideanSpace ℝ (Fin N)} {σN : ℝ}
    (hε : ∀ α : EuclideanSpace ℝ (Fin N),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪α, ε ω⟫_ℝ)
        (‖α‖₊ ^ 2 * ⟨σN ^ 2, sq_nonneg σN⟩) P) :
    AEMeasurable (fun ω ↦ (ε ω).ofLp) P := by
  refine aemeasurable_pi_iff.mpr fun i ↦ ?_
  have hcoord : ∀ ω, ⟪EuclideanSpace.single i (1 : ℝ), ε ω⟫_ℝ = (ε ω).ofLp i := fun ω ↦ by
    simp [EuclideanSpace.inner_single_left]
  have hint := (hε (EuclideanSpace.single i 1)).integrable_exp_mul 1
  simp_rw [hcoord, one_mul] at hint
  have hmeas_exp : AEMeasurable (fun ω ↦ Real.exp ((ε ω).ofLp i)) P :=
    hint.aestronglyMeasurable.aemeasurable
  have hmeas_log : AEMeasurable (fun ω ↦ Real.log (Real.exp ((ε ω).ofLp i))) P :=
    Real.measurable_log.comp_aemeasurable hmeas_exp
  simpa only [Real.log_exp] using hmeas_log

private lemma map_mulVec_orthogonal_pi_gaussianReal {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℝ) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map
        (fun g ↦ (U : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ g) =
      Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 := by
  let πg : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let Umat : Matrix (Fin N) (Fin N) ℝ := U
  have hUTU : Umatᵀ * 1 * Umatᵀᵀ = 1 := by
    rw [Matrix.mul_one, Matrix.transpose_transpose]
    simpa [Umat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      U.2.1
  have hmg : (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) 1).map
      (fun x ↦ Umatᵀ.toEuclideanLin x + 0) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin N)) Matrix.PosSemidef.one Umatᵀ 0
    simpa only [map_zero, add_zero, hUTU] using h
  have hone : ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) 1 =
      πg.map (WithLp.toLp 2) := by
    simpa [πg] using TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin N))
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearEquiv.continuous.measurable
  have hlin_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ Umatᵀ.toEuclideanLin x + 0) :=
    Umatᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable.add measurable_const
  rw [hone] at hmg
  have hstep := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)) hmg
  rw [Measure.map_map hlin_meas htoLp_meas, Measure.map_map hofLp_meas (hlin_meas.comp htoLp_meas),
    Measure.map_map hofLp_meas htoLp_meas] at hstep
  have hcomp_lhs :
      (WithLp.ofLp ∘ (fun x ↦ Umatᵀ.toEuclideanLin x + 0) ∘ WithLp.toLp 2) =
        fun g ↦ Umatᵀ *ᵥ g := by
    funext g
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hcomp_rhs : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin N → ℝ) → Fin N → ℝ) = id := rfl
  rw [hcomp_lhs, hcomp_rhs, Measure.map_id] at hstep
  exact hstep

private lemma aemeasurable_exp_dotProduct_prod {Ω : Type*} {N : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EuclideanSpace ℝ (Fin N)} (hε_meas : AEMeasurable (fun ω ↦ (ε ω).ofLp) P)
    (A : Matrix (Fin N) (Fin N) ℝ) (r : ℝ) :
    AEMeasurable
      (Function.uncurry fun ω (g : Fin N → ℝ) ↦
        ENNReal.ofReal (Real.exp (r * ((A *ᵥ (ε ω).ofLp) ⬝ᵥ g))))
      (P.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)) := by
  let g_dot : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p ↦ (A *ᵥ p.1) ⬝ᵥ p.2
  have hg_cont : Continuous g_dot := by
    simp only [g_dot, dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    refine Continuous.mul ?_ ((continuous_apply i).comp continuous_snd)
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_fst)
  have hg_meas : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ENNReal.ofReal (Real.exp (r * g_dot p)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hg_cont.measurable))
  have hpair : AEMeasurable (fun p : Ω × (Fin N → ℝ) ↦ ((ε p.1).ofLp, p.2))
      (P.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)) :=
    (hε_meas.comp_fst).prodMk measurable_snd.aemeasurable
  change AEMeasurable
    (fun p : Ω × (Fin N → ℝ) ↦ ENNReal.ofReal (Real.exp (r * g_dot ((ε p.1).ofLp, p.2)))) _
  exact hg_meas.comp_aemeasurable hpair

private lemma lintegral_exp_quadForm_le_gaussian {Ω : Type*} {N : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → EuclideanSpace ℝ (Fin N)} {σN : ℝ}
    (hε : ∀ α : EuclideanSpace ℝ (Fin N),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪α, ε ω⟫_ℝ)
        (‖α‖₊ ^ 2 * ⟨σN ^ 2, sq_nonneg σN⟩) P)
    (A : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2)) ∂P ≤
      ∫⁻ g, ENNReal.ofReal (Real.exp (lam * σN ^ 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ g)‖ ^ 2))
        ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  let πg : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let r : ℝ := Real.sqrt (2 * lam)
  have hr2 : r ^ 2 / 2 = lam := by
    dsimp [r]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hlhs_eq : ∀ ω : Ω,
      ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2)) =
        ∫⁻ g, ENNReal.ofReal (Real.exp (r * ((A *ᵥ (ε ω).ofLp) ⬝ᵥ g))) ∂πg := fun ω ↦ by
    obtain ⟨hint, hval⟩ := TauCeti.integral_exp_mul_dotProduct_pi_gaussianReal
      (A *ᵥ (ε ω).ofLp) 1 r
    have hexp_eq :
        lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2 =
          ((1 : ℝ≥0) : ℝ) * r ^ 2 / 2 * (∑ i : Fin N, (A *ᵥ (ε ω).ofLp) i ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs, sq_abs, hr2]
    rw [hexp_eq, ← hval]
    exact ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun g ↦ (Real.exp_pos _).le)
  have hjoint_meas := aemeasurable_exp_dotProduct_prod
    (aemeasurable_of_hasSubgaussianMGF_inner hε) A r
  have hinner_le : ∀ g : Fin N → ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((A *ᵥ (ε ω).ofLp) ⬝ᵥ g))) ∂P ≤
        ENNReal.ofReal (Real.exp (lam * σN ^ 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ g)‖ ^ 2)) := fun g ↦ by
    let α : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Aᵀ *ᵥ g)
    have hdot : ∀ ω, (A *ᵥ (ε ω).ofLp) ⬝ᵥ g = ⟪α, ε ω⟫_ℝ := fun ω ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (A *ᵥ (ε ω).ofLp) ⬝ᵥ g = (ε ω).ofLp ⬝ᵥ (Aᵀ *ᵥ g)
      calc (A *ᵥ (ε ω).ofLp) ⬝ᵥ g
          = ((ε ω).ofLp ᵥ* Aᵀ) ⬝ᵥ g := by rw [Matrix.vecMul_transpose]
        _ = (ε ω).ofLp ⬝ᵥ (Aᵀ *ᵥ g) := (Matrix.dotProduct_mulVec _ _ _).symm
    simp_rw [hdot]
    have hsg := hε α
    have hint := hsg.integrable_exp_mul r
    have hmgf := hsg.mgf_le r
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    change mgf (fun ω ↦ ⟪α, ε ω⟫_ℝ) P r ≤ _
    refine hmgf.trans (le_of_eq (congrArg Real.exp ?_))
    calc (‖α‖ ^ 2 * σN ^ 2) * r ^ 2 / 2
        = (r ^ 2 / 2) * σN ^ 2 * ‖α‖ ^ 2 := by ring
      _ = lam * σN ^ 2 * ‖α‖ ^ 2 := by rw [hr2]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2)) ∂P
      = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (Real.exp (r * ((A *ᵥ (ε ω).ofLp) ⬝ᵥ g))) ∂πg ∂P := by
        simp_rw [hlhs_eq]
    _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((A *ᵥ (ε ω).ofLp) ⬝ᵥ g))) ∂P ∂πg :=
        lintegral_lintegral_swap hjoint_meas
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (lam * σN ^ 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ g)‖ ^ 2)) ∂πg :=
        lintegral_mono hinner_le

private lemma lintegral_exp_quadForm_gaussian_le {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) {s : ℝ} (hs : 0 ≤ s) (hcond : 2 * s * ‖Aᵀ * A‖ < 1) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (s * ‖WithLp.toLp 2 (Aᵀ *ᵥ g)‖ ^ 2))
        ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (s * (Aᵀ * A).trace +
        s ^ 2 * ((Aᵀ * A) ^ 2).trace / (1 - 2 * s * ‖Aᵀ * A‖))) := by
  let πg : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let B : Matrix (Fin N) (Fin N) ℝ := A * Aᵀ
  have hB_psd : B.PosSemidef := by
    simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  let μ : Fin N → ℝ := hB_psd.isHermitian.eigenvalues
  let U : Matrix.unitaryGroup (Fin N) ℝ := hB_psd.isHermitian.eigenvectorUnitary
  have hB_tr : B.trace = (Aᵀ * A).trace := Matrix.trace_mul_comm A Aᵀ
  have hB2_tr : (B ^ 2).trace = ((Aᵀ * A) ^ 2).trace := by
    calc (B ^ 2).trace = ((A * Aᵀ) * (A * Aᵀ)).trace := by rw [sq]
      _ = (A * (Aᵀ * A * Aᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Aᵀ * A * Aᵀ) * A).trace := Matrix.trace_mul_comm A (Aᵀ * A * Aᵀ)
      _ = ((Aᵀ * A) * (Aᵀ * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Aᵀ * A) ^ 2).trace := by rw [sq]
  have hB_norm : ‖B‖ = ‖Aᵀ * A‖ := by
    have h1 : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        CStarRing.norm_star_mul_self (x := A)
    have h2 : ‖A * Aᵀ‖ = ‖Aᵀ‖ * ‖Aᵀ‖ := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        CStarRing.norm_star_mul_self (x := Aᵀ)
    have h3 : ‖Aᵀ‖ = ‖A‖ := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        norm_star A
    rw [h2, h3, h1]
  have hquad_rot : ∀ g : Fin N → ℝ,
      ‖WithLp.toLp 2 (Aᵀ *ᵥ g)‖ ^ 2 =
        ∑ i : Fin N, μ i * ((U : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ g) i ^ 2 := by
    intro g
    rw [norm_toLp_mulVec_sq, Matrix.transpose_transpose]
    change g ⬝ᵥ (B *ᵥ g) = _
    have hspec : B = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal μ *
        (U : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
      simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hB_psd.isHermitian.spectral_theorem
    rw [hspec]
    let z : Fin N → ℝ := (U : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ g
    have hz : g ⬝ᵥ (((U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal μ *
        (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) *ᵥ g) = z ⬝ᵥ (Matrix.diagonal μ *ᵥ z) := by
      simp only [z, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hz]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hμ_nn : ∀ i : Fin N, 0 ≤ μ i := fun i ↦ hB_psd.eigenvalues_nonneg i
  have hμ_le : ∀ i : Fin N, μ i ≤ ‖Aᵀ * A‖ := fun i ↦ by
    rw [← hB_norm, ← hermitian_norm_eigenvalues_eq_l2_opNorm hB_psd.isHermitian]
    have hle := norm_le_pi_norm μ i
    rwa [Real.norm_of_nonneg (hμ_nn i)] at hle
  have hμ_cond : ∀ i : Fin N, 2 * s * μ i < 1 := fun i ↦
    (mul_le_mul_of_nonneg_left (hμ_le i) (by positivity)).trans_lt hcond
  have hrot_meas : Measurable (fun g : Fin N → ℝ ↦ (U : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ g) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hf_meas : Measurable (fun z : Fin N → ℝ ↦
      ENNReal.ofReal (Real.exp (s * ∑ i : Fin N, μ i * z i ^ 2))) := by
    refine ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).pow_const 2))))
  have hchange :
      ∫⁻ g, ENNReal.ofReal (Real.exp (s * ‖WithLp.toLp 2 (Aᵀ *ᵥ g)‖ ^ 2)) ∂πg =
        ∫⁻ z, ENNReal.ofReal (Real.exp (s * ∑ i : Fin N, μ i * z i ^ 2)) ∂πg := by
    simp_rw [hquad_rot]
    dsimp only [πg]
    conv_rhs => rw [← map_mulVec_orthogonal_pi_gaussianReal U]
    exact (lintegral_map hf_meas hrot_meas).symm
  have hint_z : Integrable (fun z : Fin N → ℝ ↦ Real.exp (s * ∑ i : Fin N, μ i * z i ^ 2)) πg :=
    (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff μ s).mpr hμ_cond
  have hmgf_z :
      ∫ z : Fin N → ℝ, Real.exp (s * ∑ i : Fin N, μ i * z i ^ 2) ∂πg =
        ∏ i : Fin N, (1 - 2 * s * μ i) ^ (-1 / 2 : ℝ) :=
    TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hμ_cond
  rw [hchange, ← ofReal_integral_eq_lintegral_ofReal hint_z
      (Filter.Eventually.of_forall fun z ↦ (Real.exp_pos _).le), hmgf_z]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_eq :
      ∏ i : Fin N, (1 - 2 * s * μ i) ^ (-1 / 2 : ℝ) =
        Real.exp (∑ i : Fin N, (-1 / 2 : ℝ) * Real.log (1 - 2 * s * μ i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (by linarith [hμ_cond i]), mul_comm]
  rw [hprod_eq]
  refine Real.exp_le_exp.mpr ?_
  have hsum_le :
      ∑ i : Fin N, (-1 / 2 : ℝ) * Real.log (1 - 2 * s * μ i) ≤
        ∑ i : Fin N, (s * μ i + s ^ 2 * μ i ^ 2 / (1 - 2 * s * ‖Aᵀ * A‖)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos : 0 < 1 - 2 * s * μ i := by linarith [hμ_cond i]
    have hlog := neg_half_log_one_sub_le (u := 2 * s * μ i)
      (mul_nonneg (mul_nonneg zero_le_two hs) (hμ_nn i)) (hμ_cond i)
    have hterm1 : (2 * s * μ i) / 2 = s * μ i := by ring
    have hterm2 : (2 * s * μ i) ^ 2 / (4 * (1 - 2 * s * μ i)) =
        s ^ 2 * μ i ^ 2 / (1 - 2 * s * μ i) := by
      have hne : 1 - 2 * s * μ i ≠ 0 := hpos.ne'
      field_simp [hne]
      ring
    have hdenom : 1 - 2 * s * ‖Aᵀ * A‖ ≤ 1 - 2 * s * μ i := by
      have hle := mul_le_mul_of_nonneg_left (hμ_le i) (by positivity : 0 ≤ 2 * s)
      linarith
    have hfrac : s ^ 2 * μ i ^ 2 / (1 - 2 * s * μ i) ≤
        s ^ 2 * μ i ^ 2 / (1 - 2 * s * ‖Aᵀ * A‖) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hdenom
    have hneg : (-1 / 2 : ℝ) * Real.log (1 - 2 * s * μ i) =
        -(1 / 2 : ℝ) * Real.log (1 - 2 * s * μ i) := by ring
    linarith
  refine hsum_le.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
  have hsum1 : ∑ i : Fin N, μ i = (Aᵀ * A).trace := by
    rw [← hB_tr]
    simpa [μ] using hB_psd.isHermitian.trace_eq_sum_eigenvalues.symm
  have hsum2 : ∑ i : Fin N, μ i ^ 2 = ((Aᵀ * A) ^ 2).trace := by
    rw [← hB2_tr]
    exact hermitian_sum_sq_eigenvalues_eq_trace_sq hB_psd.isHermitian
  rw [hsum1, hsum2]

private lemma trace_sq_pos_of_ne_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ≠ 0) :
    0 < ((Aᵀ * A) ^ 2).trace := by
  have hex : ∃ i j : Fin N, A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hdiag_pos : 0 < (Aᵀ * A) j₀ j₀ := by
    rw [Matrix.mul_apply]
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ Aᵀ j₀ k * A k j₀ := fun k _ ↦ by
      simpa [Matrix.transpose_apply] using mul_self_nonneg (A k j₀)
    have hterm : 0 < Aᵀ j₀ i₀ * A i₀ j₀ := by
      simpa [Matrix.transpose_apply] using mul_self_pos.mpr hij
    exact hterm.trans_le (Finset.single_le_sum hnn (Finset.mem_univ i₀))
  have hsq_pos : 0 < ((Aᵀ * A) ^ 2) j₀ j₀ := by
    rw [sq, Matrix.mul_apply]
    have hsymm : ∀ k, (Aᵀ * A) j₀ k = (Aᵀ * A) k j₀ := fun k ↦ by
      simp [Matrix.mul_apply, mul_comm]
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (Aᵀ * A) j₀ k * (Aᵀ * A) k j₀ := fun k _ ↦ by
      rw [← hsymm k]
      exact mul_self_nonneg _
    have hterm : 0 < (Aᵀ * A) j₀ j₀ * (Aᵀ * A) j₀ j₀ := mul_self_pos.mpr hdiag_pos.ne'
    exact hterm.trans_le (Finset.single_le_sum hnn (Finset.mem_univ j₀))
  have hdiag_nn : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ ((Aᵀ * A) ^ 2) j j := fun j _ ↦ by
    rw [sq, Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hsymm : (Aᵀ * A) j k = (Aᵀ * A) k j := by simp [Matrix.mul_apply, mul_comm]
    rw [← hsymm]
    exact mul_self_nonneg _
  rw [Matrix.trace]
  exact hsq_pos.trans_le (Finset.single_le_sum hdiag_nn (Finset.mem_univ j₀))

private lemma measurable_exp_norm_sq_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) :
    Measurable fun x : Fin N → ℝ ↦
      ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2)) := by
  have heq : ∀ x : Fin N → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = ∑ i : Fin N, (A *ᵥ x) i ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [heq]
  refine ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)))
  simp only [Matrix.mulVec, dotProduct]
  exact (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)).pow_const 2

/-- Hsu–Kakade–Zhang exponential tail bound for quadratic forms `‖A *ᵥ ε‖₂²` of a centered
`σN`-subgaussian random vector `ε : Ω → EuclideanSpace ℝ (Fin N)`. -/
theorem quadForm_measureReal_gt_le_of_hasSubgaussianMGF {Ω : Type*} {N : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → EuclideanSpace ℝ (Fin N)} {σN : ℝ} (hσN : 0 ≤ σN)
    (hε : ∀ α : EuclideanSpace ℝ (Fin N),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪α, ε ω⟫_ℝ)
        (‖α‖₊ ^ 2 * ⟨σN ^ 2, sq_nonneg σN⟩) P)
    (A : Matrix (Fin N) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω : Ω | ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2 >
      σN ^ 2 * ((Aᵀ * A).trace + 2 * Real.sqrt (((Aᵀ * A) ^ 2).trace * t) +
        2 * ‖Aᵀ * A‖ * t)} ≤ Real.exp (-t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [measureReal_le_one]
  rcases eq_or_lt_of_le hσN with rfl | hσN_pos
  · have hae_coord : ∀ i : Fin N, ∀ᵐ ω ∂P, (ε ω).ofLp i = 0 := fun i ↦ by
      have h0 := hε (EuclideanSpace.single i 1)
      have hcoord : (fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ), ε ω⟫_ℝ) =
          fun ω ↦ (ε ω).ofLp i := by
        funext ω
        simp [EuclideanSpace.inner_single_left]
      have hzero_nn : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 := by ext; simp
      have hparam : ‖EuclideanSpace.single i (1 : ℝ)‖₊ ^ 2 * (0 : ℝ≥0) = 0 := mul_zero _
      have h0' : ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ (ε ω).ofLp i) 0 P := by
        convert h0 using 1
        · exact hcoord.symm
        · rw [← hparam]; congr 1; exact hzero_nn.symm
      exact h0'.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_zero : ∀ᵐ ω ∂P, (ε ω).ofLp = 0 := by
      filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
      funext i
      exact hω i
    have hmeas0 : P {ω : Ω | ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2 >
        0 ^ 2 * ((Aᵀ * A).trace + 2 * Real.sqrt (((Aᵀ * A) ^ 2).trace * t) +
          2 * ‖Aᵀ * A‖ * t)} = 0 := by
      have hsub : {ω : Ω | ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2 >
          0 ^ 2 * ((Aᵀ * A).trace + 2 * Real.sqrt (((Aᵀ * A) ^ 2).trace * t) +
            2 * ‖Aᵀ * A‖ * t)} ⊆ {ω : Ω | ¬ (ε ω).ofLp = 0} := by
        intro ω hω hzero
        change ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2 > _ at hω
        rw [hzero] at hω
        simp at hω
      exact measure_mono_null hsub (ae_iff.mp hae_zero)
    rw [measureReal_def, hmeas0]
    simp [(Real.exp_pos _).le]
  by_cases hA : A = 0
  · subst hA
    have hempty : {ω : Ω | ‖WithLp.toLp 2 ((0 : Matrix (Fin N) (Fin N) ℝ) *ᵥ (ε ω).ofLp)‖ ^ 2 >
        σN ^ 2 * ((0ᵀ * (0 : Matrix (Fin N) (Fin N) ℝ)).trace +
          2 * Real.sqrt (((0ᵀ * (0 : Matrix (Fin N) (Fin N) ℝ)) ^ 2).trace * t) +
          2 * ‖0ᵀ * (0 : Matrix (Fin N) (Fin N) ℝ)‖ * t)} = ∅ := by
      ext ω
      simp
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have hv_pos : 0 < ((Aᵀ * A) ^ 2).trace := trace_sq_pos_of_ne_zero hA
  let a : ℝ := (Aᵀ * A).trace
  let v : ℝ := ((Aᵀ * A) ^ 2).trace
  let c : ℝ := ‖Aᵀ * A‖
  let D : ℝ := Real.sqrt (v * t) + 2 * c * t
  have hsqrt_pos : 0 < Real.sqrt (v * t) := Real.sqrt_pos.mpr (mul_pos hv_pos ht_pos)
  have hD_pos : 0 < D := by
    have hc : 0 ≤ c := norm_nonneg _
    linarith [mul_nonneg (mul_nonneg zero_le_two hc) ht_pos.le]
  let s : ℝ := t / D
  have hs_pos : 0 < s := div_pos ht_pos hD_pos
  have h1_sub : 1 - 2 * s * c = Real.sqrt (v * t) / D := by
    have hD_eq : D - 2 * c * t = Real.sqrt (v * t) := by dsimp [D]; ring
    calc 1 - 2 * s * c
        = (D - 2 * c * t) / D := by dsimp only [s]; field_simp [hD_pos.ne']
      _ = Real.sqrt (v * t) / D := by rw [hD_eq]
  have hcond : 2 * s * c < 1 := by
    have hpos : 0 < 1 - 2 * s * c := by
      rw [h1_sub]
      exact div_pos hsqrt_pos hD_pos
    linarith
  let lam : ℝ := s / σN ^ 2
  have hlam_pos : 0 < lam := div_pos hs_pos (sq_pos_of_pos hσN_pos)
  have hlam_σ : lam * σN ^ 2 = s := div_mul_cancel₀ s (sq_pos_of_pos hσN_pos).ne'
  let M : ℝ := σN ^ 2 * (a + 2 * Real.sqrt (v * t) + 2 * c * t)
  let E : Set Ω := {ω : Ω | ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2 > M}
  have hmgf_bound :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2)) ∂P ≤
        ENNReal.ofReal (Real.exp (s * a + s ^ 2 * v / (1 - 2 * s * c))) := by
    have h1 := lintegral_exp_quadForm_le_gaussian hε A hlam_pos.le
    rw [hlam_σ] at h1
    exact h1.trans (lintegral_exp_quadForm_gaussian_le A hs_pos.le hcond)
  have hf_meas : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2))) P :=
    (measurable_exp_norm_sq_mulVec A lam).comp_aemeasurable
      (aemeasurable_of_hasSubgaussianMGF_inner hε)
  have hmarkov :
      ENNReal.ofReal (Real.exp (lam * M)) * P E ≤
        ENNReal.ofReal (Real.exp (s * a + s ^ 2 * v / (1 - 2 * s * c))) := by
    have hsub : E ⊆ {ω : Ω | ENNReal.ofReal (Real.exp (lam * M)) ≤
        ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2))} := by
      intro ω hω
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (le_of_lt hω) hlam_pos.le
    calc ENNReal.ofReal (Real.exp (lam * M)) * P E
        ≤ ENNReal.ofReal (Real.exp (lam * M)) *
            P {ω : Ω | ENNReal.ofReal (Real.exp (lam * M)) ≤
              ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2))} := by
          gcongr
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2)) ∂P :=
          mul_meas_ge_le_lintegral₀ hf_meas _
      _ ≤ ENNReal.ofReal (Real.exp (s * a + s ^ 2 * v / (1 - 2 * s * c))) := hmgf_bound
  have hreal : Real.exp (lam * M) * P.real E ≤
      Real.exp (s * a + s ^ 2 * v / (1 - 2 * s * c)) := by
    have hne : ENNReal.ofReal (Real.exp (s * a + s ^ 2 * v / (1 - 2 * s * c))) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hne hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    simpa only [measureReal_def] using hto
  have hexp_alg : s * a + s ^ 2 * v / (1 - 2 * s * c) - lam * M = -t := by
    have hlamM : lam * M = s * (a + 2 * Real.sqrt (v * t) + 2 * c * t) := by
      dsimp [M]
      rw [← mul_assoc, hlam_σ]
    have hquad_term : s ^ 2 * v / (1 - 2 * s * c) = s * Real.sqrt (v * t) := by
      rw [h1_sub]
      have hsq : Real.sqrt (v * t) * Real.sqrt (v * t) = v * t :=
        Real.mul_self_sqrt (mul_pos hv_pos ht_pos).le
      dsimp only [s]
      calc (t / D) ^ 2 * v / (Real.sqrt (v * t) / D)
          = (t * (Real.sqrt (v * t) * Real.sqrt (v * t))) / (D * Real.sqrt (v * t)) := by
            rw [hsq]
            field_simp [hD_pos.ne', hsqrt_pos.ne']
        _ = (t / D) * Real.sqrt (v * t) := by field_simp [hD_pos.ne', hsqrt_pos.ne']
    rw [hlamM, hquad_term]
    have hsD : s * D = t := div_mul_cancel₀ t hD_pos.ne'
    dsimp [D] at hsD
    linarith
  calc P.real E
      = Real.exp (-(lam * M)) * (Real.exp (lam * M) * P.real E) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(lam * M)) * Real.exp (s * a + s ^ 2 * v / (1 - 2 * s * c)) :=
        mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le
    _ = Real.exp (s * a + s ^ 2 * v / (1 - 2 * s * c) - lam * M) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (-t) := by rw [hexp_alg]

end Papers.arxiv_2406_06514
