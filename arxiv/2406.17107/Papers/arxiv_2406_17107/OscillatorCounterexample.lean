module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17107.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bounded-Multiplier Oscillator Counterexample (`arXiv:2406.17107`)

Constructs the one-dimensional nonconvex constrained optimization problem `oscProb` on `ℝ¹`
with three affine inequality constraints (`g(x) = (x, -x, (1/10)(x - 1))`) and box indicator
`r = I_{[-1, 1]}`, where every standing assumption (Assumptions 1–6, including boundedness of
dual multipliers in the convex compact box `[12, 28] × [12, 28] × [-1, 1]`) and consistent
initialization hold jointly (`oscillator_standing_nonvacuous`), yet both PLADA (`alg:plada`, under
both `eq:mu_update` and Algorithm 1 literal updates) and PPALA (`alg:ppala`) oscillate forever
across four repeating phases without converging to feasible, dual-feasible, stationary,
complementary-slack, or KKT limit points, nor converging in PPAL objective value `ℒ_ρ`.

## Main declarations

- `Papers.arxiv_2406_17107.oscProb`, `oscPLADAParams`, `oscPPALAParams`, `oscW0`:
  Counterexample problem, parameters (`α = 2`, `β = 1/2`, `ρ = 1`, `η = 1/40`, `τ = 1/400`),
  and initial state.
- `Papers.arxiv_2406_17107.oscPLADASeq`, `oscPPALASeq`: Explicit trajectories.
- `Papers.arxiv_2406_17107.oscillator_standing_nonvacuous`: Joint non-vacuity of all standing
  assumptions and initialization conditions.
- `Papers.arxiv_2406_17107.OscXSys`, `oscX_cross_pos_to_neg`, `OscInv`, `OscBounds`,
  `oscPLADASeq_inv`, `oscPPALASeq_inv_succ`, `oscPLADASeq_sig_div`, `oscPPALASeq_sig_div`:
  Global invariant boxes, 1D oscillator phase-crossing engine, and step-size divergence lemmas.

The formal refutations of the asymptotic convergence and KKT theorems continue in
`Papers.arxiv_2406_17107.OscillatorRefutations`.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

/-! ### 1. Counterexample Problem, Parameters, and Trajectories -/

private noncomputable def vec1 (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ s)

@[simp]
private theorem vec1_apply (s : ℝ) (i : Fin 1) : vec1 s i = s := rfl

private noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j : Fin 3 ↦ match j with | 0 => a | 1 => b | 2 => c)

private theorem vec3_apply_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
private theorem vec3_apply_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
private theorem vec3_apply_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

/-- Clamping projection onto `[-1, 1]`. -/
noncomputable def clampBox (t : ℝ) : ℝ :=
  max (-1 : ℝ) (min (1 : ℝ) t)

private theorem clampBox_mem {t : ℝ} : clampBox t ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Feasible box `[-1, 1]` in `EuclideanSpace ℝ (Fin 1)` for `oscProb`. -/
def oscBox : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Counterexample functional constrained problem `oscProb` (`n = 1`, `m = 3`):
`f(x) = -6 x₀²`, `g(x) = (x₀, -x₀, (1/10)(x₀ - 1))`, and `r = I_{[-1, 1]}`. -/
noncomputable def oscProb : FuncConstrainedProb 1 3 where
  f x := -6 * (x 0) ^ 2
  g x := WithLp.toLp 2 (fun j : Fin 3 ↦
    match j with
    | 0 => x 0
    | 1 => -(x 0)
    | 2 => (1 / 10 : ℝ) * (x 0 - 1))
  r x := Optimization.erealIndicator
    {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 1} x

/-- PLADA hyperparameters (`α = 2`, `β = 1/2`, `ρ = 1`, `η = 1/40`, `τ = 1/400`,
`σ₀ = 1/10000`, `κ = 1`, `Lf = 12`, `Mg = 3/2`). -/
noncomputable def oscPLADAParams : PLADAParams (12 : ℝ) (3 / 2 : ℝ) where
  alpha := 2
  beta := 1 / 2
  eta := 1 / 40
  tau := 1 / 400
  sigma0 := 1 / 10000
  kappa := 1
  alpha_gt_one := by norm_num
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  eta_pos := by norm_num
  eta_lt := by rw [rhoParam_def]; norm_num
  tau_pos := by norm_num
  tau_lt := by rw [rhoParam_def]; norm_num
  sigma0_pos := by norm_num
  kappa_pos := by norm_num
  delta0_le_one := by norm_num

/-- PPALA hyperparameters (`α = 2`, `β = 1/2`, `ρ = 1`, `η = 1/40`, `τ = 1/400`,
`p = 10000`, `q = 1`, `L_ℓ = 15`, `M_g = 3/2`). -/
noncomputable def oscPPALAParams : PPALAParams (15 : ℝ) (3 / 2 : ℝ) where
  alpha := 2
  beta := 1 / 2
  eta := 1 / 40
  tau := 1 / 400
  p := 10000
  q := 1
  alpha_gt_one := by norm_num
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  eta_pos := by norm_num
  eta_lt := by rw [rhoParam_def]; norm_num
  tau_pos := by norm_num
  tau_lt := by rw [rhoParam_def]; norm_num
  p_pos := by norm_num
  q_gt := by norm_num
  q_le := by norm_num

/-- Consistent initial iterate `w₀ = (e₁, 0, (1/2, -1/2, 0), (21, 19, 0), (20, 20, 0))`. -/
noncomputable def oscW0 : AlgoState 1 3 where
  x := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  u := 0
  z := WithLp.toLp 2 (fun j : Fin 3 ↦
    match j with | 0 => (1 / 2 : ℝ) | 1 => -(1 / 2 : ℝ) | 2 => 0)
  lam := WithLp.toLp 2 (fun j : Fin 3 ↦
    match j with | 0 => (21 : ℝ) | 1 => 19 | 2 => 0)
  mu := WithLp.toLp 2 (fun j : Fin 3 ↦
    match j with | 0 => (20 : ℝ) | 1 => 20 | 2 => 0)

private noncomputable def oscPLADAStep (k : ℕ) (w : AlgoState 1 3) : AlgoState 1 3 :=
  let s1 := clampBox (w.x 0 - (1 / 40 : ℝ) *
    (-12 * w.x 0 + w.lam 0 - w.lam 1 + (1 / 10 : ℝ) * w.lam 2))
  let x1 := vec1 s1
  let u1 := Optimization.metricProj (nonnegOrthant 3) (w.u - (1 / 400 : ℝ) • w.lam)
  let sig := pladaSigma 1 (1 / 10000 : ℝ) (pladaDelta 1 k) w.lam w.mu
  let mu1 := w.mu + sig • (w.lam - w.mu)
  let lam1 := mu1 + (1 : ℝ) • (oscProb.g x1 + u1)
  ⟨x1, u1, optZ 2 lam1 mu1, lam1, mu1⟩

/-- Explicit deterministic PLADA trajectory starting from `oscW0`. -/
noncomputable def oscPLADASeq : ℕ → AlgoState 1 3
  | 0 => oscW0
  | k + 1 => oscPLADAStep k (oscPLADASeq k)

/-- Explicit deterministic PPALA trajectory starting from `oscW0`. -/
noncomputable def oscPPALASeq : ℕ → AlgoState 1 3 :=
  ppalaSeq oscProb oscPPALAParams oscW0

/-! ### 2. Calculus, Box Geometry, and Standing Assumptions -/

/-- Parameter identity `ρ(2, 1/2) = 1` for the oscillator counterexample. -/
theorem oscProb_rho : rhoParam (2 : ℝ) (1 / 2 : ℝ) = 1 := by
  rw [rhoParam_def]; norm_num

/-- Definitional unfolding of `oscProb.f`. -/
theorem oscProb_f_def (x : EuclideanSpace ℝ (Fin 1)) :
    oscProb.f x = -6 * (x 0) ^ 2 := by rfl

/-- Coordinate unfolding of `oscProb.g`. -/
theorem oscProb_g_apply (x : EuclideanSpace ℝ (Fin 1)) :
    oscProb.g x 0 = x 0 ∧ oscProb.g x 1 = -(x 0) ∧
      oscProb.g x 2 = (1 / 10 : ℝ) * (x 0 - 1) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Unfolding of `oscProb.r` as the extended-real indicator of `oscBox`. -/
theorem oscProb_r_eq (x : EuclideanSpace ℝ (Fin 1)) :
    oscProb.r x = Optimization.erealIndicator oscBox x := by rfl

/-- Membership in `oscBox` is equivalent to `x 0 ∈ [-1, 1]`. -/
theorem mem_oscBox_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ oscBox ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Initial coordinates of `oscPLADASeq 0 = oscW0` (`s = 1`, `D = 0`). -/
theorem oscPLADASeq_zero_coords :
    (oscPLADASeq 0).x 0 = 1 ∧ (oscPLADASeq 0).mu 0 - (oscPLADASeq 0).mu 1 = 0 := by
  simp [oscPLADASeq, oscW0]

/-- Initial third-coordinate values of `oscPLADASeq 0 = oscW0` (`μ₀(2) = 0`, `u₀(2) = 0`). -/
theorem oscPLADASeq_zero_third :
    (oscPLADASeq 0).mu 2 = 0 ∧ (oscPLADASeq 0).u 2 = 0 := by
  simp [oscPLADASeq, oscW0]

/-- Definitional unfolding of `oscPLADASeq 0`. -/
theorem oscPLADASeq_zero : oscPLADASeq 0 = oscW0 := by
  unfold oscPLADASeq; rfl

/-- Definitional unfolding of `oscPPALASeq`. -/
theorem oscPPALASeq_def : oscPPALASeq = ppalaSeq oscProb oscPPALAParams oscW0 := by
  unfold oscPPALASeq; rfl

/-- Parameter field values for `oscPLADAParams`. -/
theorem oscPLADAParams_fields : oscPLADAParams.alpha = 2 ∧ oscPLADAParams.beta = 1 / 2 :=
  ⟨rfl, rfl⟩

/-- Parameter field values for `oscPPALAParams`. -/
theorem oscPPALAParams_fields :
    oscPPALAParams.alpha = 2 ∧ oscPPALAParams.beta = 1 / 2 ∧
      oscPPALAParams.p = 10000 ∧ oscPPALAParams.q = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The effective domain of `oscProb.r` is `oscBox`. -/
theorem effDom_oscProb_eq : effDom oscProb.r = oscBox := by
  ext x; rw [mem_effDom_iff, oscProb_r_eq, ne_eq, Optimization.erealIndicator_eq_top_iff, not_not]

private theorem oscBox_eq_productSet :
    oscBox = Optimization.productSet (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
  ext x; rw [Optimization.mem_productSet_iff]
  exact ⟨fun hx k ↦ by fin_cases k; exact hx, fun hx ↦ hx 0⟩

private theorem oscBox_isClosed : IsClosed oscBox := by
  rw [oscBox_eq_productSet]; exact Optimization.isClosed_productSet fun _ ↦ isClosed_Icc

private theorem oscBox_convex : Convex ℝ oscBox := by
  rw [oscBox_eq_productSet]; exact Optimization.convex_productSet fun _ ↦ convex_Icc (-1 : ℝ) 1

/-- Compactness of `oscBox`. -/
theorem oscBox_isCompact : IsCompact oscBox := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    oscBox_isClosed fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    PiLp.norm_sq_eq_of_L2]
  have hx' : -1 ≤ x 0 ∧ x 0 ≤ 1 := hx
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs]
  nlinarith [hx'.1, hx'.2]

private theorem oscProb_isProperClosedConvex : IsProperClosedConvex oscProb.r := by
  rw [isProperClosedConvex_iff, show oscProb.r = Optimization.erealIndicator oscBox from rfl]
  refine ⟨TauCeti.isProper_iff.mpr ⟨fun x ↦ Optimization.erealIndicator_ne_bot oscBox x,
    ⟨0, by rw [Optimization.erealIndicator_of_mem (by simp [oscBox])]; exact EReal.coe_ne_top 0⟩⟩,
    ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    rcases eq_or_ne a ⊤ with rfl | hatop
    · convert isClosed_univ using 1; ext x; simp
    · by_cases ha : (0 : EReal) ≤ a
      · convert oscBox_isClosed using 1
        ext x; by_cases hx : x ∈ oscBox <;> simp [ha, hatop, hx]
      · convert isClosed_empty using 1
        ext x; have ha' : a < 0 := lt_of_not_ge ha
        by_cases hx : x ∈ oscBox <;> simp [hx, not_le_of_gt ha', ne_top_of_lt ha']
  · convert oscBox_convex.prod (convex_Ici (0 : ℝ)) using 1
    ext p; by_cases hp : p.1 ∈ oscBox <;> simp [hp, EReal.coe_ne_top]

private noncomputable def coord0LM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private noncomputable def oscGLin :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := vec3 (x 0) (-(x 0)) ((1 / 10 : ℝ) * x 0)
  map_add' x y := by ext j; fin_cases j <;> simp [vec3] <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp [vec3, mul_left_comm]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp <| continuous_pi_iff.mpr fun j ↦ by
    fin_cases j
    · exact coord0LM.continuous
    · exact coord0LM.continuous.neg
    · exact continuous_const.mul coord0LM.continuous

private theorem oscProb_f_hasGradientAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt oscProb.f (vec1 (-12 * x 0)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show oscProb.f = fun z ↦ -6 * (coord0LM z * coord0LM z) by
    ext z; simp [oscProb, coord0LM, sq]]
  convert ((coord0LM.hasFDerivAt.mul coord0LM.hasFDerivAt).const_mul (-6 : ℝ)) using 1
  ext h; simp [coord0LM, PiLp.inner_apply, vec1]; ring

private theorem oscProb_f_grad (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ oscProb.f x = vec1 (-12 * x 0) := (oscProb_f_hasGradientAt x).gradient

/-- Coordinate formula for `∇ oscProb.f x`. -/
theorem oscProb_f_grad_apply (x : EuclideanSpace ℝ (Fin 1)) :
    (∇ oscProb.f x) 0 = -12 * x 0 := by
  rw [oscProb_f_grad]; rfl

private theorem oscProb_g_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt oscProb.g oscGLin x := by
  rw [show oscProb.g = fun z ↦ oscGLin z + vec3 0 0 (-(1 / 10 : ℝ)) by
    ext z j; fin_cases j <;> simp [oscProb, oscGLin, vec3]; ring]
  exact oscGLin.hasFDerivAt.add_const _

private theorem oscProb_g_fderiv (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ oscProb.g x = oscGLin := (oscProb_g_hasFDerivAt x).fderiv

private noncomputable def oscGCompLM (j : Fin 3) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  match j with | 0 => coord0LM | 1 => -coord0LM | 2 => (1 / 10 : ℝ) • coord0LM

private theorem oscProb_g_comp_eq (j : Fin 3) :
    (fun z ↦ oscProb.g z j) =
      fun z ↦ oscGCompLM j z + (match j with | 0 => 0 | 1 => 0 | 2 => -(1 / 10 : ℝ)) := by
  ext z; fin_cases j <;> simp [oscProb, oscGCompLM, coord0LM]; ring

private theorem oscProb_g_comp_hasGradientAt (j : Fin 3) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z ↦ oscProb.g z j)
      (vec1 (match j with | 0 => 1 | 1 => -1 | 2 => (1 / 10 : ℝ))) x := by
  rw [oscProb_g_comp_eq j, hasGradientAt_iff_hasFDerivAt]
  convert ((oscGCompLM j).hasFDerivAt (x := x)).add_const _ using 1
  ext h; fin_cases j <;> simp [oscGCompLM, coord0LM, PiLp.inner_apply, vec1, mul_comm]

private theorem oscProb_g_comp_grad (j : Fin 3) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun z ↦ oscProb.g z j) x =
      vec1 (match j with | 0 => 1 | 1 => -1 | 2 => (1 / 10 : ℝ)) :=
  (oscProb_g_comp_hasGradientAt j x).gradient

/-- Each coordinate constraint `g_j` of `oscProb` is continuously differentiable. -/
theorem oscProb_g_comp_contDiffAt (j : Fin 3) (x : EuclideanSpace ℝ (Fin 1)) :
    ContDiffAt ℝ 1 (fun z ↦ oscProb.g z j) x := by
  rw [oscProb_g_comp_eq j]; exact ((oscGCompLM j).contDiff.add contDiff_const).contDiffAt

private theorem oscProb_smoothJacobian (x : EuclideanSpace ℝ (Fin 1))
    (lam : EuclideanSpace ℝ (Fin 3)) :
    smoothJacobianTransposeMul oscProb.g x lam =
      vec1 (lam 0 - lam 1 + (1 / 10 : ℝ) * lam 2) := by
  rw [smoothJacobianTransposeMul_def]
  ext i; fin_cases i; simp [Fin.sum_univ_three, oscProb_g_comp_grad, vec1]; ring

/-- Coordinate formula for `∇g(x)ᵀ λ` on `oscProb`. -/
theorem oscProb_smoothJacobian_apply (x : EuclideanSpace ℝ (Fin 1))
    (lam : EuclideanSpace ℝ (Fin 3)) :
    (smoothJacobianTransposeMul oscProb.g x lam) 0 =
      lam 0 - lam 1 + (1 / 10 : ℝ) * lam 2 := by
  rw [oscProb_smoothJacobian]; rfl

private theorem norm_vec1 (s : ℝ) : ‖vec1 s‖ = |s| := by
  rw [PiLp.norm_eq_of_L2]; simp [vec1, Real.sqrt_sq_eq_abs]

private theorem norm_oscGLin_apply_le (v : EuclideanSpace ℝ (Fin 1)) :
    ‖oscGLin v‖ ≤ (3 / 2 : ℝ) * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
  change (v 0) ^ 2 + (-v 0) ^ 2 + ((1 / 10 : ℝ) * v 0) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 * (v 0) ^ 2
  nlinarith [sq_nonneg (v 0)]

private theorem oscProb_hasSmoothKKT : HasSmoothKKTAssumption oscProb := by
  rw [hasSmoothKKTAssumption_iff]
  refine ⟨0, 0, by rw [effDom_oscProb_eq]; simp [oscBox], ?_⟩
  rw [isSmoothKKTPoint_iff, mem_nonnegOrthant_iff]
  refine ⟨fun _ ↦ le_rfl, ⟨0, ?_, ?_⟩, ?_, fun _ ↦ by simp⟩
  · rw [mem_convexSubdiff_iff, oscProb_r_eq, Optimization.erealIndicator_of_mem (by simp [oscBox])]
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun y ↦ ?_⟩
    by_cases hy : y ∈ oscBox
    · rw [oscProb_r_eq, Optimization.erealIndicator_of_mem hy]; simp
    · rw [oscProb_r_eq, Optimization.erealIndicator_of_notMem hy]; exact le_top
  · ext i; fin_cases i; simp [oscProb_f_grad, oscProb_smoothJacobian, vec1]
  · intro j; fin_cases j <;> simp [oscProb]

private theorem oscProb_hasKKT : HasKKTAssumption oscProb := by
  rcases hasSmoothKKTAssumption_iff.mp oscProb_hasSmoothKKT with ⟨x, nu, hx, hkkt⟩
  exact hasKKTAssumption_iff.mpr ⟨x, nu, hx, (isKKTPoint_iff_isSmoothKKTPoint_of_contDiffAt
    (fun j ↦ oscProb_g_comp_contDiffAt j x)).mpr hkkt⟩

private theorem oscProb_hasLipschitzGradF : HasLipschitzGradF oscProb 12 := by
  rw [hasLipschitzGradF_iff]
  refine ⟨by norm_num, fun x _ ↦ (oscProb_f_hasGradientAt x).differentiableAt, fun x _ x' _ ↦ ?_⟩
  rw [oscProb_f_grad, oscProb_f_grad, show vec1 (-12 * x 0) - vec1 (-12 * x' 0) =
    vec1 (-12 * (x 0 - x' 0)) by ext i; fin_cases i; simp [vec1]; ring,
    norm_vec1, abs_mul, show |(-12 : ℝ)| = 12 by norm_num,
    show |x 0 - x' 0| = ‖x - x'‖ by rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]]

private theorem oscProb_hasLipschitzGradG : HasLipschitzGradG oscProb (3 / 152) := by
  rw [hasLipschitzGradG_iff]
  refine ⟨by norm_num, fun x _ ↦ (oscProb_g_hasFDerivAt x).differentiableAt, fun x _ x' _ ↦ ?_⟩
  rw [oscProb_g_fderiv, oscProb_g_fderiv, sub_self, norm_zero]; positivity

private theorem oscProb_hasBoundedDom : HasBoundedDom oscProb 2 := by
  rw [hasBoundedDom_iff, effDom_oscProb_eq]
  refine ⟨⟨0, by simp [oscBox]⟩, oscBox_isCompact, fun x hx x' hx' ↦ ?_⟩
  rw [PiLp.norm_eq_of_L2]
  simpa [Real.sqrt_sq_eq_abs, abs_le] using ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩

private theorem oscProb_g_sub (x x' : EuclideanSpace ℝ (Fin 1)) :
    oscProb.g x - oscProb.g x' = oscGLin (x - x') := by
  ext j; fin_cases j <;> simp [oscProb, oscGLin, vec3] <;> ring

private theorem oscProb_hasBoundedConstraintValAndJac :
    HasBoundedConstraintValAndJac oscProb 2 (3 / 2) := by
  rw [hasBoundedConstraintValAndJac_iff, effDom_oscProb_eq]
  refine ⟨by norm_num, by norm_num, fun x hx ↦ ?_, fun x _ ↦ ?_, fun x _ x' _ ↦ ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, oscProb, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2]
  · rw [oscProb_g_fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_oscGLin_apply_le
  · rw [oscProb_g_sub]; exact norm_oscGLin_apply_le (x - x')

private theorem oscProb_hasBoundedSubgradG : HasBoundedSubgradG oscProb (3 / 2) := by
  rw [hasBoundedSubgradG_iff, effDom_oscProb_eq]
  refine ⟨by norm_num, fun x _ ↦ (oscProb_g_hasFDerivAt x).continuousAt.continuousWithinAt,
    fun x _ j ↦ ⟨∇ (fun z ↦ oscProb.g z j) x, ?_⟩, fun x _ d hd ↦ ?_, fun x _ x' _ ↦ ?_⟩
  · rw [mem_limitingSubgradVec_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (oscProb_g_comp_contDiffAt j x), Set.mem_singleton_iff]; simp [gradient]
  · have hd_eq (j : Fin 3) : d j = ∇ (fun z ↦ oscProb.g z j) x := by
      have hj := hd j
      rw [mem_limitingSubgradVec_iff,
        VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
          (oscProb_g_comp_contDiffAt j x), Set.mem_singleton_iff] at hj
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective (by simpa [gradient])
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_three, hd_eq, oscProb_g_comp_grad, norm_vec1]; norm_num
  · rw [oscProb_g_sub]; exact norm_oscGLin_apply_le (x - x')

private theorem clampBox_normal {t y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (t - clampBox t) * (y - clampBox t) ≤ 0 := by
  rcases le_total t (-1) with ht1 | ht1
  · rw [show clampBox t = -1 by simp [clampBox, min_eq_right (by linarith : t ≤ 1), ht1]]
    nlinarith [hy.1]
  · rcases le_total t 1 with ht2 | ht2
    · rw [show clampBox t = t by simp [clampBox, min_eq_right ht2, max_eq_right ht1]]; simp
    · rw [show clampBox t = 1 by simp [clampBox, min_eq_left ht2]]; nlinarith [hy.2]

private theorem oscProb_proxMap_eq (eta : ℝ) (heta : 0 < eta) (v : EuclideanSpace ℝ (Fin 1)) :
    proxMap oscProb.r eta v = vec1 (clampBox (v 0)) := by
  rw [proxMap_eq_tauCeti oscProb.r heta.le v]; symm
  have hr := isProperClosedConvex_iff.mp oscProb_isProperClosedConvex
  set t : NNReal := ⟨eta, heta.le⟩
  change vec1 (clampBox (v 0)) = TauCeti.proximalMap oscProb.r t v
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr.1 hr.2.2 hr.2.1
      (Subtype.mk_lt_mk.mpr heta),
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hr.1 hr.2.2
      (Subtype.mk_lt_mk.mpr heta),
    show (t : ℝ) = eta from rfl, ← convexSubdiff_def, mem_convexSubdiff_iff]
  have hmem : vec1 (clampBox (v 0)) ∈ oscBox := clampBox_mem
  refine ⟨TauCeti.IsProper.ne_bot hr.1 _, by
    rw [oscProb_r_eq, Optimization.erealIndicator_of_mem hmem]
    exact EReal.coe_ne_top 0, fun y ↦ ?_⟩
  rw [oscProb_r_eq, Optimization.erealIndicator_of_mem hmem]
  by_cases hy : y ∈ oscBox
  · rw [oscProb_r_eq, Optimization.erealIndicator_of_mem hy, zero_add, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    simpa [PiLp.inner_apply, vec1_apply, mul_assoc] using
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr heta.le) (clampBox_normal (t := v 0) hy)
  · rw [oscProb_r_eq, Optimization.erealIndicator_of_notMem hy]; exact le_top

private theorem oscPLADAParams_isMinOn (xk : EuclideanSpace ℝ (Fin 1))
    (lamk : EuclideanSpace ℝ (Fin 3)) :
    let s1 := clampBox (xk 0 - (1 / 40 : ℝ) *
      (-12 * xk 0 + lamk 0 - lamk 1 + (1 / 10 : ℝ) * lamk 2))
    IsMinOn (pladaXSubprobObj oscProb (1 / 40) xk lamk) Set.univ (vec1 s1) := by
  intro s1 y _
  change pladaXSubprobObj oscProb (1 / 40) xk lamk (vec1 s1) ≤
    pladaXSubprobObj oscProb (1 / 40) xk lamk y
  rw [pladaXSubprobObj_def, pladaXSubprobObj_def, oscProb_r_eq,
    Optimization.erealIndicator_of_mem (Ω := oscBox) (clampBox_mem (t := _))]
  by_cases hy : y ∈ oscBox
  · rw [oscProb_r_eq, Optimization.erealIndicator_of_mem hy, add_zero, add_zero,
      EReal.coe_le_coe_iff]
    set t : ℝ := xk 0 - (1 / 40 : ℝ) * (-12 * xk 0 + lamk 0 - lamk 1 + (1 / 10 : ℝ) * lamk 2)
    have hf_in (z : EuclideanSpace ℝ (Fin 1)) : ⟪∇ oscProb.f xk, z⟫_ℝ = (-12 * xk 0) * z 0 := by
      rw [oscProb_f_grad, PiLp.inner_apply]; simp [vec1, mul_comm]
    have hg_in (z : EuclideanSpace ℝ (Fin 1)) : ⟪lamk, oscProb.g z⟫_ℝ =
        (lamk 0 - lamk 1 + (1 / 10 : ℝ) * lamk 2) * z 0 - (1 / 10 : ℝ) * lamk 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [oscProb]; ring
    have hn (z : EuclideanSpace ℝ (Fin 1)) : ‖z - xk‖ ^ 2 = (z 0 - xk 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp
    rw [hf_in, hf_in, hg_in, hg_in, hn, hn]
    have hid : ((-12 * xk 0) * y 0 + ((lamk 0 - lamk 1 + (1 / 10 : ℝ) * lamk 2) * y 0 -
          (1 / 10 : ℝ) * lamk 2) + 1 / (2 * (1 / 40 : ℝ)) * (y 0 - xk 0) ^ 2) -
        ((-12 * xk 0) * s1 + ((lamk 0 - lamk 1 + (1 / 10 : ℝ) * lamk 2) * s1 -
          (1 / 10 : ℝ) * lamk 2) + 1 / (2 * (1 / 40 : ℝ)) * (s1 - xk 0) ^ 2) =
        20 * (y 0 - s1) ^ 2 - 40 * (t - s1) * (y 0 - s1) := by dsimp [t]; ring
    simp only [vec1_apply]
    linarith [sq_nonneg (y 0 - s1), clampBox_normal (t := t) hy]
  · rw [oscProb_r_eq, Optimization.erealIndicator_of_notMem hy, EReal.coe_add_top]; exact le_top

private theorem oscPLADASeq_isPLADATrajectory :
    IsPLADATrajectory oscProb oscPLADAParams oscPLADASeq := by
  rw [isPLADATrajectory_iff]; intro k; dsimp only [oscPLADAParams]; rw [oscProb_rho, div_one]
  exact ⟨oscPLADAParams_isMinOn (oscPLADASeq k).x (oscPLADASeq k).lam, rfl, rfl, rfl, rfl⟩

private theorem oscPLADASeq_isPLADATrajectoryLit :
    IsPLADATrajectoryLit oscProb oscPLADAParams oscPLADASeq :=
  (isPLADATrajectory_iff_lit_of_rho_eq_one oscProb oscPLADAParams
    oscProb_rho oscPLADASeq).mp oscPLADASeq_isPLADATrajectory

private theorem oscPPALASeq_isPPALATrajectory :
    IsPPALATrajectory oscProb oscPPALAParams oscPPALASeq :=
  ppalaSeq_isPPALATrajectory oscProb oscPPALAParams oscProb_isProperClosedConvex oscW0

/-! ### 3. Shared Divergence, Contraction, and 1D Oscillator Phase Lemmas -/

private theorem clampBox_neg (t : ℝ) : clampBox (-t) = -clampBox t := by
  rw [clampBox, clampBox]
  rcases le_total t (-1) with ht1 | ht1
  · simp [min_eq_right (by linarith : t ≤ 1), max_eq_left ht1, min_eq_left (by linarith : 1 ≤ -t)]
  · rcases le_total t 1 with ht2 | ht2
    · simp [min_eq_right ht2, max_eq_right ht1, min_eq_right (by linarith : -t ≤ 1),
        max_eq_right (by linarith : -1 ≤ -t)]
    · simp [min_eq_left ht2, min_eq_right (by linarith : -t ≤ 1),
        max_eq_left (by linarith : -t ≤ -1)]

private theorem clampBox_eq_one_of_ge {t : ℝ} (ht : 1 ≤ t) : clampBox t = 1 := by
  simp [clampBox, min_eq_left ht]

private theorem clampBox_le_min_one {t b : ℝ} (hb : -1 ≤ b) (ht : t ≤ b) : clampBox t ≤ b := by
  rw [clampBox]; exact max_le hb (min_le_of_right_le ht)

private theorem ge_clampBox_of_le {t b : ℝ} (hb : b ≤ 1) (ht : b ≤ t) : b ≤ clampBox t := by
  rw [clampBox]; exact le_max_of_le_right (le_min hb ht)

private theorem harmonic_block_ge {M : ℕ} (hM : 1 ≤ M) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico M (2 * M), (1 : ℝ) / ((k : ℝ) + 1) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  calc (1 / 2 : ℝ) = ∑ _k ∈ Finset.Ico M (2 * M), (1 : ℝ) / (2 * (M : ℝ)) := by
        simp [Nat.card_Ico, show 2 * M - M = M by omega]; field_simp
    _ ≤ ∑ k ∈ Finset.Ico M (2 * M), (1 : ℝ) / ((k : ℝ) + 1) := Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk.2)

private theorem sigma_non_summable_of_inv_linear {sig : ℕ → ℝ} {C : ℝ} {K0 : ℕ}
    (hC : 0 < C) (hsig0 : ∀ k, 0 ≤ sig k)
    (hsig : ∀ k, K0 ≤ k → 1 / (C * ((k : ℝ) + 1)) ≤ sig k) (k0 : ℕ) (S : ℝ) :
    ∃ k1 : ℕ, k0 < k1 ∧ S ≤ ∑ k ∈ Finset.Ico k0 k1, sig k := by
  have hblocks : ∀ n m : ℕ, 1 ≤ m →
      (n : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico m (2 ^ n * m), (1 : ℝ) / ((k : ℝ) + 1) := fun n ↦ by
    induction n with
    | zero => intro m _; simp
    | succ n ih =>
      intro m hm; have h1 : m ≤ 2 ^ n * m := Nat.le_mul_of_pos_left m (by positivity)
      rw [show 2 ^ (n + 1) * m = 2 * (2 ^ n * m) by ring,
        ← Finset.Ico_union_Ico_eq_Ico h1 (by omega),
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
      have hb := harmonic_block_ge (le_trans hm h1); have ihn := ih m hm; push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (2 * C * max S 0))
  set m := max (max k0 K0) 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm_k0 : k0 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_K0 : K0 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2n : 1 < 2 ^ n :=
    Nat.one_lt_two_pow (Nat.ne_of_gt (by exact_mod_cast le_trans (le_max_left _ _) hn))
  refine ⟨2 ^ n * m, lt_of_le_of_lt hm_k0 (by nlinarith), ?_⟩
  have hS_le : max S 0 ≤ (1 / C) * ((n : ℝ) / 2) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [le_max_right (1 : ℝ) (2 * C * max S 0)]
  calc S ≤ max S 0 := le_max_left S 0
    _ ≤ (1 / C) * ((n : ℝ) / 2) := hS_le
    _ ≤ (1 / C) * ∑ k ∈ Finset.Ico m (2 ^ n * m), (1 : ℝ) / ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (hblocks n m hm1) (one_div_nonneg.mpr hC.le)
    _ = ∑ k ∈ Finset.Ico m (2 ^ n * m), (1 / C) * ((1 : ℝ) / ((k : ℝ) + 1)) := Finset.mul_sum ..
    _ ≤ ∑ k ∈ Finset.Ico m (2 ^ n * m), sig k := Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [one_div_mul_one_div]; exact hsig k (le_trans hm_K0 hk.1)
    _ ≤ ∑ k ∈ Finset.Ico k0 (2 ^ n * m), sig k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico hm_k0 le_rfl) fun k _ _ ↦ hsig0 k

/-- Telescoping contraction bound `B(k₁) ≤ B(k₀) / (1 + ∑ r_k)` for multiplicative decay. -/
theorem telescope_prod_le {B r : ℕ → ℝ} {k0 k1 : ℕ} (hk : k0 ≤ k1)
    (hB0 : ∀ k ∈ Finset.Ico k0 k1, 0 ≤ B k) (hr0 : ∀ k ∈ Finset.Ico k0 k1, 0 ≤ r k)
    (hstep : ∀ k ∈ Finset.Ico k0 k1, B (k + 1) ≤ (1 - r k) * B k) :
    B k1 ≤ B k0 / (1 + ∑ k ∈ Finset.Ico k0 k1, r k) := by
  set S : ℕ → ℝ := fun k ↦ 1 + ∑ j ∈ Finset.Ico k0 k, r j
  have hinv : ∀ k, k0 ≤ k → k ≤ k1 → 1 ≤ S k ∧ S k * B k ≤ B k0 := fun k hk0 hk1 ↦ by
    induction k, hk0 using Nat.le_induction with
    | base => simp [S]
    | succ m hm ih =>
      have hih := ih (Nat.le_of_lt hk1); have hmm := Finset.mem_Ico.mpr ⟨hm, hk1⟩
      have hSm : S (m + 1) = S m + r m := by simp only [S, Finset.sum_Ico_succ_top hm]; ring
      have hSB : S (m + 1) * B (m + 1) ≤ S m * B m := by
        rw [hSm]; calc (S m + r m) * B (m + 1)
            ≤ (S m + r m) * ((1 - r m) * B m) :=
              mul_le_mul_of_nonneg_left (hstep m hmm) (by linarith [hih.1, hr0 m hmm])
          _ = ((S m + r m) * (1 - r m)) * B m := by ring
          _ ≤ S m * B m := mul_le_mul_of_nonneg_right
              (by nlinarith [hih.1, hr0 m hmm, sq_nonneg (r m)]) (hB0 m hmm)
      exact ⟨by linarith [hih.1, hr0 m hmm], le_trans hSB hih.2⟩
  rcases hinv k1 hk le_rfl with ⟨hS1, hSB1⟩; exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem one_sub_pow_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    (1 - r) ^ n ≤ 1 / (1 + (n : ℝ) * r) := by
  refine (le_div_iff₀' (by positivity)).mpr ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (1 + ((n + 1 : ℕ) : ℝ) * r) * (1 - r) ≤ 1 + (n : ℝ) * r := by
      push_cast; nlinarith [sq_nonneg r, Nat.cast_nonneg (α := ℝ) n]
    calc (1 + ((n + 1 : ℕ) : ℝ) * r) * (1 - r) ^ (n + 1)
        = ((1 + ((n + 1 : ℕ) : ℝ) * r) * (1 - r)) * (1 - r) ^ n := by ring
      _ ≤ (1 + (n : ℝ) * r) * (1 - r) ^ n :=
          mul_le_mul_of_nonneg_right hstep (pow_nonneg (sub_nonneg.mpr hr1) n)
      _ ≤ 1 := ih

/-- Affine geometric-decay bound `x(k₀ + n) ≤ x(k₀) / (1 + n r) + d / r`. -/
theorem affine_decay_bound {x : ℕ → ℝ} {r d : ℝ} {k0 n : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hd : 0 ≤ d) (hx0 : 0 ≤ x k0)
    (hstep : ∀ k ∈ Finset.Ico k0 (k0 + n), x (k + 1) ≤ (1 - r) * x k + d) :
    x (k0 + n) ≤ x k0 / (1 + (n : ℝ) * r) + d / r := by
  set y : ℕ → ℝ := fun k ↦ max (x k - d / r) 0
  have hy_step : ∀ m : ℕ, m ≤ n → y (k0 + m) ≤ (1 - r) ^ m * y k0 := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
      have hxm := hstep (k0 + m) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hdr : (1 - r) * (d / r) + d = d / r := by field_simp [hr0.ne']; ring
      rw [← add_assoc]
      have hsub : x (k0 + m + 1) - d / r ≤ (1 - r) * y (k0 + m) := by
        linarith [mul_le_mul_of_nonneg_left (le_max_left (x (k0 + m) - d / r) 0) h1r]
      exact (max_le hsub (mul_nonneg h1r (le_max_right _ _))).trans
        (le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) h1r)
          (by rw [← mul_assoc]; ring_nf; rfl))
  have h1n_pos : 0 < 1 + (n : ℝ) * r := by positivity
  have hmul1 : (1 - r) ^ n * y k0 ≤ x k0 / (1 + (n : ℝ) * r) := by
    rw [← one_div_mul_eq_div]
    calc (1 - r) ^ n * y k0
        ≤ (1 / (1 + (n : ℝ) * r)) * y k0 :=
          mul_le_mul_of_nonneg_right (one_sub_pow_le_inv hr0.le hr1 n) (le_max_right _ _)
      _ ≤ (1 / (1 + (n : ℝ) * r)) * x k0 := mul_le_mul_of_nonneg_left
          (max_le (sub_le_self _ (div_nonneg hd hr0.le)) hx0) (one_div_nonneg.mpr h1n_pos.le)
  linarith [le_max_left (x (k0 + n) - d / r) 0, hy_step n le_rfl]

/-- Abstract 1D clamped relaxation-oscillator system capturing both PLADA and PPALA dynamics
on `oscProb`. -/
structure OscXSys where
  /-- Scalar primal coordinate `s_k = x_k(0) ∈ [-1, 1]`. -/
  s : ℕ → ℝ
  /-- Dual-difference coordinate `D_k = μ_k(0) - μ_k(1)`. -/
  D : ℕ → ℝ
  /-- Bounded third-constraint perturbation. -/
  pert : ℕ → ℝ
  /-- Non-summable dual-averaging step size `σ_k`. -/
  sig : ℕ → ℝ
  /-- Expansion factor `a ∈ (1, 5/4]`. -/
  a : ℝ
  /-- Uniform bound `ε` on `|pert k|`. -/
  eps : ℝ
  /-- Lower threshold for leaving `s = +1`. -/
  T_exit : ℝ
  /-- Upper threshold guaranteeing strict descent from `s > 9/10`. -/
  T_hi : ℝ
  hs_mem : ∀ k, s k ∈ Set.Icc (-1 : ℝ) 1
  hD_succ : ∀ k, D (k + 1) = D k + 2 * sig k * s k
  hs_succ : ∀ k, s (k + 1) = clampBox (a * s k - (1 / 40) * (D k + pert k))
  hpert_bd : ∀ k, |pert k| ≤ eps
  hsig_bd : ∀ k, 0 ≤ sig k ∧ sig k ≤ 1 / 10000
  hsig_div : ∀ k0 : ℕ, ∀ S : ℝ, ∃ k1, k0 < k1 ∧ S ≤ ∑ k ∈ Finset.Ico k0 k1, sig k
  ha1 : 1 < a ∧ a ≤ 5 / 4
  heps : 0 < eps ∧ eps ≤ 3 / 20
  hstay : 1 ≤ a - (1 / 40) * (T_exit + eps)
  hstep_hi : a - (1 / 40) * (T_hi - eps) ≤ 1 - 1 / 300
  hstep_9 : (a - 1) * (9 / 10) - (1 / 40) * (T_exit - 1 / 50 - eps) ≤ -(1 / 100)
  hstep_half : (a - 1) * (1 / 2) - (1 / 40) * (T_exit - 1 / 50 - eps) ≤ -(1 / 12)
  hno_overshoot : -(1 / 2) ≤ a * (1 / 2) - (1 / 40) * (T_hi + 1 / 10 + eps)
  hT_ge : 7.8 ≤ T_exit ∧ T_exit + 1 / 10 ≤ T_hi ∧ T_hi - T_exit ≤ 1 / 2 ∧ T_hi ≤ 11

/-- Sign-negated dual oscillator system `(-s, -D, -pert)` for the `-1 → +1` half-cycle. -/
@[expose]
def OscXSys.neg (sys : OscXSys) : OscXSys :=
  { sys with
    s := fun k ↦ -sys.s k
    D := fun k ↦ -sys.D k
    pert := fun k ↦ -sys.pert k
    hs_mem := fun k ↦ ⟨by linarith [(sys.hs_mem k).2], by linarith [(sys.hs_mem k).1]⟩
    hD_succ := fun k ↦ by rw [sys.hD_succ k]; ring
    hs_succ := fun k ↦ by rw [sys.hs_succ k, ← clampBox_neg]; congr 1; ring
    hpert_bd := fun k ↦ by simpa [abs_neg] using sys.hpert_bd k }

/-- Coordinate `s` of `sys.neg`. -/
@[simp]
theorem OscXSys.neg_s (sys : OscXSys) (k : ℕ) : sys.neg.s k = -sys.s k := by rfl

/-- Coordinate `D` of `sys.neg`. -/
@[simp]
theorem OscXSys.neg_D (sys : OscXSys) (k : ℕ) : sys.neg.D k = -sys.D k := by rfl

/-- Threshold `T_exit` of `sys.neg`. -/
@[simp]
theorem OscXSys.neg_T_exit (sys : OscXSys) : sys.neg.T_exit = sys.T_exit := by rfl

private theorem oscX_stay_pos (sys : OscXSys) {k : ℕ} (hs : sys.s k = 1)
    (hD : sys.D k ≤ sys.T_exit) :
    sys.s (k + 1) = 1 ∧ sys.D (k + 1) = sys.D k + 2 * sys.sig k := by
  have hp := (abs_le.mp (sys.hpert_bd k)).2
  refine ⟨by rw [sys.hs_succ k]; exact clampBox_eq_one_of_ge (by
    rw [hs, mul_one]; linarith [sys.hstay]), by rw [sys.hD_succ k, hs, mul_one]⟩

private theorem oscX_D_diff_le (sys : OscXSys) (k : ℕ) :
    |sys.D (k + 1) - sys.D k| ≤ 1 / 5000 := by
  rw [sys.hD_succ k, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
    abs_of_nonneg (sys.hsig_bd k).1]
  have h1s : |sys.s k| ≤ 1 := abs_le.mpr (sys.hs_mem k)
  nlinarith [(sys.hsig_bd k).1, (sys.hsig_bd k).2]

private theorem oscX_D_le_of_le (sys : OscXSys) {k0 k1 : ℕ} (hk : k0 ≤ k1) :
    |sys.D k1 - sys.D k0| ≤ ((k1 - k0 : ℕ) : ℝ) / 5000 := by
  induction k1, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show ((m + 1 - k0 : ℕ) : ℝ) = ((m - k0 : ℕ) : ℝ) + 1 by
        rw [show m + 1 - k0 = m - k0 + 1 by omega]; push_cast; ring,
      show sys.D (m + 1) - sys.D k0 = (sys.D (m + 1) - sys.D m) + (sys.D m - sys.D k0) by ring]
    linarith [abs_add_le (sys.D (m + 1) - sys.D m) (sys.D m - sys.D k0), oscX_D_diff_le sys m]

/-- Telescoping sum formula for `D(k₁) - D(k₀)`. -/
theorem oscX_D_sum_eq (sys : OscXSys) {k0 k1 : ℕ} (hk : k0 ≤ k1) :
    sys.D k1 - sys.D k0 = ∑ k ∈ Finset.Ico k0 k1, 2 * sys.sig k * sys.s k := by
  induction k1, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih, sys.hD_succ m]; ring

private theorem oscX_D_unbounded (sys : OscXSys) {a : ℕ} {c : ℝ} (hc : 0 < c)
    (hs : ∀ k, a ≤ k → c ≤ sys.s k) (T : ℝ) : ∃ k, a ≤ k ∧ T < sys.D k := by
  obtain ⟨kend, hkend_gt, hkend_sum⟩ := sys.hsig_div a ((T - sys.D a) / (2 * c) + 1)
  have hsum : (2 * c) * ∑ k ∈ Finset.Ico a kend, sys.sig k ≤ sys.D kend - sys.D a := by
    rw [oscX_D_sum_eq sys hkend_gt.le, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ by
      nlinarith [hs k (Finset.mem_Ico.mp hk).1, (sys.hsig_bd k).1]
  have h1 : (2 * c) * ((T - sys.D a) / (2 * c) + 1) = T - sys.D a + 2 * c := by field_simp [hc.ne']
  have h2 := mul_le_mul_of_nonneg_left hkend_sum (by positivity : 0 ≤ 2 * c)
  exact ⟨kend, hkend_gt.le, by linarith⟩

/-- Half-cycle crossing lemma: from `s(k₀) = 1` and `D(k₀) ≤ T_exit`, the oscillator dwells at
`s = 1` until `D` exceeds `T_exit` (`k₁`), crosses through `[-1/2, 1/2]` (`k_mid`), and reaches
`s(k₃) = -1` with `D(k₃) ∈ [T_exit - 1/50, T_hi + 1/20]`. -/
theorem oscX_cross_pos_to_neg (sys : OscXSys) {k0 : ℕ}
    (hs0 : sys.s k0 = 1) (hD0 : sys.D k0 ≤ sys.T_exit) :
    ∃ k1 k2 k_mid k3 : ℕ,
      k0 ≤ k1 ∧ k1 < k2 ∧ k2 ≤ k_mid ∧ k_mid ≤ k3 ∧ k_mid ≤ k2 + 40 ∧ k3 ≤ k_mid + 18 ∧
      (∀ k ∈ Finset.Ico k0 k1, sys.s k = 1 ∧ sys.D k ≤ sys.T_exit) ∧
      sys.s k1 = 1 ∧ sys.T_exit < sys.D k1 ∧ sys.D k1 ≤ sys.T_exit + 1 / 5000 ∧
      (∀ k ∈ Finset.Ico k1 k2, 9 / 10 < sys.s k ∧ sys.s k ≤ 1) ∧
      ∑ k ∈ Finset.Ico k1 k2, sys.sig k ≤ 17 / 60 ∧
      (∀ k ∈ Finset.Ico k2 k_mid, 1 / 2 < sys.s k) ∧
      (∀ k, k2 ≤ k → k ≤ k_mid → -(1 / 2 : ℝ) ≤ sys.s k) ∧
      sys.s k_mid ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      sys.T_exit - 1 / 50 ≤ sys.D k_mid ∧ sys.D k_mid ≤ sys.T_hi + 1 / 20 ∧
      sys.s k3 = -1 ∧ sys.T_exit - 1 / 50 ≤ sys.D k3 ∧ sys.D k3 ≤ sys.T_hi + 1 / 20 := by
  classical
  have hex1 : ∃ k, k0 ≤ k ∧ sys.T_exit < sys.D k := by
    by_contra hnone; push Not at hnone
    have hsall : ∀ k, k0 ≤ k → sys.s k = 1 := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => exact hs0
      | succ m hm ih => exact (oscX_stay_pos sys ih (hnone m hm)).1
    obtain ⟨kend, hge, hgt⟩ :=
      oscX_D_unbounded sys one_pos (fun k hk ↦ by rw [hsall k hk]) sys.T_exit
    linarith [hnone kend hge]
  let k1 := Nat.find hex1; have hk1 := Nat.find_spec hex1
  have hk0_k1 : ∀ k ∈ Finset.Ico k0 k1, sys.s k = 1 ∧ sys.D k ≤ sys.T_exit := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hD : ∀ j, k0 ≤ j → j < k1 → sys.D j ≤ sys.T_exit := fun j hj0 hj1 ↦ by_contra fun hgt ↦
      absurd hj1 (not_lt.mpr (Nat.find_min' hex1 ⟨hj0, lt_of_not_ge hgt⟩))
    have hs : ∀ j, k0 ≤ j → j < k1 → sys.s j = 1 := fun j hj0 ↦ by
      induction j, hj0 using Nat.le_induction with
      | base => intro _; exact hs0
      | succ m hm ih => intro hm1; exact (oscX_stay_pos sys (ih (by omega)) (hD m hm (by omega))).1
    exact ⟨hs k hk.1 hk.2, hD k hk.1 hk.2⟩
  have hk1_prev : k0 = k1 ∨ k0 < k1 := eq_or_lt_of_le hk1.1
  have hsk1 : sys.s k1 = 1 := hk1_prev.elim (fun h ↦ h ▸ hs0) fun hlt ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k1 ≠ 0)
    have hmk := hk0_k1 m (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [hm]; exact (oscX_stay_pos sys hmk.1 hmk.2).1
  have hD_k1_le : sys.D k1 ≤ sys.T_exit + 1 / 5000 :=
    hk1_prev.elim (fun h ↦ by rw [← h]; linarith) fun hlt ↦ by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k1 ≠ 0)
      have hmk := hk0_k1 m (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [hm]; linarith [(abs_le.mp (oscX_D_diff_le sys m)).2]
  have hstep_hi : ∀ k, sys.T_hi ≤ sys.D k → 9 / 10 < sys.s k →
      sys.s (k + 1) ≤ sys.s k - 1 / 300 := fun k hDk _ ↦ by
    have ha_mul : (sys.a - 1) * sys.s k ≤ (sys.a - 1) * 1 :=
      mul_le_mul_of_nonneg_left (sys.hs_mem k).2 (by linarith [sys.ha1.1])
    rw [sys.hs_succ k]
    exact clampBox_le_min_one (by linarith)
      (by linarith [sys.hstep_hi, (abs_le.mp (sys.hpert_bd k)).1])
  have hex2 : ∃ k, k1 ≤ k ∧ sys.s k ≤ 9 / 10 := by
    by_contra hnone; push Not at hnone
    obtain ⟨k1', _, hk1'_hi⟩ := oscX_D_unbounded sys (by norm_num : (0 : ℝ) < 9 / 10)
      (fun k hk ↦ (hnone k hk).le) sys.T_hi
    have hD_hi : ∀ m : ℕ, sys.T_hi ≤ sys.D (k1' + m) := fun m ↦ by
      induction m with
      | zero => exact hk1'_hi.le
      | succ m ih =>
        rw [← add_assoc, sys.hD_succ]
        nlinarith [hnone (k1' + m) (by omega), (sys.hsig_bd (k1' + m)).1]
    have hs_drop : ∀ m : ℕ, sys.s (k1' + m) ≤ 1 - (m : ℝ) / 300 := fun m ↦ by
      induction m with
      | zero => simpa using (sys.hs_mem k1').2
      | succ m ih =>
        rw [← add_assoc]; push_cast
        linarith [hstep_hi (k1' + m) (hD_hi m) (hnone (k1' + m) (by omega))]
    have h35 := hs_drop 35; have hg35 := hnone (k1' + 35) (by omega); norm_num at h35; linarith
  let k2 := Nat.find hex2; have hk2 := Nat.find_spec hex2
  have hk1_lt_k2 : k1 < k2 := (eq_or_lt_of_le hk2.1).elim
    (fun h ↦ by rw [← h] at hk2; linarith [hk2.2]) id
  have hk1_k2 : ∀ k ∈ Finset.Ico k1 k2, 9 / 10 < sys.s k ∧ sys.s k ≤ 1 := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    exact ⟨by_contra fun hle ↦ absurd hk.2 (not_lt.mpr (Nat.find_min' hex2 ⟨hk.1, not_lt.mp hle⟩)),
      (sys.hs_mem k).2⟩
  have hD_k1_k2 : ∀ k, k1 ≤ k → k ≤ k2 → sys.T_exit < sys.D k := fun k h1 h2 ↦ by
    induction k, h1 using Nat.le_induction with
    | base => exact hk1.2
    | succ m hm ih =>
      rw [sys.hD_succ]; nlinarith [(hk1_k2 m (Finset.mem_Ico.mpr ⟨hm, h2⟩)).1,
        (sys.hsig_bd m).1, ih (by omega)]
  have hD_k2_le : sys.D k2 ≤ sys.T_hi + 1 / 100 := by
    by_cases hDs : sys.D k2 ≤ sys.T_hi
    · linarith
    · push Not at hDs
      have hex_hi : ∃ k, k1 ≤ k ∧ k ≤ k2 ∧ sys.T_hi ≤ sys.D k := ⟨k2, hk1_lt_k2.le, le_rfl, hDs.le⟩
      let k1' := Nat.find hex_hi; have hk1' := Nat.find_spec hex_hi
      have hk1'_D : sys.D k1' ≤ sys.T_hi + 1 / 5000 := by
        by_cases h0 : k1' = k1
        · rw [h0]; linarith [sys.hT_ge.2.1]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k1' ≠ 0)
          have hmD : sys.D m < sys.T_hi := by_contra fun hge ↦ absurd (by omega : m < k1')
            (not_lt.mpr (Nat.find_min' hex_hi ⟨by omega, by omega, not_lt.mp hge⟩))
          rw [hm]; linarith [(abs_le.mp (oscX_D_diff_le sys m)).2]
      have hD_hi : ∀ k, k1' ≤ k → k ≤ k2 → sys.T_hi ≤ sys.D k := fun k h1 h2 ↦ by
        induction k, h1 using Nat.le_induction with
        | base => exact hk1'.2.2
        | succ m hm ih =>
          rw [sys.hD_succ]; nlinarith [(hk1_k2 m (Finset.mem_Ico.mpr ⟨by omega, h2⟩)).1,
            (sys.hsig_bd m).1, ih (by omega)]
      have hs_drop : ∀ m : ℕ, k1' + m < k2 → sys.s (k1' + m) ≤ 1 - (m : ℝ) / 300 := fun m ↦ by
        induction m with
        | zero => intro _; simpa using (sys.hs_mem k1').2
        | succ m ih =>
          intro hm; have hkm : k1' + m < k2 := by omega
          have hdrop := hstep_hi (k1' + m) (hD_hi (k1' + m) (by omega) hkm.le)
            (hk1_k2 (k1' + m) (Finset.mem_Ico.mpr ⟨by omega, hkm⟩)).1
          have ihm := ih hkm; rw [← add_assoc]; push_cast; linarith
      have hk2_sub : k2 - k1' ≤ 31 := by_contra fun hgt ↦ by
        have hlt31 : k1' + 31 < k2 := by omega
        have h31 := hs_drop 31 hlt31; norm_num at h31
        linarith [(hk1_k2 (k1' + 31) (Finset.mem_Ico.mpr ⟨by omega, hlt31⟩)).1]
      have hdiff := (abs_le.mp (oscX_D_le_of_le sys hk1'.2.1)).2
      have hcast : ((k2 - k1' : ℕ) : ℝ) ≤ 31 := by exact_mod_cast hk2_sub
      linarith
  have hsig_k1_k2 : ∑ k ∈ Finset.Ico k1 k2, sys.sig k ≤ 17 / 60 := by
    have hD_diff : (9 / 5 : ℝ) * ∑ k ∈ Finset.Ico k1 k2, sys.sig k ≤ sys.D k2 - sys.D k1 := by
      rw [oscX_D_sum_eq sys hk1_lt_k2.le, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ by nlinarith [(hk1_k2 k hk).1, (sys.hsig_bd k).1]
    linarith [sys.hT_ge.2.2.1, hk1.2]
  have hk2_ge_half : -(1 / 2 : ℝ) ≤ sys.s k2 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k2 ≠ 0)
    have hsm : 1 / 2 < sys.s m := by
      linarith [(hk1_k2 m (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1]
    have hdiff := (abs_le.mp (oscX_D_diff_le sys m)).1; rw [show m + 1 = k2 by omega] at hdiff
    have hmul : sys.a * (1 / 2 : ℝ) ≤ sys.a * sys.s m := by nlinarith [sys.ha1.1]
    rw [show k2 = m + 1 by omega, sys.hs_succ m]
    exact ge_clampBox_of_le (by norm_num)
      (by linarith [sys.hno_overshoot, (abs_le.mp (sys.hpert_bd m)).2])
  have hstep_from_k2 : ∀ k, k2 ≤ k → k ≤ k2 + 58 →
      sys.T_exit - 1 / 50 ≤ sys.D k ∧ sys.D k ≤ sys.T_hi + 1 / 20 ∧
      (1 / 2 < sys.s k → sys.s k ≤ 9 / 10 →
        sys.s (k + 1) ≤ sys.s k - 1 / 100 ∧ -(1 / 2 : ℝ) ≤ sys.s (k + 1)) ∧
      (sys.s k ≤ 1 / 2 → sys.s (k + 1) ≤ max (-1 : ℝ) (sys.s k - 1 / 12)) := by
    intro k hk_ge hk_le
    have hdiff := abs_le.mp (oscX_D_le_of_le sys hk_ge)
    have hcast : ((k - k2 : ℕ) : ℝ) ≤ 58 := by exact_mod_cast (by omega : k - k2 ≤ 58)
    have hpm := abs_le.mp (sys.hpert_bd k)
    have hD_k2_gt : sys.T_exit < sys.D k2 := hD_k1_k2 k2 hk1_lt_k2.le le_rfl
    have ha_sub : 0 ≤ sys.a - 1 := by linarith [sys.ha1.1]
    refine ⟨by linarith, by linarith, fun h12 h9 ↦ ?_, fun h12 ↦ ?_⟩
    · have hmul : (sys.a - 1) * sys.s k ≤ (sys.a - 1) * (9 / 10) :=
        mul_le_mul_of_nonneg_left h9 ha_sub
      have ha_mul : sys.a * (1 / 2 : ℝ) ≤ sys.a * sys.s k := by nlinarith [sys.ha1.1]
      rw [sys.hs_succ k]
      exact ⟨clampBox_le_min_one (by linarith) (by linarith [sys.hstep_9]),
        ge_clampBox_of_le (by norm_num) (by linarith [sys.hno_overshoot])⟩
    · have hmul : (sys.a - 1) * sys.s k ≤ (sys.a - 1) * (1 / 2) :=
        mul_le_mul_of_nonneg_left h12 ha_sub
      rw [sys.hs_succ k, clampBox]
      exact max_le (le_max_left _ _) (le_trans (min_le_right _ _)
        (le_trans (by linarith [sys.hstep_half]) (le_max_right _ _)))
  have hex_mid : ∃ k, k2 ≤ k ∧ k ≤ k2 + 40 ∧ sys.s k ≤ 1 / 2 := by
    by_contra hnone; push Not at hnone
    have hdrop : ∀ m ≤ 40, sys.s (k2 + m) ≤ 9 / 10 - (m : ℝ) / 100 := fun m hm ↦ by
      induction m with
      | zero => simpa using hk2.2
      | succ m ih =>
        have hsm := (hstep_from_k2 (k2 + m) (by omega) (by omega)).2.2.1
          (hnone (k2 + m) (by omega) (by omega))
          (by linarith [ih (by omega), Nat.cast_nonneg (α := ℝ) m])
        rw [← add_assoc]; push_cast; linarith [hsm.1, ih (by omega), Nat.cast_nonneg (α := ℝ) m]
    have h40 := hdrop 40 le_rfl
    have hg40 := hnone (k2 + 40) (by omega) le_rfl; norm_num at h40; linarith
  let k_mid := Nat.find hex_mid; have hk_mid := Nat.find_spec hex_mid
  have hmid_inv : ∀ j, k2 ≤ j → j ≤ k_mid → -(1 / 2 : ℝ) ≤ sys.s j ∧
      (j < k_mid → sys.s j ≤ 9 / 10) := fun j hj ↦ by
    induction j, hj using Nat.le_induction with
    | base => intro _; exact ⟨hk2_ge_half, fun _ ↦ hk2.2⟩
    | succ p hp ihp =>
      intro hp1; have ih := ihp (by omega)
      have hp_gt : 1 / 2 < sys.s p := by_contra fun hle ↦ absurd (by omega : p < k_mid)
        (not_lt.mpr (Nat.find_min' hex_mid ⟨hp, by omega, not_lt.mp hle⟩))
      have hsp := (hstep_from_k2 p hp (by omega)).2.2.1 hp_gt (ih.2 (by omega))
      exact ⟨hsp.2, fun _ ↦ by linarith [hsp.1, ih.2 (by omega)]⟩
  have hex3 : ∃ k, k_mid ≤ k ∧ k ≤ k_mid + 18 ∧ sys.s k = -1 := by
    by_contra hnone; push Not at hnone
    have hgt1 : ∀ m ≤ 18, -1 < sys.s (k_mid + m) := fun m hm ↦
      lt_of_le_of_ne (sys.hs_mem _).1 (Ne.symm (hnone (k_mid + m) (by omega) (by omega)))
    have hdrop : ∀ m ≤ 18, sys.s (k_mid + m) ≤ 1 / 2 - (m : ℝ) / 12 := fun m hm ↦ by
      induction m with
      | zero => simpa [k_mid] using hk_mid.2.2
      | succ m ih =>
        have hsm := (hstep_from_k2 (k_mid + m) (by omega) (by omega)).2.2.2
          (by linarith [ih (by omega), Nat.cast_nonneg (α := ℝ) m])
        have hgt := hgt1 (m + 1) hm; rw [← add_assoc] at hgt ⊢
        rcases le_total (-1 : ℝ) (sys.s (k_mid + m) - 1 / 12) with hmax | hmax
        · rw [max_eq_right hmax] at hsm; push_cast
          linarith [ih (by omega), Nat.cast_nonneg (α := ℝ) m]
        · rw [max_eq_left hmax] at hsm; linarith
    have h18 := hdrop 18 le_rfl; have hg18 := hgt1 18 le_rfl; norm_num at h18; linarith
  obtain ⟨k3, hk3_ge, hk3_le, hsk3⟩ := hex3
  have hD_mid := hstep_from_k2 k_mid hk_mid.1 (by omega)
  have hD_k3 := hstep_from_k2 k3 (le_trans hk_mid.1 hk3_ge) (by omega)
  exact ⟨k1, k2, k_mid, k3, hk1.1, hk1_lt_k2, hk_mid.1, hk3_ge, hk_mid.2.1, hk3_le, hk0_k1, hsk1,
    hk1.2, hD_k1_le, hk1_k2, hsig_k1_k2, fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; exact by_contra fun hle ↦
        absurd hk.2 (not_lt.mpr (Nat.find_min' hex_mid ⟨hk.1, by omega, not_lt.mp hle⟩)),
    fun k h1 h2 ↦ (hmid_inv k h1 h2).1, ⟨(hmid_inv k_mid hk_mid.1 le_rfl).1, hk_mid.2.2⟩,
    hD_mid.1, hD_mid.2.1, hsk3, hD_k3.1, hD_k3.2.1⟩

/-! ### 4a. Global Invariants for PLADA and PPALA -/

/-- Compact convex box `[12, 28] × [12, 28] × [-1, 1]` containing all dual iterates `λ_k`. -/
noncomputable def oscLamBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  Optimization.productSet (fun j : Fin 3 ↦
    match j with | 0 => Set.Icc (12 : ℝ) 28 | 1 => Set.Icc (12 : ℝ) 28 | 2 => Set.Icc (-1 : ℝ) 1)

/-- Coordinate characterization of `oscLamBox`. -/
theorem mem_oscLamBox_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ oscLamBox ↔
      v 0 ∈ Set.Icc (12 : ℝ) 28 ∧ v 1 ∈ Set.Icc (12 : ℝ) 28 ∧ v 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [oscLamBox, Optimization.mem_productSet_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j <;> assumption⟩

private theorem oscLamBox_convex : Convex ℝ oscLamBox :=
  Optimization.convex_productSet fun j ↦ by fin_cases j <;> exact convex_Icc _ _

/-- Compactness of `oscLamBox`. -/
theorem oscLamBox_isCompact : IsCompact oscLamBox := by
  have hcl : IsClosed oscLamBox :=
    Optimization.isClosed_productSet fun j ↦ by fin_cases j <;> exact isClosed_Icc
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 40).of_isClosed_subset hcl
    fun v hv ↦ ?_
  rcases mem_oscLamBox_iff.mp hv with ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; nlinarith

private theorem osc_D_step_upper {a pert D s sig : ℝ}
    (ha : 1 < a ∧ a ≤ 5 / 4) (hpert : -pert ≤ 3 / 20)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hsig : 0 ≤ sig ∧ sig ≤ 1 / 10000)
    (hD : D + (1 / 10 : ℝ) * s ≤ 11) :
    D + 2 * sig * s + (1 / 10 : ℝ) * clampBox (a * s - (1 / 40) * (D + pert)) ≤ 11 := by
  set t := a * s - (1 / 40) * (D + pert)
  by_cases hD10 : D ≤ 21 / 2
  · have hDs : D + 2 * sig * s ≤ 21 / 2 + 1 / 5000 := by nlinarith [hs.2, hsig.1, hsig.2]
    linarith [clampBox_mem (t := t).2]
  · push Not at hD10
    have ht_le : t ≤ s - 1 / 200 := by dsimp only [t]; nlinarith [hs.2, ha.1, ha.2, hpert]
    by_cases hs0 : s ≤ 0
    · have hDs : D + 2 * sig * s ≤ D := by nlinarith [hsig.1]
      linarith [clampBox_le_min_one (t := t) hs.1 (by linarith)]
    · push Not at hs0
      have hDs : D + 2 * sig * s ≤ D + 1 / 5000 := by nlinarith [hs.2, hsig.1, hsig.2]
      rcases le_total t (-1) with ht1 | ht1
      · rw [show clampBox t = -1 by
          simp [clampBox, min_eq_right (by linarith : t ≤ 1), ht1]]; linarith
      · linarith [clampBox_le_min_one (t := t) ht1 le_rfl]

private theorem osc_D_step_le {a pert D s sig : ℝ}
    (ha : 1 < a ∧ a ≤ 5 / 4) (hpert : |pert| ≤ 3 / 20)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hsig : 0 ≤ sig ∧ sig ≤ 1 / 10000)
    (hD : |D + (1 / 10 : ℝ) * s| ≤ 11) :
    |D + 2 * sig * s + (1 / 10 : ℝ) * clampBox (a * s - (1 / 40) * (D + pert))| ≤ 11 := by
  rcases abs_le.mp hpert with ⟨hp1, hp2⟩; rcases abs_le.mp hD with ⟨hD1, hD2⟩
  refine abs_le.mpr ⟨?_, osc_D_step_upper ha (by linarith) hs hsig hD2⟩
  have hlow := osc_D_step_upper (pert := -pert) (D := -D) (s := -s) ha (by linarith)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ hsig (by linarith)
  rw [show clampBox (a * (-s) - (1 / 40) * (-D + -pert)) =
    -clampBox (a * s - (1 / 40) * (D + pert)) by rw [← clampBox_neg]; congr 1; ring] at hlow
  linarith

/-- Global per-iterate invariant for the oscillator trajectories (`fl = 0` for PLADA,
`fl = 1` for PPALA). -/
structure OscInv (fl : ℝ) (w : AlgoState 1 3) : Prop where
  hx_eq : w.x = WithLp.toLp 2 (fun _ : Fin 1 ↦ w.x 0)
  hs_mem : w.x 0 ∈ Set.Icc (-1 : ℝ) 1
  hu0 : w.u 0 = 0
  hu1 : w.u 1 = 0
  hu2_ge : 0 ≤ w.u 2
  hu2_lt : w.u 2 < 9 / 20
  hmu_sum : w.mu 0 + w.mu 1 = 40
  hmu_diff : |w.mu 0 - w.mu 1 + (1 / 10 : ℝ) * w.x 0| ≤ 11
  hlam : w.lam = w.mu + (oscProb.g w.x + w.u)
  hz : w.z = optZ 2 w.lam w.mu
  hm2_lo : -(1 + fl) / 5 - 1 / 100 ≤ w.mu 2 - (1 / 25 : ℝ) * max (1 / 5 - w.u 2) 0
  hm2_hi : w.mu 2 + (1 / 25 : ℝ) * w.u 2 ≤ 1 / 2

/-- Derived uniform bounds from `OscInv`. -/
structure OscBounds (fl : ℝ) (w : AlgoState 1 3) : Prop where
  hD_bd : |w.mu 0 - w.mu 1| ≤ 12
  hm2_lo : -(1 + fl) / 5 - 1 / 100 ≤ w.mu 2
  hm2_hi : w.mu 2 ≤ 1 / 2
  hl2 : |w.lam 2| ≤ 1
  h2l2 : |2 * w.lam 2 - w.mu 2| ≤ 3 / 2
  hlam_box : w.lam ∈ oscLamBox
  hlam_norm : ‖w.lam‖ ≤ 35
  hu_norm : ‖w.u‖ ≤ 1
  hdiff_sq : ‖w.lam - w.mu‖ ^ 2 ≤ 3

/-- Derive `OscBounds` from `OscInv` for `fl ∈ {0, 1}`. -/
theorem oscInv_bounds {fl : ℝ} {w : AlgoState 1 3}
    (hfl : fl = 0 ∨ fl = 1) (hw : OscInv fl w) : OscBounds fl w := by
  have hs1 := hw.hs_mem.1; have hs2 := hw.hs_mem.2
  have hg2_lo : -(1 / 5 : ℝ) ≤ oscProb.g w.x 2 := by
    change (1 / 10 : ℝ) * (w.x 0 - 1) ≥ -(1 / 5); linarith
  have hg2_hi : oscProb.g w.x 2 ≤ 0 := by
    change (1 / 10 : ℝ) * (w.x 0 - 1) ≤ 0; linarith
  have hD_bd : |w.mu 0 - w.mu 1| ≤ 12 := by
    rcases abs_le.mp hw.hmu_diff with ⟨h1, h2⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm2_lo : -(1 + fl) / 5 - 1 / 100 ≤ w.mu 2 := by
    linarith [hw.hm2_lo, le_max_right (1 / 5 - w.u 2) 0]
  have hm2_hi : w.mu 2 ≤ 1 / 2 := by linarith [hw.hm2_hi, hw.hu2_ge]
  have hl0 : w.lam 0 = w.mu 0 + w.x 0 := by rw [hw.hlam]; simp [oscProb, hw.hu0]
  have hl1 : w.lam 1 = w.mu 1 - w.x 0 := by rw [hw.hlam]; simp [oscProb, hw.hu1]; ring
  have hl2 : w.lam 2 = w.mu 2 + oscProb.g w.x 2 + w.u 2 := by rw [hw.hlam]; simp; ring
  have hfl_le : fl ≤ 1 := by rcases hfl with rfl | rfl <;> norm_num
  have hml2_ge : -(1 + fl) / 5 - 1 / 100 + 1 / 125 ≤ w.mu 2 + w.u 2 := by
    have hm2 := hw.hm2_lo
    rcases le_total (w.u 2) (1 / 5) with hu | hu
    · rw [max_eq_left (by linarith)] at hm2; linarith [hw.hu2_ge]
    · rw [max_eq_right (by linarith)] at hm2; linarith
  have hl2_mem : w.lam 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [hw.hm2_hi, hw.hu2_lt]⟩
  have h2l2_mem : 2 * w.lam 2 - w.mu 2 ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) :=
    ⟨by linarith [hw.hu2_ge], by linarith [hw.hm2_hi, hw.hu2_lt]⟩
  rcases abs_le.mp hD_bd with ⟨hD1, hD2⟩
  have hlam_box : w.lam ∈ oscLamBox := mem_oscLamBox_iff.mpr
    ⟨⟨by linarith [hw.hmu_sum], by linarith [hw.hmu_sum]⟩,
     ⟨by linarith [hw.hmu_sum], by linarith [hw.hmu_sum]⟩, hl2_mem⟩
  have hlam_norm : ‖w.lam‖ ≤ 35 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h01 : (w.lam 0) ^ 2 + (w.lam 1) ^ 2 =
        ((w.lam 0 + w.lam 1) ^ 2 + (w.lam 0 - w.lam 1) ^ 2) / 2 := by ring
    have hsum : (w.lam 0 + w.lam 1) ^ 2 = 40 ^ 2 := by
      rw [show w.lam 0 + w.lam 1 = 40 by linarith [hw.hmu_sum]]
    have hdiff : (w.lam 0 - w.lam 1) ^ 2 ≤ 14 ^ 2 := by nlinarith
    have h2sq : (w.lam 2) ^ 2 ≤ 1 := by nlinarith [hl2_mem.1, hl2_mem.2]
    linarith
  have hu_norm : ‖w.u‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, hw.hu0, hw.hu1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
    nlinarith [hw.hu2_ge, hw.hu2_lt]
  have hdiff_sq : ‖w.lam - w.mu‖ ^ 2 ≤ 3 := by
    rw [show w.lam - w.mu = oscProb.g w.x + w.u by rw [hw.hlam, add_sub_cancel_left],
      PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    change (w.x 0 + w.u 0) ^ 2 + (-w.x 0 + w.u 1) ^ 2 + (oscProb.g w.x 2 + w.u 2) ^ 2 ≤ 3
    rw [hw.hu0, hw.hu1, add_zero, add_zero]
    nlinarith [sq_nonneg (w.x 0), hw.hu2_ge, hw.hu2_lt]
  exact ⟨hD_bd, hm2_lo, hm2_hi, abs_le.mpr hl2_mem, abs_le.mpr h2l2_mem,
    hlam_box, hlam_norm, hu_norm, hdiff_sq⟩

private theorem oscThird_step_inv {fl sig m2 g2 g2' u2 : ℝ}
    (hfl : fl = 0 ∨ fl = 1) (hsig : 0 ≤ sig ∧ sig ≤ 1 / 10000)
    (hg2 : -(1 / 5 : ℝ) ≤ g2 ∧ g2 ≤ 0) (hg2' : -(1 / 5 : ℝ) ≤ g2' ∧ g2' ≤ 0)
    (hu2 : 0 ≤ u2 ∧ u2 < 9 / 20)
    (hm2_lo : -(1 + fl) / 5 - 1 / 100 ≤ m2 - (1 / 25 : ℝ) * max (1 / 5 - u2) 0)
    (hm2_hi : m2 + (1 / 25 : ℝ) * u2 ≤ 1 / 2) :
    let u2' := max 0 (u2 - (1 / 400 : ℝ) * (m2 + g2 + fl * g2' + (1 + fl) * u2))
    let m2' := m2 + sig * (g2 + u2)
    0 ≤ u2' ∧ u2' < 9 / 20 ∧
      -(1 + fl) / 5 - 1 / 100 ≤ m2' - (1 / 25 : ℝ) * max (1 / 5 - u2') 0 ∧
      m2' + (1 / 25 : ℝ) * u2' ≤ 1 / 2 := by
  have hfl0 : 0 ≤ fl := by rcases hfl with rfl | rfl <;> norm_num
  have hfl1 : fl ≤ 1 := by rcases hfl with rfl | rfl <;> norm_num
  have hsg_lo : -(1 / 50000 : ℝ) ≤ sig * (g2 + u2) := by
    nlinarith [hsig.1, hsig.2, hg2.1, hu2.1]
  have hsg_hi : sig * (g2 + u2) ≤ (1 / 10000 : ℝ) * u2 := by
    nlinarith [hsig.1, hsig.2, hg2.2, hu2.1]
  have hm2_ge : -(1 + fl) / 5 - 1 / 100 ≤ m2 := by
    linarith [hm2_lo, le_max_right (1 / 5 - u2) 0]
  set t_u := u2 - (1 / 400 : ℝ) * (m2 + g2 + fl * g2' + (1 + fl) * u2)
  set u2' := max 0 t_u; set m2' := m2 + sig * (g2 + u2)
  have hfg'_lo : -(fl / 5) ≤ fl * g2' := by nlinarith [hg2'.1, hfl0]
  have hfg'_hi : fl * g2' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfl0 hg2'.2
  have hu2'_lt : u2' < 9 / 20 := by
    have hflu : (1 - (1 + fl) / 400) * u2 < (1 - (1 + fl) / 400) * (9 / 20) :=
      mul_lt_mul_of_pos_left hu2.2 (by linarith)
    have htid : t_u = (1 - (1 + fl) / 400) * u2 - (1 / 400) * (m2 + g2 + fl * g2') := by
      dsimp only [t_u]; ring
    exact max_lt (by norm_num) (by rw [htid]; linarith)
  refine ⟨le_max_left _ _, hu2'_lt, ?_, ?_⟩
  · by_cases hu'_ge : 1 / 5 ≤ u2'
    · rw [max_eq_right (by linarith)]
      rcases le_total 0 (g2 + u2) with hgu | hgu
      · linarith [mul_nonneg hsig.1 hgu]
      · have hm2' := hm2_lo; rw [max_eq_left (by linarith)] at hm2'
        have hsgu : (1 / 10000 : ℝ) * (-(1 / 5 - u2)) ≤ sig * (g2 + u2) := by
          nlinarith [hsig.1, hsig.2, hg2.1]
        linarith
    · push Not at hu'_ge; rw [max_eq_left (by linarith)]
      by_cases hm2_ge2 : -(1 + fl) / 5 ≤ m2
      · linarith [le_max_left (0 : ℝ) t_u]
      · push Not at hm2_ge2
        have hu_le : u2 ≤ 1 / 5 := by_contra fun hgt ↦ by
          have hpos : 0 < (1 - (1 + fl) / 400) * (u2 - 1 / 5) :=
            mul_pos (by linarith) (by linarith)
          have htu_id : t_u - 1 / 5 = (1 - (1 + fl) / 400) * (u2 - 1 / 5) -
              (1 / 400) * (m2 + (1 + fl) / 5 + g2 + fl * g2') := by dsimp only [t_u]; ring
          linarith [le_max_right (0 : ℝ) t_u]
        have hm2' := hm2_lo; rw [max_eq_left (by linarith)] at hm2'
        have hflu : fl * u2 ≤ fl / 5 := by nlinarith [hu_le, hfl0]
        have htu_le : t_u ≤ u2' := le_max_right _ _
        have hsgu : sig * (g2 + u2) ≥ min 0 ((1 / 10000 : ℝ) * (g2 + u2)) := by
          rcases le_total (g2 + u2) 0 with hgu | hgu
          · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hsig.2 hgu)
          · exact le_trans (min_le_left _ _) (mul_nonneg hsig.1 hgu)
        rcases min_cases (0 : ℝ) ((1 / 10000 : ℝ) * (g2 + u2)) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
          (dsimp only [t_u] at htu_le; linarith)
  · by_cases hm2_le : m2 ≤ 2 / 5
    · linarith
    · push Not at hm2_le
      rcases le_total t_u 0 with htu | htu
      · rw [show u2' = 0 from max_eq_left htu]; linarith
      · rw [show u2' = t_u from max_eq_right htu]; dsimp only [t_u]
        have hflu0 : 0 ≤ fl * u2 := mul_nonneg hfl0 hu2.1; linarith

private theorem oscInv_step {fl a sig : ℝ} {w w' : AlgoState 1 3}
    (hfl : fl = 0 ∨ fl = 1) (ha : 1 < a ∧ a ≤ 5 / 4) (hw : OscInv fl w)
    (hsig : 0 ≤ sig ∧ sig ≤ 1 / 10000)
    (hx' : w'.x = vec1 (clampBox (a * w.x 0 - (1 / 40) *
      (w.mu 0 - w.mu 1 + (1 / 10 : ℝ) * ((1 + fl) * w.lam 2 - fl * w.mu 2)))))
    (hu' : w'.u = Optimization.metricProj (nonnegOrthant 3)
      (w.u - (1 / 400 : ℝ) • (w.lam + fl • (oscProb.g w'.x + w.u))))
    (hmu' : w'.mu = w.mu + sig • (w.lam - w.mu))
    (hlam' : w'.lam = w'.mu + (oscProb.g w'.x + w'.u))
    (hz' : w'.z = optZ 2 w'.lam w'.mu) : OscInv fl w' := by
  have hbd := oscInv_bounds hfl hw
  set pert := (1 / 10 : ℝ) * ((1 + fl) * w.lam 2 - fl * w.mu 2)
  have hpert : |pert| ≤ 3 / 20 := by
    rcases hfl with rfl | rfl
    · simp only [pert, add_zero, one_mul, zero_mul, sub_zero, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith [hbd.hl2]
    · simp only [pert, show (1 + (1 : ℝ)) * w.lam 2 - 1 * w.mu 2 = 2 * w.lam 2 - w.mu 2 by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith [hbd.h2l2]
  have hs'_eq : w'.x 0 = clampBox (a * w.x 0 - (1 / 40) * (w.mu 0 - w.mu 1 + pert)) := by
    rw [hx']; rfl
  have hs'_mem : w'.x 0 ∈ Set.Icc (-1 : ℝ) 1 := by rw [hs'_eq]; exact clampBox_mem
  have hu'_eq : ∀ j : Fin 3, w'.u j = max 0
      (w.u j - (1 / 400 : ℝ) * (w.lam j + fl * (oscProb.g w'.x j + w.u j))) := fun j ↦ by
    rw [hu', metricProj_nonnegOrthant_eq, posPartVec_apply]; rfl
  have hl0 : w.lam 0 = w.mu 0 + w.x 0 := by rw [hw.hlam]; simp [oscProb, hw.hu0]
  have hl1 : w.lam 1 = w.mu 1 - w.x 0 := by rw [hw.hlam]; simp [oscProb, hw.hu1]; ring
  have hl2 : w.lam 2 = w.mu 2 + oscProb.g w.x 2 + w.u 2 := by rw [hw.hlam]; simp; ring
  have hu'0 : w'.u 0 = 0 := by
    rw [hu'_eq 0, hw.hu0, show oscProb.g w'.x 0 = w'.x 0 from rfl, add_zero]
    refine max_eq_left ?_
    rcases hfl with rfl | rfl <;>
      linarith [hl0, hw.hmu_sum, abs_le.mp hbd.hD_bd, hw.hs_mem.1, hs'_mem.1]
  have hu'1 : w'.u 1 = 0 := by
    rw [hu'_eq 1, hw.hu1, show oscProb.g w'.x 1 = -w'.x 0 from rfl, add_zero]
    refine max_eq_left ?_
    rcases hfl with rfl | rfl <;>
      linarith [hl1, hw.hmu_sum, abs_le.mp hbd.hD_bd, hw.hs_mem.2, hs'_mem.2]
  have hmu'0 : w'.mu 0 = w.mu 0 + sig * w.x 0 := by rw [hmu']; simp [hl0]
  have hmu'1 : w'.mu 1 = w.mu 1 - sig * w.x 0 := by rw [hmu']; simp [hl1]; ring
  have hmu'_diff : |w'.mu 0 - w'.mu 1 + (1 / 10 : ℝ) * w'.x 0| ≤ 11 := by
    rw [hmu'0, hmu'1, hs'_eq, show w.mu 0 + sig * w.x 0 - (w.mu 1 - sig * w.x 0) =
      (w.mu 0 - w.mu 1) + 2 * sig * w.x 0 by ring]
    exact osc_D_step_le ha hpert hw.hs_mem hsig hw.hmu_diff
  have hg2 : -(1 / 5 : ℝ) ≤ oscProb.g w.x 2 ∧ oscProb.g w.x 2 ≤ 0 := by
    change -(1 / 5 : ℝ) ≤ (1 / 10 : ℝ) * (w.x 0 - 1) ∧ (1 / 10 : ℝ) * (w.x 0 - 1) ≤ 0
    exact ⟨by linarith [hw.hs_mem.1], by linarith [hw.hs_mem.2]⟩
  have hg2' : -(1 / 5 : ℝ) ≤ oscProb.g w'.x 2 ∧ oscProb.g w'.x 2 ≤ 0 := by
    change -(1 / 5 : ℝ) ≤ (1 / 10 : ℝ) * (w'.x 0 - 1) ∧ (1 / 10 : ℝ) * (w'.x 0 - 1) ≤ 0
    exact ⟨by linarith [hs'_mem.1], by linarith [hs'_mem.2]⟩
  have hthird := oscThird_step_inv hfl hsig hg2 hg2' ⟨hw.hu2_ge, hw.hu2_lt⟩ hw.hm2_lo hw.hm2_hi
  have hu'2_eq : w'.u 2 = max 0 (w.u 2 - (1 / 400 : ℝ) *
      (w.mu 2 + oscProb.g w.x 2 + fl * oscProb.g w'.x 2 + (1 + fl) * w.u 2)) := by
    rw [hu'_eq 2, hl2]; congr 1; ring
  have hm'2_eq : w'.mu 2 = w.mu 2 + sig * (oscProb.g w.x 2 + w.u 2) := by
    rw [hmu', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hl2]; ring
  rw [← hu'2_eq, ← hm'2_eq] at hthird
  exact ⟨by rw [hx']; rfl, hs'_mem, hu'0, hu'1, hthird.1, hthird.2.1,
    by linarith [hw.hmu_sum], hmu'_diff, hlam', hz', hthird.2.2.1, hthird.2.2.2⟩

/-- Global invariant `OscInv 0` holds at every iterate of `oscPLADASeq`. -/
theorem oscPLADASeq_inv (k : ℕ) : OscInv 0 (oscPLADASeq k) := by
  induction k with
  | zero =>
    refine ⟨by ext i; fin_cases i; simp [oscPLADASeq, oscW0],
      ⟨by simp [oscPLADASeq, oscW0], by simp [oscPLADASeq, oscW0]⟩, by simp [oscPLADASeq, oscW0],
      by simp [oscPLADASeq, oscW0], by simp [oscPLADASeq, oscW0],
      by simp [oscPLADASeq, oscW0], by simp [oscPLADASeq, oscW0]; norm_num,
      by simp [oscPLADASeq, oscW0]; norm_num, ?_, ?_,
      by simp [oscPLADASeq, oscW0]; norm_num, by simp [oscPLADASeq, oscW0]⟩
    · ext j; fin_cases j <;> simp [oscPLADASeq, oscW0, oscProb] <;> norm_num
    · ext j; fin_cases j <;> simp [oscPLADASeq, oscW0, optZ_def] <;> norm_num
  | succ k ih =>
    set w := oscPLADASeq k; set sig := pladaSigma 1 (1 / 10000 : ℝ) (pladaDelta 1 k) w.lam w.mu
    have hsig : 0 ≤ sig ∧ sig ≤ 1 / 10000 := by
      dsimp only [sig]; rw [pladaSigma_def, pladaDelta_def]
      exact ⟨le_min (by norm_num) (div_nonneg (by positivity) (by positivity)), min_le_left _ _⟩
    have hl0 : w.lam 0 = w.mu 0 + w.x 0 := by rw [ih.hlam]; simp [oscProb, ih.hu0]
    have hl1 : w.lam 1 = w.mu 1 - w.x 0 := by rw [ih.hlam]; simp [oscProb, ih.hu1]; ring
    refine oscInv_step (fl := 0) (a := 5 / 4) (Or.inl rfl) ⟨by norm_num, by norm_num⟩ ih hsig
      (by change vec1 _ = _; rw [hl0, hl1]; congr 2; ring)
      (by simp [w, oscPLADASeq, oscPLADAStep]) rfl
      (by simp [oscPLADASeq, oscPLADAStep, one_smul]) rfl

private theorem oscPPALAParams_rho :
    rhoParam oscPPALAParams.alpha oscPPALAParams.beta = 1 := oscProb_rho

private theorem oscPPALASeq_one_eq :
    oscPPALASeq 1 = ⟨vec1 1, 0, vec3 (1 / 2) (-(1 / 2)) 0,
      vec3 (21 + 1 / 3) (19 - 1 / 3) 0, vec3 (20 + 1 / 3) (20 - 1 / 3) 0⟩ := by
  dsimp only [oscPPALASeq]
  rw [ppalaSeq_succ, ppalaSeq_zero, ppalaStep_def, oscPPALAParams_rho]
  dsimp only [oscPPALAParams]
  have hgx : gradXppalSmooth oscProb 1 oscW0.x oscW0.u oscW0.lam = vec1 (-8) := by
    rw [gradXppalSmooth_def, oscProb_f_grad, oscProb_smoothJacobian]
    ext i; fin_cases i; simp [oscW0, oscProb, vec1]; ring
  have hx1 : proxMap oscProb.r (1 / 40 : ℝ)
      (oscW0.x - (1 / 40 : ℝ) • gradXppalSmooth oscProb 1 oscW0.x oscW0.u oscW0.lam) =
      vec1 1 := by
    rw [hgx, oscProb_proxMap_eq _ (by norm_num)]
    congr 1; rw [show (oscW0.x - (1 / 40 : ℝ) • vec1 (-8)) 0 = (6 / 5 : ℝ) by
      simp [oscW0, vec1]; norm_num]
    exact clampBox_eq_one_of_ge (by norm_num)
  have hu1 : Optimization.metricProj (nonnegOrthant 3)
      (oscW0.u - (1 / 400 : ℝ) • (oscW0.lam + (1 : ℝ) • (oscProb.g (vec1 1) + oscW0.u))) =
      0 := by
    rw [metricProj_nonnegOrthant_eq]; ext j; fin_cases j
    · simp [oscW0, oscProb, vec1]; norm_num
    · simp [oscW0, oscProb, vec1]
    · simp [oscW0, oscProb, vec1]
  have hsig : ppalaSigma (ppalaDelta 10000 1 0) oscW0.lam oscW0.mu = 1 / 3 := by
    rw [ppalaSigma_def, ppalaDelta_q_one, show ‖oscW0.lam - oscW0.mu‖ ^ 2 = 2 by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, oscW0]; norm_num]
    norm_num
  have hmu1 : oscW0.mu + (1 / 3 : ℝ) • (oscW0.lam - oscW0.mu) =
      vec3 (20 + 1 / 3) (20 - 1 / 3) 0 := by
    ext j; fin_cases j <;> simp [oscW0, vec3] <;> norm_num
  have hlam1 : vec3 (20 + 1 / 3) (20 - 1 / 3) 0 + (1 : ℝ) • (oscProb.g (vec1 1) + 0) =
      vec3 (21 + 1 / 3) (19 - 1 / 3) 0 := by
    ext j; fin_cases j <;> simp [oscProb, vec1, vec3] <;> norm_num
  have hz1 : optZ 2 (vec3 (21 + 1 / 3) (19 - 1 / 3) 0) (vec3 (20 + 1 / 3) (20 - 1 / 3) 0) =
      vec3 (1 / 2) (-(1 / 2)) 0 := by
    ext j; fin_cases j <;> simp [optZ_def, vec3] <;> norm_num
  rw [hx1, hu1, hsig, hmu1, hlam1, hz1]

/-- Initial coordinates of `oscPPALASeq 1` (`s = 1`, `D = 2/3`). -/
theorem oscPPALASeq_one_coords :
    (oscPPALASeq 1).x 0 = 1 ∧ (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 = 2 / 3 := by
  rw [oscPPALASeq_one_eq]; simp [vec1, vec3]; norm_num

/-- Initial third-coordinate values of `oscPPALASeq 1` (`μ₁(2) = 0`, `u₁(2) = 0`). -/
theorem oscPPALASeq_one_third :
    (oscPPALASeq 1).mu 2 = 0 ∧ (oscPPALASeq 1).u 2 = 0 := by
  rw [oscPPALASeq_one_eq]; simp [vec3]

/-- Global invariant `OscInv 1` holds at every iterate `oscPPALASeq (k + 1)`. -/
theorem oscPPALASeq_inv_succ (k : ℕ) : OscInv 1 (oscPPALASeq (k + 1)) := by
  induction k with
  | zero =>
    rw [oscPPALASeq_one_eq]
    refine ⟨rfl, ⟨by norm_num, by norm_num⟩, rfl, rfl, le_rfl, by norm_num,
      by simp [vec3]; norm_num, by simp [vec3, vec1]; norm_num, ?_, ?_,
      by simp [vec3]; norm_num, by simp [vec3]⟩
    · ext j; fin_cases j <;> simp [vec3, vec1, oscProb] <;> norm_num
    · ext j; fin_cases j <;> simp [vec3, optZ_def] <;> norm_num
  | succ k ih =>
    have hη : oscPPALAParams.eta = 1 / 40 := rfl
    have hτ : oscPPALAParams.tau = 1 / 400 := rfl
    have hp : oscPPALAParams.p = 10000 := rfl
    have hq : oscPPALAParams.q = 1 := rfl
    have hα : oscPPALAParams.alpha = 2 := rfl
    set w := oscPPALASeq (k + 1)
    rw [show oscPPALASeq (k + 1 + 1) = ppalaStep oscProb oscPPALAParams (k + 1) w from
      ppalaSeq_succ oscProb oscPPALAParams oscW0 (k + 1),
      ppalaStep_def, oscPPALAParams_rho, hη, hτ, hp, hq, hα]
    set sig := ppalaSigma (ppalaDelta 10000 1 (k + 1)) w.lam w.mu
    have hsig : 0 ≤ sig ∧ sig ≤ 1 / 10000 := by
      dsimp only [sig]; rw [ppalaSigma_def, ppalaDelta_q_one]
      have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hd : 1 / (10000 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 10000 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact ⟨div_nonneg (one_div_nonneg.mpr (by positivity)) (by positivity),
        le_trans (div_le_self (by positivity) (by linarith [sq_nonneg ‖w.lam - w.mu‖])) hd⟩
    have hx1_eq : proxMap oscProb.r (1 / 40 : ℝ)
        (w.x - (1 / 40 : ℝ) • gradXppalSmooth oscProb 1 w.x w.u w.lam) =
        vec1 (clampBox ((6 / 5 : ℝ) * w.x 0 - (1 / 40) *
          (w.mu 0 - w.mu 1 + (1 / 10 : ℝ) * ((1 + 1) * w.lam 2 - 1 * w.mu 2)))) := by
      rw [oscProb_proxMap_eq _ (by norm_num), gradXppalSmooth_def, oscProb_f_grad,
        oscProb_smoothJacobian]
      have hl0 : w.lam 0 = w.mu 0 + w.x 0 := by rw [ih.hlam]; simp [oscProb, ih.hu0]
      have hl1 : w.lam 1 = w.mu 1 - w.x 0 := by rw [ih.hlam]; simp [oscProb, ih.hu1]; ring
      have hl2 : w.lam 2 = w.mu 2 + oscProb.g w.x 2 + w.u 2 := by rw [ih.hlam]; simp; ring
      congr 2; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
        vec1_apply, oscProb, PiLp.toLp_apply, hl0, hl1, hl2, ih.hu0, ih.hu1]; ring
    refine oscInv_step (fl := 1) (a := 6 / 5) (Or.inr rfl) ⟨by norm_num, by norm_num⟩ ih
      hsig hx1_eq rfl rfl (by simp only [one_smul]) rfl

private theorem oscInv_0_lam_box (k : ℕ) : (oscPLADASeq k).lam ∈ oscLamBox :=
  (oscInv_bounds (Or.inl rfl) (oscPLADASeq_inv k)).hlam_box

private theorem oscInv_1_lam_box (k : ℕ) : (oscPPALASeq k).lam ∈ oscLamBox := by
  cases k with
  | zero =>
    rw [oscPPALASeq, ppalaSeq_zero]
    refine mem_oscLamBox_iff.mpr ⟨?_, ?_, ?_⟩ <;> simp [oscW0] <;> norm_num
  | succ k => exact (oscInv_bounds (Or.inr rfl) (oscPPALASeq_inv_succ k)).hlam_box

/-- Non-summability of the PLADA dual step sizes `σ_k` along `oscPLADASeq`. -/
theorem oscPLADASeq_sig_div (k0 : ℕ) (S : ℝ) :
    ∃ k1 : ℕ, k0 < k1 ∧ S ≤ ∑ k ∈ Finset.Ico k0 k1,
      pladaSigma 1 (1 / 10000 : ℝ) (pladaDelta 1 k)
        (oscPLADASeq k).lam (oscPLADASeq k).mu := by
  refine sigma_non_summable_of_inv_linear (C := 40000) (K0 := 0) (by norm_num) ?_ ?_ k0 S
  · intro k; rw [pladaSigma_def, pladaDelta_def]
    exact le_min (by norm_num) (div_nonneg (by positivity) (by positivity))
  · intro k _
    have hbd := oscInv_bounds (Or.inl rfl) (oscPLADASeq_inv k)
    rw [pladaSigma_def, pladaDelta_def]
    refine le_min
      (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])) ?_
    rw [one_mul, div_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [hbd.hdiff_sq, Nat.cast_nonneg (α := ℝ) k])

/-- Non-summability of the PPALA dual step sizes `σ_{k+1}` along `oscPPALASeq`. -/
theorem oscPPALASeq_sig_div (k0 : ℕ) (S : ℝ) :
    ∃ k1 : ℕ, k0 < k1 ∧ S ≤ ∑ k ∈ Finset.Ico k0 k1,
      ppalaSigma (ppalaDelta 10000 1 (k + 1))
        (oscPPALASeq (k + 1)).lam (oscPPALASeq (k + 1)).mu := by
  refine sigma_non_summable_of_inv_linear (C := 50000) (K0 := 0) (by norm_num) ?_ ?_ k0 S
  · intro k; rw [ppalaSigma_def, ppalaDelta_q_one]
    exact div_nonneg (one_div_nonneg.mpr (by positivity)) (by positivity)
  · intro k _
    have hbd := oscInv_bounds (Or.inr rfl) (oscPPALASeq_inv_succ k)
    rw [ppalaSigma_def, ppalaDelta_q_one, div_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by push_cast; nlinarith [hbd.hdiff_sq, Nat.cast_nonneg (α := ℝ) k])

/-- Scalar coordinate recurrences for `oscPLADASeq`. -/
theorem oscPLADASeq_step_coords (k : ℕ) :
    let w := oscPLADASeq k
    let w' := oscPLADASeq (k + 1)
    let sig := pladaSigma 1 (1 / 10000 : ℝ) (pladaDelta 1 k) w.lam w.mu
    w'.x 0 = clampBox ((5 / 4 : ℝ) * w.x 0 - (1 / 40) *
      ((w.mu 0 - w.mu 1) + (1 / 10 : ℝ) * w.lam 2)) ∧
    (w'.mu 0 - w'.mu 1) = (w.mu 0 - w.mu 1) + 2 * sig * w.x 0 ∧
    w'.u 2 = max 0 (w.u 2 - (1 / 400 : ℝ) * (w.mu 2 + oscProb.g w.x 2 + w.u 2)) ∧
    w'.mu 2 = w.mu 2 + sig * (oscProb.g w.x 2 + w.u 2) := by
  have ih := oscPLADASeq_inv k
  set w := oscPLADASeq k
  set sig := pladaSigma 1 (1 / 10000 : ℝ) (pladaDelta 1 k) w.lam w.mu
  have hl0 : w.lam 0 = w.mu 0 + w.x 0 := by rw [ih.hlam]; simp [oscProb, ih.hu0]
  have hl1 : w.lam 1 = w.mu 1 - w.x 0 := by rw [ih.hlam]; simp [oscProb, ih.hu1]; ring
  have hl2 : w.lam 2 = w.mu 2 + oscProb.g w.x 2 + w.u 2 := by rw [ih.hlam]; simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change clampBox _ = _; rw [hl0, hl1]; congr 1; ring
  · change (w.mu 0 + sig * (w.lam 0 - w.mu 0)) - (w.mu 1 + sig * (w.lam 1 - w.mu 1)) = _
    rw [hl0, hl1]; ring
  · change (Optimization.metricProj (nonnegOrthant 3) (w.u - (1 / 400 : ℝ) • w.lam)) 2 = _
    rw [metricProj_nonnegOrthant_eq, posPartVec_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hl2]
  · change w.mu 2 + sig * (w.lam 2 - w.mu 2) = _; rw [hl2]; ring

/-- Scalar coordinate recurrences for `oscPPALASeq (k + 1)`. -/
theorem oscPPALASeq_step_coords (k : ℕ) :
    let w := oscPPALASeq (k + 1)
    let w' := oscPPALASeq (k + 2)
    let sig := ppalaSigma (ppalaDelta 10000 1 (k + 1)) w.lam w.mu
    w'.x 0 = clampBox ((6 / 5 : ℝ) * w.x 0 - (1 / 40) *
      ((w.mu 0 - w.mu 1) + (1 / 10 : ℝ) * (2 * w.lam 2 - w.mu 2))) ∧
    (w'.mu 0 - w'.mu 1) = (w.mu 0 - w.mu 1) + 2 * sig * w.x 0 ∧
    w'.u 2 = max 0 (w.u 2 - (1 / 400 : ℝ) *
      (w.mu 2 + oscProb.g w.x 2 + oscProb.g w'.x 2 + 2 * w.u 2)) ∧
    w'.mu 2 = w.mu 2 + sig * (oscProb.g w.x 2 + w.u 2) := by
  have ih := oscPPALASeq_inv_succ k
  set w := oscPPALASeq (k + 1)
  have hη : oscPPALAParams.eta = 1 / 40 := rfl
  have hτ : oscPPALAParams.tau = 1 / 400 := rfl
  have hp : oscPPALAParams.p = 10000 := rfl
  have hq : oscPPALAParams.q = 1 := rfl
  have hα : oscPPALAParams.alpha = 2 := rfl
  have hstep : oscPPALASeq (k + 2) = ppalaStep oscProb oscPPALAParams (k + 1) w :=
    ppalaSeq_succ oscProb oscPPALAParams oscW0 (k + 1)
  have hl0 : w.lam 0 = w.mu 0 + w.x 0 := by rw [ih.hlam]; simp [oscProb, ih.hu0]
  have hl1 : w.lam 1 = w.mu 1 - w.x 0 := by rw [ih.hlam]; simp [oscProb, ih.hu1]; ring
  have hl2 : w.lam 2 = w.mu 2 + oscProb.g w.x 2 + w.u 2 := by rw [ih.hlam]; simp; ring
  have hx' : (oscPPALASeq (k + 2)).x =
      vec1 (clampBox ((6 / 5 : ℝ) * w.x 0 - (1 / 40) *
        ((w.mu 0 - w.mu 1) + (1 / 10 : ℝ) * (2 * w.lam 2 - w.mu 2)))) := by
    rw [hstep, ppalaStep_def, oscPPALAParams_rho, hη]
    dsimp only
    rw [oscProb_proxMap_eq _ (by norm_num), gradXppalSmooth_def, oscProb_f_grad,
      oscProb_smoothJacobian]
    congr 2; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
      vec1_apply, oscProb, PiLp.toLp_apply, hl0, hl1, hl2, ih.hu0, ih.hu1]; ring
  refine ⟨by rw [hx']; rfl, ?_, ?_, ?_⟩
  · rw [hstep, ppalaStep_def, oscPPALAParams_rho, hp, hq]; dsimp only
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hl0, hl1]; ring
  · have hu_eq : (oscPPALASeq (k + 2)).u = Optimization.metricProj (nonnegOrthant 3)
        (w.u - (1 / 400 : ℝ) • (w.lam + (1 : ℝ) • (oscProb.g (oscPPALASeq (k + 2)).x + w.u))) := by
      rw [hstep, ppalaStep_def, oscPPALAParams_rho, hτ, hη]
    rw [hu_eq, metricProj_nonnegOrthant_eq, posPartVec_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, one_mul, hl2]
    congr 1; ring
  · rw [hstep, ppalaStep_def, oscPPALAParams_rho, hp, hq]; dsimp only
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hl2]
    ring

/-- Joint non-vacuity of all standing assumptions (Assumptions 1–6), consistent `k = 0`
initialization, exact `L_ℓ` calibration, and bounded dual multipliers for both `oscPLADASeq`
(under both `eq:mu_update` and Algorithm 1 literal updates) and `oscPPALASeq` on `oscProb`. -/
theorem oscillator_standing_nonvacuous :
    IsProperClosedConvex oscProb.r ∧
    HasSmoothKKTAssumption oscProb ∧
    HasKKTAssumption oscProb ∧
    HasLipschitzGradF oscProb 12 ∧
    HasLipschitzGradG oscProb (3 / 152) ∧
    HasBoundedDom oscProb 2 ∧
    HasBoundedSubgradG oscProb (3 / 2) ∧
    HasBoundedConstraintValAndJac oscProb 2 (3 / 2) ∧
    IsPLADATrajectory oscProb oscPLADAParams oscPLADASeq ∧
    IsPLADATrajectoryLit oscProb oscPLADAParams oscPLADASeq ∧
    HasBoundedMultipliers (fun k ↦ (oscPLADASeq k).lam) ∧
    IsPPALATrajectory oscProb oscPPALAParams oscPPALASeq ∧
    HasBoundedMultipliers (fun k ↦ (oscPPALASeq k).lam) ∧
    (∀ k, ‖(oscPPALASeq k).lam‖ ≤ 35 ∧ ‖(oscPPALASeq k).u‖ ≤ 1) ∧
    (15 : ℝ) = 12 + (3 / 152) * 35 +
      rhoParam oscPPALAParams.alpha oscPPALAParams.beta *
        ((3 / 152) * 1 + (3 / 152) * 2 + (3 / 2) ^ 2) ∧
    (oscW0.x ∈ effDom oscProb.r ∧ oscW0.u ∈ nonnegOrthant 3 ∧
      oscW0.z = optZ 2 oscW0.lam oscW0.mu ∧
      oscW0.lam = optLambda oscProb 1 oscW0.x oscW0.u oscW0.mu) := by
  have h0 := oscPLADASeq_inv 0
  have hpp_bd : ∀ k, ‖(oscPPALASeq k).lam‖ ≤ 35 ∧ ‖(oscPPALASeq k).u‖ ≤ 1 := fun k ↦ by
    cases k with
    | zero =>
      rw [oscPPALASeq, ppalaSeq_zero]
      refine ⟨?_, by simp [oscW0]⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, oscW0, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      norm_num
    | succ k =>
      have hb := oscInv_bounds (Or.inr rfl) (oscPPALASeq_inv_succ k)
      exact ⟨hb.hlam_norm, hb.hu_norm⟩
  refine ⟨oscProb_isProperClosedConvex, oscProb_hasSmoothKKT, oscProb_hasKKT,
    oscProb_hasLipschitzGradF, oscProb_hasLipschitzGradG, oscProb_hasBoundedDom,
    oscProb_hasBoundedSubgradG, oscProb_hasBoundedConstraintValAndJac,
    oscPLADASeq_isPLADATrajectory, oscPLADASeq_isPLADATrajectoryLit,
    hasBoundedMultipliers_iff.mpr ⟨oscLamBox, oscLamBox_convex, oscLamBox_isCompact,
      oscInv_0_lam_box⟩,
    oscPPALASeq_isPPALATrajectory,
    hasBoundedMultipliers_iff.mpr ⟨oscLamBox, oscLamBox_convex, oscLamBox_isCompact,
      oscInv_1_lam_box⟩,
    hpp_bd, by rw [oscPPALAParams_rho]; norm_num, ?_, ?_, h0.hz, ?_⟩
  · rw [effDom_oscProb_eq]; exact h0.hs_mem
  · rw [mem_nonnegOrthant_iff]; intro j; fin_cases j <;> simp [oscW0]
  · rw [optLambda_def, one_smul]; exact h0.hlam

end Papers.arxiv_2406_17107
