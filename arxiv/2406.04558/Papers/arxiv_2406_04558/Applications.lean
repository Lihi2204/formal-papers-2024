module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Juan Ramirez, Tianyue H.
   Zhang, Simon Lacoste-Julien, Jose Gallego-Posada, "On PI Controllers for Updating Lagrange
   Multipliers in Constrained Optimization", arXiv:2406.04558 (v1),
   https://arxiv.org/abs/2406.04558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04558.ConstrainedOpt
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Calculus.Gradient

/-!
# Applications and Illustrative Optimization Problems

Formalization of Section 5 and Appendices E and F of Sohrabi et al.,
*On PI Controllers for Updating Lagrange Multipliers in Constrained Optimization*
(`arXiv:2406.04558v1`), under standard Lean axioms:

1. **Hard-margin linear SVM**: `svmWeights`,
   `svmBias`, `svmProblem`, feasibility, $C^2$ smoothness, convexity of the objective and feasible
   set, KKT uniqueness under LICQ, saddle-point sufficiency from KKT, and an explicit 2D witness.
2. **Algorithmic fairness / statistical parity**:
   `statisticalParityDiff`, `fairnessProblem`, probability-measure feasibility equivalence in
   `ℝ` and `ℝ≥0∞`, the 10-group Adult dataset cardinality equivalence `adultGroupEquiv`, and a
   finite uniform probability-space witness separating unfair and balanced classifiers.
3. **Structured $L_0$ sparsity**:
   `l0Norm`, `hardConcreteGate` (with default parameters), `sparsityDensity`, `sparsityProblem`,
   bounds, feasibility characterization, monotonicity in $\epsilon$, and a Dirac gate witness.
4. **2D nonconvex equality-constrained problem**: `nonconvex2DObj`,
   `nonconvex2DEq`, `nonconvex2DProblem`, $C^2$ regularity, exact constraint gradient, global
   LICQ, feasible witnesses, and explicit nonconvexity of both the feasible set and objective.
-/

public section

namespace Papers.arxiv_2406_04558

open Filter Set MeasureTheory
open scoped BigOperators Gradient InnerProductSpace ProbabilityTheory ContDiff Topology ENNReal

/-! ### 1. Hard-Margin Linear SVM -/

section SVM

/-- Extract the primal weight vector $w \in \mathbb{R}^d$ from $(w, b) \in \mathbb{R}^{d+1}$. -/
def svmWeights {d : ℕ} (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ u.ofLp (Sum.inl i))

/-- Definitional unfolding of `svmWeights`. -/
theorem svmWeights_def {d : ℕ} :
    @svmWeights d = fun u ↦ WithLp.toLp 2 (fun i ↦ u.ofLp (Sum.inl i)) := by rfl

@[simp, grind =] theorem svmWeights_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1))
    (i : Fin d) : (svmWeights u).ofLp i = u.ofLp (Sum.inl i) := by rfl

/-- Extract the scalar bias $b \in \mathbb{R}$ from $(w, b) \in \mathbb{R}^{d+1}$. -/
def svmBias {d : ℕ} (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) : ℝ := u.ofLp (Sum.inr 0)

/-- Definitional unfolding of `svmBias`. -/
theorem svmBias_def {d : ℕ} :
    @svmBias d = fun u ↦ u.ofLp (Sum.inr 0) := by rfl

@[simp, grind =] theorem svmBias_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    svmBias u = u.ofLp (Sum.inr 0) := by rfl

/-- Hard-margin linear SVM constrained optimization problem:
$\min_{w, b} \frac{1}{2}\|w\|_2^2$ subject to $1 - y_i(\langle w, x_i \rangle + b) \le 0$. -/
noncomputable def svmProblem {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ) :
    ConstrainedOptProblem (EuclideanSpace ℝ (Fin d ⊕ Fin 1)) (Fin m) Empty where
  obj u := ‖svmWeights u‖ ^ 2 / 2
  ineqCon u i := 1 - y i * (⟪svmWeights u, x i⟫_ℝ + svmBias u)
  eqCon _ := Empty.elim

/-- Definitional unfolding of `svmProblem`. -/
theorem svmProblem_def {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ) :
    svmProblem x y =
      { obj := fun u ↦ ‖svmWeights u‖ ^ 2 / 2
        ineqCon := fun u i ↦ 1 - y i * (⟪svmWeights u, x i⟫_ℝ + svmBias u)
        eqCon := fun _ ↦ Empty.elim } := by rfl

@[simp, grind =] theorem svmProblem_obj {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    (svmProblem x y).obj u = ‖svmWeights u‖ ^ 2 / 2 := by rfl

@[simp, grind =] theorem svmProblem_ineqCon {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) (i : Fin m) :
    (svmProblem x y).ineqCon u i = 1 - y i * (⟪svmWeights u, x i⟫_ℝ + svmBias u) := by rfl

@[simp, grind =] theorem svmProblem_eqCon {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) (k : Empty) :
    (svmProblem x y).eqCon u k = Empty.elim k := by rfl

private lemma svmWeights_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    svmWeights (u + v) = svmWeights u + svmWeights v := by
  ext i; simp

private lemma svmWeights_smul {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    svmWeights (c • u) = c • svmWeights u := by
  ext i; simp

private lemma svmBias_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    svmBias (u + v) = svmBias u + svmBias v := by
  simp [svmBias_apply]

private lemma svmBias_smul {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    svmBias (c • u) = c * svmBias u := by
  simp [svmBias_apply]

private def svmWeightsLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := svmWeights
  map_add' := svmWeights_add
  map_smul' := svmWeights_smul

private noncomputable def svmWeightsCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (svmWeightsLM d).mkContinuous 1 fun u ↦ by
    change ‖svmWeights u‖ ≤ 1 * ‖u‖
    rw [one_mul]
    have hsq : ‖svmWeights u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ ?_) ?_
      · simp
      · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [norm_nonneg (svmWeights u), norm_nonneg u]

private lemma svmWeightsCLM_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    svmWeightsCLM d u = svmWeights u := rfl

private lemma svmProblem_affine_ineq {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) (i : Fin m) (a b : ℝ) (hab : a + b = 1)
    (u v : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    (svmProblem x y).ineqCon (a • u + b • v) i =
      a * (svmProblem x y).ineqCon u i + b * (svmProblem x y).ineqCon v i := by
  simp only [svmProblem_ineqCon, svmWeights_add, svmWeights_smul, svmBias_add, svmBias_smul,
    inner_add_left, real_inner_smul_left]
  have h1 : (1 : ℝ) - a - b = 0 := by linarith
  linear_combination h1

/-- Feasibility of `svmProblem x y` is equivalent to margin separation
$1 \le y_i (\langle w, x_i \rangle + b)$ for all $i$. -/
theorem svmProblem_isFeasible_iff {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    (svmProblem x y).IsFeasible u ↔ ∀ i, 1 ≤ y i * (⟪svmWeights u, x i⟫_ℝ + svmBias u) := by
  simp only [ConstrainedOptProblem.isFeasible_iff, svmProblem_ineqCon, sub_nonpos]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k ↦ Empty.elim k⟩⟩

/-- Both the SVM objective and inequality constraints are $C^2$ smooth everywhere. -/
theorem svmProblem_contDiff {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ) :
    ContDiff ℝ 2 (svmProblem x y).obj ∧
      ∀ i, ContDiff ℝ 2 (fun u ↦ (svmProblem x y).ineqCon u i) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · have hW : ContDiff ℝ ⊤ (svmWeightsCLM d) := (svmWeightsCLM d).contDiff
    have hfun : (svmProblem x y).obj = fun u ↦ ‖svmWeightsCLM d u‖ ^ 2 / 2 := by
      ext u; simp [svmWeightsCLM_apply]
    rw [hfun]
    exact ((hW.norm_sq ℝ).div_const 2).of_le le_top
  · have hW : ContDiff ℝ ⊤ (svmWeightsCLM d) := (svmWeightsCLM d).contDiff
    let bProj : StrongDual ℝ (EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :=
      EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (0 : Fin 1))
    have hfun : (fun u ↦ (svmProblem x y).ineqCon u i) =
        fun u ↦ 1 - y i * (⟪svmWeightsCLM d u, x i⟫_ℝ + bProj u) := by
      ext u
      simp [svmWeightsCLM_apply, bProj, svmBias_apply]
    rw [hfun]
    have hinner : ContDiff ℝ ⊤ (fun u ↦ ⟪svmWeightsCLM d u, x i⟫_ℝ) :=
      hW.inner ℝ contDiff_const
    have hbias : ContDiff ℝ ⊤ (fun u ↦ bProj u) := bProj.contDiff
    exact (contDiff_const.sub (contDiff_const.mul (hinner.add hbias))).of_le le_top

/-- The SVM objective $\frac{1}{2} \|w\|_2^2$ is globally convex. -/
theorem svmProblem_convexOn_obj {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) : ConvexOn ℝ Set.univ (svmProblem x y).obj := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [svmProblem_obj, svmWeights_add, svmWeights_smul, smul_eq_mul]
  have hid : a * ‖svmWeights u‖ ^ 2 + b * ‖svmWeights v‖ ^ 2 -
      ‖a • svmWeights u + b • svmWeights v‖ ^ 2 =
      a * b * ‖svmWeights u - svmWeights v‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_right, real_inner_comm]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  have hnonneg : 0 ≤ a * b * ‖svmWeights u - svmWeights v‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- The SVM feasible set is convex. -/
theorem svmProblem_convex_feasibleSet {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) : Convex ℝ (svmProblem x y).feasibleSet := by
  intro u hu v hv a b ha hb hab
  rw [ConstrainedOptProblem.mem_feasibleSet_iff, ConstrainedOptProblem.isFeasible_iff]
    at hu hv ⊢
  refine ⟨fun i ↦ ?_, fun k ↦ Empty.elim k⟩
  rw [svmProblem_affine_ineq x y i a b hab u v]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu.1 i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hv.1 i))

/-- Under LICQ at a feasible local minimizer `uStar`, the SVM problem admits a unique KKT
Lagrange multiplier `lamStar : Fin m → ℝ`. -/
theorem svmProblem_existsUnique_kkt_of_hasLICQ {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) {uStar : EuclideanSpace ℝ (Fin d ⊕ Fin 1)}
    (hfeas : (svmProblem x y).IsFeasible uStar)
    (hmin : IsLocalMinOn (svmProblem x y).obj (svmProblem x y).feasibleSet uStar)
    (hlicq : (svmProblem x y).toNonlinearProgram.HasLICQ uStar) :
    ∃! lamStar : Fin m → ℝ,
      (svmProblem x y).toNonlinearProgram.IsKKTPoint uStar isEmptyElim lamStar := by
  have hsmooth := svmProblem_contDiff x y
  have hObj : DifferentiableAt ℝ (svmProblem x y).toNonlinearProgram.obj uStar := by
    rw [ConstrainedOptProblem.toNonlinearProgram_obj]
    exact hsmooth.1.contDiffAt.differentiableAt (by norm_num)
  have hEq : ∀ i : Empty,
      ContDiffAt ℝ 1 ((svmProblem x y).toNonlinearProgram.eqCon i) uStar := fun i ↦ Empty.elim i
  have hIneq : ∀ j : Fin m,
      ContDiffAt ℝ 1 ((svmProblem x y).toNonlinearProgram.ineqCon j) uStar := by
    intro j
    have hfun : (svmProblem x y).toNonlinearProgram.ineqCon j =
        fun u ↦ -(svmProblem x y).ineqCon u j := by
      ext u; rw [ConstrainedOptProblem.toNonlinearProgram_ineqCon]
    rw [hfun]
    exact ((hsmooth.2 j).contDiffAt.neg).of_le (by norm_num)
  have hfeasNP : (svmProblem x y).toNonlinearProgram.IsFeasible uStar :=
    ((svmProblem x y).isFeasible_iff_nonlinearProgram uStar).1 hfeas
  have hminNP : IsLocalMinOn (svmProblem x y).toNonlinearProgram.obj
      (svmProblem x y).toNonlinearProgram.feasibleSet uStar := by
    rwa [← (svmProblem x y).feasibleSet_eq_nonlinearProgram,
      ConstrainedOptProblem.toNonlinearProgram_obj]
  obtain ⟨p, hp, hp_uniq⟩ :=
    Optimization.NonlinearProgram.existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      (svmProblem x y).toNonlinearProgram hfeasNP hminNP hObj hEq hIneq hlicq
  have hp1 : p.1 = isEmptyElim := funext fun e ↦ Empty.elim e
  refine ⟨p.2, by rwa [← hp1], fun lam hlam ↦ ?_⟩
  have heq := hp_uniq (isEmptyElim, lam) hlam
  exact congrArg Prod.snd heq

private lemma convexOn_le_of_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hconv : ConvexOn ℝ Set.univ f) (hdiff : DifferentiableAt ℝ f x₀)
    (hf0 : fderiv ℝ f x₀ = 0) (x : E) : f x₀ ≤ f x := by
  let φ : ℝ → ℝ := fun t ↦ f (x₀ + t • (x - x₀))
  have hφ : HasDerivAt φ 0 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x - x₀)) (x - x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - x₀)).const_add x₀
    have hx0 : x₀ + (0 : ℝ) • (x - x₀) = x₀ := by simp
    have hdiff0 : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • (x - x₀)) := by
      simpa [hx0] using hdiff.hasFDerivAt
    have hfline : HasDerivAt φ (fderiv ℝ f x₀ (x - x₀)) 0 :=
      hdiff0.comp_hasDerivAt 0 hline
    simpa [hf0] using hfline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] 0) (𝓝 0) := by
    simpa [smul_eq_mul] using hφ.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ t - φ 0) ≤ f x - f x₀ := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with t ht
    have hpt : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by module
    have hle := hconv.2 (x := x₀) trivial (y := x) trivial (sub_nonneg.2 ht.2.le) ht.1.le
      (by ring)
    have hle' : φ t ≤ (1 - t) * f x₀ + t * f x := by
      simpa [φ, hpt, smul_eq_mul] using hle
    have hφ0 : φ 0 = f x₀ := by simp [φ]
    rw [hφ0]
    have hdiff_le : φ t - f x₀ ≤ t * (f x - f x₀) := by linarith
    have htpos : 0 < t⁻¹ := inv_pos.2 ht.1
    calc
      t⁻¹ * (φ t - f x₀) ≤ t⁻¹ * (t * (f x - f x₀)) :=
        mul_le_mul_of_nonneg_left hdiff_le htpos.le
      _ = f x - f x₀ := by field_simp [ht.1.ne']
  have h0le : 0 ≤ f x - f x₀ := le_of_tendsto htend hbound
  linarith

/-- Any KKT point `(uStar, lamStar)` of `svmProblem x y` is a global Lagrangian saddle point
(by convexity of `lagrangianSplit · lamStar isEmptyElim`). -/
theorem svmProblem_isSaddlePoint_of_isKKTPoint {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) {uStar : EuclideanSpace ℝ (Fin d ⊕ Fin 1)} {lamStar : Fin m → ℝ}
    (hkkt : (svmProblem x y).toNonlinearProgram.IsKKTPoint uStar isEmptyElim lamStar) :
    (svmProblem x y).IsSaddlePoint uStar lamStar isEmptyElim := by
  have hsmooth := svmProblem_contDiff x y
  have hf_diff : ∀ u, DifferentiableAt ℝ (svmProblem x y).obj u :=
    fun u ↦ hsmooth.1.contDiffAt.differentiableAt (by norm_num)
  have hg_diff : ∀ u j, DifferentiableAt ℝ (fun v ↦ (svmProblem x y).ineqCon v j) u :=
    fun u j ↦ (hsmooth.2 j).contDiffAt.differentiableAt (by norm_num)
  have hh_diff : ∀ u (k : Empty), DifferentiableAt ℝ (fun v ↦ (svmProblem x y).eqCon v k) u :=
    fun _ k ↦ Empty.elim k
  have hkkt' := hkkt
  have hempty : (-isEmptyElim : Empty → ℝ) = isEmptyElim := funext fun e ↦ Empty.elim e
  rw [← hempty, (svmProblem x y).isKKTPoint_toNonlinearProgram_iff lamStar isEmptyElim
    (hf_diff uStar) (hg_diff uStar) (hh_diff uStar)] at hkkt'
  rcases hkkt' with ⟨hfeas, hlam, hcompl, hgrad⟩
  have hL_diff : DifferentiableAt ℝ
      (fun u ↦ (svmProblem x y).lagrangianSplit u lamStar isEmptyElim) uStar := by
    have hfun : (fun u ↦ (svmProblem x y).lagrangianSplit u lamStar isEmptyElim) =
        fun u ↦ (svmProblem x y).obj u + ∑ j, lamStar j * (svmProblem x y).ineqCon u j := by
      ext u; simp [ConstrainedOptProblem.lagrangianSplit_apply]
    rw [hfun]
    exact (hf_diff uStar).add
      (DifferentiableAt.fun_sum fun j _ ↦ (hg_diff uStar j).const_mul (lamStar j))
  have hL_fderiv : fderiv ℝ
      (fun u ↦ (svmProblem x y).lagrangianSplit u lamStar isEmptyElim) uStar = 0 := by
    rw [← TauCeti.gradient_eq_zero_iff]
    exact hgrad
  have hL_conv : ConvexOn ℝ Set.univ
      (fun u ↦ (svmProblem x y).lagrangianSplit u lamStar isEmptyElim) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hobj := (svmProblem_convexOn_obj x y).2 (x := u) trivial (y := v) trivial ha hb hab
    have hineq : ∑ j, lamStar j * (svmProblem x y).ineqCon (a • u + b • v) j =
        a * (∑ j, lamStar j * (svmProblem x y).ineqCon u j) +
        b * (∑ j, lamStar j * (svmProblem x y).ineqCon v j) := by
      simp_rw [svmProblem_affine_ineq x y _ a b hab u v, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    simp only [ConstrainedOptProblem.lagrangianSplit_apply, Fintype.sum_empty, add_zero,
      smul_eq_mul] at hobj ⊢
    linarith
  have hmin : ∀ u, (svmProblem x y).lagrangianSplit uStar lamStar isEmptyElim ≤
      (svmProblem x y).lagrangianSplit u lamStar isEmptyElim :=
    convexOn_le_of_fderiv_eq_zero hL_conv hL_diff hL_fderiv
  exact ConstrainedOptProblem.isSaddlePoint_of_feasible_min_lagrangian hfeas hlam hcompl hmin

private noncomputable def svmWitnessX : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![2, 3]]

private noncomputable def svmWitnessY : Fin 3 → ℝ := ![1, -1, 1]

private noncomputable def svmWitnessUStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim ![1 / 2, 1 / 2] ![0])

private noncomputable def svmWitnessLamStar : Fin 3 → ℝ := ![1 / 4, 1 / 4, 0]

private lemma svmWitness_gradient_obj (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    ∇ (svmProblem svmWitnessX svmWitnessY).obj u =
      WithLp.toLp 2 (Sum.elim ![u (Sum.inl 0), u (Sum.inl 1)] ![0]) := by
  let g : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim ![u (Sum.inl 0), u (Sum.inl 1)] ![0])
  have hg : HasGradientAt (svmProblem svmWitnessX svmWitnessY).obj g u := by
    let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :=
      EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 0)
    let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :=
      EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 1)
    have hp0v : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1), p0 v = v (Sum.inl 0) := fun _ ↦ rfl
    have hp1v : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1), p1 v = v (Sum.inl 1) := fun _ ↦ rfl
    have hfun : (svmProblem svmWitnessX svmWitnessY).obj =
        fun v ↦ (p0 v ^ 2 + p1 v ^ 2) * (1 / 2) := by
      ext v
      simp only [svmProblem_obj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        svmWeights_apply, hp0v, hp1v]
      ring
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    have h0 : HasFDerivAt (fun v ↦ p0 v ^ 2) ((2 * u (Sum.inl 0)) • p0) u := by
      simpa [hp0v, pow_one, mul_comm] using p0.hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun v ↦ p1 v ^ 2) ((2 * u (Sum.inl 1)) • p1) u := by
      simpa [hp1v, pow_one, mul_comm] using p1.hasFDerivAt.pow 2
    have hsum := (h0.add h1).mul_const (1 / 2 : ℝ)
    refine hsum.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, star_trivial, Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, g, smul_apply, add_apply, smul_eq_mul,
      hp0v, hp1v]
    ring
  exact hg.gradient

private lemma svmWitness_gradient_ineq0 (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    ∇ (fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v 0) u =
      WithLp.toLp 2 (Sum.elim ![-1, -1] ![-1]) := by
  let g : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![-1, -1] ![-1])
  have hg : HasGradientAt (fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v 0) g u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : (fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v 0) =
        fun v ↦ 1 + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) g) v := by
      ext v
      simp only [svmProblem_ineqCon, svmWitnessY, svmWitnessX, Matrix.cons_val_zero, one_mul,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fin.sum_univ_two,
        Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        InnerProductSpace.toDual_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_one, g, svmWeights_apply, svmBias_apply]
      ring
    rw [hfun]
    exact (InnerProductSpace.toDual ℝ _ g).hasFDerivAt.const_add 1
  exact hg.gradient

private lemma svmWitness_gradient_ineq1 (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    ∇ (fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v 1) u =
      WithLp.toLp 2 (Sum.elim ![-1, -1] ![1]) := by
  let g : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![-1, -1] ![1])
  have hg : HasGradientAt (fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v 1) g u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : (fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v 1) =
        fun v ↦ 1 + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) g) v := by
      ext v
      simp only [svmProblem_ineqCon, svmWitnessY, svmWitnessX, Matrix.cons_val_one,
        Matrix.cons_val_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Fin.sum_univ_two, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, InnerProductSpace.toDual_apply_apply, Sum.elim_inl, Sum.elim_inr,
        g, svmWeights_apply, svmBias_apply]
      ring
    rw [hfun]
    exact (InnerProductSpace.toDual ℝ _ g).hasFDerivAt.const_add 1
  exact hg.gradient

/-- Concrete non-degenerate 2D hard-margin SVM witness (`d = 2, m = 3`):
`x 0 = (1, 1), y 0 = 1`; `x 1 = (-1, -1), y 1 = -1`; `x 2 = (2, 3), y 2 = 1` with
`w* = (1/2, 1/2), b* = 0`, `lam* = (1/4, 1/4, 0)`. Proves feasibility, active support vectors
`x 0, x 1`, strict feasibility of `x 2`, `HasLICQ`, unique KKT multiplier, and global
`IsSaddlePoint`. -/
theorem svmProblem_witness_fin2 :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (y : Fin 3 → ℝ)
      (uStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (lamStar : Fin 3 → ℝ),
      x 0 = WithLp.toLp 2 ![1, 1] ∧
      x 1 = WithLp.toLp 2 ![-1, -1] ∧
      x 2 = WithLp.toLp 2 ![2, 3] ∧
      y = ![1, -1, 1] ∧
      svmWeights uStar = WithLp.toLp 2 ![1 / 2, 1 / 2] ∧
      svmBias uStar = 0 ∧
      lamStar = ![1 / 4, 1 / 4, 0] ∧
      (svmProblem x y).IsFeasible uStar ∧
      (0 : Fin 3) ∈ (svmProblem x y).toNonlinearProgram.activeSet uStar ∧
      (1 : Fin 3) ∈ (svmProblem x y).toNonlinearProgram.activeSet uStar ∧
      (svmProblem x y).ineqCon uStar 2 < 0 ∧
      (svmProblem x y).toNonlinearProgram.HasLICQ uStar ∧
      (svmProblem x y).toNonlinearProgram.IsKKTPoint uStar isEmptyElim lamStar ∧
      (∀ lam, (svmProblem x y).toNonlinearProgram.IsKKTPoint uStar isEmptyElim lam →
        lam = lamStar) ∧
      (svmProblem x y).IsSaddlePoint uStar lamStar isEmptyElim := by
  have hfeas : (svmProblem svmWitnessX svmWitnessY).IsFeasible svmWitnessUStar := by
    rw [svmProblem_isFeasible_iff]
    intro i
    fin_cases i <;>
      simp [svmWitnessX, svmWitnessY, svmWitnessUStar, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] <;> norm_num
  have hact0 : (0 : Fin 3) ∈ (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.activeSet
      svmWitnessUStar := by
    simp [Optimization.NonlinearProgram.mem_activeSet_iff, svmWitnessX, svmWitnessY,
      svmWitnessUStar, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num
  have hact1 : (1 : Fin 3) ∈ (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.activeSet
      svmWitnessUStar := by
    simp [Optimization.NonlinearProgram.mem_activeSet_iff, svmWitnessX, svmWitnessY,
      svmWitnessUStar, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num
  have hstrict2 : (svmProblem svmWitnessX svmWitnessY).ineqCon svmWitnessUStar 2 < 0 := by
    simp [svmProblem_ineqCon, svmWitnessX, svmWitnessY, svmWitnessUStar,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hnot2 : (2 : Fin 3) ∉ (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.activeSet
      svmWitnessUStar := by
    rw [Optimization.NonlinearProgram.mem_activeSet_iff,
      ConstrainedOptProblem.toNonlinearProgram_ineqCon, neg_eq_zero]
    exact hstrict2.ne
  have hlicq : (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.HasLICQ svmWitnessUStar := by
    rw [(svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.hasLICQ_iff_gradient,
      Fintype.linearIndependent_iff]
    intro c hc k
    have hsum : (∑ i : Empty ⊕
        {j : Fin 3 // (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon j
          svmWitnessUStar = 0},
        c i • Sum.elim
          (fun i ↦ ∇ ((svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.eqCon i)
            svmWitnessUStar)
          (fun j ↦ ∇ ((svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon j.1)
            svmWitnessUStar) i) = 0 := hc
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add] at hsum
    have hgrad0 : ∇ ((svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon 0)
        svmWitnessUStar = WithLp.toLp 2 (Sum.elim ![1, 1] ![1]) := by
      have hfun : (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon 0 =
          fun v ↦ -(svmProblem svmWitnessX svmWitnessY).ineqCon v 0 := by
        ext v; rw [ConstrainedOptProblem.toNonlinearProgram_ineqCon]
      rw [hfun]
      change ∇ (-(fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v 0)) svmWitnessUStar = _
      rw [TauCeti.gradient_neg, svmWitness_gradient_ineq0]
      ext r; rcases r with r | r <;> fin_cases r <;> simp
    have hgrad1 : ∇ ((svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon 1)
        svmWitnessUStar = WithLp.toLp 2 (Sum.elim ![1, 1] ![-1]) := by
      have hfun : (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon 1 =
          fun v ↦ -(svmProblem svmWitnessX svmWitnessY).ineqCon v 1 := by
        ext v; rw [ConstrainedOptProblem.toNonlinearProgram_ineqCon]
      rw [hfun]
      change ∇ (-(fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v 1)) svmWitnessUStar = _
      rw [TauCeti.gradient_neg, svmWitness_gradient_ineq1]
      ext r; rcases r with r | r <;> fin_cases r <;> simp
    let a0 : {j : Fin 3 // (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon j
        svmWitnessUStar = 0} := ⟨0, hact0⟩
    let a1 : {j : Fin 3 // (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon j
        svmWitnessUStar = 0} := ⟨1, hact1⟩
    have huniv : Finset.univ = ({a0, a1} : Finset _) := by
      ext ⟨j, hj⟩
      fin_cases j
      · simp [a0]
      · simp [a1]
      · exact absurd hj hnot2
    have hne : a0 ≠ a1 := fun h ↦ by
      have hv : (0 : Fin 3) = 1 := congrArg Subtype.val h
      exact absurd hv (by decide)
    rw [huniv, Finset.sum_pair hne] at hsum
    change c (Sum.inr a0) • ∇ ((svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon 0)
        svmWitnessUStar +
      c (Sum.inr a1) • ∇ ((svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.ineqCon 1)
        svmWitnessUStar = 0 at hsum
    rw [hgrad0, hgrad1] at hsum
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ v (Sum.inl 0)) hsum
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ v (Sum.inr 0)) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero] at h0 h2
    have hc0 : c (Sum.inr a0) = 0 := by linarith
    have hc1 : c (Sum.inr a1) = 0 := by linarith
    rcases k with e | ⟨j, hj⟩
    · exact Empty.elim e
    · fin_cases j
      · exact hc0
      · exact hc1
      · exact absurd hj hnot2
  have hkkt : (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.IsKKTPoint
      svmWitnessUStar isEmptyElim svmWitnessLamStar := by
    have hsmooth := svmProblem_contDiff svmWitnessX svmWitnessY
    have hf : DifferentiableAt ℝ (svmProblem svmWitnessX svmWitnessY).obj svmWitnessUStar :=
      hsmooth.1.contDiffAt.differentiableAt (by norm_num)
    have hg : ∀ j, DifferentiableAt ℝ
        (fun v ↦ (svmProblem svmWitnessX svmWitnessY).ineqCon v j) svmWitnessUStar :=
      fun j ↦ (hsmooth.2 j).contDiffAt.differentiableAt (by norm_num)
    have hh : ∀ i : Empty, DifferentiableAt ℝ
        (fun v ↦ (svmProblem svmWitnessX svmWitnessY).eqCon v i) svmWitnessUStar :=
      fun i ↦ Empty.elim i
    have hempty : (-isEmptyElim : Empty → ℝ) = isEmptyElim := funext fun e ↦ Empty.elim e
    rw [← hempty, (svmProblem svmWitnessX svmWitnessY).isKKTPoint_toNonlinearProgram_iff
      svmWitnessLamStar isEmptyElim hf hg hh]
    refine ⟨hfeas, fun j ↦ by fin_cases j <;> norm_num [svmWitnessLamStar], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> dsimp
      · have h0 : (svmProblem svmWitnessX svmWitnessY).ineqCon svmWitnessUStar 0 = 0 := by
          rw [Optimization.NonlinearProgram.mem_activeSet_iff,
            ConstrainedOptProblem.toNonlinearProgram_ineqCon, neg_eq_zero] at hact0
          exact hact0
        rw [h0, mul_zero]
      · have h1 : (svmProblem svmWitnessX svmWitnessY).ineqCon svmWitnessUStar 1 = 0 := by
          rw [Optimization.NonlinearProgram.mem_activeSet_iff,
            ConstrainedOptProblem.toNonlinearProgram_ineqCon, neg_eq_zero] at hact1
          exact hact1
        rw [h1, mul_zero]
      · simp [svmWitnessLamStar]
    · rw [(svmProblem svmWitnessX svmWitnessY).gradient_lagrangianSplit svmWitnessLamStar
        isEmptyElim hf hg hh, Fin.sum_univ_three, Fintype.sum_empty, add_zero,
        svmWitness_gradient_obj, svmWitness_gradient_ineq0, svmWitness_gradient_ineq1]
      have hlam2 : svmWitnessLamStar 2 = 0 := rfl
      rw [hlam2, zero_smul, add_zero]
      ext r
      rcases r with r | r <;> fin_cases r <;> simp [svmWitnessUStar, svmWitnessLamStar] <;> norm_num
  have huniq : ∀ lam, (svmProblem svmWitnessX svmWitnessY).toNonlinearProgram.IsKKTPoint
      svmWitnessUStar isEmptyElim lam → lam = svmWitnessLamStar := fun lam hlam ↦
    (hlam.unique_multipliers_of_hasLICQ hlicq hkkt).2
  have hsaddle : (svmProblem svmWitnessX svmWitnessY).IsSaddlePoint svmWitnessUStar
      svmWitnessLamStar isEmptyElim :=
    svmProblem_isSaddlePoint_of_isKKTPoint svmWitnessX svmWitnessY hkkt
  refine ⟨svmWitnessX, svmWitnessY, svmWitnessUStar, svmWitnessLamStar,
    rfl, rfl, rfl, rfl, ?_, rfl, rfl, hfeas, hact0, hact1, hstrict2, hlicq, hkkt, huniq, hsaddle⟩
  ext i; fin_cases i <;> rfl

end SVM

/-! ### 2. Algorithmic Fairness / Statistical Parity -/

section Fairness

/-- Statistical parity violation $\mathrm{P}(\hat{y} = 1 \mid g) - \mathrm{P}(\hat{y} = 1)$
for a model `w` predicting positive outcomes on `predPos w` across protected group `group g`. -/
noncomputable def statisticalParityDiff {Ω W ιG : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (predPos : W → Set Ω) (group : ιG → Set Ω) (w : W) (g : ιG) : ℝ :=
  (μ[predPos w | group g]).toReal - (μ (predPos w)).toReal

/-- Definitional unfolding of `statisticalParityDiff`. -/
theorem statisticalParityDiff_def {Ω W ιG : Type*} [MeasurableSpace Ω] :
    @statisticalParityDiff Ω W ιG _ =
      fun μ predPos group w g ↦ (μ[predPos w | group g]).toReal - (μ (predPos w)).toReal := by
  rfl

@[simp, grind =] theorem statisticalParityDiff_apply {Ω W ιG : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (predPos : W → Set Ω) (group : ιG → Set Ω) (w : W) (g : ιG) :
    statisticalParityDiff μ predPos group w g =
      (μ[predPos w | group g]).toReal - (μ (predPos w)).toReal := by rfl

/-- Statistical parity constrained classification problem (`eq:fairness_problem`):
$\min_w L(w)$ subject to $\mathrm{P}(\hat{y} = 1 \mid g) = \mathrm{P}(\hat{y} = 1)$ for all
$g \in G$. -/
noncomputable def fairnessProblem {Ω W ιG : Type*} [MeasurableSpace Ω] (L : W → ℝ)
    (μ : Measure Ω) (predPos : W → Set Ω) (group : ιG → Set Ω) :
    ConstrainedOptProblem W Empty ιG where
  obj := L
  ineqCon _ := Empty.elim
  eqCon := statisticalParityDiff μ predPos group

/-- Definitional unfolding of `fairnessProblem`. -/
theorem fairnessProblem_def {Ω W ιG : Type*} [MeasurableSpace Ω] (L : W → ℝ) (μ : Measure Ω)
    (predPos : W → Set Ω) (group : ιG → Set Ω) :
    fairnessProblem L μ predPos group =
      { obj := L
        ineqCon := fun _ ↦ Empty.elim
        eqCon := statisticalParityDiff μ predPos group } := by rfl

@[simp, grind =] theorem fairnessProblem_obj {Ω W ιG : Type*} [MeasurableSpace Ω] (L : W → ℝ)
    (μ : Measure Ω) (predPos : W → Set Ω) (group : ιG → Set Ω) (w : W) :
    (fairnessProblem L μ predPos group).obj w = L w := by rfl

@[simp, grind =] theorem fairnessProblem_ineqCon {Ω W ιG : Type*} [MeasurableSpace Ω]
    (L : W → ℝ) (μ : Measure Ω) (predPos : W → Set Ω) (group : ιG → Set Ω) (w : W)
    (k : Empty) : (fairnessProblem L μ predPos group).ineqCon w k = Empty.elim k := by rfl

@[simp, grind =] theorem fairnessProblem_eqCon {Ω W ιG : Type*} [MeasurableSpace Ω] (L : W → ℝ)
    (μ : Measure Ω) (predPos : W → Set Ω) (group : ιG → Set Ω) (w : W) (g : ιG) :
    (fairnessProblem L μ predPos group).eqCon w g =
      statisticalParityDiff μ predPos group w g := by rfl

private lemma cond_ne_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Set Ω) :
    μ[B | A] ≠ ⊤ := by
  have hcond : μ[B | A] = (μ A)⁻¹ * μ.restrict A B := by
    rw [ProbabilityTheory.cond, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hcond]
  by_cases hA : μ A = 0
  · have hrestr : μ.restrict A B = 0 := by
      have hle : μ.restrict A B ≤ μ.restrict A Set.univ := measure_mono (Set.subset_univ B)
      rw [Measure.restrict_apply_univ, hA] at hle
      exact le_antisymm hle zero_le
    simp [hrestr]
  · have hle : (μ A)⁻¹ * μ.restrict A B ≤ 1 := by
      calc
        (μ A)⁻¹ * μ.restrict A B ≤ (μ A)⁻¹ * μ.restrict A Set.univ := by
          gcongr; exact Set.subset_univ B
        _ = (μ A)⁻¹ * μ A := by rw [Measure.restrict_apply_univ]
        _ ≤ 1 := ENNReal.inv_mul_le_one (μ A)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

/-- Under `[IsProbabilityMeasure μ]`, `fairnessProblem` feasibility holds iff
`μ[predPos w | group g]` and `μ (predPos w)` agree both in `ℝ` (`.toReal`) and in `ℝ≥0∞`. -/
theorem fairnessProblem_isFeasible_iff {Ω W ιG : Type*} [MeasurableSpace Ω] (L : W → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (predPos : W → Set Ω) (group : ιG → Set Ω) (w : W) :
    (fairnessProblem L μ predPos group).IsFeasible w ↔
      (∀ g, (μ[predPos w | group g]).toReal = (μ (predPos w)).toReal) ∧
        (∀ g, μ[predPos w | group g] = μ (predPos w)) := by
  rw [ConstrainedOptProblem.isFeasible_iff]
  simp only [fairnessProblem_eqCon, statisticalParityDiff_apply, sub_eq_zero]
  refine ⟨fun h ↦ ⟨h.2, fun g ↦ ?_⟩, fun h ↦ ⟨fun k ↦ Empty.elim k, h.1⟩⟩
  exact (ENNReal.toReal_eq_toReal_iff' (cond_ne_top μ (group g) (predPos w))
    (measure_ne_top μ (predPos w))).1 (h.2 g)

/-- Equivalence between the 10 intersected race-and-sex groups in the Adult dataset
(`Fin 2 × Fin 5`) and `Fin 10`. -/
def adultGroupEquiv : Fin 2 × Fin 5 ≃ Fin 10 := finProdFinEquiv

/-- Definitional unfolding of `adultGroupEquiv`. -/
theorem adultGroupEquiv_def : adultGroupEquiv = finProdFinEquiv := by rfl

/-- The cardinality of the Adult dataset intersection groups `Fin 2 × Fin 5` equals `10`. -/
theorem adultGroup_card : Fintype.card (Fin 2 × Fin 5) = 10 := by
  rw [Fintype.card_congr adultGroupEquiv, Fintype.card_fin]

/-- Concrete finite uniform probability-space witness on `Fin 4` with protected groups
`{0, 1}` and `{2, 3}`: the unfair classifier `{0, 1, 2}` violates statistical parity while the
balanced classifier `{0, 2}` is feasible. -/
theorem fairnessProblem_witness_fin4 :
    ∃ (mSpace : MeasurableSpace (Fin 4)) (μ : @Measure (Fin 4) mSpace)
      (group : Fin 2 → Set (Fin 4)) (L : Set (Fin 4) → ℝ),
      @IsProbabilityMeasure (Fin 4) mSpace μ ∧
      μ = ((4 : ℝ≥0∞)⁻¹) • Measure.count ∧
      group 0 = ({0, 1} : Set (Fin 4)) ∧
      group 1 = ({2, 3} : Set (Fin 4)) ∧
      ¬ (@fairnessProblem (Fin 4) (Set (Fin 4)) (Fin 2) mSpace L μ id group).IsFeasible
          ({0, 1, 2} : Set (Fin 4)) ∧
      (@fairnessProblem (Fin 4) (Set (Fin 4)) (Fin 2) mSpace L μ id group).IsFeasible
          ({0, 2} : Set (Fin 4)) := by
  let _ : MeasurableSpace (Fin 4) := ⊤
  have : MeasurableSingletonClass (Fin 4) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
  let group : Fin 2 → Set (Fin 4) := ![({0, 1} : Set (Fin 4)), ({2, 3} : Set (Fin 4))]
  let L : Set (Fin 4) → ℝ := fun S ↦ (μ S).toReal
  have huniv : μ Set.univ = 1 := by
    simp [μ, Measure.count_univ, ENNReal.inv_mul_cancel]
  have : IsProbabilityMeasure μ := ⟨huniv⟩
  have hcount : ∀ (s : Finset (Fin 4)), μ (s : Set (Fin 4)) = (s.card : ℝ≥0∞) / 4 := fun s ↦ by
    simp [μ, div_eq_mul_inv, mul_comm]
  have hs01 : ({0, 1} : Set (Fin 4)) = (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; simp
  have hs23 : ({2, 3} : Set (Fin 4)) = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; simp
  have hs012 : ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; simp
  have hs02 : ({0, 2} : Set (Fin 4)) = (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; simp
  have hne4 : ∀ n : ℕ, (n : ℝ≥0∞) / 4 ≠ ⊤ := fun _ ↦ ENNReal.div_ne_top (by simp) (by simp)
  have hne2 : (1 : ℝ≥0∞) / 2 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hS01 : μ ({0, 1} : Set (Fin 4)) = 1 / 2 := by
    rw [hs01, hcount, ← ENNReal.toReal_eq_toReal_iff' (hne4 _) hne2]
    simp [ENNReal.toReal_div]
    norm_num
  have hS23 : μ ({2, 3} : Set (Fin 4)) = 1 / 2 := by
    rw [hs23, hcount, ← ENNReal.toReal_eq_toReal_iff' (hne4 _) hne2]
    simp [ENNReal.toReal_div]
    norm_num
  have hUnfair : ¬ (fairnessProblem L μ id group).IsFeasible ({0, 1, 2} : Set (Fin 4)) := by
    intro hfeas
    have h0 := ((fairnessProblem_isFeasible_iff L μ id group _).1 hfeas).2 0
    dsimp only [id_eq] at h0
    have hLHS : μ[({0, 1, 2} : Set (Fin 4)) | group 0] = 1 := by
      have hg0 : group 0 = {0, 1} := rfl
      have hm0 : MeasurableSet ({0, 1} : Set (Fin 4)) := trivial
      rw [hg0, ProbabilityTheory.cond_apply hm0 μ]
      have hinter : ({0, 1} : Set (Fin 4)) ∩ {0, 1, 2} = {0, 1} := by
        ext x; fin_cases x <;> simp
      rw [hinter, hS01, ← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
      simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hRHS : μ ({0, 1, 2} : Set (Fin 4)) = 3 / 4 := by
      rw [hs012, hcount, ← ENNReal.toReal_eq_toReal_iff' (hne4 _)
        (ENNReal.div_ne_top (by simp) (by simp))]
      simp [ENNReal.toReal_div]
    rw [hLHS, hRHS] at h0
    have h0' : (1 : ℝ) = (3 / 4 : ℝ) := by
      simpa [ENNReal.toReal_div] using congrArg ENNReal.toReal h0
    norm_num at h0'
  have hFair : (fairnessProblem L μ id group).IsFeasible ({0, 2} : Set (Fin 4)) := by
    rw [fairnessProblem_isFeasible_iff]
    have hRHS : μ ({0, 2} : Set (Fin 4)) = 1 / 2 := by
      rw [hs02, hcount, ← ENNReal.toReal_eq_toReal_iff' (hne4 _) hne2]
      simp [ENNReal.toReal_div]
      norm_num
    have hcond : ∀ g : Fin 2, μ[({0, 2} : Set (Fin 4)) | group g] = 1 / 2 := by
      intro g
      fin_cases g <;> dsimp
      · have hg0 : group 0 = {0, 1} := rfl
        have hm0 : MeasurableSet ({0, 1} : Set (Fin 4)) := trivial
        rw [hg0, ProbabilityTheory.cond_apply hm0 μ]
        have hinter : ({0, 1} : Set (Fin 4)) ∩ {0, 2} =
            (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
          ext x; fin_cases x <;> simp
        rw [hinter, hS01, hcount, ← ENNReal.toReal_eq_toReal_iff'
          (ENNReal.mul_ne_top (by simp) (hne4 _)) (by simp)]
        simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
        norm_num
      · have hg1 : group 1 = {2, 3} := rfl
        have hm1 : MeasurableSet ({2, 3} : Set (Fin 4)) := trivial
        rw [hg1, ProbabilityTheory.cond_apply hm1 μ]
        have hinter : ({2, 3} : Set (Fin 4)) ∩ {0, 2} =
            (({2} : Finset (Fin 4)) : Set (Fin 4)) := by
          ext x; fin_cases x <;> simp
        rw [hinter, hS23, hcount, ← ENNReal.toReal_eq_toReal_iff'
          (ENNReal.mul_ne_top (by simp) (hne4 _)) (by simp)]
        simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
        norm_num
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · dsimp only [id_eq]; rw [hcond g, hRHS]
    · dsimp only [id_eq]; rw [hcond g, hRHS]
  exact ⟨⊤, μ, group, L, inferInstance, rfl, rfl, rfl, hUnfair, hFair⟩

end Fairness

/-! ### 3. Structured $L_0$ Sparsity -/

section Sparsity

/-- The $L_0$ pseudo-norm $\|z\|_0$ counting the nonzero coordinates of `z : Fin d → ℝ`. -/
noncomputable def l0Norm {d : ℕ} (z : Fin d → ℝ) : ℕ :=
  ({i : Fin d | z i ≠ 0}).ncard

/-- Definitional unfolding of `l0Norm`. -/
theorem l0Norm_def {d : ℕ} :
    @l0Norm d = fun z ↦ ({i : Fin d | z i ≠ 0}).ncard := by rfl

@[simp, grind =] theorem l0Norm_apply {d : ℕ} (z : Fin d → ℝ) :
    l0Norm z = ({i : Fin d | z i ≠ 0}).ncard := by rfl

/-- Filtered finset cardinality expression for `l0Norm` given a decidable predicate instance. -/
theorem l0Norm_eq_card_filter {d : ℕ} (z : Fin d → ℝ) [DecidablePred fun i ↦ z i ≠ 0] :
    l0Norm z = (Finset.univ.filter fun i ↦ z i ≠ 0).card := by
  have hcoe : ({i : Fin d | z i ≠ 0} : Set (Fin d)) =
      ((Finset.univ.filter fun i ↦ z i ≠ 0 : Finset (Fin d)) : Set (Fin d)) := by
    ext i; simp
  rw [l0Norm_apply, hcoe, Set.ncard_coe_finset]

/-- Default stretching lower bound $\gamma = -0.1$ for the hard-concrete gate. -/
noncomputable def hardConcreteDefaultGamma : ℝ := -1 / 10

/-- Default stretching upper bound $\zeta = 1.1$ for the hard-concrete gate. -/
noncomputable def hardConcreteDefaultZeta : ℝ := 11 / 10

/-- Default temperature $\tau = 2 / 3$ for the hard-concrete gate. -/
noncomputable def hardConcreteDefaultTau : ℝ := 2 / 3

/-- Hard-concrete stochastic gate reparameterization:
$\min(1, \max(0, \sigma((\log u - \log(1-u) + \log \alpha) / \tau)(\zeta - \gamma) + \gamma))$. -/
noncomputable def hardConcreteGate (gamma zeta tau logAlpha u : ℝ) : ℝ :=
  min 1 (max 0
    (((1 + Real.exp (-(Real.log u - Real.log (1 - u) + logAlpha) / tau))⁻¹) *
      (zeta - gamma) + gamma))

/-- Definitional unfolding of `hardConcreteGate`. -/
theorem hardConcreteGate_def :
    hardConcreteGate = fun gamma zeta tau logAlpha u ↦
      min 1 (max 0
        (((1 + Real.exp (-(Real.log u - Real.log (1 - u) + logAlpha) / tau))⁻¹) *
          (zeta - gamma) + gamma)) := by rfl

/-- Expected parameter density $\mathbb{E}_{z \mid \varphi}[\|z\|_0] / d$ under gate law
`gateLaw φ`. -/
noncomputable def sparsityDensity (d : ℕ) (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ))
    (φ : Fin d → ℝ) : ℝ :=
  (∫ z, (l0Norm z : ℝ) ∂(gateLaw φ)) / (d : ℝ)

/-- Definitional unfolding of `sparsityDensity`. -/
theorem sparsityDensity_def (d : ℕ) :
    sparsityDensity d = fun gateLaw φ ↦ (∫ z, (l0Norm z : ℝ) ∂(gateLaw φ)) / (d : ℝ) := by rfl

@[simp, grind =] theorem sparsityDensity_apply (d : ℕ)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) (φ : Fin d → ℝ) :
    sparsityDensity d gateLaw φ = (∫ z, (l0Norm z : ℝ) ∂(gateLaw φ)) / (d : ℝ) := by rfl

/-- $L_0$-sparsity constrained optimization problem (`eq:sparsity_cmp`):
$\min_{w, \varphi} \mathbb{E}_{z \mid \varphi}[L(w \odot z \mid \mathcal{D})]$ subject to
$\mathbb{E}_{z \mid \varphi}[\|z\|_0] / d \le \epsilon$. -/
noncomputable def sparsityProblem (d : ℕ) (expectedLoss : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) (eps : ℝ) :
    ConstrainedOptProblem ((Fin d → ℝ) × (Fin d → ℝ)) (Fin 1) Empty where
  obj p := expectedLoss p.1 p.2
  ineqCon p _ := sparsityDensity d gateLaw p.2 - eps
  eqCon _ := Empty.elim

/-- Definitional unfolding of `sparsityProblem`. -/
theorem sparsityProblem_def (d : ℕ) (expectedLoss : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) (eps : ℝ) :
    sparsityProblem d expectedLoss gateLaw eps =
      { obj := fun p ↦ expectedLoss p.1 p.2
        ineqCon := fun p _ ↦ sparsityDensity d gateLaw p.2 - eps
        eqCon := fun _ ↦ Empty.elim } := by rfl

@[simp, grind =] theorem sparsityProblem_obj (d : ℕ)
    (expectedLoss : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) (eps : ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    (sparsityProblem d expectedLoss gateLaw eps).obj p = expectedLoss p.1 p.2 := by rfl

@[simp, grind =] theorem sparsityProblem_ineqCon (d : ℕ)
    (expectedLoss : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) (eps : ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) (j : Fin 1) :
    (sparsityProblem d expectedLoss gateLaw eps).ineqCon p j =
      sparsityDensity d gateLaw p.2 - eps := by rfl

@[simp, grind =] theorem sparsityProblem_eqCon (d : ℕ)
    (expectedLoss : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) (eps : ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) (k : Empty) :
    (sparsityProblem d expectedLoss gateLaw eps).eqCon p k = Empty.elim k := by rfl

/-- The $L_0$ pseudo-norm is bounded above by the ambient dimension `d`. -/
theorem l0Norm_le {d : ℕ} (z : Fin d → ℝ) : l0Norm z ≤ d := by
  classical
  rw [l0Norm_eq_card_filter]
  simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin d ↦ z i ≠ 0)

/-- The hard-concrete gate always takes values in `[0, 1]`. -/
theorem hardConcreteGate_mem_Icc (gamma zeta tau logAlpha u : ℝ) :
    hardConcreteGate gamma zeta tau logAlpha u ∈ Set.Icc 0 1 := by
  rw [hardConcreteGate_def]
  exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

private lemma measurable_l0Norm_real (d : ℕ) :
    Measurable (fun z : Fin d → ℝ ↦ (l0Norm z : ℝ)) := by
  classical
  have hsum : (fun z : Fin d → ℝ ↦ (l0Norm z : ℝ)) =
      fun z ↦ ∑ i : Fin d, if z i ≠ 0 then (1 : ℝ) else 0 := by
    ext z
    rw [l0Norm_eq_card_filter, Finset.card_filter]
    simp
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact ((measurable_pi_apply i) (MeasurableSingletonClass.measurableSet_singleton 0).compl)

/-- For `0 < d` and any probability measure `gateLaw φ`, the expected sparsity density lies in
`[0, 1]`. -/
theorem sparsityDensity_mem_Icc {d : ℕ} (hd : 0 < d)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) (φ : Fin d → ℝ)
    [IsProbabilityMeasure (gateLaw φ)] :
    sparsityDensity d gateLaw φ ∈ Set.Icc 0 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hint : Integrable (fun z : Fin d → ℝ ↦ (l0Norm z : ℝ)) (gateLaw φ) :=
    Integrable.of_mem_Icc (0 : ℝ) (d : ℝ) (measurable_l0Norm_real d).aemeasurable
      (Filter.Eventually.of_forall fun z ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.2 (l0Norm_le z)⟩)
  have hnonneg : 0 ≤ ∫ z, (l0Norm z : ℝ) ∂(gateLaw φ) :=
    integral_nonneg fun z ↦ Nat.cast_nonneg _
  have hle : ∫ z, (l0Norm z : ℝ) ∂(gateLaw φ) ≤ (d : ℝ) := by
    calc
      ∫ z, (l0Norm z : ℝ) ∂(gateLaw φ) ≤ ∫ _z : Fin d → ℝ, (d : ℝ) ∂(gateLaw φ) :=
        integral_mono hint (integrable_const _) fun z ↦ Nat.cast_le.2 (l0Norm_le z)
      _ = (d : ℝ) := by simp
  rw [sparsityDensity_apply]
  exact ⟨div_nonneg hnonneg hd_pos.le, (div_le_one hd_pos).2 hle⟩

/-- Feasibility of `sparsityProblem` holds iff the expected density is at most `eps`. -/
theorem sparsityProblem_isFeasible_iff (d : ℕ) (expectedLoss : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) (eps : ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    (sparsityProblem d expectedLoss gateLaw eps).IsFeasible p ↔
      sparsityDensity d gateLaw p.2 ≤ eps := by
  rw [ConstrainedOptProblem.isFeasible_iff]
  simp only [sparsityProblem_ineqCon, sub_nonpos]
  exact ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun _ ↦ h, fun k ↦ Empty.elim k⟩⟩

/-- Feasibility of `sparsityProblem` is monotone with respect to the density budget `eps`. -/
theorem sparsityProblem_isFeasible_mono {d : ℕ} (expectedLoss : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (gateLaw : (Fin d → ℝ) → Measure (Fin d → ℝ)) {eps₁ eps₂ : ℝ} (heps : eps₁ ≤ eps₂)
    {p : (Fin d → ℝ) × (Fin d → ℝ)}
    (hp : (sparsityProblem d expectedLoss gateLaw eps₁).IsFeasible p) :
    (sparsityProblem d expectedLoss gateLaw eps₂).IsFeasible p := by
  rw [sparsityProblem_isFeasible_iff] at hp ⊢
  exact hp.trans heps

/-- Concrete `d = 2, eps = 1 / 2` Dirac gate witness separating a feasible 1-sparse gate
`![1, 0]` from an infeasible dense gate `![1, 1]`. -/
theorem sparsityProblem_witness_fin2 :
    ∃ (expectedLoss : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (gateLaw : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ))
      (w : Fin 2 → ℝ) (φFeas φInfeas : Fin 2 → ℝ),
      (∀ φ, IsProbabilityMeasure (gateLaw φ)) ∧
      φFeas = ![1, 0] ∧
      φInfeas = ![1, 1] ∧
      sparsityDensity 2 gateLaw φFeas = 1 / 2 ∧
      sparsityDensity 2 gateLaw φInfeas = 1 ∧
      (sparsityProblem 2 expectedLoss gateLaw (1 / 2)).IsFeasible (w, φFeas) ∧
      ¬ (sparsityProblem 2 expectedLoss gateLaw (1 / 2)).IsFeasible (w, φInfeas) := by
  classical
  let expectedLoss : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦ ‖u‖ ^ 2 + ‖v‖ ^ 2
  let gateLaw : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ) := fun φ ↦ Measure.dirac φ
  let w : Fin 2 → ℝ := ![1, 1]
  let φFeas : Fin 2 → ℝ := ![1, 0]
  let φInfeas : Fin 2 → ℝ := ![1, 1]
  have hsm := (measurable_l0Norm_real 2).stronglyMeasurable
  have hdFeas : sparsityDensity 2 gateLaw φFeas = 1 / 2 := by
    rw [sparsityDensity_apply, integral_dirac' _ _ hsm]
    have hl0 : l0Norm φFeas = 1 := by
      rw [l0Norm_eq_card_filter]
      have hf : Finset.univ.filter (fun i : Fin 2 ↦ φFeas i ≠ 0) = {0} := by
        ext i; fin_cases i <;> simp [φFeas]
      simp [hf]
    rw [hl0]; norm_num
  have hdInfeas : sparsityDensity 2 gateLaw φInfeas = 1 := by
    rw [sparsityDensity_apply, integral_dirac' _ _ hsm]
    have hl0 : l0Norm φInfeas = 2 := by
      rw [l0Norm_eq_card_filter]
      have hf : Finset.univ.filter (fun i : Fin 2 ↦ φInfeas i ≠ 0) = Finset.univ := by
        ext i; fin_cases i <;> simp [φInfeas]
      simp [hf]
    rw [hl0]; norm_num
  refine ⟨expectedLoss, gateLaw, w, φFeas, φInfeas, fun _ ↦ inferInstance, rfl, rfl,
    hdFeas, hdInfeas, ?_, ?_⟩
  · rw [sparsityProblem_isFeasible_iff, hdFeas]
  · rw [sparsityProblem_isFeasible_iff, hdInfeas]; norm_num

end Sparsity

/-! ### 4. Illustrative 2D Nonconvex Problem -/

section Nonconvex2D

/-- Objective of the 2D nonconvex equality-constrained problem (`eq:2d_problem`):
$f(x_1, x_2) = (x_1 + e^{-x_2})^2 + (x_1^2 + 2 x_2 + 1)^2$. -/
noncomputable def nonconvex2DObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 + Real.exp (-x 1)) ^ 2 + (x 0 ^ 2 + 2 * x 1 + 1) ^ 2

/-- Definitional unfolding of `nonconvex2DObj`. -/
theorem nonconvex2DObj_def :
    nonconvex2DObj = fun x ↦ (x 0 + Real.exp (-x 1)) ^ 2 + (x 0 ^ 2 + 2 * x 1 + 1) ^ 2 := by rfl

@[simp, grind =] theorem nonconvex2DObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvex2DObj x = (x 0 + Real.exp (-x 1)) ^ 2 + (x 0 ^ 2 + 2 * x 1 + 1) ^ 2 := by rfl

/-- Equality constraint of the 2D nonconvex problem (`eq:2d_problem`):
$h(x_1, x_2) = x_1 + x_1^3 + x_2 + x_2^2 - 2$. -/
def nonconvex2DEq (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) : ℝ :=
  x 0 + x 0 ^ 3 + x 1 + x 1 ^ 2 - 2

/-- Definitional unfolding of `nonconvex2DEq`. -/
theorem nonconvex2DEq_def :
    nonconvex2DEq = fun x _ ↦ x 0 + x 0 ^ 3 + x 1 + x 1 ^ 2 - 2 := by rfl

@[simp, grind =] theorem nonconvex2DEq_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    nonconvex2DEq x i = x 0 + x 0 ^ 3 + x 1 + x 1 ^ 2 - 2 := by rfl

/-- The 2D nonconvex equality-constrained optimization problem (`eq:2d_problem`). -/
noncomputable def nonconvex2DProblem :
    ConstrainedOptProblem (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1) where
  obj := nonconvex2DObj
  ineqCon _ := Empty.elim
  eqCon := nonconvex2DEq

/-- Definitional unfolding of `nonconvex2DProblem`. -/
theorem nonconvex2DProblem_def :
    nonconvex2DProblem =
      { obj := nonconvex2DObj
        ineqCon := fun _ ↦ Empty.elim
        eqCon := nonconvex2DEq } := by rfl

@[simp, grind =] theorem nonconvex2DProblem_obj (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvex2DProblem.obj x = nonconvex2DObj x := by rfl

@[simp, grind =] theorem nonconvex2DProblem_ineqCon (x : EuclideanSpace ℝ (Fin 2)) (k : Empty) :
    nonconvex2DProblem.ineqCon x k = Empty.elim k := by rfl

@[simp, grind =] theorem nonconvex2DProblem_eqCon (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    nonconvex2DProblem.eqCon x i = nonconvex2DEq x i := by rfl

/-- `nonconvex2DObj` is $C^2$ smooth everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem nonconvex2DObj_contDiff : ContDiff ℝ 2 nonconvex2DObj := by
  have hp0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + Real.exp (-x 1)) ^ 2) :=
    (hp0.add hp1.neg.exp).pow 2
  have h2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 + 2 * x 1 + 1) ^ 2) :=
    (((hp0.pow 2).add (contDiff_const.mul hp1)).add contDiff_const).pow 2
  exact (h1.add h2).of_le le_top

/-- `nonconvex2DEq` is $C^2$ smooth everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem nonconvex2DEq_contDiff (i : Fin 1) :
    ContDiff ℝ 2 (fun x ↦ nonconvex2DEq x i) := by
  have hp0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have h : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 0 ^ 3 + x 1 + x 1 ^ 2 - 2) :=
    ((((hp0.add (hp0.pow 3)).add hp1).add (hp1.pow 2)).sub contDiff_const)
  exact h.of_le le_top

/-- Exact gradient $\nabla h(x) = (1 + 3 x_1^2, 1 + 2 x_2)^\top$ of `nonconvex2DEq`. -/
theorem nonconvex2DEq_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y ↦ nonconvex2DEq y 0) x = WithLp.toLp 2 ![1 + 3 * x 0 ^ 2, 1 + 2 * x 1] := by
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + 3 * x 0 ^ 2, 1 + 2 * x 1]
  have hg : HasGradientAt (fun y ↦ nonconvex2DEq y 0) g x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hp0v : ∀ v : EuclideanSpace ℝ (Fin 2), p0 v = v 0 := fun _ ↦ rfl
    have hp1v : ∀ v : EuclideanSpace ℝ (Fin 2), p1 v = v 1 := fun _ ↦ rfl
    have hp0_3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 3)
        ((3 * x 0 ^ 2) • p0) x := by
      simpa [hp0v, mul_comm] using p0.hasFDerivAt.pow 3
    have hp1_2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
        ((2 * x 1) • p1) x := by
      simpa [hp1v, pow_one, mul_comm] using p1.hasFDerivAt.pow 2
    have hfd := (((p0.hasFDerivAt.add hp0_3).add p1.hasFDerivAt).add hp1_2).sub_const 2
    refine hfd.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, g,
      add_apply, smul_apply, smul_eq_mul, hp0v, hp1v]
    ring
  exact hg.gradient

/-- `nonconvex2DProblem` satisfies LICQ globally at every $x \in \mathbb{R}^2$. -/
theorem nonconvex2DProblem_hasLICQ (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvex2DProblem.toNonlinearProgram.HasLICQ x := by
  rw [nonconvex2DProblem.toNonlinearProgram.hasLICQ_iff_gradient, Fintype.linearIndependent_iff]
  intro c hc k
  have hsum : (∑ i : Fin 1 ⊕ {j : Empty //
      nonconvex2DProblem.toNonlinearProgram.ineqCon j x = 0},
      c i • Sum.elim (fun i ↦ ∇ (nonconvex2DProblem.toNonlinearProgram.eqCon i) x)
        (fun j ↦ ∇ (nonconvex2DProblem.toNonlinearProgram.ineqCon j.1) x) i) = 0 := hc
  rw [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Fintype.sum_empty, add_zero] at hsum
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
  simp only [Sum.elim_inl] at h0
  have heq : nonconvex2DProblem.toNonlinearProgram.eqCon 0 =
      fun y ↦ nonconvex2DEq y 0 := by
    ext y; rw [ConstrainedOptProblem.toNonlinearProgram_eqCon, nonconvex2DProblem_eqCon]
  rw [heq, nonconvex2DEq_gradient] at h0
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero] at h0
  have hpos : 0 < 1 + 3 * x 0 ^ 2 := by positivity
  have hc0 : c (Sum.inl 0) = 0 := (mul_eq_zero.1 h0).resolve_right hpos.ne'
  rcases k with i | ⟨j, _⟩
  · fin_cases i; exact hc0
  · exact Empty.elim j

/-- Explicit feasible points `(1, 0)`, `(0, 1)`, and `(0, -2)` of `nonconvex2DProblem`. -/
theorem nonconvex2DProblem_feasible_witnesses :
    nonconvex2DProblem.IsFeasible (WithLp.toLp 2 ![1, 0]) ∧
    nonconvex2DProblem.IsFeasible (WithLp.toLp 2 ![0, 1]) ∧
    nonconvex2DProblem.IsFeasible (WithLp.toLp 2 ![0, -2]) := by
  simp only [ConstrainedOptProblem.isFeasible_iff]
  refine ⟨⟨fun k ↦ Empty.elim k, fun i ↦ ?_⟩, ⟨fun k ↦ Empty.elim k, fun i ↦ ?_⟩,
      ⟨fun k ↦ Empty.elim k, fun i ↦ ?_⟩⟩ <;>
    fin_cases i <;> simp [nonconvex2DProblem_eqCon, nonconvex2DEq_apply] <;> norm_num

/-- The feasible set of `nonconvex2DProblem` is not convex. -/
theorem not_convex_nonconvex2D_feasibleSet : ¬ Convex ℝ nonconvex2DProblem.feasibleSet := by
  intro hconv
  have hw := nonconvex2DProblem_feasible_witnesses
  have h1 : WithLp.toLp 2 ![1, 0] ∈ nonconvex2DProblem.feasibleSet :=
    (ConstrainedOptProblem.mem_feasibleSet_iff nonconvex2DProblem).2 hw.1
  have h2 : WithLp.toLp 2 ![0, 1] ∈ nonconvex2DProblem.feasibleSet :=
    (ConstrainedOptProblem.mem_feasibleSet_iff nonconvex2DProblem).2 hw.2.1
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [ConstrainedOptProblem.mem_feasibleSet_iff, ConstrainedOptProblem.isFeasible_iff] at hmid
  have heq := hmid.2 0
  simp [nonconvex2DProblem_eqCon, nonconvex2DEq_apply] at heq
  norm_num at heq

/-- `nonconvex2DObj` is not convex on `ℝ²` (witnessed by `(-1, -2)` and `(1, -2)`). -/
theorem not_convexOn_nonconvex2DObj : ¬ ConvexOn ℝ Set.univ nonconvex2DObj := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -2]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  have hle := hconv.2 (x := p) trivial (y := q) trivial (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = WithLp.toLp 2 ![0, -2] := by
    ext i; fin_cases i <;> simp [p, q]; norm_num
  rw [hmid] at hle
  simp only [nonconvex2DObj_apply, smul_eq_mul, p, q] at hle
  norm_num at hle
  ring_nf at hle
  linarith

end Nonconvex2D

end Papers.arxiv_2406_04558
