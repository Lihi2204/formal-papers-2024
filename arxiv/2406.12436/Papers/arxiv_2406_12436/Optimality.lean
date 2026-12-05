module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Affordable
   mixed-integer Lagrangian methods: optimality conditions and convergence analysis",
   arXiv:2406.12436, https://arxiv.org/abs/2406.12436. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2406_12436.Lagrangian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.Gradient

/-!
# Optimality Concepts, Illustrative Toy Scenarios, and Necessary AKKT Conditions

This module formalizes the two-dimensional mixed-integer illustrative scenarios comparing
continuous stationarity, heuristic coordinatewise optimality, and partial-localization criticality,
together with the penalized-localization necessary asymptotic KKT (AKKT) optimality analysis under
standard Lean axioms.

## Main declarations

- Three two-dimensional benchmark geometries (`toyBaseProblem`, `toyEnlargedSet`, `toyGapProblem`)
  with objective `toyObj` and partial-localization norm `toyPLNorm`, contrasting M-stationarity,
  projected-gradient fixed points, Euclidean local minimizers, Bouligand tangent-cone stationarity,
  coordinatewise optimality, and partial-localization criticality at `toyFocus = (1, 1)`.
- Penalized localization objective `MixedIntegerNLP.penaltyObj` and necessary AKKT optimality
  (`MixedIntegerNLP.IsLocalMinimizer.isAKKTCritical_of_fiberIsolated` and
  `MixedIntegerNLP.IsLocalMinimizer.isAKKTCritical_of_intVars_empty`), together with the
  unconditional continuous-slice problem `MixedIntegerNLP.fixedIntSlice` and its necessary AKKT
  theorem `MixedIntegerNLP.IsLocalMinimizer.isAKKTCritical_fixedIntSlice`.
- Concrete mixed-integer counterexample `counterexThm26` and
  `thm_kktNecessaryCondition_counterexample` demonstrating that without fiber isolation of integer
  coordinates, a global minimizer of a smooth integer-bounded MINLP can fail to be AKKT-critical
  over the full mixed-integer set.

## Source correspondence

- Example 2.3 `\label{example:optimality_notions}`, Equation `\eqref{eq:toy_example_criticality}`,
  and Figure 1 `\label{fig:toy_example_criticality}` (`main.tex:379-471`, `arXiv:2406.12436`):
  `toyIntVars`, `toyObj`, `toyPLNorm`, `toyFocus`,
  - Scenario 1 `\label{fig:toy_example_criticality:base}` (`main.tex:380-424`): `toyBasePolySet`,
    `toyBaseProblem`, `mem_toyBase_mixedIntSet_iff`, `toyBaseProblem_isStandardMINLP`,
    `toyBase_origin_isGlobalMinimizer`, `toyBase_focus_mStationary`,
    `toyBase_focus_projected_step_minimizer`, `toyBase_focus_coordinate_optimal`,
    `toyBase_focus_pl_descent`, `toyBase_focus_not_critical_and_not_localMin`;
  - Scenario 2 `\label{fig:toy_example_criticality:enlarged}` (`main.tex:402-406`, `448-450`):
    `toyEnlargedSet`, `toyBase_subset_toyEnlargedSet`, `isConnected_toyEnlargedSet`,
    `toyEnlarged_focus_mStationary`, `toyEnlarged_focus_euclidean_localMin_yet_not_pl_critical`;
  - Scenario 3 `\label{fig:toy_example_criticality:gap}` (`main.tex:448`, `464-466`):
    `toyGapPolySet`, `toyGapProblem`, `toyGapProblem_isStandardMINLP`, `toyGap_subset_toyBase`,
    `toyGap_focus_mStationary`, `toyGap_focus_psiMeas_eq_zero_and_critical`.
- Theorem 2.6 `\label{thm:KKTnecessaryCondition}` (`main.tex:561-643`, `arXiv:2406.12436`):
  `MixedIntegerNLP.penaltyObj`, `MixedIntegerNLP.IsLocalMinimizer.isAKKTCritical_of_fiberIsolated`,
  `MixedIntegerNLP.IsLocalMinimizer.isAKKTCritical_of_intVars_empty`,
  `MixedIntegerNLP.fixedIntSlice`,
  `MixedIntegerNLP.IsLocalMinimizer.isAKKTCritical_fixedIntSlice`, `counterexThm26`,
  `thm_kktNecessaryCondition_counterexample`.

## Formalization Notes

In the proof of Theorem 2.6 (`\label{thm:KKTnecessaryCondition}`, `main.tex:616-626`,
`arXiv:2406.12436`), minimizing the smooth penalized surrogate $\pi_k$ over
$\mathcal{X} \cap \mathbb{B}_{\mathrm{PL}}(x^\star, \delta)$ at $x^k$ in the interior of
$\mathbb{B}_{\mathrm{PL}}(x^\star, \delta)$ does not in general imply
$\Psi_{\pi_k, \mathcal{X}}(x^k, \Delta_k) = 0$ when $\mathcal{X} \cap
\mathbb{B}_{\mathrm{PL}}(x^\star, \delta)$ contains points with distinct integer coordinates:
because $\mathbb{B}_{\mathrm{PL}}$ constrains only continuous coordinates, discrete jumps in
integer coordinates remain inside $\mathbb{B}_{\mathrm{PL}}(x^k, \Delta_k)$ for every
$\Delta_k > 0$, where $\pi_k(w) \ge \pi_k(x^k)$ can coexist with
$\langle \nabla \pi_k(x^k), x^k - w \rangle > 0$. This phenomenon is verified on a genuine
standard MINLP in `counterexThm26` and `thm_kktNecessaryCondition_counterexample`, while the
penalized-localization proof is established both under continuous-fiber isolation of $x^\star$
(`MixedIntegerNLP.IsLocalMinimizer.isAKKTCritical_of_fiberIsolated`) and unconditionally on the
fixed-integer slice (`MixedIntegerNLP.IsLocalMinimizer.isAKKTCritical_fixedIntSlice`).
-/

public section

namespace Papers.arxiv_2406_12436

open scoped Topology InnerProductSpace Gradient NNReal

/-! ### Private coordinate, affine-map, and directional-derivative helpers -/

private noncomputable def basisVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

private lemma inner_basisVec {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪basisVec i, x⟫_ℝ = x i := by
  rw [basisVec, EuclideanSpace.inner_single_left]; simp

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (basisVec i)

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM i x = x i := by
  simp [coordCLM, inner_basisVec]

private lemma continuous_coord {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

private noncomputable def coordAffine {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  (coordCLM i).toContinuousAffineMap

private lemma coordAffine_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordAffine i x = x i :=
  coordCLM_apply i x

private noncomputable def affineConst {n : ℕ} (c : ℝ) : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) c

private lemma affineConst_apply {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    affineConst c x = c := by
  rw [affineConst, ContinuousAffineMap.coe_const, Function.const_apply]

private lemma hasGradientAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) (basisVec i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hEq : (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) = coordCLM i := by
    ext w; exact (coordCLM_apply i w).symm
  rw [hEq]; exact (coordCLM i).hasFDerivAt

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2, sq, sq]

private lemma int01_of_bounds {x : EuclideanSpace ℝ (Fin 2)} (h0 : 0 ≤ x 1) (h1 : x 1 ≤ 1)
    (hInt : x.ofLp ∈ mixedIntPoints ({1} : Set (Fin 2))) : x 1 = 0 ∨ x 1 = 1 := by
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hInt 1 rfl
  have hzL : (0 : ℤ) ≤ z := by exact_mod_cast (hz.symm ▸ h0 : (0 : ℝ) ≤ (z : ℝ))
  have hzU : z ≤ (1 : ℤ) := by exact_mod_cast (hz.symm ▸ h1 : (z : ℝ) ≤ (1 : ℝ))
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
  · exact Or.inl (by simpa using hz.symm)
  · exact Or.inr (by simpa using hz.symm)

private lemma deriv_nonneg_of_le_on_Icc {g : ℝ → ℝ} {d : ℝ}
    (hDeriv : HasDerivAt g d 0) (hMin : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 0 ≤ g t) :
    0 ≤ d := by
  let s : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hsPos : ∀ m, 0 < s m := fun m ↦ by positivity
  have hsIcc : ∀ m, s m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    refine ⟨(hsPos m).le, ?_⟩
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    exact div_le_one_of_le₀ hm (by positivity)
  have hsLim : Filter.Tendsto s Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Filter.Eventually.of_forall fun m ↦ (hsPos m).ne')
  have hSlopeLim : Filter.Tendsto (fun m ↦ (s m)⁻¹ * (g (s m) - g 0)) Filter.atTop (𝓝 d) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hDeriv).comp hsLim
  exact ge_of_tendsto' hSlopeLim fun m ↦
    mul_nonneg (inv_nonneg.mpr (hsPos m).le) (sub_nonneg.mpr (hMin (s m) (hsIcc m)))

/-! ### Two-dimensional mixed-integer benchmark setup -/

/-- Integer-constrained coordinate index set $\{1\} \subseteq \{0, 1\}$ for the two-dimensional
mixed-integer benchmark problems with decision vector $x = (u, z)$. -/
def toyIntVars : Set (Fin 2) := {1}

/-- Definitional equality for `toyIntVars`. -/
lemma toyIntVars_def : toyIntVars = ({1} : Set (Fin 2)) := by rfl

/-- Membership characterization for `toyIntVars`. -/
@[simp, grind =]
lemma mem_toyIntVars_iff {i : Fin 2} : i ∈ toyIntVars ↔ i = 1 := by
  rw [toyIntVars_def, Set.mem_singleton_iff]

/-- Quadratic objective $f(u, z) = u^2$ depending on the continuous coordinate $x_0 = u$. -/
def toyObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2

/-- Unapplied functional definition of `toyObj`. -/
lemma toyObj_def : toyObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 := by rfl

/-- Pointwise evaluation of `toyObj`. -/
@[simp, grind =]
lemma toyObj_apply (x : EuclideanSpace ℝ (Fin 2)) : toyObj x = (x 0) ^ 2 := by rw [toyObj_def]

/-- `C¹` smoothness of `toyObj`. -/
lemma contDiff_toyObj : ContDiff ℝ 1 toyObj := by
  have hEq : toyObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ (coordCLM (0 : Fin 2) x) ^ 2 := by
    ext x; simp [coordCLM_apply]
  rw [hEq]; exact (coordCLM (0 : Fin 2)).contDiff.pow 2

/-- `HasGradientAt` formula $\nabla f(u, z) = (2u, 0)$ for `toyObj`. -/
theorem hasGradientAt_toyObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt toyObj (WithLp.toLp 2 ![2 * x 0, 0]) x := by
  let L0 := coordCLM (0 : Fin 2)
  rw [hasGradientAt_iff_hasFDerivAt, toyObj_def]
  have hMul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ L0 w * L0 w)
      (L0 x • L0 + L0 x • L0) x :=
    (L0.hasFDerivAt (x := x)).mul (L0.hasFDerivAt (x := x))
  have hFn : (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2) = fun w ↦ L0 w * L0 w := by
    ext w; simp [L0, coordCLM_apply, sq]
  have hLin : L0 x • L0 + L0 x • L0 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![2 * x 0, 0]) := by
    ext v
    rw [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_fin2]
    simp only [L0, coordCLM_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero]
    ring
  rw [hFn, ← hLin]; exact hMul

/-- Gradient formula $\nabla f(u, z) = (2u, 0)$ for `toyObj`. -/
@[simp]
theorem gradient_toyObj (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ toyObj x = WithLp.toLp 2 ![2 * x 0, 0] :=
  (hasGradientAt_toyObj x).gradient

/-- Partial-localization norm $\|v\|_{\mathrm{PL}} = |v_0|$ on the continuous coordinate $v_0$. -/
noncomputable def toyPLNorm : PLNorm 2 toyIntVars := plNormSup 2 toyIntVars

/-- Definitional equality for `toyPLNorm`. -/
lemma toyPLNorm_def : toyPLNorm = plNormSup 2 toyIntVars := by rfl

/-- Evaluation of `toyPLNorm` as $|v_0|$. -/
@[simp, grind =]
theorem toyPLNorm_apply (v : EuclideanSpace ℝ (Fin 2)) : toyPLNorm v = |v 0| := by
  rw [toyPLNorm_def]
  exact plNormSup_eq_abs_of_unique (i₀ := 0) (fun i ↦ by fin_cases i <;> simp) v

/-- Focus point $\bar{x} = (1, 1)$ for comparing continuous and partial-localization stationarity.
-/
def toyFocus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Definitional equality for `toyFocus`. -/
lemma toyFocus_def : toyFocus = WithLp.toLp 2 ![1, 1] := by rfl

/-- First coordinate of `toyFocus`. -/
@[simp, grind =]
lemma toyFocus_zero : toyFocus 0 = 1 := by rw [toyFocus_def]; rfl

/-- Second coordinate of `toyFocus`. -/
@[simp, grind =]
lemma toyFocus_one : toyFocus 1 = 1 := by rw [toyFocus_def]; rfl

/-! ### Scenario 1: Base two-dimensional mixed-integer toy problem -/

/-- Ambient polyhedron $\{(u, z) \in \mathbb{R}^2 \mid 0 \le z \le 1,\; z \le u \le 1 + z\}$ for
the base two-dimensional mixed-integer problem. -/
def toyBasePolySet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 + x 1}

/-- Definitional equality for `toyBasePolySet`. -/
lemma toyBasePolySet_def :
    toyBasePolySet = {x | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 + x 1} := by rfl

/-- Membership characterization for `toyBasePolySet`. -/
@[simp, grind =]
lemma mem_toyBasePolySet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toyBasePolySet ↔ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 + x 1 := by
  rw [toyBasePolySet_def]; rfl

/-- Convex polyhedrality of `toyBasePolySet`. -/
theorem isConvexPolyhedron_toyBasePolySet : TauCeti.IsConvexPolyhedron toyBasePolySet := by
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![-coordAffine 1, coordAffine 1 - affineConst 1, coordAffine 1 - coordAffine 0,
      coordAffine 0 - coordAffine 1 - affineConst 1]
  have hEq : toyBasePolySet = {x | ∀ k : Fin 4, g k x ≤ 0} := by
    ext x
    simp only [mem_toyBasePolySet_iff, Set.mem_ofPred, Fin.forall_fin_succ, Fin.isValue,
      IsEmpty.forall_iff, and_true, g, ContinuousAffineMap.neg_apply,
      ContinuousAffineMap.sub_apply, affineConst_apply, coordAffine_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Base two-dimensional mixed-integer problem minimizing $u^2$ subject to $z \le u \le 1 + z$ and
$z \in \{0, 1\}$. -/
@[expose]
def toyBaseProblem : MixedIntegerNLP 2 1 where
  obj := toyObj
  constr := fun _ ↦ 0
  polySet := toyBasePolySet
  intVars := toyIntVars
  constrSet := Set.univ
  isConvexPolyhedron_polySet := isConvexPolyhedron_toyBasePolySet
  mixedIntSet_nonempty := ⟨0, by simp, mem_mixedIntPoints_iff.mpr fun i hi ↦ by
    rw [mem_toyIntVars_iff.mp hi]; exact ⟨0, by simp⟩⟩
  constrSet_nonempty := Set.univ_nonempty
  isClosed_constrSet := isClosed_univ
  convex_constrSet := convex_univ

/-- Two-segment decomposition of `toyBaseProblem.mixedIntSet` into $[0, 1] \times \{0\}$ and
$[1, 2] \times \{1\}$. -/
theorem mem_toyBase_mixedIntSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toyBaseProblem.mixedIntSet ↔
      (x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) ∨ (x 1 = 1 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2) := by
  rw [MixedIntegerNLP.mem_mixedIntSet_iff]
  change x ∈ toyBasePolySet ∧ x.ofLp ∈ mixedIntPoints toyIntVars ↔ _
  rw [mem_toyBasePolySet_iff, toyIntVars_def]
  refine ⟨fun ⟨⟨hz0, hz1, huz, hzu⟩, hInt⟩ ↦ ?_, ?_⟩
  · rcases int01_of_bounds hz0 hz1 hInt with hx1 | hx1
    · exact Or.inl ⟨hx1, by linarith, by linarith⟩
    · exact Or.inr ⟨hx1, by linarith, by linarith⟩
  · rintro (⟨hx1, hx0, hx01⟩ | ⟨hx1, hx10, hx02⟩)
    · refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, mem_mixedIntPoints_iff.mpr ?_⟩
      intro i hi; rw [Set.mem_singleton_iff.mp hi]; exact ⟨0, by simp [hx1]⟩
    · refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, mem_mixedIntPoints_iff.mpr ?_⟩
      intro i hi; rw [Set.mem_singleton_iff.mp hi]; exact ⟨1, by simp [hx1]⟩

/-- `toyBaseProblem` satisfies all standing MINLP assumptions (well-posedness, $C^1$ smoothness,
and integer boundedness). -/
theorem toyBaseProblem_isStandardMINLP : toyBaseProblem.IsStandardMINLP := by
  rw [MixedIntegerNLP.isStandardMINLP_iff, MixedIntegerNLP.isWellPosed_iff,
    MixedIntegerNLP.isSmooth_iff, MixedIntegerNLP.isIntegerBounded_iff]
  refine ⟨⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩, ⟨contDiff_toyObj, contDiff_const⟩, fun i hi ↦ ?_⟩
  · rw [toyBaseProblem.mem_feasibleSet_iff, toyBaseProblem.isFeasible_iff,
      mem_toyBase_mixedIntSet_iff]
    exact ⟨Or.inl (by simp), Set.mem_univ _⟩
  · rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x 0)
  · rw [show toyBaseProblem.intVars = toyIntVars from rfl, mem_toyIntVars_iff] at hi; subst hi
    refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> rintro a ⟨x, hx, hxa⟩ <;>
      rcases mem_toyBase_mixedIntSet_iff.mp hx with ⟨hx1, _, _⟩ | ⟨hx1, _, _⟩
    · exact_mod_cast (by linarith : (0 : ℝ) ≤ (a : ℝ))
    · exact_mod_cast (by linarith : (0 : ℝ) ≤ (a : ℝ))
    · exact_mod_cast (by linarith : (a : ℝ) ≤ (1 : ℝ))
    · exact_mod_cast (by linarith : (a : ℝ) ≤ (1 : ℝ))

/-- The origin $x^\star = (0, 0)$ is a global minimizer of `toyBaseProblem` with optimal value $0$.
-/
theorem toyBase_origin_isGlobalMinimizer :
    toyBaseProblem.IsGlobalMinimizer 0 ∧ toyBaseProblem.obj 0 = 0 := by
  have hObj0 : toyBaseProblem.obj 0 = 0 := by change toyObj 0 = 0; simp
  refine ⟨toyBaseProblem.isGlobalMinimizer_iff.mpr
    ⟨toyBaseProblem.isFeasible_iff.mpr ⟨mem_toyBase_mixedIntSet_iff.mpr (Or.inl (by simp)),
      Set.mem_univ _⟩, fun x _ ↦ ?_⟩, hObj0⟩
  rw [hObj0]; exact sq_nonneg (x 0)

private lemma toyFocus_mem_limitingNormalCone_of_mem {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hFocus : toyFocus ∈ X)
    (hMem : ∀ w ∈ X,
      (w 1 = 0 ∧ 0 ≤ w 0 ∧ w 0 ≤ 1) ∨
      (w 0 = 1 ∧ 0 ≤ w 1 ∧ w 1 ≤ 1) ∨
      (w 1 = 1 ∧ 1 ≤ w 0 ∧ w 0 ≤ 2)) :
    -∇ toyObj toyFocus ∈ VariationalAnalysis.innerLimitingNormalCone X toyFocus ∧
      -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ toyObj toyFocus) ∈
        VariationalAnalysis.limitingNormalCone X toyFocus := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1]
  have hq0 : q 0 = 3 / 4 := by simp [q]
  have hq1 : q 1 = 1 := by simp [q]
  have hMin : ∀ w ∈ X, ‖q - toyFocus‖ ≤ ‖q - w‖ := fun w hw ↦ by
    have hFocusSq : ‖q - toyFocus‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [norm_sq_fin2]
      simp only [PiLp.sub_apply, hq0, hq1, toyFocus_zero, toyFocus_one]
      norm_num
    have hWSq : ‖q - toyFocus‖ ^ 2 ≤ ‖q - w‖ ^ 2 := by
      rw [hFocusSq, norm_sq_fin2]
      simp only [PiLp.sub_apply, hq0, hq1]
      rcases hMem w hw with ⟨hw1, _, _⟩ | ⟨hw0, _, _⟩ | ⟨hw1, hw10, _⟩
      · rw [hw1]; nlinarith
      · rw [hw0]; nlinarith
      · rw [hw1]; nlinarith
    nlinarith [norm_nonneg (q - toyFocus), norm_nonneg (q - w)]
  have hFrechet : q - toyFocus ∈ VariationalAnalysis.innerFrechetNormalCone X toyFocus :=
    VariationalAnalysis.sub_mem_innerFrechetNormalCone_of_isMinOn_norm hFocus hMin
  have hScaled : -∇ toyObj toyFocus ∈ VariationalAnalysis.innerFrechetNormalCone X toyFocus := by
    have hEq : (8 : ℝ) • (q - toyFocus) = -∇ toyObj toyFocus := by
      ext i
      rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.neg_apply, gradient_toyObj]
      fin_cases i
      · change 8 * (q 0 - toyFocus 0) = -(2 * toyFocus 0)
        rw [hq0, toyFocus_zero]; norm_num
      · change 8 * (q 1 - toyFocus 1) = -0
        rw [hq1, toyFocus_one]; norm_num
    exact hEq ▸ VariationalAnalysis.smul_mem_innerFrechetNormalCone (by norm_num) hFrechet
  have hInnerLim : -∇ toyObj toyFocus ∈ VariationalAnalysis.innerLimitingNormalCone X toyFocus :=
    VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone X toyFocus hScaled
  have hDualEq :
      -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ toyObj toyFocus) =
        innerSL ℝ (-∇ toyObj toyFocus) := by
    ext u
    simp only [neg_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, inner_neg_left]
  exact ⟨hInnerLim, hDualEq ▸ VariationalAnalysis.mem_innerLimitingNormalCone_iff.mp hInnerLim⟩

/-- At `toyFocus = (1, 1)`, $-\nabla f(\bar{x})$ belongs to the limiting normal cone of
`toyBaseProblem.mixedIntSet`, witnessing M-stationarity
$0 \in \nabla f(\bar{x}) + \mathcal{N}^{\mathrm{lim}}_{\mathcal{X}}(\bar{x})$. -/
theorem toyBase_focus_mStationary :
    -∇ toyObj toyFocus ∈
        VariationalAnalysis.innerLimitingNormalCone toyBaseProblem.mixedIntSet toyFocus ∧
      -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ toyObj toyFocus) ∈
        VariationalAnalysis.limitingNormalCone toyBaseProblem.mixedIntSet toyFocus :=
  toyFocus_mem_limitingNormalCone_of_mem
    (mem_toyBase_mixedIntSet_iff.mpr (Or.inr (by simp))) fun _ hw ↦ by
      rcases mem_toyBase_mixedIntSet_iff.mp hw with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inr h1)

/-- At `toyFocus = (1, 1)`, `toyFocus` is the unique Euclidean projection of the gradient step
$\bar{x} - \gamma \nabla f(\bar{x})$ onto `toyBaseProblem.mixedIntSet` for all
$\gamma \in (0, 1/4]$ and is a classical Euclidean local minimizer on the ball of radius $1/2$. -/
theorem toyBase_focus_projected_step_minimizer :
    (∀ γ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ w ∈ toyBaseProblem.mixedIntSet,
      ‖toyFocus - (toyFocus - γ • ∇ toyObj toyFocus)‖ ≤
        ‖w - (toyFocus - γ • ∇ toyObj toyFocus)‖ ∧
        (w ≠ toyFocus →
          ‖toyFocus - (toyFocus - γ • ∇ toyObj toyFocus)‖ <
            ‖w - (toyFocus - γ • ∇ toyObj toyFocus)‖)) ∧
      (∀ w ∈ toyBaseProblem.mixedIntSet ∩ Metric.ball toyFocus (1 / 2),
        toyObj toyFocus ≤ toyObj w) := by
  refine ⟨fun γ ⟨hγ0, hγ4⟩ w hw ↦ ?_, fun w ⟨hwX, hwBall⟩ ↦ ?_⟩
  · let q : EuclideanSpace ℝ (Fin 2) := toyFocus - γ • ∇ toyObj toyFocus
    have hq0 : q 0 = 1 - 2 * γ := by simp [q]; ring
    have hq1 : q 1 = 1 := by simp [q]
    have hFocusSq : ‖toyFocus - q‖ ^ 2 = 4 * γ ^ 2 := by
      rw [norm_sq_fin2]; simp only [PiLp.sub_apply, toyFocus_zero, toyFocus_one, hq0, hq1]; ring
    have hwStrict : w ≠ toyFocus → ‖toyFocus - q‖ ^ 2 < ‖w - q‖ ^ 2 := fun hne ↦ by
      rw [hFocusSq, norm_sq_fin2]
      simp only [PiLp.sub_apply, hq0, hq1]
      rcases mem_toyBase_mixedIntSet_iff.mp hw with ⟨hw1, _, _⟩ | ⟨hw1, hw10, _⟩
      · rw [hw1]; nlinarith [sq_nonneg (w 0 - (1 - 2 * γ))]
      · rw [hw1]
        have hw0Ne : w 0 ≠ 1 := fun h0 ↦ hne (by ext i; fin_cases i <;> simp [h0, hw1])
        have hw0Gt : 1 < w 0 := lt_of_le_of_ne hw10 hw0Ne.symm
        nlinarith
    by_cases hEq : w = toyFocus
    · subst hEq; exact ⟨le_rfl, fun hne ↦ False.elim (hne rfl)⟩
    · have hLt : ‖toyFocus - q‖ < ‖w - q‖ := by
        nlinarith [hwStrict hEq, norm_nonneg (toyFocus - q), norm_nonneg (w - q)]
      exact ⟨hLt.le, fun _ ↦ hLt⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hwBall
    have hCoord1 : |w 1 - 1| < 1 / 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (w - toyFocus) 1).trans_lt hwBall
    rcases mem_toyBase_mixedIntSet_iff.mp hwX with ⟨hw1, _, _⟩ | ⟨_, hw10, _⟩
    · rw [hw1] at hCoord1; norm_num at hCoord1
    · simp only [toyObj_apply, toyFocus_zero]; nlinarith

/-- Fixing either coordinate of `toyFocus = (1, 1)` yields a coordinatewise optimal point over
`toyBaseProblem.mixedIntSet`. -/
theorem toyBase_focus_coordinate_optimal :
    (∀ u : ℝ, WithLp.toLp 2 ![u, 1] ∈ toyBaseProblem.mixedIntSet →
      toyObj toyFocus ≤ toyObj (WithLp.toLp 2 ![u, 1])) ∧
    (∀ z : ℝ, WithLp.toLp 2 ![1, z] ∈ toyBaseProblem.mixedIntSet →
      toyObj toyFocus ≤ toyObj (WithLp.toLp 2 ![1, z])) := by
  refine ⟨fun u hu ↦ ?_, fun z _ ↦ by simp⟩
  rcases mem_toyBase_mixedIntSet_iff.mp hu with ⟨h1, _, _⟩ | ⟨_, hu1, _⟩
  · simp at h1
  · simp at hu1; simp only [toyObj_apply, toyFocus_zero, Matrix.cons_val_zero]; nlinarith

/-- For every trust-region radius $\Delta \in (0, 1]$, the point $x_\Delta = (1 - \Delta, 0)$ lies
in `toyBaseProblem.mixedIntSet ∩ plBall toyPLNorm toyFocus Δ` and strictly improves `toyObj` over
`toyFocus`. -/
theorem toyBase_focus_pl_descent :
    ∀ Δ ∈ Set.Ioc (0 : ℝ) 1,
      let xΔ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - Δ, 0]
      xΔ ∈ toyBaseProblem.mixedIntSet ∩ plBall toyPLNorm toyFocus Δ ∧
        toyObj xΔ = (1 - Δ) ^ 2 ∧ toyObj xΔ < toyObj toyFocus := by
  rintro Δ ⟨hΔ0, hΔ1⟩; dsimp only
  refine ⟨⟨?_, ?_⟩, by simp, ?_⟩
  · rw [mem_toyBase_mixedIntSet_iff]; left
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, true_and]
    exact ⟨by linarith, by linarith⟩
  · rw [mem_plBall_iff, toyPLNorm_apply]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, toyFocus_zero]
    rw [show 1 - Δ - 1 = -Δ by ring, abs_neg, abs_of_pos hΔ0]
  · simp only [toyObj_apply, Matrix.cons_val_zero, toyFocus_zero]; nlinarith

/-- At `toyFocus = (1, 1)`, the criticality measure satisfies
$\Psi(1, 1; \Delta) \ge 2 \min(\Delta, 1) > 0$ for every $\Delta > 0$, so `toyFocus` is neither a
partial-localization critical point nor a local minimizer of `toyBaseProblem`. -/
theorem toyBase_focus_not_critical_and_not_localMin :
    (∀ Δ > 0, 2 * min Δ 1 ≤ psiMeas toyPLNorm toyObj toyBaseProblem.mixedIntSet toyFocus Δ) ∧
      ¬ IsCriticalPoint toyPLNorm toyObj toyBaseProblem.mixedIntSet toyFocus ∧
      ¬ toyBaseProblem.IsLocalMinimizer toyPLNorm toyFocus := by
  have hPsiLower : ∀ Δ > 0,
      2 * min Δ 1 ≤ psiMeas toyPLNorm toyObj toyBaseProblem.mixedIntSet toyFocus Δ := by
    intro Δ hΔ
    let δ : ℝ := min Δ 1
    obtain ⟨hxδMem, _, _⟩ := toyBase_focus_pl_descent δ ⟨lt_min hΔ zero_lt_one, min_le_right Δ 1⟩
    let xδ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - δ, 0]
    have hxδΔ : xδ ∈ toyBaseProblem.mixedIntSet ∩ plBall toyPLNorm toyFocus Δ :=
      ⟨hxδMem.1, plBall_mono toyPLNorm toyFocus (min_le_left Δ 1) hxδMem.2⟩
    have hComp := toyBaseProblem.isCompact_mixedIntSet_inter_plBall
      toyBaseProblem_isStandardMINLP.isIntegerBounded toyPLNorm toyFocus Δ
    have hLe := le_psiMeas_of_mem toyPLNorm toyObj hComp hxδΔ
    have hInner : ⟪∇ toyObj toyFocus, toyFocus - xδ⟫_ℝ = 2 * δ := by
      rw [gradient_toyObj, inner_fin2]; simp [xδ]
    linarith
  refine ⟨hPsiLower, fun hCrit ↦ ?_, fun hMin ↦ ?_⟩
  · rw [isCriticalPoint_iff] at hCrit
    obtain ⟨_, Δ, hΔ, hLe0⟩ := hCrit
    linarith [hPsiLower Δ hΔ, mul_pos two_pos (lt_min hΔ zero_lt_one)]
  · obtain ⟨_, Δ, hΔ, hOpt⟩ := (toyBaseProblem.isLocalMinimizer_iff toyPLNorm).mp hMin
    let δ : ℝ := min Δ 1
    obtain ⟨hxδMem, _, hxδLt⟩ :=
      toyBase_focus_pl_descent δ ⟨lt_min hΔ zero_lt_one, min_le_right Δ 1⟩
    have hxδBall := plBall_mono toyPLNorm toyFocus (min_le_left Δ 1) hxδMem.2
    have hxδFeas : toyBaseProblem.IsFeasible (WithLp.toLp 2 ![1 - δ, 0]) :=
      toyBaseProblem.isFeasible_iff.mpr ⟨hxδMem.1, Set.mem_univ _⟩
    have hGe : toyObj toyFocus ≤ toyObj (WithLp.toLp 2 ![1 - δ, 0]) := hOpt _ hxδBall hxδFeas
    linarith

/-! ### Scenario 2: Connected enlarged feasible set -/

/-- Connected enlargement of `toyBaseProblem.mixedIntSet` adding the vertical segment
$\{1\} \times [0, 1]$ joining $(1, 0)$ and $(1, 1)$. -/
def toyEnlargedSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) ∨
       (x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
       (x 1 = 1 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2)}

/-- Definitional equality for `toyEnlargedSet`. -/
lemma toyEnlargedSet_def :
    toyEnlargedSet =
      {x | (x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) ∨
           (x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
           (x 1 = 1 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2)} := by rfl

/-- Membership characterization for `toyEnlargedSet`. -/
@[simp, grind =]
lemma mem_toyEnlargedSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toyEnlargedSet ↔
      (x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) ∨
      (x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
      (x 1 = 1 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2) := by
  rw [toyEnlargedSet_def]; rfl

/-- Inclusion of `toyBaseProblem.mixedIntSet` in `toyEnlargedSet`. -/
theorem toyBase_subset_toyEnlargedSet : toyBaseProblem.mixedIntSet ⊆ toyEnlargedSet := by
  intro x hx
  rcases mem_toyBase_mixedIntSet_iff.mp hx with h0 | h1
  · exact mem_toyEnlargedSet_iff.mpr (Or.inl h0)
  · exact mem_toyEnlargedSet_iff.mpr (Or.inr (Or.inr h1))

private lemma continuous_seg2 (f₀ f₁ : ℝ → ℝ) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) :
    Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![f₀ t, f₁ t] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [simpa using hf₀; simpa using hf₁]

private lemma toyEnlargedSet_eq_union_images :
    toyEnlargedSet =
      ((fun t : ℝ ↦ (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc 0 1 ∪
       (fun t : ℝ ↦ (WithLp.toLp 2 ![1, t] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc 0 1) ∪
       (fun t : ℝ ↦ (WithLp.toLp 2 ![1 + t, 1] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc 0 1 := by
  ext x
  simp only [mem_toyEnlargedSet_iff, Set.mem_union, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro (⟨hx1, hx0, hx01⟩ | ⟨hx0, hx10, hx11⟩ | ⟨hx1, hx10, hx02⟩)
    · exact Or.inl (Or.inl ⟨x 0, ⟨hx0, hx01⟩, by ext i; fin_cases i <;> simp [hx1]⟩)
    · exact Or.inl (Or.inr ⟨x 1, ⟨hx10, hx11⟩, by ext i; fin_cases i <;> simp [hx0]⟩)
    · exact Or.inr ⟨x 0 - 1, ⟨by linarith, by linarith⟩, by ext i; fin_cases i <;> simp [hx1]⟩
  · rintro ((⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩) | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · left; simp [ht0, ht1]
    · right; left; simp [ht0, ht1]
    · right; right
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, true_and]
      exact ⟨by linarith, by linarith⟩

private lemma isCompact_toyEnlargedSet : IsCompact toyEnlargedSet := by
  rw [toyEnlargedSet_eq_union_images]
  have hIcc : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have h1 := hIcc.image (continuous_seg2 id (fun _ ↦ 0) continuous_id continuous_const)
  have h2 := hIcc.image (continuous_seg2 (fun _ ↦ 1) id continuous_const continuous_id)
  have h3 := hIcc.image (continuous_seg2 (fun t ↦ 1 + t) (fun _ ↦ 1)
    (continuous_const.add continuous_id) continuous_const)
  exact (h1.union h2).union h3

/-- Connectedness of `toyEnlargedSet` in $\mathbb{R}^2$. -/
theorem isConnected_toyEnlargedSet : IsConnected toyEnlargedSet := by
  rw [toyEnlargedSet_eq_union_images]
  have hIcc : IsConnected (Set.Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  have h1 := hIcc.image _
    (continuous_seg2 id (fun _ ↦ 0) continuous_id continuous_const).continuousOn
  have h2 := hIcc.image _
    (continuous_seg2 (fun _ ↦ 1) id continuous_const continuous_id).continuousOn
  have h3 := hIcc.image _
    (continuous_seg2 (fun t ↦ 1 + t) (fun _ ↦ 1) (continuous_const.add continuous_id)
      continuous_const).continuousOn
  have h12 : IsConnected
      ((fun t : ℝ ↦ (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc 0 1 ∪
       (fun t : ℝ ↦ (WithLp.toLp 2 ![1, t] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc 0 1) :=
    IsConnected.union ⟨(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ h1 h2
  exact IsConnected.union ⟨(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)),
    Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩ h12 h3

/-- At `toyFocus = (1, 1)`, $-\nabla f(\bar{x})$ belongs to the limiting normal cone of the
connected set `toyEnlargedSet`, witnessing M-stationarity
$0 \in \nabla f(\bar{x}) + \mathcal{N}^{\mathrm{lim}}_{\mathcal{X}}(\bar{x})$. -/
theorem toyEnlarged_focus_mStationary :
    -∇ toyObj toyFocus ∈
        VariationalAnalysis.innerLimitingNormalCone toyEnlargedSet toyFocus ∧
      -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ toyObj toyFocus) ∈
        VariationalAnalysis.limitingNormalCone toyEnlargedSet toyFocus :=
  toyFocus_mem_limitingNormalCone_of_mem
    (mem_toyEnlargedSet_iff.mpr (Or.inr (Or.inr (by simp))))
    fun _ hw ↦ mem_toyEnlargedSet_iff.mp hw

/-- Over the connected set `toyEnlargedSet`, `toyFocus = (1, 1)` is a classical Euclidean local
minimizer and is Bouligand stationary ($\langle \nabla f(\bar{x}), d \rangle \ge 0$ on the
Bouligand tangent cone), yet every partial-localization ball of radius $\Delta \in (0, 1]$ contains
$x_\Delta = (1 - \Delta, 0)$ with strictly lower objective value and `toyFocus` is not critical. -/
theorem toyEnlarged_focus_euclidean_localMin_yet_not_pl_critical :
    (∀ w ∈ toyEnlargedSet ∩ Metric.ball toyFocus (1 / 2), toyObj toyFocus ≤ toyObj w) ∧
      (∀ d ∈ Optimization.bouligandTangentCone toyEnlargedSet toyFocus,
        0 ≤ ⟪∇ toyObj toyFocus, d⟫_ℝ) ∧
      (∀ Δ ∈ Set.Ioc (0 : ℝ) 1,
        WithLp.toLp 2 ![1 - Δ, 0] ∈ toyEnlargedSet ∩ plBall toyPLNorm toyFocus Δ ∧
          toyObj (WithLp.toLp 2 ![1 - Δ, 0]) < toyObj toyFocus) ∧
      ¬ IsCriticalPoint toyPLNorm toyObj toyEnlargedSet toyFocus := by
  have hCoordGeOne : ∀ w ∈ toyEnlargedSet ∩ Metric.ball toyFocus (1 / 2), 1 ≤ w 0 := by
    rintro w ⟨hwE, hwBall⟩
    rw [Metric.mem_ball, dist_eq_norm] at hwBall
    have hCoord1 : |w 1 - 1| < 1 / 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (w - toyFocus) 1).trans_lt hwBall
    rcases mem_toyEnlargedSet_iff.mp hwE with ⟨hw1, _, _⟩ | ⟨hw0, _, _⟩ | ⟨_, hw10, _⟩
    · rw [hw1] at hCoord1; norm_num at hCoord1
    · linarith
    · exact hw10
  refine ⟨fun w hw ↦ ?_, fun d hd ↦ ?_, fun Δ hΔ ↦ ?_, fun hCrit ↦ ?_⟩
  · have hw0 := hCoordGeOne w hw
    simp only [toyObj_apply, toyFocus_zero]; nlinarith
  · obtain ⟨c, u, huLim, huMem, hcuLim⟩ :=
      Optimization.mem_bouligandTangentCone_iff_exists_seq.mp hd
    have huBall : ∀ᶠ k in Filter.atTop, toyFocus + u k ∈ Metric.ball toyFocus (1 / 2) :=
      (Metric.tendsto_nhds.mp huLim (1 / 2) (by norm_num)).mono fun k hk ↦ by
        rw [Metric.mem_ball]; simpa [dist_eq_norm] using hk
    have hcuNonneg : ∀ᶠ k in Filter.atTop, 0 ≤ ((c k • u k : EuclideanSpace ℝ (Fin 2)) 0) :=
      (huMem.and huBall).mono fun k ⟨hkE, hkB⟩ ↦ by
        have hu0 : 0 ≤ u k 0 := by simpa using hCoordGeOne (toyFocus + u k) ⟨hkE, hkB⟩
        exact mul_nonneg (NNReal.coe_nonneg (c k)) hu0
    have hd0Lim : Filter.Tendsto (fun k ↦ (c k • u k : EuclideanSpace ℝ (Fin 2)) 0)
        Filter.atTop (𝓝 (d 0)) := by
      simpa [Function.comp_def] using ((continuous_coord (0 : Fin 2)).tendsto d).comp hcuLim
    have hd0Nonneg : 0 ≤ d 0 := ge_of_tendsto hd0Lim hcuNonneg
    rw [gradient_toyObj, inner_fin2]
    simp only [Matrix.cons_val_zero, toyFocus_zero, mul_one, Matrix.cons_val_one, zero_mul,
      add_zero]
    linarith
  · obtain ⟨hxΔMem, _, hxΔLt⟩ := toyBase_focus_pl_descent Δ hΔ
    exact ⟨⟨toyBase_subset_toyEnlargedSet hxΔMem.1, hxΔMem.2⟩, hxΔLt⟩
  · rw [isCriticalPoint_iff] at hCrit
    obtain ⟨_, Δ, hΔ, hPsiLe⟩ := hCrit
    let δ : ℝ := min Δ 1
    have hδ0 : 0 < δ := lt_min hΔ zero_lt_one
    obtain ⟨hxδMem, _, _⟩ := toyBase_focus_pl_descent δ ⟨hδ0, min_le_right Δ 1⟩
    let xδ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - δ, 0]
    have hxδΔ : xδ ∈ toyEnlargedSet ∩ plBall toyPLNorm toyFocus Δ :=
      ⟨toyBase_subset_toyEnlargedSet hxδMem.1,
        plBall_mono toyPLNorm toyFocus (min_le_left Δ 1) hxδMem.2⟩
    have hComp := isCompact_toyEnlargedSet.inter_right (isClosed_plBall toyPLNorm toyFocus Δ)
    have hLe := le_psiMeas_of_mem toyPLNorm toyObj hComp hxδΔ
    have hInner : ⟪∇ toyObj toyFocus, toyFocus - xδ⟫_ℝ = 2 * δ := by
      rw [gradient_toyObj, inner_fin2]; simp [xδ]
    linarith

/-! ### Scenario 3: Reduced gap feasible set -/

/-- Ambient polyhedron $\{(u, z) \in \mathbb{R}^2 \mid 0 \le z \le 1,\; z \le u \le 1/2 + z\}$ for
the reduced-segment gap problem. -/
def toyGapPolySet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 / 2 + x 1}

/-- Definitional equality for `toyGapPolySet`. -/
lemma toyGapPolySet_def :
    toyGapPolySet = {x | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 / 2 + x 1} := by rfl

/-- Membership characterization for `toyGapPolySet`. -/
@[simp, grind =]
lemma mem_toyGapPolySet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toyGapPolySet ↔ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 / 2 + x 1 := by
  rw [toyGapPolySet_def]; rfl

/-- Convex polyhedrality of `toyGapPolySet`. -/
theorem isConvexPolyhedron_toyGapPolySet : TauCeti.IsConvexPolyhedron toyGapPolySet := by
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![-coordAffine 1, coordAffine 1 - affineConst 1, coordAffine 1 - coordAffine 0,
      coordAffine 0 - coordAffine 1 - affineConst (1 / 2)]
  have hEq : toyGapPolySet = {x | ∀ k : Fin 4, g k x ≤ 0} := by
    ext x
    simp only [mem_toyGapPolySet_iff, Set.mem_ofPred, Fin.forall_fin_succ, Fin.isValue,
      IsEmpty.forall_iff, and_true, g, ContinuousAffineMap.neg_apply,
      ContinuousAffineMap.sub_apply, affineConst_apply, coordAffine_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Reduced-segment mixed-integer problem minimizing $u^2$ subject to $z \le u \le 1/2 + z$ and
$z \in \{0, 1\}$. -/
@[expose]
def toyGapProblem : MixedIntegerNLP 2 1 where
  obj := toyObj
  constr := fun _ ↦ 0
  polySet := toyGapPolySet
  intVars := toyIntVars
  constrSet := Set.univ
  isConvexPolyhedron_polySet := isConvexPolyhedron_toyGapPolySet
  mixedIntSet_nonempty := ⟨0, by simp, mem_mixedIntPoints_iff.mpr fun i hi ↦ by
    rw [mem_toyIntVars_iff.mp hi]; exact ⟨0, by simp⟩⟩
  constrSet_nonempty := Set.univ_nonempty
  isClosed_constrSet := isClosed_univ
  convex_constrSet := convex_univ

/-- Two-segment decomposition of `toyGapProblem.mixedIntSet` into $[0, 1/2] \times \{0\}$ and
$[1, 3/2] \times \{1\}$. -/
theorem mem_toyGap_mixedIntSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toyGapProblem.mixedIntSet ↔
      (x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 / 2) ∨ (x 1 = 1 ∧ 1 ≤ x 0 ∧ x 0 ≤ 3 / 2) := by
  rw [MixedIntegerNLP.mem_mixedIntSet_iff]
  change x ∈ toyGapPolySet ∧ x.ofLp ∈ mixedIntPoints toyIntVars ↔ _
  rw [mem_toyGapPolySet_iff, toyIntVars_def]
  refine ⟨fun ⟨⟨hz0, hz1, huz, hzu⟩, hInt⟩ ↦ ?_, ?_⟩
  · rcases int01_of_bounds hz0 hz1 hInt with hx1 | hx1
    · exact Or.inl ⟨hx1, by linarith, by linarith⟩
    · exact Or.inr ⟨hx1, by linarith, by linarith⟩
  · rintro (⟨hx1, hx0, hx01⟩ | ⟨hx1, hx10, hx02⟩)
    · refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, mem_mixedIntPoints_iff.mpr ?_⟩
      intro i hi; rw [Set.mem_singleton_iff.mp hi]; exact ⟨0, by simp [hx1]⟩
    · refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, mem_mixedIntPoints_iff.mpr ?_⟩
      intro i hi; rw [Set.mem_singleton_iff.mp hi]; exact ⟨1, by simp [hx1]⟩

/-- `toyGapProblem` satisfies all standing MINLP assumptions. -/
theorem toyGapProblem_isStandardMINLP : toyGapProblem.IsStandardMINLP := by
  rw [MixedIntegerNLP.isStandardMINLP_iff, MixedIntegerNLP.isWellPosed_iff,
    MixedIntegerNLP.isSmooth_iff, MixedIntegerNLP.isIntegerBounded_iff]
  refine ⟨⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩, ⟨contDiff_toyObj, contDiff_const⟩, fun i hi ↦ ?_⟩
  · rw [toyGapProblem.mem_feasibleSet_iff, toyGapProblem.isFeasible_iff,
      mem_toyGap_mixedIntSet_iff]
    exact ⟨Or.inl (by simp), Set.mem_univ _⟩
  · rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x 0)
  · rw [show toyGapProblem.intVars = toyIntVars from rfl, mem_toyIntVars_iff] at hi; subst hi
    refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> rintro a ⟨x, hx, hxa⟩ <;>
      rcases mem_toyGap_mixedIntSet_iff.mp hx with ⟨hx1, _, _⟩ | ⟨hx1, _, _⟩
    · exact_mod_cast (by linarith : (0 : ℝ) ≤ (a : ℝ))
    · exact_mod_cast (by linarith : (0 : ℝ) ≤ (a : ℝ))
    · exact_mod_cast (by linarith : (a : ℝ) ≤ (1 : ℝ))
    · exact_mod_cast (by linarith : (a : ℝ) ≤ (1 : ℝ))

/-- Inclusion of `toyGapProblem.mixedIntSet` in `toyBaseProblem.mixedIntSet`. -/
theorem toyGap_subset_toyBase : toyGapProblem.mixedIntSet ⊆ toyBaseProblem.mixedIntSet := by
  intro x hx
  rcases mem_toyGap_mixedIntSet_iff.mp hx with ⟨hx1, hx0, hx0h⟩ | ⟨hx1, hx10, hx0t⟩
  · exact mem_toyBase_mixedIntSet_iff.mpr (Or.inl ⟨hx1, hx0, by linarith⟩)
  · exact mem_toyBase_mixedIntSet_iff.mpr (Or.inr ⟨hx1, hx10, by linarith⟩)

/-- At `toyFocus = (1, 1)`, $-\nabla f(\bar{x})$ belongs to the limiting normal cone of
`toyGapProblem.mixedIntSet`, witnessing M-stationarity
$0 \in \nabla f(\bar{x}) + \mathcal{N}^{\mathrm{lim}}_{\mathcal{X}}(\bar{x})$. -/
theorem toyGap_focus_mStationary :
    -∇ toyObj toyFocus ∈
        VariationalAnalysis.innerLimitingNormalCone toyGapProblem.mixedIntSet toyFocus ∧
      -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ toyObj toyFocus) ∈
        VariationalAnalysis.limitingNormalCone toyGapProblem.mixedIntSet toyFocus :=
  toyFocus_mem_limitingNormalCone_of_mem
    (mem_toyGap_mixedIntSet_iff.mpr (Or.inr (by simp; norm_num)))
    fun _ hw ↦ mem_toyEnlargedSet_iff.mp
      (toyBase_subset_toyEnlargedSet (toyGap_subset_toyBase hw))

/-- For `toyGapProblem`, the criticality measure at `toyFocus = (1, 1)` vanishes identically for
every radius $\Delta \in (0, 1/2)$, and `toyFocus` is both critical and a local minimizer. -/
theorem toyGap_focus_psiMeas_eq_zero_and_critical :
    (∀ Δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      psiMeas toyPLNorm toyObj toyGapProblem.mixedIntSet toyFocus Δ = 0) ∧
      IsCriticalPoint toyPLNorm toyObj toyGapProblem.mixedIntSet toyFocus ∧
      toyGapProblem.IsLocalMinimizer toyPLNorm toyFocus := by
  have hFocusMem : toyFocus ∈ toyGapProblem.mixedIntSet := by
    rw [mem_toyGap_mixedIntSet_iff]; right; simp; norm_num
  have hLower0 : ∀ Δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ w ∈ toyGapProblem.mixedIntSet ∩ plBall toyPLNorm toyFocus Δ, 1 ≤ w 0 := by
    rintro Δ ⟨_, hΔHalf⟩ w ⟨hwX, hwBall⟩
    rw [mem_plBall_iff, toyPLNorm_apply] at hwBall
    have hwDiff : |w 0 - 1| < 1 / 2 := by simpa using hwBall.trans_lt hΔHalf
    rcases mem_toyGap_mixedIntSet_iff.mp hwX with ⟨_, _, hwLeHalf⟩ | ⟨_, hw10, _⟩
    · linarith [(abs_lt.mp hwDiff).1]
    · exact hw10
  have hPsiZero : ∀ Δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      psiMeas toyPLNorm toyObj toyGapProblem.mixedIntSet toyFocus Δ = 0 := by
    rintro Δ ⟨hΔ0, hΔHalf⟩
    have hComp := toyGapProblem.isCompact_mixedIntSet_inter_plBall
      toyGapProblem_isStandardMINLP.isIntegerBounded toyPLNorm toyFocus Δ
    rw [psiMeas_eq_zero_iff toyPLNorm toyObj hComp hFocusMem hΔ0.le]
    intro w hw
    have hw0 := hLower0 Δ ⟨hΔ0, hΔHalf⟩ w hw
    rw [gradient_toyObj, inner_fin2]
    simp only [Matrix.cons_val_zero, toyFocus_zero, mul_one, PiLp.sub_apply,
      Matrix.cons_val_one, zero_mul, add_zero]
    linarith
  refine ⟨hPsiZero, ?_, ?_⟩
  · rw [isCriticalPoint_iff]
    exact ⟨hFocusMem, 1 / 4, by norm_num, (hPsiZero (1 / 4) (by norm_num)).le⟩
  · refine (toyGapProblem.isLocalMinimizer_iff toyPLNorm).mpr
      ⟨toyGapProblem.isFeasible_iff.mpr ⟨hFocusMem, Set.mem_univ _⟩, 1 / 4, by norm_num,
        fun w hwBall hwFeas ↦ ?_⟩
    have hwX : w ∈ toyGapProblem.mixedIntSet := (toyGapProblem.isFeasible_iff.mp hwFeas).1
    have hw0 := hLower0 (1 / 4) (by norm_num) w ⟨hwX, hwBall⟩
    change toyObj toyFocus ≤ toyObj w
    simp only [toyObj_apply, toyFocus_zero]; nlinarith

/-! ### Penalized localization analysis and necessary AKKT optimality -/

namespace MixedIntegerNLP

/-- Penalized localization objective
$\pi_\rho(x) = f(x) + \|x - x^\star\|^2 + \rho \, \mathrm{dist}_{\mathcal{C}}^2(c(x))$
associated with a candidate local minimizer $x^\star$ and penalty parameter $\rho$. -/
noncomputable def penaltyObj {n m : ℕ} (P : MixedIntegerNLP n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x + ‖x - xStar‖ ^ 2 + ρ * Metric.infDist (P.constr x) P.constrSet ^ 2

/-- Unapplied functional definition of `penaltyObj`. -/
lemma penaltyObj_def {n m : ℕ} (P : MixedIntegerNLP n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    P.penaltyObj xStar ρ = fun x ↦
      P.obj x + ‖x - xStar‖ ^ 2 + ρ * Metric.infDist (P.constr x) P.constrSet ^ 2 := by rfl

/-- Pointwise evaluation of `penaltyObj`. -/
@[simp, grind =]
lemma penaltyObj_apply {n m : ℕ} (P : MixedIntegerNLP n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.penaltyObj xStar ρ x =
      P.obj x + ‖x - xStar‖ ^ 2 + ρ * Metric.infDist (P.constr x) P.constrSet ^ 2 := by
  rw [penaltyObj_def]

/-- `C¹` regularity of `penaltyObj` under `P.IsSmooth`. -/
theorem contDiff_penaltyObj {n m : ℕ} (P : MixedIntegerNLP n m) (hSmooth : P.IsSmooth)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    ContDiff ℝ 1 (P.penaltyObj xStar ρ) := by
  have hFn : P.penaltyObj xStar ρ = fun x ↦
      P.obj x + ‖x - xStar‖ ^ 2 + (2 * ρ) * P.feasibilityObj x := by
    ext x; simp only [penaltyObj_apply, feasibilityObj_apply]; ring
  rw [hFn]
  have hQuad : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - xStar‖ ^ 2) :=
    ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)
  exact (hSmooth.contDiff_obj.add hQuad).add
    (contDiff_const.mul (P.contDiff_feasibilityObj hSmooth))

/-- `HasGradientAt` formula for `penaltyObj`:
$\nabla \pi_\rho(x) = \nabla_x \mathcal{L}(x, 2\rho(c(x) - \mathrm{proj}_{\mathcal{C}}(c(x))))
+ 2(x - x^\star)$. -/
theorem hasGradientAt_penaltyObj {n m : ℕ} (P : MixedIntegerNLP n m) (hSmooth : P.IsSmooth)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let y := (2 * ρ) • (P.constr x - Optimization.metricProj P.constrSet (P.constr x))
    HasGradientAt (P.penaltyObj xStar ρ)
      (∇ (fun u ↦ P.lagrangian u y) x + (2 : ℝ) • (x - xStar)) x := by
  intro y
  rw [hasGradientAt_iff_hasFDerivAt]
  have hObj := hasGradientAt_iff_hasFDerivAt.mp (hSmooth.differentiable_obj x).hasGradientAt
  have hQuad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - xStar‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (x - xStar))) x := by
    have hNorm := ((hasFDerivAt_id x).sub_const xStar).norm_sq
    have hLin : ((2 : ℕ) • innerSL ℝ (x - xStar)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (x - xStar)) := by
      ext u; simp [nsmul_eq_mul, smul_eq_mul]
    exact hLin ▸ hNorm
  have hPen := ((Optimization.hasFDerivAt_infDist_sq P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet (P.constr x)).comp x
    (hSmooth.differentiable_constr x).hasFDerivAt).const_mul ρ
  have hSum := (hObj.fun_add hQuad).fun_add hPen
  have hFn : P.penaltyObj xStar ρ = fun w ↦
      (P.obj w + ‖w - xStar‖ ^ 2) + ρ * Metric.infDist (P.constr w) P.constrSet ^ 2 := by
    ext w; rw [penaltyObj_apply]
  rw [hFn]
  have hLinEq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ P.obj x) +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (x - xStar)) +
        ρ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
          ((2 : ℝ) • (P.constr x - Optimization.metricProj P.constrSet (P.constr x)))).comp
          (fderiv ℝ P.constr x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∇ (fun u ↦ P.lagrangian u y) x + (2 : ℝ) • (x - xStar)) := by
    rw [P.gradient_lagrangian_primal hSmooth x y]
    ext u
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, y]
    ring
  exact hLinEq ▸ hSum

/-- Gradient formula for `penaltyObj` in terms of the primal Lagrangian gradient. -/
theorem gradient_penaltyObj {n m : ℕ} (P : MixedIntegerNLP n m) (hSmooth : P.IsSmooth)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let y := (2 * ρ) • (P.constr x - Optimization.metricProj P.constrSet (P.constr x))
    ∇ (P.penaltyObj xStar ρ) x =
      ∇ (fun u ↦ P.lagrangian u y) x + (2 : ℝ) • (x - xStar) :=
  (P.hasGradientAt_penaltyObj hSmooth xStar ρ x).gradient

/-- Necessary AKKT optimality condition under continuous-fiber isolation: if $x^\star$ is a local
minimizer of a $C^1$ integer-bounded MINLP $P$ and is the unique point of `P.mixedIntSet` with its
continuous coordinates, then $x^\star$ is AKKT-critical. -/
theorem IsLocalMinimizer.isAKKTCritical_of_fiberIsolated {n m : ℕ} {P : MixedIntegerNLP n m}
    {N : PLNorm n P.intVars} {xStar : EuclideanSpace ℝ (Fin n)}
    (hSmooth : P.IsSmooth) (hInt : P.IsIntegerBounded) (hMin : P.IsLocalMinimizer N xStar)
    (hIso : ∀ w ∈ P.mixedIntSet, (∀ i ∉ P.intVars, w i = xStar i) → w = xStar) :
    P.IsAKKTCritical N xStar := by
  obtain ⟨hFeas, δ₁, hδ₁, hLocOpt⟩ := (P.isLocalMinimizer_iff N).mp hMin
  obtain ⟨hxStarX, hxStarC⟩ := P.isFeasible_iff.mp hFeas
  obtain ⟨r₀, hr₀, hIntCoords⟩ :=
    P.exists_plRadius_eq_intCoords_of_fiberIsolated hxStarX hInt N hIso
  let δ : ℝ := min δ₁ r₀
  have hδ : 0 < δ := lt_min hδ₁ hr₀
  let K : Set (EuclideanSpace ℝ (Fin n)) := P.mixedIntSet ∩ plBall N xStar δ
  have hxStarK : xStar ∈ K := ⟨hxStarX, self_mem_plBall N xStar hδ.le⟩
  have hKComp : IsCompact K := P.isCompact_mixedIntSet_inter_plBall hInt N xStar δ
  have hKInt : ∀ w ∈ K, ∀ i ∈ P.intVars, w i = xStar i := fun w hw ↦
    hIntCoords w ⟨hw.1, plBall_mono N xStar (min_le_right δ₁ r₀) hw.2⟩
  have hKConv : Convex ℝ K := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨P.mem_mixedIntSet_iff.mpr ⟨P.convex_polySet (P.mem_mixedIntSet_iff.mp hw₁.1).1
      (P.mem_mixedIntSet_iff.mp hw₂.1).1 ha hb hab, mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_⟩,
      convex_plBall N xStar δ hw₁.2 hw₂.2 ha hb hab⟩
    obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp (P.mem_mixedIntSet_iff.mp hxStarX).2 i hi
    refine ⟨z, ?_⟩
    change (z : ℝ) = a * w₁ i + b * w₂ i
    rw [hKInt w₁ hw₁ i hi, hKInt w₂ hw₂ i hi, ← add_mul, hab, one_mul, hz]
  let ρ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hρPos : ∀ k, 0 < ρ k := fun k ↦ by positivity
  choose xSeq₀ hxSeq₀K hxSeq₀Min using fun k : ℕ ↦
    hKComp.exists_isMinOn ⟨xStar, hxStarK⟩
      (P.contDiff_penaltyObj hSmooth xStar (ρ k)).continuous.continuousOn
  have hInfDistStar : Metric.infDist (P.constr xStar) P.constrSet = 0 :=
    (P.isClosed_constrSet.mem_iff_infDist_zero P.constrSet_nonempty).mp hxStarC
  have hUpper : ∀ k, P.penaltyObj xStar (ρ k) (xSeq₀ k) ≤ P.obj xStar := fun k ↦
    (hxSeq₀Min k hxStarK).trans_eq (by simp [hInfDistStar])
  obtain ⟨xTilde, hxTildeK, φ, hφMono, hφLim⟩ := hKComp.tendsto_subseq hxSeq₀K
  obtain ⟨xMinObj, _, hxMinObj⟩ :=
    hKComp.exists_isMinOn ⟨xStar, hxStarK⟩ hSmooth.continuous_obj.continuousOn
  have hDistSqLim : Filter.Tendsto
      (fun j ↦ Metric.infDist (P.constr (xSeq₀ (φ j))) P.constrSet ^ 2)
      Filter.atTop (𝓝 0) := by
    have hBoundLim : Filter.Tendsto
        (fun j : ℕ ↦ (P.obj xStar - P.obj xMinObj) / ((φ j : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφMono.tendsto_atTop).const_mul
          (P.obj xStar - P.obj xMinObj)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBoundLim
      (fun _ ↦ sq_nonneg _) fun j ↦ ?_
    change Metric.infDist (P.constr (xSeq₀ (φ j))) P.constrSet ^ 2 ≤
      (P.obj xStar - P.obj xMinObj) / ρ (φ j)
    rw [le_div_iff₀ (hρPos (φ j)), mul_comm]
    have hUp := hUpper (φ j); rw [penaltyObj_apply] at hUp
    have hMinK : P.obj xMinObj ≤ P.obj (xSeq₀ (φ j)) := hxMinObj (hxSeq₀K (φ j))
    linarith [sq_nonneg ‖xSeq₀ (φ j) - xStar‖]
  have hDistSqCont : Filter.Tendsto
      (fun j ↦ Metric.infDist (P.constr (xSeq₀ (φ j))) P.constrSet ^ 2)
      Filter.atTop (𝓝 (Metric.infDist (P.constr xTilde) P.constrSet ^ 2)) :=
    (((Metric.continuous_infDist_pt P.constrSet).comp hSmooth.continuous_constr).pow 2).tendsto
      xTilde |>.comp hφLim
  have hxTildeC : P.constr xTilde ∈ P.constrSet :=
    (P.isClosed_constrSet.mem_iff_infDist_zero P.constrSet_nonempty).mpr
      (sq_eq_zero_iff.mp (tendsto_nhds_unique hDistSqCont hDistSqLim))
  have hObjStarLe : P.obj xStar ≤ P.obj xTilde :=
    hLocOpt xTilde (plBall_mono N xStar (min_le_left δ₁ r₀) hxTildeK.2)
      (P.isFeasible_iff.mpr ⟨hxTildeK.1, hxTildeC⟩)
  have hQuadLim : Filter.Tendsto
      (fun j ↦ P.obj (xSeq₀ (φ j)) + ‖xSeq₀ (φ j) - xStar‖ ^ 2) Filter.atTop
      (𝓝 (P.obj xTilde + ‖xTilde - xStar‖ ^ 2)) :=
    ((hSmooth.continuous_obj.add ((continuous_id.sub continuous_const).norm.pow 2)).tendsto
      xTilde).comp hφLim
  have hQuadLe : P.obj xTilde + ‖xTilde - xStar‖ ^ 2 ≤ P.obj xStar :=
    le_of_tendsto hQuadLim (Filter.Eventually.of_forall fun j ↦ by
      have hUp := hUpper (φ j); rw [penaltyObj_apply] at hUp
      linarith [mul_nonneg (hρPos (φ j)).le
        (sq_nonneg (Metric.infDist (P.constr (xSeq₀ (φ j))) P.constrSet))])
  have hxTildeEq : xTilde = xStar :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg ‖xTilde - xStar‖))))
  rw [hxTildeEq] at hφLim
  have hNLim : Filter.Tendsto (fun j ↦ N (xSeq₀ (φ j) - xStar)) Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_plNorm N).tendsto (xStar - xStar)).comp (hφLim.sub_const xStar)
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hNLim (δ / 2) (half_pos hδ)
  let φ' : ℕ → ℕ := fun j ↦ φ (j + J₀)
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ xSeq₀ (φ' j)
  let ΔSeq : ℕ → ℝ := fun _ ↦ δ / 2
  let zSeq : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun j ↦ Optimization.metricProj P.constrSet (P.constr (xSeq j))
  let ySeq : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun j ↦ (2 * ρ (φ' j)) • (P.constr (xSeq j) - zSeq j)
  have hxSeqLim : Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) :=
    (Filter.tendsto_add_atTop_iff_nat J₀).mpr hφLim
  have hxSeqNLe : ∀ j, N (xSeq j - xStar) ≤ δ / 2 := fun j ↦ by
    have hj := hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.apply_nonneg _)] at hj; exact hj.le
  have hSubK : ∀ j, P.mixedIntSet ∩ plBall N (xSeq j) (δ / 2) ⊆ K := by
    rintro j w ⟨hwX, hwBall⟩
    refine ⟨hwX, mem_plBall_iff.mpr ?_⟩
    rw [show w - xStar = (w - xSeq j) + (xSeq j - xStar) by abel]
    linarith [N.map_add_le_add (w - xSeq j) (xSeq j - xStar), mem_plBall_iff.mp hwBall, hxSeqNLe j]
  have hPsiPenZero : ∀ j,
      psiMeas N (P.penaltyObj xStar (ρ (φ' j))) P.mixedIntSet (xSeq j) (δ / 2) = 0 := by
    intro j
    have hCompj := P.isCompact_mixedIntSet_inter_plBall hInt N (xSeq j) (δ / 2)
    rw [psiMeas_eq_zero_iff N _ hCompj (hxSeq₀K (φ' j)).1 (half_pos hδ).le]
    intro w hw
    let g : ℝ → ℝ := fun t ↦ P.penaltyObj xStar (ρ (φ' j)) (xSeq j + t • (w - xSeq j))
    have hgDeriv : HasDerivAt g
        ⟪∇ (P.penaltyObj xStar (ρ (φ' j))) (xSeq j), w - xSeq j⟫_ℝ 0 := by
      let v : EuclideanSpace ℝ (Fin n) := w - xSeq j
      let φPen := P.penaltyObj xStar (ρ (φ' j))
      have hDiff : DifferentiableAt ℝ φPen (xSeq j) :=
        ((P.contDiff_penaltyObj hSmooth xStar (ρ (φ' j))).differentiable one_ne_zero) (xSeq j)
      have hLine : HasDerivAt (fun t : ℝ ↦ xSeq j + t • v) v 0 := by
        simpa using ((((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt (x := 0)).const_add
          (xSeq j)).hasDerivAt
      have hBase : xSeq j + (0 : ℝ) • v = xSeq j := by simp
      have hF0 : HasFDerivAt φPen (fderiv ℝ φPen (xSeq j)) (xSeq j + (0 : ℝ) • v) :=
        hBase.symm ▸ hDiff.hasFDerivAt
      have hComp : HasDerivAt g ((fderiv ℝ φPen (xSeq j)) v) 0 := by
        exact HasFDerivAt.comp_hasDerivAt 0 hF0 hLine
      have hVal : (fderiv ℝ φPen (xSeq j)) v = ⟪∇ φPen (xSeq j), v⟫_ℝ := by
        have hUniq := DFunLike.congr_fun
          (hDiff.hasGradientAt.hasFDerivAt.unique hDiff.hasFDerivAt) v
        rw [InnerProductSpace.toDual_apply_apply] at hUniq
        exact hUniq.symm
      exact hVal ▸ hComp
    have hgMin : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 0 ≤ g t := by
      rintro t ⟨ht0, ht1⟩
      have hMemK : xSeq j + t • (w - xSeq j) ∈ K := by
        rw [show xSeq j + t • (w - xSeq j) = (1 - t) • xSeq j + t • w by
          rw [sub_smul, one_smul, smul_sub]; abel]
        exact hKConv (hxSeq₀K (φ' j)) (hSubK j hw) (by linarith) ht0 (by ring)
      simpa [g] using hxSeq₀Min (φ' j) hMemK
    have hNonneg := deriv_nonneg_of_le_on_Icc hgDeriv hgMin
    rw [show xSeq j - w = -(w - xSeq j) by abel, inner_neg_right]
    linarith
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKComp.isBounded
  let D : ℝ := 2 * max R 0
  have hPsiLagrLim : Filter.Tendsto
      (fun j ↦ psiMeas N (fun u ↦ P.lagrangian u (ySeq j)) P.mixedIntSet (xSeq j) (ΔSeq j))
      Filter.atTop (𝓝 0) := by
    have hUpperLim : Filter.Tendsto (fun j ↦ 2 * ‖xSeq j - xStar‖ * D) Filter.atTop (𝓝 0) := by
      have hNormZero : Filter.Tendsto (fun j ↦ ‖xSeq j - xStar‖) Filter.atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (continuous_norm.tendsto (xStar - xStar)).comp (hxSeqLim.sub_const xStar)
      simpa using (hNormZero.const_mul 2).mul_const D
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpperLim
      (fun j ↦ psiMeas_nonneg N _
        (P.isCompact_mixedIntSet_inter_plBall hInt N (xSeq j) (δ / 2))
        (hxSeq₀K (φ' j)).1 (half_pos hδ).le)
      fun j ↦ ?_
    have hCompj := P.isCompact_mixedIntSet_inter_plBall hInt N (xSeq j) (δ / 2)
    have hBoundD : ∀ w ∈ P.mixedIntSet ∩ plBall N (xSeq j) (δ / 2), ‖xSeq j - w‖ ≤ D := by
      intro w hw
      have hxNorm : ‖xSeq j‖ ≤ max R 0 := (hR _ (hxSeq₀K (φ' j))).trans (le_max_left R 0)
      have hwNorm : ‖w‖ ≤ max R 0 := (hR _ (hSubK j hw)).trans (le_max_left R 0)
      calc
        ‖xSeq j - w‖ ≤ ‖xSeq j‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ D := by dsimp [D]; linarith
    have hPert := psiMeas_le_add_norm_gradient_sub N (fun u ↦ P.lagrangian u (ySeq j))
      (P.penaltyObj xStar (ρ (φ' j))) hCompj (hxSeq₀K (φ' j)).1 (half_pos hδ).le hBoundD
    rw [hPsiPenZero j, zero_add] at hPert
    have hGradSub : ∇ (fun u ↦ P.lagrangian u (ySeq j)) (xSeq j) -
        ∇ (P.penaltyObj xStar (ρ (φ' j))) (xSeq j) = -((2 : ℝ) • (xSeq j - xStar)) := by
      have hGradPen := P.gradient_penaltyObj hSmooth xStar (ρ (φ' j)) (xSeq j)
      dsimp only at hGradPen; rw [hGradPen]; abel
    rw [hGradSub, norm_neg, norm_smul, Real.norm_ofNat] at hPert
    exact hPert
  have hConstrResLim : Filter.Tendsto (fun j ↦ P.constr (xSeq j) - zSeq j) Filter.atTop (𝓝 0) := by
    have hConstrLim := (hSmooth.continuous_constr.tendsto xStar).comp hxSeqLim
    have hzLim : Filter.Tendsto zSeq Filter.atTop (𝓝 (P.constr xStar)) := by
      have hProj := ((Optimization.continuous_metricProj P.constrSet).tendsto
        (P.constr xStar)).comp hConstrLim
      simpa [zSeq, Function.comp_def, Optimization.metricProj_eq_self hxStarC] using hProj
    simpa [sub_self] using hConstrLim.sub hzLim
  refine (P.isAKKTCritical_iff N xStar).mpr ⟨hxStarX, xSeq, ySeq, zSeq, ΔSeq,
    fun j ↦ (hxSeq₀K (φ' j)).1,
    fun j ↦ Optimization.metricProj_mem P.constrSet_nonempty P.isClosed_constrSet
      P.convex_constrSet _,
    fun _ ↦ half_pos hδ, hxSeqLim, hPsiLagrLim, fun j ↦ ?_, hConstrResLim⟩
  exact Optimization.smul_sub_metricProj_mem_normalCone P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet (P.constr (xSeq j)) (by positivity)

/-- For purely continuous nonlinear programs (`P.intVars = ∅`), every local minimizer under $C^1$
smoothness is AKKT-critical. -/
theorem IsLocalMinimizer.isAKKTCritical_of_intVars_empty {n m : ℕ} {P : MixedIntegerNLP n m}
    {N : PLNorm n P.intVars} {xStar : EuclideanSpace ℝ (Fin n)}
    (hSmooth : P.IsSmooth) (hEmpty : P.intVars = ∅) (hMin : P.IsLocalMinimizer N xStar) :
    P.IsAKKTCritical N xStar := by
  have hInt : P.IsIntegerBounded := by rw [P.isIntegerBounded_iff]; simp [hEmpty]
  refine hMin.isAKKTCritical_of_fiberIsolated hSmooth hInt fun w _ hw ↦ ?_
  ext i; exact hw i (by simp [hEmpty])

/-! ### Unconditional continuous-slice AKKT optimality -/

/-- Convex polyhedrality of the affine subspace fixing coordinates in `I` to `xStar`. -/
theorem isConvexPolyhedron_fixedIntCoords {n : ℕ} (I : Set (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ I, x i = xStar i} := by
  classical
  let _ : Fintype {i : Fin n // i ∈ I} := Subtype.fintype (· ∈ I)
  let g : ({i : Fin n // i ∈ I} × Bool) → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun ⟨i, b⟩ ↦
    if b then affineConst (xStar i.1) - coordAffine i.1
    else coordAffine i.1 - affineConst (xStar i.1)
  have hEq : {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ I, x i = xStar i} =
      {x | ∀ idx, g idx x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred, Prod.forall, Subtype.forall, Bool.forall_bool, g,
      Bool.false_eq_true, ↓reduceIte, ContinuousAffineMap.sub_apply, affineConst_apply,
      coordAffine_apply]
    exact ⟨fun h i hi ↦ ⟨by linarith [h i hi], by linarith [h i hi]⟩,
      fun h i hi ↦ le_antisymm (by linarith [(h i hi).1]) (by linarith [(h i hi).2])⟩
  rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Continuous-slice problem obtained by fixing every integer-constrained coordinate $x_i$
($i \in \mathcal{I}$) to $x^\star_i$. -/
@[expose]
def fixedIntSlice {n m : ℕ} (P : MixedIntegerNLP n m) (xStar : EuclideanSpace ℝ (Fin n))
    (hx : xStar ∈ P.mixedIntSet) : MixedIntegerNLP n m where
  obj := P.obj
  constr := P.constr
  polySet := P.polySet ∩ {x | ∀ i ∈ P.intVars, x i = xStar i}
  intVars := P.intVars
  constrSet := P.constrSet
  isConvexPolyhedron_polySet :=
    P.isConvexPolyhedron_polySet.inter (isConvexPolyhedron_fixedIntCoords P.intVars xStar)
  mixedIntSet_nonempty := ⟨xStar, ⟨(P.mem_mixedIntSet_iff.mp hx).1, fun _ _ ↦ rfl⟩,
    (P.mem_mixedIntSet_iff.mp hx).2⟩
  constrSet_nonempty := P.constrSet_nonempty
  isClosed_constrSet := P.isClosed_constrSet
  convex_constrSet := P.convex_constrSet

/-- Membership characterization for `(P.fixedIntSlice xStar hx).mixedIntSet`. -/
theorem mem_fixedIntSlice_mixedIntSet_iff {n m : ℕ} (P : MixedIntegerNLP n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (hx : xStar ∈ P.mixedIntSet)
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ (P.fixedIntSlice xStar hx).mixedIntSet ↔
      w ∈ P.mixedIntSet ∧ ∀ i ∈ P.intVars, w i = xStar i := by
  rw [mem_mixedIntSet_iff, mem_mixedIntSet_iff]
  change (w ∈ P.polySet ∧ ∀ i ∈ P.intVars, w i = xStar i) ∧ w.ofLp ∈ mixedIntPoints P.intVars ↔ _
  refine ⟨fun ⟨⟨hwPoly, hwEq⟩, hwInt⟩ ↦ ⟨⟨hwPoly, hwInt⟩, hwEq⟩,
    fun ⟨⟨hwPoly, _⟩, hwEq⟩ ↦ ⟨⟨hwPoly, hwEq⟩, mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp (P.mem_mixedIntSet_iff.mp hx).2 i hi
  exact ⟨z, hz.trans (hwEq i hi).symm⟩

/-- Unconditional continuous-slice necessary AKKT theorem: for any local minimizer $x^\star$ of a
$C^1$ MINLP $P$ (without assuming fiber isolation or ambient integer boundedness), $x^\star$ is
AKKT-critical for the fixed-integer slice problem `P.fixedIntSlice xStar ...`. -/
theorem IsLocalMinimizer.isAKKTCritical_fixedIntSlice {n m : ℕ} {P : MixedIntegerNLP n m}
    {N : PLNorm n P.intVars} {xStar : EuclideanSpace ℝ (Fin n)}
    (hSmooth : P.IsSmooth) (hMin : P.IsLocalMinimizer N xStar) :
    (P.fixedIntSlice xStar (P.isFeasible_iff.mp hMin.isFeasible).1).IsAKKTCritical N xStar := by
  have hxStarX : xStar ∈ P.mixedIntSet := (P.isFeasible_iff.mp hMin.isFeasible).1
  let Q := P.fixedIntSlice xStar hxStarX
  have hQSmooth : Q.IsSmooth := Q.isSmooth_iff.mpr (P.isSmooth_iff.mp hSmooth)
  have hQInt : Q.IsIntegerBounded := by
    rw [Q.isIntegerBounded_iff]; intro i hi
    obtain ⟨z₀, hz₀⟩ := mem_mixedIntPoints_iff.mp (P.mem_mixedIntSet_iff.mp hxStarX).2 i hi
    refine ⟨⟨z₀, ?_⟩, ⟨z₀, ?_⟩⟩ <;> rintro a ⟨w, hw, hwa⟩ <;>
      have hwEq := ((P.mem_fixedIntSlice_mixedIntSet_iff xStar hxStarX).mp hw).2 i hi
    · exact_mod_cast (by linarith : (z₀ : ℝ) ≤ (a : ℝ))
    · exact_mod_cast (by linarith : (a : ℝ) ≤ (z₀ : ℝ))
  have hQMin : Q.IsLocalMinimizer N xStar := by
    obtain ⟨hFeas, Δ, hΔ, hOpt⟩ := (P.isLocalMinimizer_iff N).mp hMin
    obtain ⟨_, hxStarC⟩ := P.isFeasible_iff.mp hFeas
    refine (Q.isLocalMinimizer_iff N).mpr ⟨Q.isFeasible_iff.mpr
      ⟨(P.mem_fixedIntSlice_mixedIntSet_iff xStar hxStarX).mpr ⟨hxStarX, fun _ _ ↦ rfl⟩, hxStarC⟩,
      Δ, hΔ, fun w hwBall hwQFeas ↦ ?_⟩
    obtain ⟨hwQX, hwQC⟩ := Q.isFeasible_iff.mp hwQFeas
    exact hOpt w hwBall (P.isFeasible_iff.mpr
      ⟨((P.mem_fixedIntSlice_mixedIntSet_iff xStar hxStarX).mp hwQX).1, hwQC⟩)
  refine hQMin.isAKKTCritical_of_fiberIsolated hQSmooth hQInt fun w hwQ hwCont ↦ ?_
  have hwInt := ((P.mem_fixedIntSlice_mixedIntSet_iff xStar hxStarX).mp hwQ).2
  ext i
  by_cases hi : i ∈ P.intVars
  · exact hwInt i hi
  · exact hwCont i hi

end MixedIntegerNLP

/-! ### Genuine-carrier counterexample without continuous-fiber isolation -/

/-- Convex polyhedrality of the box $[-1, 1] \times [0, 1] \subseteq \mathbb{R}^2$. -/
theorem isConvexPolyhedron_counterexBox :
    TauCeti.IsConvexPolyhedron
      {x : EuclideanSpace ℝ (Fin 2) | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![-coordAffine 0 - affineConst 1, coordAffine 0 - affineConst 1, -coordAffine 1,
      coordAffine 1 - affineConst 1]
  have hEq : {x : EuclideanSpace ℝ (Fin 2) | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} =
      {x | ∀ k : Fin 4, g k x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, g,
      ContinuousAffineMap.neg_apply, ContinuousAffineMap.sub_apply, affineConst_apply,
      coordAffine_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Standard two-variable MINLP minimizing $-x_1$ over $[-1, 1] \times \{0, 1\}$ subject to
$x_1 - 1/3 \le 0$, whose global minimizer $0$ is not isolated in its continuous-coordinate fiber
within `mixedIntSet`. -/
@[expose]
noncomputable def counterexThm26 : MixedIntegerNLP 2 1 where
  obj := fun x ↦ -(x 1)
  constr := fun x ↦ WithLp.toLp 2 ![x 1 - 1 / 3]
  polySet := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  intVars := {1}
  constrSet := {v | v 0 ≤ 0}
  isConvexPolyhedron_polySet := isConvexPolyhedron_counterexBox
  mixedIntSet_nonempty := ⟨0, by simp, mem_mixedIntPoints_iff.mpr fun i hi ↦ by
    rw [Set.mem_singleton_iff.mp hi]; exact ⟨0, by simp⟩⟩
  constrSet_nonempty := ⟨0, by simp⟩
  isClosed_constrSet :=
    isClosed_le ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)) continuous_const
  convex_constrSet := fun v₁ hv₁ v₂ hv₂ a b ha hb _ ↦ by
    simp only [Set.mem_ofPred, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv₁ hv₂ ⊢
    nlinarith

private lemma counterexThm26_obj (x : EuclideanSpace ℝ (Fin 2)) :
    counterexThm26.obj x = -(x 1) := rfl

private lemma counterexThm26_constr (x : EuclideanSpace ℝ (Fin 2)) :
    counterexThm26.constr x = WithLp.toLp 2 ![x 1 - 1 / 3] := rfl

private lemma counterexThm26_constrSet :
    counterexThm26.constrSet = {v | v 0 ≤ 0} := rfl

private lemma mem_counterexThm26_mixedIntSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ counterexThm26.mixedIntSet ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ (x 1 = 0 ∨ x 1 = 1) := by
  rw [MixedIntegerNLP.mem_mixedIntSet_iff]
  change (-1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∧ x.ofLp ∈ mixedIntPoints {1} ↔ _
  refine ⟨fun ⟨⟨hx0L, hx0U, hx1L, hx1U⟩, hInt⟩ ↦
    ⟨hx0L, hx0U, int01_of_bounds hx1L hx1U hInt⟩, ?_⟩
  rintro ⟨hx0L, hx0U, hx1 | hx1⟩
  · refine ⟨⟨hx0L, hx0U, by linarith, by linarith⟩, mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hi]; exact ⟨0, by simp [hx1]⟩
  · refine ⟨⟨hx0L, hx0U, by linarith, by linarith⟩, mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hi]; exact ⟨1, by simp [hx1]⟩

private lemma counterexThm26_isFeasible_iff {x : EuclideanSpace ℝ (Fin 2)} :
    counterexThm26.IsFeasible x ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 := by
  rw [counterexThm26.isFeasible_iff, mem_counterexThm26_mixedIntSet_iff]
  change (_ ∧ (WithLp.toLp 2 ![x 1 - 1 / 3] : EuclideanSpace ℝ (Fin 1)) 0 ≤ 0) ↔ _
  simp only [Matrix.cons_val_zero]
  exact ⟨fun ⟨⟨hx0L, hx0U, hx1⟩, hC⟩ ↦ ⟨hx0L, hx0U, hx1.resolve_right (by linarith)⟩,
    fun ⟨hx0L, hx0U, hx1⟩ ↦ ⟨⟨hx0L, hx0U, Or.inl hx1⟩, by linarith⟩⟩

/-- Genuine-carrier counterexample showing that `counterexThm26` satisfies all standing MINLP
assumptions and has $0$ as a global and partial-localization local minimizer, yet $0$ is not
AKKT-critical over `counterexThm26.mixedIntSet`. -/
theorem thm_kktNecessaryCondition_counterexample :
    counterexThm26.IsStandardMINLP ∧
      counterexThm26.IsGlobalMinimizer 0 ∧
      counterexThm26.IsLocalMinimizer (plNormSup 2 {1}) 0 ∧
      ¬ counterexThm26.IsAKKTCritical (plNormSup 2 {1}) 0 := by
  have hStandard : counterexThm26.IsStandardMINLP := by
    rw [counterexThm26.isStandardMINLP_iff, counterexThm26.isWellPosed_iff,
      counterexThm26.isSmooth_iff, counterexThm26.isIntegerBounded_iff]
    refine ⟨⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩, ⟨?_, ?_⟩, fun i hi ↦ ?_⟩
    · rw [counterexThm26.mem_feasibleSet_iff, counterexThm26_isFeasible_iff]; simp
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨_, _, hx1⟩ := counterexThm26_isFeasible_iff.mp
        (counterexThm26.mem_feasibleSet_iff.mp hx)
      change (0 : ℝ) ≤ -(x 1); linarith
    · have hObjEq : counterexThm26.obj = fun x ↦ -(coordCLM (1 : Fin 2) x) := by
        ext x; rw [counterexThm26_obj, coordCLM_apply]
      rw [hObjEq]; exact (coordCLM (1 : Fin 2)).contDiff.neg
    · have hConstrEq : counterexThm26.constr =
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm ∘
            fun x : EuclideanSpace ℝ (Fin 2) ↦ fun _ : Fin 1 ↦ coordCLM (1 : Fin 2) x - 1 / 3 := by
        ext x i; rw [Fin.eq_zero i, counterexThm26_constr]; simp [coordCLM_apply]
      rw [hConstrEq]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun _ ↦ (coordCLM (1 : Fin 2)).contDiff.sub contDiff_const)
    · rw [show counterexThm26.intVars = {1} from rfl, Set.mem_singleton_iff] at hi; subst hi
      refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> rintro a ⟨x, hx, hxa⟩ <;>
        rcases (mem_counterexThm26_mixedIntSet_iff.mp hx).2.2 with hx1 | hx1
      · exact_mod_cast (by linarith : (0 : ℝ) ≤ (a : ℝ))
      · exact_mod_cast (by linarith : (0 : ℝ) ≤ (a : ℝ))
      · exact_mod_cast (by linarith : (a : ℝ) ≤ (1 : ℝ))
      · exact_mod_cast (by linarith : (a : ℝ) ≤ (1 : ℝ))
  have hGlobal : counterexThm26.IsGlobalMinimizer 0 := by
    rw [counterexThm26.isGlobalMinimizer_iff]
    refine ⟨counterexThm26_isFeasible_iff.mpr (by simp), fun x hx ↦ ?_⟩
    obtain ⟨_, _, hx1⟩ := counterexThm26_isFeasible_iff.mp hx
    change -(0 : ℝ) ≤ -(x 1); linarith
  refine ⟨hStandard, hGlobal, hGlobal.isLocalMinimizer (plNormSup 2 {1}), fun hAKKT ↦ ?_⟩
  obtain ⟨_, xSeq, ySeq, zSeq, ΔSeq, _, _, hΔ, hxLim, hPsiLim, hy, hResLim⟩ :=
    (counterexThm26.isAKKTCritical_iff (plNormSup 2 {1}) 0).mp hAKKT
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hxLim (1 / 6) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hResLim (1 / 12) (by norm_num)
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hPsiLim (1 / 2) (by norm_num)
  let k : ℕ := max (max K₁ K₂) K₃
  have hk₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans (le_max_left _ K₃)
  have hk₂ : K₂ ≤ k := (le_max_right K₁ K₂).trans (le_max_left _ K₃)
  have hk₃ : K₃ ≤ k := le_max_right _ K₃
  have hxNorm : ‖xSeq k‖ < 1 / 6 := by simpa [dist_eq_norm] using hK₁ k hk₁
  have hx0Abs : |xSeq k 0| < 1 / 6 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (xSeq k) 0).trans_lt hxNorm
  have hx1Abs : |xSeq k 1| < 1 / 6 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (xSeq k) 1).trans_lt hxNorm
  have hResCoord : |(xSeq k 1 - 1 / 3) - zSeq k 0| < 1 / 12 := by
    have hNormRes : ‖counterexThm26.constr (xSeq k) - zSeq k‖ < 1 / 12 := by
      simpa [dist_eq_norm] using hK₂ k hk₂
    have hLe := PiLp.norm_apply_le (counterexThm26.constr (xSeq k) - zSeq k) 0
    rw [PiLp.sub_apply, counterexThm26_constr, Real.norm_eq_abs] at hLe
    simpa using hLe.trans_lt hNormRes
  have hzNeg : zSeq k 0 < -1 / 12 := by
    linarith [(abs_lt.mp hx1Abs).2, (abs_lt.mp hResCoord).1]
  have hyZero : ySeq k = 0 := by
    have hNC := (Optimization.mem_normalCone_iff.mp (hy k)).2
    have hLe1 : ⟪ySeq k, (0 : EuclideanSpace ℝ (Fin 1)) - zSeq k⟫_ℝ ≤ 0 :=
      hNC 0 (by rw [counterexThm26_constrSet]; simp)
    have hTwoMem : (2 : ℝ) • zSeq k ∈ counterexThm26.constrSet := by
      rw [counterexThm26_constrSet]
      simp only [Set.mem_ofPred, PiLp.smul_apply, smul_eq_mul]; linarith
    have hLe2 : ⟪ySeq k, (2 : ℝ) • zSeq k - zSeq k⟫_ℝ ≤ 0 := hNC _ hTwoMem
    rw [PiLp.inner_apply, Fin.sum_univ_one] at hLe1 hLe2
    simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, RCLike.conj_to_real] at hLe1 hLe2
    ext i; rw [Fin.eq_zero i, PiLp.zero_apply]; nlinarith
  have hLagrEq : (fun u ↦ counterexThm26.lagrangian u (ySeq k)) = fun u ↦ -(u 1) := by
    ext u; simp [MixedIntegerNLP.lagrangian_apply, hyZero, counterexThm26_obj]
  have hGradEq : ∇ (fun u : EuclideanSpace ℝ (Fin 2) ↦ -(u 1)) (xSeq k) = -basisVec 1 := by
    have hNeg : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ -(u 1)) (-basisVec 1) (xSeq k) :=
      by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_coord 1 (xSeq k))).fun_neg
    exact hNeg.gradient
  let wk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![xSeq k 0, 1]
  have hwkMem : wk ∈ counterexThm26.mixedIntSet ∩
      plBall (plNormSup 2 {1}) (xSeq k) (ΔSeq k) := by
    refine ⟨mem_counterexThm26_mixedIntSet_iff.mpr ⟨?_, ?_, Or.inr (by simp [wk])⟩, ?_⟩
    · simp only [wk, Matrix.cons_val_zero]; linarith [(abs_lt.mp hx0Abs).1]
    · simp only [wk, Matrix.cons_val_zero]; linarith [(abs_lt.mp hx0Abs).2]
    · rw [mem_plBall_iff, plNormSup_eq_abs_of_unique (i₀ := 0) (fun i ↦ by fin_cases i <;> simp)]
      have hSub0 : (wk - xSeq k) 0 = 0 := by simp [wk]
      rw [hSub0, abs_zero]; exact (hΔ k).le
  have hComp := counterexThm26.isCompact_mixedIntSet_inter_plBall hStandard.isIntegerBounded
    (plNormSup 2 {1}) (xSeq k) (ΔSeq k)
  have hPsiGe := le_psiMeas_of_mem (plNormSup 2 {1})
    (fun u ↦ counterexThm26.lagrangian u (ySeq k)) hComp hwkMem
  rw [hLagrEq, hGradEq, inner_neg_left, inner_basisVec] at hPsiGe
  have hInnerVal : -(xSeq k - wk) 1 = 1 - xSeq k 1 := by simp [wk]
  rw [hInnerVal] at hPsiGe
  have hPsiLt : psiMeas (plNormSup 2 {1}) (fun u ↦ counterexThm26.lagrangian u (ySeq k))
      counterexThm26.mixedIntSet (xSeq k) (ΔSeq k) < 1 / 2 := by
    have hDist := hK₃ k hk₃
    rw [Real.dist_eq, sub_zero] at hDist
    exact (abs_lt.mp hDist).2
  rw [hLagrEq] at hPsiLt
  linarith [(abs_lt.mp hx1Abs).2]

end Papers.arxiv_2406_12436
