module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedram Emami, Brendan Pass, "On the
   existence of Monge solutions to multi-marginal optimal transport with quadratic cost and
   uniform discrete marginals", arXiv:2401.12417, https://arxiv.org/abs/2401.12417. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12417.Defs

/-!
# Counterexample to Monge Solutions and Barycentric Convexity for $m$-Empirical Marginals

This module formalizes, under standard Lean axioms, the explicit counterexample for
$(N, d, m) = (3, 2, 3)$ and its extension to all $N \ge 3$, $d \ge 2$, and $m \ge 3$:

1. **The $(3, 2, 3)$ counterexample marginals and optimal coupling**: the explicit $3$-point
   configurations `counterexamplePoints` in $\mathbb{R}^2$, their strict $3$-empirical marginals
   `counterexampleMarginals`, and the $6$-atom non-Monge multi-coupling `counterexamplePlan` with
   exact pairwise squared distance cost `102041290439 / 750000000` (halved cost
   `102041290439 / 1500000000`, approximately `68.0275`).
2. **Global optimality via Kantorovich duality**: exact rational dual potentials certifying
   `isOptimalMultiCoupling_quadraticMultiCost_counterexamplePlan` and
   `isOptimalMultiCoupling_halfQuadraticMultiCost_counterexamplePlan`.
3. **Minimal Monge cost and failure of the Monge ansatz**: the optimal permutation plan
   `minimalMongePlan` with exact pairwise squared distance cost `13612991851 / 100000000` (halved
   cost `13612991851 / 200000000`, approximately `68.0650`), exhaustive optimality over all
   $(3!)^2 = 36$ Monge plans (`minimalMongeCost_le_of_isMongeMultiCoupling`), non-existence of a
   Monge solution (`not_hasMongeSolution_counterexampleMarginals`), non-existence of a $3$-empirical
   Wasserstein barycenter (`not_exists_empirical_isWassersteinBarycenter_counterexampleMarginals`),
   and failure of barycentric convexity for $E_3$ in $\mathbb{R}^2$
   (`not_isBarycentricallyConvex_empiricalMeasures_three_two`).
4. **Extension to all $N \ge 3$, $d \ge 2$, and $m \ge 3$**: embedding and padding the $(3, 2, 3)$
   configuration to show `not_hasMongeSolution_of_three_le`,
   `not_isBarycentricallyConvex_empiricalMeasures`, and
   `not_isBarycentricallyConvex_strictEmpiricalMeasures`.

## Main declarations

- `Papers.arxiv_2401_12417.counterexamplePoints`,
  `Papers.arxiv_2401_12417.counterexampleMarginals`,
  `Papers.arxiv_2401_12417.counterexamplePlan`,
  `Papers.arxiv_2401_12417.isMultiCoupling_counterexamplePlan`.
- `Papers.arxiv_2401_12417.integral_quadraticMultiCost_counterexamplePlan`,
  `Papers.arxiv_2401_12417.integral_halfQuadraticMultiCost_counterexamplePlan`,
  `Papers.arxiv_2401_12417.isOptimalMultiCoupling_quadraticMultiCost_counterexamplePlan`,
  `Papers.arxiv_2401_12417.isOptimalMultiCoupling_halfQuadraticMultiCost_counterexamplePlan`.
- `Papers.arxiv_2401_12417.minimalMongePlan`,
  `Papers.arxiv_2401_12417.isMongeMultiCoupling_minimalMongePlan`,
  `Papers.arxiv_2401_12417.integral_quadraticMultiCost_minimalMongePlan`,
  `Papers.arxiv_2401_12417.minimalMongeCost_le_of_isMongeMultiCoupling`,
  `Papers.arxiv_2401_12417.not_hasMongeSolution_counterexampleMarginals`,
  `Papers.arxiv_2401_12417.not_exists_empirical_isWassersteinBarycenter_counterexampleMarginals`,
  `Papers.arxiv_2401_12417.not_isBarycentricallyConvex_empiricalMeasures_three_two`.
- `Papers.arxiv_2401_12417.not_hasMongeSolution_of_three_le`,
  `Papers.arxiv_2401_12417.not_isBarycentricallyConvex_empiricalMeasures`,
  `Papers.arxiv_2401_12417.not_isBarycentricallyConvex_strictEmpiricalMeasures`.

## Source correspondence

- Section 2 (`ex: counterexample`, `eqn: marginals for counterexample`,
  `Wasserstein_Barycenter.tex`, lines 198–235):
  `counterexamplePoints`, `counterexampleMarginals`, `counterexamplePlan`,
  `isOptimalMultiCoupling_quadraticMultiCost_counterexamplePlan`, `minimalMongePlan`,
  `minimalMongeCost_le_of_isMongeMultiCoupling`, `not_hasMongeSolution_counterexampleMarginals`,
  and `not_exists_empirical_isWassersteinBarycenter_counterexampleMarginals`.
- Abstract and Section 1 (lines 100–103, 186–192):
  `not_isBarycentricallyConvex_empiricalMeasures_three_two`, `not_hasMongeSolution_of_three_le`,
  `not_isBarycentricallyConvex_empiricalMeasures`, and
  `not_isBarycentricallyConvex_strictEmpiricalMeasures`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_12417

/-! ### 1. The $(N = 3, d = 2, m = 3)$ Counterexample Marginals and Plan -/

/-- The three $3$-point configurations in $\mathbb{R}^2$ forming the support points of the
counterexample marginals $\mu_1, \mu_2, \mu_3$. -/
def counterexamplePoints : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![![WithLp.toLp 2 ![0.4417, -4.7665], WithLp.toLp 2 ![-0.27748, 1.0397],
      WithLp.toLp 2 ![1.4826, 4.7896]],
    ![WithLp.toLp 2 ![-2.1054, -3.9784], WithLp.toLp 2 ![3.5763, -1.8988],
      WithLp.toLp 2 ![3.328, -1.558]],
    ![WithLp.toLp 2 ![-3.6728, 0.23451], WithLp.toLp 2 ![1.6988, -2.2917],
      WithLp.toLp 2 ![-1.1644, -2.386]]]

/-- Definitional unfolding of `counterexamplePoints`. -/
theorem counterexamplePoints_def :
    counterexamplePoints =
      ![![WithLp.toLp 2 ![0.4417, -4.7665], WithLp.toLp 2 ![-0.27748, 1.0397],
          WithLp.toLp 2 ![1.4826, 4.7896]],
        ![WithLp.toLp 2 ![-2.1054, -3.9784], WithLp.toLp 2 ![3.5763, -1.8988],
          WithLp.toLp 2 ![3.328, -1.558]],
        ![WithLp.toLp 2 ![-3.6728, 0.23451], WithLp.toLp 2 ![1.6988, -2.2917],
          WithLp.toLp 2 ![-1.1644, -2.386]]] := by rfl

private lemma counterexamplePoints_injective_coord0 (i r s : Fin 3)
    (h : counterexamplePoints i r 0 = counterexamplePoints i s 0) : r = s := by
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    first | rfl | (exfalso; norm_num [counterexamplePoints] at h)

/-- For each marginal `i : Fin 3`, the three support points `counterexamplePoints i` are
pairwise distinct. -/
theorem counterexamplePoints_injective (i : Fin 3) :
    Function.Injective (counterexamplePoints i) := by
  intro r s hrs
  exact counterexamplePoints_injective_coord0 i r s
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hrs)

private lemma counterexamplePoints_coord0_abs_le (i r : Fin 3) :
    |counterexamplePoints i r 0| ≤ 5 := by
  fin_cases i <;> fin_cases r <;> norm_num [counterexamplePoints]

private lemma counterexamplePoints_norm_sq_le (i r : Fin 3) :
    ‖counterexamplePoints i r‖ ^ 2 ≤ 36 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  fin_cases i <;> fin_cases r <;> norm_num [counterexamplePoints]

/-- The three $3$-empirical marginals $\mu_1, \mu_2, \mu_3$ in $\mathbb{R}^2$ of the
counterexample. -/
def counterexampleMarginals : Fin 3 → Measure (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ empiricalMeasure (counterexamplePoints i)

/-- Definitional unfolding of `counterexampleMarginals`. -/
theorem counterexampleMarginals_def :
    counterexampleMarginals = fun i ↦ empiricalMeasure (counterexamplePoints i) := by rfl

/-- Pointwise evaluation of `counterexampleMarginals`. -/
@[simp, grind =]
theorem counterexampleMarginals_apply (i : Fin 3) :
    counterexampleMarginals i = empiricalMeasure (counterexamplePoints i) := by rfl

/-- Each marginal `counterexampleMarginals i` is a strict $3$-empirical measure in $\mathbb{R}^2$.
-/
theorem counterexampleMarginals_mem_strictEmpiricalMeasures (i : Fin 3) :
    counterexampleMarginals i ∈ strictEmpiricalMeasures 3 2 := by
  rw [mem_strictEmpiricalMeasures_iff]
  exact ⟨counterexamplePoints i, counterexamplePoints_injective i, rfl⟩

/-- Each marginal `counterexampleMarginals i` belongs to `empiricalMeasures 3 2`. -/
theorem counterexampleMarginals_mem_empiricalMeasures (i : Fin 3) :
    counterexampleMarginals i ∈ empiricalMeasures 3 2 :=
  strictEmpiricalMeasures_subset_empiricalMeasures 3 2
    (counterexampleMarginals_mem_strictEmpiricalMeasures i)

private def counterexampleAtom (a b c : Fin 3) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ counterexamplePoints i (![a, b, c] i)

/-- The $6$-atom non-Monge multi-coupling
$\gamma = \frac{1}{6}[\delta_{x^{113}} + \delta_{x^{122}} + \delta_{x^{211}} + \delta_{x^{223}} +
\delta_{x^{331}} + \delta_{x^{332}}]$ of `counterexampleMarginals`. -/
def counterexamplePlan : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
  (6 : ℝ≥0∞)⁻¹ •
    (Measure.dirac (fun i ↦ counterexamplePoints i (![0, 0, 2] i)) +
     Measure.dirac (fun i ↦ counterexamplePoints i (![0, 1, 1] i)) +
     Measure.dirac (fun i ↦ counterexamplePoints i (![1, 0, 0] i)) +
     Measure.dirac (fun i ↦ counterexamplePoints i (![1, 1, 2] i)) +
     Measure.dirac (fun i ↦ counterexamplePoints i (![2, 2, 0] i)) +
     Measure.dirac (fun i ↦ counterexamplePoints i (![2, 2, 1] i)))

/-- Definitional unfolding of `counterexamplePlan`. -/
theorem counterexamplePlan_def :
    counterexamplePlan =
      (6 : ℝ≥0∞)⁻¹ •
        (Measure.dirac (fun i ↦ counterexamplePoints i (![0, 0, 2] i)) +
         Measure.dirac (fun i ↦ counterexamplePoints i (![0, 1, 1] i)) +
         Measure.dirac (fun i ↦ counterexamplePoints i (![1, 0, 0] i)) +
         Measure.dirac (fun i ↦ counterexamplePoints i (![1, 1, 2] i)) +
         Measure.dirac (fun i ↦ counterexamplePoints i (![2, 2, 0] i)) +
         Measure.dirac (fun i ↦ counterexamplePoints i (![2, 2, 1] i))) := by rfl

private lemma six_inv_two_smul_dirac_sum {α : Type*} [MeasurableSpace α]
    (d₀ d₁ d₂ : Measure α) :
    (6 : ℝ≥0∞)⁻¹ • ((d₀ + d₀) + (d₁ + d₁) + (d₂ + d₂)) =
      (3 : ℝ≥0∞)⁻¹ • (d₀ + d₁ + d₂) := by
  have h6 : ((6 : ℝ≥0∞)⁻¹) * 2 = (3 : ℝ≥0∞)⁻¹ := by
    rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num)), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      mul_one]
  rw [← two_smul ℝ≥0∞ d₀, ← two_smul ℝ≥0∞ d₁, ← two_smul ℝ≥0∞ d₂,
    ← smul_add, ← smul_add, smul_smul, h6]

/-- `counterexamplePlan` is a multi-marginal coupling of `counterexampleMarginals`. -/
theorem isMultiCoupling_counterexamplePlan :
    TauCeti.Measure.IsMultiCoupling counterexamplePlan counterexampleMarginals := by
  refine ⟨fun i ↦ ?_⟩
  have h6 : ((6 : ℝ≥0∞)⁻¹) * 2 = (3 : ℝ≥0∞)⁻¹ := by
    rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num)), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      mul_one]
  have heval := measurable_pi_apply (X := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) i
  rw [counterexamplePlan_def]
  simp only [Measure.map_smul, heval.aemeasurable]
  repeat rw [Measure.map_add _ _ heval]
  simp only [Measure.map_dirac, counterexampleMarginals_apply,
    empiricalMeasure_eq_sum_dirac, Fin.sum_univ_three]
  ext s hs
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ hs, smul_eq_mul, Nat.cast_ofNat]
  rw [← h6]
  fin_cases i <;> (dsimp; ring)

private lemma counterexamplePlan_eq_atoms :
    counterexamplePlan =
      (6 : ℝ≥0∞)⁻¹ •
        (Measure.dirac (counterexampleAtom 0 0 2) +
         Measure.dirac (counterexampleAtom 0 1 1) +
         Measure.dirac (counterexampleAtom 1 0 0) +
         Measure.dirac (counterexampleAtom 1 1 2) +
         Measure.dirac (counterexampleAtom 2 2 0) +
         Measure.dirac (counterexampleAtom 2 2 1)) := rfl

private lemma integral_counterexamplePlan (f : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → ℝ) :
    ∫ z, f z ∂counterexamplePlan =
      (6 : ℝ)⁻¹ *
        (f (counterexampleAtom 0 0 2) + f (counterexampleAtom 0 1 1) +
         f (counterexampleAtom 1 0 0) + f (counterexampleAtom 1 1 2) +
         f (counterexampleAtom 2 2 0) + f (counterexampleAtom 2 2 1)) := by
  have hint : ∀ z, Integrable f (Measure.dirac z) := fun _ ↦ integrable_dirac (by simp)
  let z₁ := counterexampleAtom 0 0 2
  let z₂ := counterexampleAtom 0 1 1
  let z₃ := counterexampleAtom 1 0 0
  let z₄ := counterexampleAtom 1 1 2
  let z₅ := counterexampleAtom 2 2 0
  let z₆ := counterexampleAtom 2 2 1
  have h12 := (hint z₁).add_measure (hint z₂)
  have h123 := h12.add_measure (hint z₃)
  have h1234 := h123.add_measure (hint z₄)
  have h12345 := h1234.add_measure (hint z₅)
  rw [counterexamplePlan_eq_atoms, integral_smul_measure,
    integral_add_measure h12345 (hint z₆),
    integral_add_measure h1234 (hint z₅),
    integral_add_measure h123 (hint z₄),
    integral_add_measure h12 (hint z₃),
    integral_add_measure (hint z₁) (hint z₂)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  rfl

/-! ### 2. Exact Costs and Kantorovich Duality Optimality -/

private lemma euclidean2_norm_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma quadraticMultiCost_fin3 (z : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    quadraticMultiCost z = 2 * (‖z 0 - z 1‖ ^ 2 + ‖z 0 - z 2‖ ^ 2 + ‖z 1 - z 2‖ ^ 2) := by
  rw [quadraticMultiCost_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, zero_add]
  rw [norm_sub_rev (z 1) (z 0), norm_sub_rev (z 2) (z 0), norm_sub_rev (z 2) (z 1)]; ring

private def tripleCostVal (a b c : Fin 3) : ℝ :=
  quadraticMultiCost (counterexampleAtom a b c)

private lemma tripleCostVal_formula (a b c : Fin 3) :
    tripleCostVal a b c =
      2 * (((counterexamplePoints 0 a 0 - counterexamplePoints 1 b 0) ^ 2 +
            (counterexamplePoints 0 a 1 - counterexamplePoints 1 b 1) ^ 2) +
           ((counterexamplePoints 0 a 0 - counterexamplePoints 2 c 0) ^ 2 +
            (counterexamplePoints 0 a 1 - counterexamplePoints 2 c 1) ^ 2) +
           ((counterexamplePoints 1 b 0 - counterexamplePoints 2 c 0) ^ 2 +
            (counterexamplePoints 1 b 1 - counterexamplePoints 2 c 1) ^ 2)) := by
  rw [tripleCostVal, quadraticMultiCost_fin3, euclidean2_norm_sq, euclidean2_norm_sq,
    euclidean2_norm_sq]
  simp [counterexampleAtom]

private lemma tripleCostVal_eq (a b c : Fin 3) :
    tripleCostVal a b c =
      match a, b, c with
      | 0, 0, 0 => 346266923591 / 2500000000 | 0, 0, 1 => 642613 / 10000
      | 0, 0, 2 => 234704703 / 6250000 | 0, 1, 0 => 585445470431 / 2500000000
      | 0, 1, 1 => 367921657 / 6250000 | 0, 1, 2 => 306295989 / 3125000
      | 0, 2, 0 => 563943519751 / 2500000000 | 0, 2, 1 => 738068593 / 12500000
      | 0, 2, 2 => 1193469479 / 12500000 | 1, 0, 0 => 60904501403 / 500000000
      | 1, 0, 1 => 76054277831 / 625000000 | 1, 0, 2 => 55582356841 / 625000000
      | 1, 1, 0 => 92763393743 / 500000000 | 1, 1, 1 => 26356054873 / 312500000
      | 1, 1, 2 => 4587503941 / 39062500 | 1, 2, 0 => 84148352899 / 500000000
      | 1, 2, 1 => 47430060311 / 625000000 | 1, 2, 2 => 66421025821 / 625000000
      | 2, 0, 0 => 786419577481 / 2500000000 | 2, 0, 1 => 7863000733 / 25000000
      | 2, 0, 2 => 1895857889 / 6250000 | 2, 1, 0 => 767728653421 / 2500000000
      | 2, 1, 1 => 643682519 / 3125000 | 2, 1, 2 => 6516285947 / 25000000
      | 2, 2, 0 => 716244068641 / 2500000000 | 2, 2, 1 => 4854084369 / 25000000
      | 2, 2, 2 => 1538257663 / 6250000 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [tripleCostVal_formula, counterexamplePoints]

/-- Exact expected pairwise squared distance cost `102041290439 / 750000000` of
`counterexamplePlan`. -/
theorem integral_quadraticMultiCost_counterexamplePlan :
    ∫ z, quadraticMultiCost z ∂counterexamplePlan = 102041290439 / 750000000 := by
  rw [integral_counterexamplePlan]
  change (6 : ℝ)⁻¹ *
    (tripleCostVal 0 0 2 + tripleCostVal 0 1 1 + tripleCostVal 1 0 0 +
     tripleCostVal 1 1 2 + tripleCostVal 2 2 0 + tripleCostVal 2 2 1) =
    102041290439 / 750000000
  simp only [tripleCostVal_eq]; norm_num

/-- Exact expected halved quadratic cost `102041290439 / 1500000000` (`≈ 68.0275`) of
`counterexamplePlan`. -/
theorem integral_halfQuadraticMultiCost_counterexamplePlan :
    ∫ z, halfQuadraticMultiCost z ∂counterexamplePlan = 102041290439 / 1500000000 := by
  simp_rw [halfQuadraticMultiCost_apply]
  rw [integral_const_mul, integral_quadraticMultiCost_counterexamplePlan]; norm_num

/-- Numerical enclosure `68.027 < ∫ halfQuadraticMultiCost d(counterexamplePlan) < 68.028`. -/
theorem integral_halfQuadraticMultiCost_counterexamplePlan_bounds :
    (68027 : ℝ) / 1000 < ∫ z, halfQuadraticMultiCost z ∂counterexamplePlan ∧
      ∫ z, halfQuadraticMultiCost z ∂counterexamplePlan < 68028 / 1000 := by
  rw [integral_halfQuadraticMultiCost_counterexamplePlan]; constructor <;> norm_num

private def dualCoeff : Fin 3 → Fin 3 → ℝ :=
  ![![0, 63118291749 / 2500000000, 2938718827 / 20000000],
    ![0, 5464003171 / 100000000, 43],
    ![120702107633 / 1250000000, 422743341 / 100000000, 234704703 / 6250000]]

private lemma dualCoeff_le_tripleCostVal (a b c : Fin 3) :
    dualCoeff 0 a + dualCoeff 1 b + dualCoeff 2 c ≤ tripleCostVal a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [tripleCostVal_eq, dualCoeff] <;> norm_num

private lemma dualCoeff_sum_eq :
    (3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ r : Fin 3, dualCoeff i r = 102041290439 / 750000000 := by
  simp only [Fin.sum_univ_three, dualCoeff]; norm_num

private def dualPotential (i : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if y = counterexamplePoints i 0 then dualCoeff i 0
  else if y = counterexamplePoints i 1 then dualCoeff i 1
  else if y = counterexamplePoints i 2 then dualCoeff i 2
  else 0

private lemma measurable_dualPotential (i : Fin 3) : Measurable (dualPotential i) := by
  unfold dualPotential
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

private lemma dualPotential_apply_point (i r : Fin 3) :
    dualPotential i (counterexamplePoints i r) = dualCoeff i r := by
  have hinj := counterexamplePoints_injective i
  fin_cases r
  · simp [dualPotential]
  · simp [dualPotential, hinj.ne (by decide : (1 : Fin 3) ≠ 0)]
  · simp [dualPotential, hinj.ne (by decide : (2 : Fin 3) ≠ 0),
      hinj.ne (by decide : (2 : Fin 3) ≠ 1)]

/-- Global LP optimality of `counterexamplePlan` for `quadraticMultiCost` among all multi-couplings
of `counterexampleMarginals`. -/
theorem isOptimalMultiCoupling_quadraticMultiCost_counterexamplePlan :
    IsOptimalMultiCoupling quadraticMultiCost counterexampleMarginals counterexamplePlan := by
  rw [counterexampleMarginals_def, isOptimalMultiCoupling_empiricalMeasure_iff]
  refine ⟨isMultiCoupling_counterexamplePlan, fun γ' hγ' ↦ ?_⟩
  have hsupp : ∀ᵐ z ∂γ', ∀ i : Fin 3, z i ∈ Set.range (counterexamplePoints i) := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    have hmeas : MeasurableSet (Set.range (counterexamplePoints i))ᶜ :=
      (Set.finite_range (counterexamplePoints i)).isClosed.measurableSet.compl
    change γ' (Function.eval i ⁻¹' (Set.range (counterexamplePoints i))ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply i) hmeas, hγ'.marginal_eq i,
      empiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_apply hmeas]
    simp [Set.indicator_of_notMem]
  have hae_le : (fun z : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin 3, dualPotential i (z i)) ≤ᵐ[γ'] quadraticMultiCost := by
    filter_upwards [hsupp] with z hz
    choose r hr using hz
    have hz_eq : z = counterexampleAtom (r 0) (r 1) (r 2) := by
      funext i; fin_cases i <;> simp [counterexampleAtom, hr]
    rw [hz_eq, Fin.sum_univ_three]
    simp only [counterexampleAtom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      dualPotential_apply_point]
    exact dualCoeff_le_tripleCostVal (r 0) (r 1) (r 2)
  have hint_dual_i : ∀ i : Fin 3, Integrable (fun z ↦ dualPotential i (z i)) γ' := fun i ↦
    integrable_of_isMultiCoupling_empiricalMeasure hγ' _
  have hdual_int : ∫ z, (∑ i : Fin 3, dualPotential i (z i)) ∂γ' =
      102041290439 / 750000000 := by
    rw [integral_finsetSum _ fun i _ ↦ hint_dual_i i]
    have hterm : ∀ i : Fin 3, ∫ z, dualPotential i (z i) ∂γ' =
        (3 : ℝ)⁻¹ * ∑ r : Fin 3, dualCoeff i r := fun i ↦ by
      rw [hγ'.integral_comp_eval i (f := dualPotential i)
        (measurable_dualPotential i).aestronglyMeasurable,
        integral_empiricalMeasure, smul_eq_mul]
      simp_rw [dualPotential_apply_point]; norm_num
    simp_rw [hterm, ← Finset.mul_sum]; exact dualCoeff_sum_eq
  calc
    ∫ z, quadraticMultiCost z ∂counterexamplePlan
        = 102041290439 / 750000000 := integral_quadraticMultiCost_counterexamplePlan
    _ = ∫ z, (∑ i : Fin 3, dualPotential i (z i)) ∂γ' := hdual_int.symm
    _ ≤ ∫ z, quadraticMultiCost z ∂γ' :=
          integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hint_dual_i i)
            (integrable_of_isMultiCoupling_empiricalMeasure hγ' quadraticMultiCost) hae_le

/-- Global LP optimality of `counterexamplePlan` for `halfQuadraticMultiCost` among all
multi-couplings of `counterexampleMarginals`. -/
theorem isOptimalMultiCoupling_halfQuadraticMultiCost_counterexamplePlan :
    IsOptimalMultiCoupling halfQuadraticMultiCost counterexampleMarginals counterexamplePlan :=
  isOptimalMultiCoupling_halfQuadraticMultiCost_iff.mpr
    isOptimalMultiCoupling_quadraticMultiCost_counterexamplePlan

/-! ### 3. Minimal Monge Cost and Non-Existence of Monge Solutions and Empirical Barycenters -/

/-- The minimal-cost Monge coupling
$\frac{1}{3}[\delta_{x^{113}} + \delta_{x^{222}} + \delta_{x^{331}}]$ of
`counterexampleMarginals`, generated by $(\sigma_1, \sigma_2, \sigma_3) = (1, 1, (1\,3))$. -/
def minimalMongePlan : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
  permMultiPlan counterexamplePoints ![1, 1, Equiv.swap 0 2]

/-- Definitional unfolding of `minimalMongePlan`. -/
theorem minimalMongePlan_def :
    minimalMongePlan = permMultiPlan counterexamplePoints ![1, 1, Equiv.swap 0 2] := by rfl

/-- `minimalMongePlan` is a Monge multi-coupling of `counterexampleMarginals`. -/
theorem isMongeMultiCoupling_minimalMongePlan :
    IsMongeMultiCoupling counterexampleMarginals minimalMongePlan :=
  isMongeMultiCoupling_permMultiPlan (counterexamplePoints_injective 0) rfl

/-- Exact expected pairwise squared distance cost `13612991851 / 100000000` of
`minimalMongePlan`. -/
theorem integral_quadraticMultiCost_minimalMongePlan :
    ∫ z, quadraticMultiCost z ∂minimalMongePlan = 13612991851 / 100000000 := by
  rw [minimalMongePlan_def, integral_permMultiPlan, Fin.sum_univ_three, smul_eq_mul]
  have hk0 : quadraticMultiCost (fun i ↦ counterexamplePoints i ((![1, 1, Equiv.swap 0 2] i) 0)) =
      tripleCostVal 0 0 2 := by congr 1; funext i; congr 1; fin_cases i <;> decide
  have hk1 : quadraticMultiCost (fun i ↦ counterexamplePoints i ((![1, 1, Equiv.swap 0 2] i) 1)) =
      tripleCostVal 1 1 1 := by congr 1; funext i; congr 1; fin_cases i <;> decide
  have hk2 : quadraticMultiCost (fun i ↦ counterexamplePoints i ((![1, 1, Equiv.swap 0 2] i) 2)) =
      tripleCostVal 2 2 0 := by congr 1; funext i; congr 1; fin_cases i <;> decide
  rw [hk0, hk1, hk2]; simp only [tripleCostVal_eq]; norm_num

/-- Exact expected halved quadratic cost `13612991851 / 200000000` (`≈ 68.0650`) of
`minimalMongePlan`. -/
theorem integral_halfQuadraticMultiCost_minimalMongePlan :
    ∫ z, halfQuadraticMultiCost z ∂minimalMongePlan = 13612991851 / 200000000 := by
  simp_rw [halfQuadraticMultiCost_apply]
  rw [integral_const_mul, integral_quadraticMultiCost_minimalMongePlan]; norm_num

/-- Numerical enclosure `68.064 < ∫ halfQuadraticMultiCost d(minimalMongePlan) < 68.065`. -/
theorem integral_halfQuadraticMultiCost_minimalMongePlan_bounds :
    (68064 : ℝ) / 1000 < ∫ z, halfQuadraticMultiCost z ∂minimalMongePlan ∧
      ∫ z, halfQuadraticMultiCost z ∂minimalMongePlan < 68065 / 1000 := by
  rw [integral_halfQuadraticMultiCost_minimalMongePlan]; constructor <;> norm_num

private lemma perm_cost_ge_mmc (σ₁ σ₂ : Equiv.Perm (Fin 3)) :
    (13612991851 : ℝ) / 100000000 ≤
      (3 : ℝ)⁻¹ *
        (tripleCostVal 0 (σ₁ 0) (σ₂ 0) + tripleCostVal 1 (σ₁ 1) (σ₂ 1) +
         tripleCostVal 2 (σ₁ 2) (σ₂ 2)) := by
  have ha01 : σ₁ 0 ≠ σ₁ 1 := σ₁.injective.ne (by decide)
  have ha02 : σ₁ 0 ≠ σ₁ 2 := σ₁.injective.ne (by decide)
  have ha12 : σ₁ 1 ≠ σ₁ 2 := σ₁.injective.ne (by decide)
  have hb01 : σ₂ 0 ≠ σ₂ 1 := σ₂.injective.ne (by decide)
  have hb02 : σ₂ 0 ≠ σ₂ 2 := σ₂.injective.ne (by decide)
  have hb12 : σ₂ 1 ≠ σ₂ 2 := σ₂.injective.ne (by decide)
  generalize σ₁ 0 = a₀, σ₁ 1 = a₁, σ₁ 2 = a₂, σ₂ 0 = b₀, σ₂ 1 = b₁, σ₂ 2 = b₂ at *
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    simp only [ne_eq, not_true_eq_false] at ha01 ha02 ha12
  all_goals
    fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp only [ne_eq, not_true_eq_false] at hb01 hb02 hb12
  all_goals
    simp only [tripleCostVal_eq]
    norm_num

/-- Every Monge multi-coupling `γ` of `counterexampleMarginals` has `quadraticMultiCost` integral
at least that of `minimalMongePlan` (`13612991851 / 100000000`). -/
theorem minimalMongeCost_le_of_isMongeMultiCoupling
    {γ : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2))}
    (hγ : IsMongeMultiCoupling counterexampleMarginals γ) :
    ∫ z, quadraticMultiCost z ∂minimalMongePlan ≤ ∫ z, quadraticMultiCost z ∂γ := by
  rw [counterexampleMarginals_def,
    isMongeMultiCoupling_empiricalMeasure_iff_exists_perm (counterexamplePoints_injective 0)] at hγ
  obtain ⟨σ, hσ₀, rfl⟩ := hγ
  rw [integral_quadraticMultiCost_minimalMongePlan, integral_permMultiPlan, Fin.sum_univ_three,
    smul_eq_mul, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  have hk : ∀ k : Fin 3,
      quadraticMultiCost (fun i ↦ counterexamplePoints i (σ i k)) =
        tripleCostVal k (σ 1 k) (σ 2 k) := fun k ↦ by
    congr 1; funext i; fin_cases i <;> simp [counterexampleAtom, hσ₀]
  rw [hk 0, hk 1, hk 2]; exact perm_cost_ge_mmc (σ 1) (σ 2)

/-- The multi-marginal optimal transport problem for `quadraticMultiCost` and
`counterexampleMarginals` admits **no** Monge solution. -/
theorem not_hasMongeSolution_counterexampleMarginals :
    ¬ HasMongeSolution quadraticMultiCost counterexampleMarginals := by
  rw [hasMongeSolution_iff]
  rintro ⟨γ, hγ⟩
  obtain ⟨hmonge, hopt⟩ := isMongeSolution_iff.mp hγ
  have hle1 := minimalMongeCost_le_of_isMongeMultiCoupling hmonge
  have hle2 := hopt.integral_le isMultiCoupling_counterexamplePlan
    (integrable_of_isMultiCoupling_empiricalMeasure isMultiCoupling_counterexamplePlan
      quadraticMultiCost)
  rw [integral_quadraticMultiCost_minimalMongePlan] at hle1
  rw [integral_quadraticMultiCost_counterexamplePlan] at hle2
  linarith

/-- There exists **no** $3$-empirical $2$-Wasserstein barycenter of `counterexampleMarginals`. -/
theorem not_exists_empirical_isWassersteinBarycenter_counterexampleMarginals :
    ¬ ∃ ν ∈ empiricalMeasures 3 2, IsWassersteinBarycenter counterexampleMarginals ν := by
  rintro ⟨ν, hν_emp, hν_bary⟩
  exact not_hasMongeSolution_counterexampleMarginals
    (hasMongeSolution_of_empirical_isWassersteinBarycenter
      counterexampleMarginals_mem_empiricalMeasures
      (counterexampleMarginals_mem_strictEmpiricalMeasures 0) hν_bary hν_emp)

/-- The set `empiricalMeasures 3 2` of $3$-empirical measures on $\mathbb{R}^2$ is **not**
barycentrically convex. -/
theorem not_isBarycentricallyConvex_empiricalMeasures_three_two :
    ¬ IsBarycentricallyConvex (empiricalMeasures 3 2) := by
  intro hconv
  rw [isBarycentricallyConvex_iff] at hconv
  have hμ_prob : ∀ i : Fin 3, IsProbabilityMeasure (counterexampleMarginals i) :=
    fun i ↦ by rw [counterexampleMarginals_apply]; infer_instance
  have hμ_mem : ∀ i : Fin 3, MemLp id 2 (counterexampleMarginals i) :=
    fun i ↦ by rw [counterexampleMarginals_apply]; exact memLp_id_two_empiricalMeasure _
  have hbary := isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling hμ_mem
    isOptimalMultiCoupling_quadraticMultiCost_counterexamplePlan
  have hmem := hconv 3 counterexampleMarginals counterexampleMarginals_mem_empiricalMeasures
    _ hbary
  exact not_exists_empirical_isWassersteinBarycenter_counterexampleMarginals ⟨_, hmem, hbary⟩

/-! ### 4. Extension to All $N \ge 3$, $d \ge 2$, and $m \ge 3$ -/

private def embed2ToD {d : ℕ} (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if j.1 = 0 then v 0 else if j.1 = 1 then v 1 else 0)

private lemma embed2ToD_coord0 {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin 2)) :
    embed2ToD (d := d) v ⟨0, by omega⟩ = v 0 := by simp [embed2ToD]

private lemma norm_embed2ToD_sq {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖embed2ToD (d := d) v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hi0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
  have hi1 : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hi0, ← Finset.add_sum_erase _ _ hi1]
  have hrest : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
      ‖embed2ToD (d := d) v j‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have h0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have h1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    simp [embed2ToD, h0, h1]
  rw [hrest]; simp [embed2ToD]

private lemma norm_embed2ToD_sub_sq {d : ℕ} (hd : 2 ≤ d) (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖embed2ToD (d := d) u - embed2ToD v‖ ^ 2 = ‖u - v‖ ^ 2 := by
  have hsub : embed2ToD (d := d) u - embed2ToD v = embed2ToD (u - v) := by
    ext j; dsimp [embed2ToD]; split_ifs <;> simp
  rw [hsub, norm_embed2ToD_sq hd]

private def farPoint {d : ℕ} (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if j.1 = 0 then (1000 * ((r : ℝ) + 1)) else 0)

private lemma farPoint_coord0 {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    farPoint (d := d) r ⟨0, by omega⟩ = 1000 * ((r : ℝ) + 1) := by simp [farPoint]

private def tinyPoint {d : ℕ} (N : ℕ) (r : Fin 3) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦
    if j.1 = 0 then (((r.1 : ℝ) + 1) * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) else 0)

private lemma tinyPoint_coord0 {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (r : Fin 3) :
    tinyPoint (d := d) N r ⟨0, by omega⟩ =
      ((r.1 : ℝ) + 1) * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)) := by simp [tinyPoint]

private lemma norm_tinyPoint_le {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 3 ≤ N) (r : Fin 3) :
    ‖tinyPoint (d := d) N r‖ ≤ 3 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have heps_nn : 0 ≤ (10 : ℝ) ^ (-6 : ℤ) / (N : ℝ) := by positivity
  have hr_le : ((r.1 : ℝ) + 1) ≤ 3 := by
    have : (r.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp r.2
    linarith
  have hsq : ‖tinyPoint (d := d) N r‖ ^ 2 ≤ (3 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
    have hrest : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖tinyPoint (d := d) N r j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [tinyPoint, h0]
    rw [hrest, add_zero, tinyPoint_coord0 hd, Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hr_le heps_nn) 2
  nlinarith [norm_nonneg (tinyPoint (d := d) N r)]

private def liftedPoints (N d m : ℕ) : Fin N → Fin m → EuclideanSpace ℝ (Fin d) :=
  fun i k ↦
    if hk : k.1 < 3 then
      if hi : i.1 < 3 then embed2ToD (counterexamplePoints ⟨i.1, hi⟩ ⟨k.1, hk⟩)
      else tinyPoint N ⟨k.1, hk⟩
    else farPoint (k.1 - 3)

private lemma liftedPoints_coord0_le_five {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d)
    (i : Fin N) {k : Fin m} (hk : k.1 < 3) :
    |liftedPoints N d m i k ⟨0, by omega⟩| ≤ 5 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hi : i.1 < 3
  · simp only [liftedPoints, hk, hi, ↓reduceDIte]
    rw [embed2ToD_coord0 hd]; exact counterexamplePoints_coord0_abs_le ⟨i.1, hi⟩ ⟨k.1, hk⟩
  · simp only [liftedPoints, hk, hi, ↓reduceDIte, tinyPoint_coord0 hd]
    have hr : ((k.1 : ℝ) + 1) ≤ 3 := by
      have : (k.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      linarith
    have h1 : (10 : ℝ) ^ (-6 : ℤ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]; norm_num; linarith
    rw [abs_of_nonneg (by positivity)]; nlinarith

private lemma liftedPoints_low_ne_high {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d)
    (i : Fin N) {k₁ k₂ : Fin m} (hk₁ : k₁.1 < 3) (hk₂ : ¬ k₂.1 < 3) :
    liftedPoints N d m i k₁ ≠ liftedPoints N d m i k₂ := by
  intro heq
  have hb := (abs_le.mp (liftedPoints_coord0_le_five hN hd i hk₁)).2
  have hhi : liftedPoints N d m i k₂ ⟨0, by omega⟩ = 1000 * (((k₂.1 - 3 : ℕ) : ℝ) + 1) := by
    simp [liftedPoints, hk₂, farPoint_coord0 hd]
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) heq
  rw [hhi] at h0
  have : (0 : ℝ) ≤ ((k₂.1 - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

private lemma liftedPoints_injective {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d) (i : Fin N) :
    Function.Injective (liftedPoints N d m i) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have heps_pos : 0 < (10 : ℝ) ^ (-6 : ℤ) / (N : ℝ) := by positivity
  intro k₁ k₂ hk
  by_cases hk₁ : k₁.1 < 3 <;> by_cases hk₂ : k₂.1 < 3
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) hk
    by_cases hi : i.1 < 3
    · simp only [liftedPoints, hk₁, hk₂, hi, ↓reduceDIte] at h0
      rw [embed2ToD_coord0 hd, embed2ToD_coord0 hd] at h0
      exact Fin.ext (congrArg (Fin.val : Fin 3 → ℕ)
        (counterexamplePoints_injective_coord0 ⟨i.1, hi⟩ ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ h0))
    · simp only [liftedPoints, hk₁, hk₂, hi, ↓reduceDIte, tinyPoint_coord0 hd] at h0
      have heq : (k₁.1 : ℝ) = k₂.1 := add_right_cancel ((mul_left_inj' heps_pos.ne').mp h0)
      exact Fin.ext (by exact_mod_cast heq)
  · exact absurd hk (liftedPoints_low_ne_high hN hd i hk₁ hk₂)
  · exact absurd hk.symm (liftedPoints_low_ne_high hN hd i hk₂ hk₁)
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) hk
    simp only [liftedPoints, hk₁, hk₂, ↓reduceDIte, farPoint_coord0 hd] at h0
    have hsub : k₁.1 - 3 = k₂.1 - 3 := by
      have : ((k₁.1 - 3 : ℕ) : ℝ) = ((k₂.1 - 3 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    exact Fin.ext (by omega)

private lemma low_high_dist_sq_ge {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d)
    {i j : Fin N} {k₁ k₂ : Fin m} (hk₁ : k₁.1 < 3) (hk₂ : ¬ k₂.1 < 3) :
    (990025 : ℝ) ≤ ‖liftedPoints N d m i k₁ - liftedPoints N d m j k₂‖ ^ 2 := by
  have hhi : (1000 : ℝ) ≤ liftedPoints N d m j k₂ ⟨0, by omega⟩ := by
    simp only [liftedPoints, hk₂, ↓reduceDIte, farPoint_coord0 hd]
    have : (0 : ℝ) ≤ ((k₂.1 - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hlo := (abs_le.mp (liftedPoints_coord0_le_five hN hd i hk₁)).2
  have hcoord : (995 : ℝ) ^ 2 ≤
      (liftedPoints N d m i k₁ ⟨0, by omega⟩ - liftedPoints N d m j k₂ ⟨0, by omega⟩) ^ 2 := by
    nlinarith
  have hnorm : (liftedPoints N d m i k₁ ⟨0, by omega⟩ -
      liftedPoints N d m j k₂ ⟨0, by omega⟩) ^ 2 ≤
      ‖liftedPoints N d m i k₁ - liftedPoints N d m j k₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩), WithLp.ofLp_sub,
      Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma sum_fin_split {m : ℕ} (hm : 3 ≤ m) {M : Type*} [AddCommMonoid M]
    (f : Fin m → M) :
    ∑ k : Fin m, f k =
      (∑ r : Fin 3, f ⟨r.1, by omega⟩) + (∑ r : Fin (m - 3), f ⟨r.1 + 3, by omega⟩) := by
  let e : Fin (3 + (m - 3)) ≃ Fin m := finCongr (by omega)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1; apply Fin.ext; dsimp [e]; omega

private def liftedMarginals (N d m : ℕ) : Fin N → Measure (EuclideanSpace ℝ (Fin d)) :=
  fun i ↦ empiricalMeasure (liftedPoints N d m i)

private def sixTriples : Fin 6 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 0, 2), (0, 1, 1), (1, 0, 0), (1, 1, 2), (2, 2, 0), (2, 2, 1)]

private def liftedLowAtom (N d m : ℕ) (hm : 3 ≤ m) (s : Fin 6) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  fun i ↦
    let t := sixTriples s
    let r : Fin 3 :=
      if i.1 = 0 then t.1 else if i.1 = 1 then t.2.1 else if i.1 = 2 then t.2.2 else t.1
    liftedPoints N d m i ⟨r.1, by omega⟩

private def liftedHighAtom (N d m : ℕ) (r : Fin (m - 3)) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ liftedPoints N d m i ⟨r.1 + 3, by omega⟩

private def liftedNonMongePlan (N d m : ℕ) (hm : 3 ≤ m) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  ((2 * m : ℝ≥0∞)⁻¹) • (∑ s : Fin 6, Measure.dirac (liftedLowAtom N d m hm s)) +
    ((m : ℝ≥0∞)⁻¹) • (∑ r : Fin (m - 3), Measure.dirac (liftedHighAtom N d m r))

private lemma two_mul_inv_two_smul_dirac_sum {α : Type*} [MeasurableSpace α]
    (m : ℕ) (d₀ d₁ d₂ : Measure α) :
    ((2 * m : ℝ≥0∞)⁻¹) • ((d₀ + d₀) + (d₁ + d₁) + (d₂ + d₂)) =
      ((m : ℝ≥0∞)⁻¹) • (d₀ + d₁ + d₂) := by
  have h2m : ((2 * m : ℝ≥0∞)⁻¹) * 2 = (m : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
      mul_comm ((2 : ℝ≥0∞)⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
  rw [← two_smul ℝ≥0∞ d₀, ← two_smul ℝ≥0∞ d₁, ← two_smul ℝ≥0∞ d₂,
    ← smul_add, ← smul_add, smul_smul, h2m]

private lemma map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (s : Finset ι) (μ : ι → Measure α) :
    (∑ k ∈ s, μ k).map f = ∑ k ∈ s, (μ k).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

private lemma isMultiCoupling_liftedNonMongePlan {N d m : ℕ} (hm : 3 ≤ m) :
    TauCeti.Measure.IsMultiCoupling (liftedNonMongePlan N d m hm) (liftedMarginals N d m) := by
  refine ⟨fun i ↦ ?_⟩
  have heval := measurable_pi_apply (X := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  rw [liftedNonMongePlan, Measure.map_add _ _ heval]
  simp only [Measure.map_smul, heval.aemeasurable, map_finset_sum heval, Measure.map_dirac,
    liftedMarginals, empiricalMeasure_eq_sum_dirac]
  rw [sum_fin_split hm, Finset.smul_sum, Finset.smul_sum]
  congr 1
  have hatom : ∀ (s : Fin 6) (r : Fin 3),
      (if i.1 = 0 then (sixTriples s).1
       else if i.1 = 1 then (sixTriples s).2.1
       else if i.1 = 2 then (sixTriples s).2.2
       else (sixTriples s).1) = r →
      liftedLowAtom N d m hm s i = liftedPoints N d m i ⟨r.1, by omega⟩ := by
    intro s r hr
    dsimp only [liftedLowAtom]
    congr 1
    exact Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hr)
  simp only [Fin.sum_univ_six, Fin.sum_univ_three]
  repeat rw [← smul_add]
  rw [← two_mul_inv_two_smul_dirac_sum]
  congr 1
  by_cases hi0 : i.1 = 0
  · rw [hatom 0 0 (by simp [sixTriples, hi0]), hatom 1 0 (by simp [sixTriples, hi0]),
      hatom 2 1 (by simp [sixTriples, hi0]), hatom 3 1 (by simp [sixTriples, hi0]),
      hatom 4 2 (by simp [sixTriples, hi0]), hatom 5 2 (by simp [sixTriples, hi0])]
    abel
  · by_cases hi1 : i.1 = 1
    · rw [hatom 0 0 (by simp [sixTriples, hi1]), hatom 1 1 (by simp [sixTriples, hi1]),
        hatom 2 0 (by simp [sixTriples, hi1]), hatom 3 1 (by simp [sixTriples, hi1]),
        hatom 4 2 (by simp [sixTriples, hi1]), hatom 5 2 (by simp [sixTriples, hi1])]
      abel
    · by_cases hi2 : i.1 = 2
      · rw [hatom 0 2 (by simp [sixTriples, hi2]), hatom 1 1 (by simp [sixTriples, hi2]),
          hatom 2 0 (by simp [sixTriples, hi2]), hatom 3 2 (by simp [sixTriples, hi2]),
          hatom 4 0 (by simp [sixTriples, hi2]), hatom 5 1 (by simp [sixTriples, hi2])]
        abel
      · rw [hatom 0 0 (by simp [sixTriples, hi0, hi1, hi2]),
          hatom 1 0 (by simp [sixTriples, hi0, hi1, hi2]),
          hatom 2 1 (by simp [sixTriples, hi0, hi1, hi2]),
          hatom 3 1 (by simp [sixTriples, hi0, hi1, hi2]),
          hatom 4 2 (by simp [sixTriples, hi0, hi1, hi2]),
          hatom 5 2 (by simp [sixTriples, hi0, hi1, hi2])]
        abel

private lemma integral_liftedNonMongePlan_quadraticMultiCost {N d m : ℕ} (hm : 3 ≤ m) :
    ∫ z, quadraticMultiCost z ∂liftedNonMongePlan N d m hm =
      (2 * (m : ℝ))⁻¹ * ∑ s : Fin 6, quadraticMultiCost (liftedLowAtom N d m hm s) := by
  have hm_ne : ((2 * m : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega)))
  have hm_ne' : ((m : ℝ≥0∞)⁻¹) ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hint : ∀ z : Fin N → EuclideanSpace ℝ (Fin d),
      Integrable quadraticMultiCost (Measure.dirac z) := fun _ ↦ integrable_dirac (by simp)
  rw [liftedNonMongePlan, integral_add_measure
    ((integrable_finsetSum_measure.mpr fun _ _ ↦ hint _).smul_measure hm_ne)
    ((integrable_finsetSum_measure.mpr fun _ _ ↦ hint _).smul_measure hm_ne'),
    integral_smul_measure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ hint _),
    integral_finsetSum_measure (fun _ _ ↦ hint _)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, smul_eq_mul]
  have hhigh : ∀ r : Fin (m - 3), quadraticMultiCost (liftedHighAtom N d m r) = 0 := fun r ↦ by
    rw [quadraticMultiCost_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ r.1 + 3 < 3 := by omega
    simp [liftedHighAtom, liftedPoints, hnot]
  simp_rw [hhigh, Finset.sum_const_zero, mul_zero, add_zero]

private lemma quad_cost_split_three {N d : ℕ} (hN : 3 ≤ N)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    quadraticMultiCost z =
      (∑ a : Fin 3, ∑ b : Fin 3, ‖z ⟨a.1, by omega⟩ - z ⟨b.1, by omega⟩‖ ^ 2) +
      (∑ a : Fin 3, ∑ b : Fin (N - 3), ‖z ⟨a.1, by omega⟩ - z ⟨b.1 + 3, by omega⟩‖ ^ 2) +
      (∑ a : Fin (N - 3), ∑ b : Fin 3, ‖z ⟨a.1 + 3, by omega⟩ - z ⟨b.1, by omega⟩‖ ^ 2) +
      (∑ a : Fin (N - 3), ∑ b : Fin (N - 3),
        ‖z ⟨a.1 + 3, by omega⟩ - z ⟨b.1 + 3, by omega⟩‖ ^ 2) := by
  rw [quadraticMultiCost_apply, sum_fin_split hN]; simp_rw [sum_fin_split hN]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

private lemma sub_three_mul_div_le {N : ℕ} (hN : 3 ≤ N) (c : ℝ) (hc : 0 ≤ c) :
    ((N - 3 : ℕ) : ℝ) * (c / (N : ℝ)) ≤ c := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN3_le : ((N - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 3
  calc ((N - 3 : ℕ) : ℝ) * (c / (N : ℝ)) ≤ (N : ℝ) * (c / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hN3_le (div_nonneg hc hNpos.le)
    _ = c := mul_div_cancel₀ c hNpos.ne'

private lemma norm_embed_sub_tiny_sq_bounds {d N : ℕ} (hd : 2 ≤ d) (hN : 3 ≤ N)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ^ 2 ≤ 36) (r : Fin 3) :
    ‖v‖ ^ 2 - 36 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)) ≤
      ‖embed2ToD (d := d) v - tinyPoint N r‖ ^ 2 ∧
    ‖embed2ToD (d := d) v - tinyPoint N r‖ ^ 2 ≤
      ‖v‖ ^ 2 + 40 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set ε : ℝ := (10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)
  have heps_nn : 0 ≤ ε := by positivity
  have heps_le : ε ≤ 1 / 3 := by
    dsimp [ε]; rw [div_le_div_iff₀ hNpos (by norm_num)]; norm_num; linarith
  have hv_le : ‖v‖ ≤ 6 := by nlinarith [norm_nonneg v]
  have hu_norm : ‖embed2ToD (d := d) v‖ = ‖v‖ := by
    have hsq := norm_embed2ToD_sq (d := d) hd v
    nlinarith [norm_nonneg (embed2ToD (d := d) v), norm_nonneg v]
  have hw_le : ‖tinyPoint (d := d) N r‖ ≤ 3 * ε := norm_tinyPoint_le hd hN r
  have hw_nn : 0 ≤ ‖tinyPoint (d := d) N r‖ := norm_nonneg _
  have hdiff_nn : 0 ≤ ‖embed2ToD (d := d) v - tinyPoint N r‖ := norm_nonneg _
  constructor
  · by_cases hvw : ‖v‖ < ‖tinyPoint (d := d) N r‖
    · nlinarith [norm_nonneg v]
    · push Not at hvw
      have htri : ‖v‖ - ‖tinyPoint (d := d) N r‖ ≤ ‖embed2ToD (d := d) v - tinyPoint N r‖ := by
        rw [← hu_norm]; exact norm_sub_norm_le _ _
      nlinarith [norm_nonneg v]
  · have htri : ‖embed2ToD (d := d) v - tinyPoint N r‖ ≤ ‖v‖ + ‖tinyPoint (d := d) N r‖ := by
      rw [← hu_norm]; exact norm_sub_le _ _
    nlinarith [norm_nonneg v]

private def counterexampleMoment2 : ℝ :=
  (3 : ℝ)⁻¹ * ∑ a : Fin 3, ∑ r : Fin 3, ‖counterexamplePoints a r‖ ^ 2

private lemma counterexampleMoment2_le : counterexampleMoment2 ≤ 108 := by
  dsimp [counterexampleMoment2]
  have hsum : ∑ a : Fin 3, ∑ r : Fin 3, ‖counterexamplePoints a r‖ ^ 2 ≤ 324 := by
    calc ∑ a : Fin 3, ∑ r : Fin 3, ‖counterexamplePoints a r‖ ^ 2
        ≤ ∑ _a : Fin 3, ∑ _r : Fin 3, (36 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun r _ ↦
            counterexamplePoints_norm_sq_le a r
      _ = 324 := by simp; norm_num
  linarith

private lemma sum_sixTriples_cost :
    ∑ s : Fin 6, tripleCostVal (sixTriples s).1 (sixTriples s).2.1 (sixTriples s).2.2 =
      6 * (102041290439 / 750000000) := by
  simp only [Fin.sum_univ_six, sixTriples, tripleCostVal_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]; norm_num

private lemma sum_sixTriples_norm_sq :
    ∑ s : Fin 6, ∑ a : Fin 3,
      ‖counterexampleAtom (sixTriples s).1 (sixTriples s).2.1 (sixTriples s).2.2 a‖ ^ 2 =
      6 * counterexampleMoment2 := by
  simp [Fin.sum_univ_six, Fin.sum_univ_three, sixTriples, counterexampleAtom,
    counterexampleMoment2]; ring

private lemma sum_perm_norm_sq (τ : Fin 3 → Equiv.Perm (Fin 3)) :
    ∑ r : Fin 3, ∑ a : Fin 3, ‖counterexamplePoints a (τ a r)‖ ^ 2 =
      3 * counterexampleMoment2 := by
  rw [Finset.sum_comm]
  have h1 : ∀ a : Fin 3, ∑ r : Fin 3, ‖counterexamplePoints a (τ a r)‖ ^ 2 =
      ∑ r : Fin 3, ‖counterexamplePoints a r‖ ^ 2 := fun a ↦
    Equiv.sum_comp (τ a) (fun k ↦ ‖counterexamplePoints a k‖ ^ 2)
  simp_rw [h1, counterexampleMoment2]; ring

private lemma integral_quadraticMultiCost_liftedNonMongePlan_le {N d m : ℕ}
    (hN : 3 ≤ N) (hd : 2 ≤ d) (hm : 3 ≤ m) :
    ∫ z, quadraticMultiCost z ∂liftedNonMongePlan N d m hm ≤
      (m : ℝ)⁻¹ *
        (3 * (102041290439 / 750000000) +
         6 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 +
         720 * (10 : ℝ) ^ (-6 : ℤ)) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [integral_liftedNonMongePlan_quadraticMultiCost hm]
  have hlow : ∀ s : Fin 6,
      quadraticMultiCost (liftedLowAtom N d m hm s) ≤
        tripleCostVal (sixTriples s).1 (sixTriples s).2.1 (sixTriples s).2.2 +
          2 * ((N - 3 : ℕ) : ℝ) *
            ∑ a : Fin 3,
              ‖counterexampleAtom (sixTriples s).1 (sixTriples s).2.1 (sixTriples s).2.2 a‖ ^ 2 +
          240 * (10 : ℝ) ^ (-6 : ℤ) := by
    intro s
    set t := sixTriples s
    set y := counterexampleAtom t.1 t.2.1 t.2.2
    rw [quad_cost_split_three hN]
    have ha_eq : ∀ a : Fin 3, liftedLowAtom N d m hm s ⟨a.1, by omega⟩ = embed2ToD (y a) :=
      fun a ↦ by fin_cases a <;> simp [liftedLowAtom, liftedPoints, y, counterexampleAtom, t]
    have hb_eq : ∀ b : Fin (N - 3),
        liftedLowAtom N d m hm s ⟨b.1 + 3, by omega⟩ = tinyPoint N t.1 := fun b ↦ by
      have hi1 : b.1 + 3 ≠ 1 := by omega
      have hi2 : b.1 + 3 ≠ 2 := by omega
      have hi3 : ¬ b.1 + 3 < 3 := by omega
      simp [liftedLowAtom, liftedPoints, hi1, hi2, hi3, t]
    have hb1 : (∑ a : Fin 3, ∑ b : Fin 3,
        ‖liftedLowAtom N d m hm s ⟨a.1, by omega⟩ -
          liftedLowAtom N d m hm s ⟨b.1, by omega⟩‖ ^ 2) = tripleCostVal t.1 t.2.1 t.2.2 := by
      simp_rw [ha_eq, norm_embed2ToD_sub_sq hd]; rw [tripleCostVal, quadraticMultiCost_apply]
    have hb23 : (∑ a : Fin 3, ∑ b : Fin (N - 3),
        ‖liftedLowAtom N d m hm s ⟨a.1, by omega⟩ -
          liftedLowAtom N d m hm s ⟨b.1 + 3, by omega⟩‖ ^ 2) +
        (∑ a : Fin (N - 3), ∑ b : Fin 3,
        ‖liftedLowAtom N d m hm s ⟨a.1 + 3, by omega⟩ -
          liftedLowAtom N d m hm s ⟨b.1, by omega⟩‖ ^ 2) =
        2 * ((N - 3 : ℕ) : ℝ) * ∑ a : Fin 3, ‖embed2ToD (d := d) (y a) - tinyPoint N t.1‖ ^ 2 := by
      simp_rw [ha_eq, hb_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        norm_sub_rev (tinyPoint N t.1), ← Finset.mul_sum]; ring
    have hb4 : (∑ a : Fin (N - 3), ∑ b : Fin (N - 3),
        ‖liftedLowAtom N d m hm s ⟨a.1 + 3, by omega⟩ -
          liftedLowAtom N d m hm s ⟨b.1 + 3, by omega⟩‖ ^ 2) = 0 := by
      simp [hb_eq]
    rw [hb1, add_assoc (tripleCostVal t.1 t.2.1 t.2.2), hb23, hb4, add_zero]
    have hsum_le : ∑ a : Fin 3, ‖embed2ToD (d := d) (y a) - tinyPoint N t.1‖ ^ 2 ≤
        (∑ a : Fin 3, ‖y a‖ ^ 2) + 120 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)) := by
      calc ∑ a : Fin 3, ‖embed2ToD (d := d) (y a) - tinyPoint N t.1‖ ^ 2
          ≤ ∑ a : Fin 3, (‖y a‖ ^ 2 + 40 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) :=
            Finset.sum_le_sum fun a _ ↦ (norm_embed_sub_tiny_sq_bounds hd hN (y a)
              (by fin_cases a <;> exact counterexamplePoints_norm_sq_le _ _) t.1).2
        _ = (∑ a : Fin 3, ‖y a‖ ^ 2) + 120 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have herr : 2 * ((N - 3 : ℕ) : ℝ) * (120 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) ≤
        240 * (10 : ℝ) ^ (-6 : ℤ) := by
      have h1 := sub_three_mul_div_le hN (120 * (10 : ℝ) ^ (-6 : ℤ)) (by positivity)
      calc 2 * ((N - 3 : ℕ) : ℝ) * (120 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)))
          = 2 * (((N - 3 : ℕ) : ℝ) * (120 * (10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) := by ring
        _ ≤ 2 * (120 * (10 : ℝ) ^ (-6 : ℤ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 240 * (10 : ℝ) ^ (-6 : ℤ) := by ring
    have hnn : 0 ≤ 2 * ((N - 3 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_le hnn
    rw [mul_add] at hmul
    set MS1 := 2 * ((N - 3 : ℕ) : ℝ) * ∑ a : Fin 3, ‖embed2ToD (d := d) (y a) - tinyPoint N t.1‖ ^ 2
    set MS2 := 2 * ((N - 3 : ℕ) : ℝ) * ∑ a : Fin 3, ‖y a‖ ^ 2
    set ME := 2 * ((N - 3 : ℕ) : ℝ) * (120 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)))
    set E := (10 : ℝ) ^ (-6 : ℤ)
    linarith only [hmul, herr]
  have hsum_s : ∑ s : Fin 6, quadraticMultiCost (liftedLowAtom N d m hm s) ≤
      6 * (102041290439 / 750000000) +
        12 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 +
        6 * (240 * (10 : ℝ) ^ (-6 : ℤ)) := by
    calc ∑ s : Fin 6, quadraticMultiCost (liftedLowAtom N d m hm s)
        ≤ ∑ s : Fin 6, (tripleCostVal (sixTriples s).1 (sixTriples s).2.1 (sixTriples s).2.2 +
            2 * ((N - 3 : ℕ) : ℝ) * ∑ a : Fin 3,
              ‖counterexampleAtom (sixTriples s).1 (sixTriples s).2.1
                (sixTriples s).2.2 a‖ ^ 2 + 240 * (10 : ℝ) ^ (-6 : ℤ)) :=
          Finset.sum_le_sum fun s _ ↦ hlow s
      _ = 6 * (102041290439 / 750000000) + 12 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 +
          6 * (240 * (10 : ℝ) ^ (-6 : ℤ)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, sum_sixTriples_cost, sum_sixTriples_norm_sq]; ring
  calc (2 * (m : ℝ))⁻¹ * ∑ s : Fin 6, quadraticMultiCost (liftedLowAtom N d m hm s)
      ≤ (2 * (m : ℝ))⁻¹ * (6 * (102041290439 / 750000000) +
          12 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 + 6 * (240 * (10 : ℝ) ^ (-6 : ℤ))) :=
        mul_le_mul_of_nonneg_left hsum_s (by positivity)
    _ = (m : ℝ)⁻¹ * (3 * (102041290439 / 750000000) +
          6 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 + 720 * (10 : ℝ) ^ (-6 : ℤ)) := by
        field_simp [hmpos.ne']; ring

private lemma lifted_perm_cost_false_of_mix {N d m : ℕ}
    (hN : 3 ≤ N) (hd : 2 ≤ d) (hm : 3 ≤ m)
    (σ : Fin N → Equiv.Perm (Fin m)) (hσ₀ : σ ⟨0, by omega⟩ = 1)
    (h3_le : ∑ r : Fin 3,
      quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i ⟨r.1, by omega⟩)) ≤
      3 * (102041290439 / 750000000) +
        6 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 +
        720 * (10 : ℝ) ^ (-6 : ℤ))
    (hmix : ∃ (r₀ : Fin 3) (j₀ : Fin N), ¬ (σ j₀ ⟨r₀.1, by omega⟩).1 < 3) : False := by
  let i₀ : Fin N := ⟨0, by omega⟩
  obtain ⟨r₀, j₀, hj₀⟩ := hmix
  set k₀ : Fin m := ⟨r₀.1, by omega⟩
  have hk₀0 : (σ i₀ k₀).1 < 3 := by simp [i₀, hσ₀, k₀]
  have hsingle : quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i k₀)) ≤
      ∑ r : Fin 3, quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i ⟨r.1, by omega⟩)) :=
    Finset.single_le_sum (f := fun r : Fin 3 ↦
        quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i ⟨r.1, by omega⟩)))
      (fun _ _ ↦ by
        rw [quadraticMultiCost_apply]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ r₀)
  have hterm_j : ∀ j : Fin N, (990025 : ℝ) ≤
      ∑ b : Fin N, ‖liftedPoints N d m j (σ j k₀) - liftedPoints N d m b (σ b k₀)‖ ^ 2 := fun j ↦ by
    by_cases hj : (σ j k₀).1 < 3
    · exact le_trans (low_high_dist_sq_ge hN hd hj hj₀)
        (Finset.single_le_sum (f := fun b : Fin N ↦
          ‖liftedPoints N d m j (σ j k₀) - liftedPoints N d m b (σ b k₀)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
    · calc (990025 : ℝ) ≤ ‖liftedPoints N d m i₀ (σ i₀ k₀) - liftedPoints N d m j (σ j k₀)‖ ^ 2 :=
            low_high_dist_sq_ge hN hd hk₀0 hj
        _ = ‖liftedPoints N d m j (σ j k₀) - liftedPoints N d m i₀ (σ i₀ k₀)‖ ^ 2 := by
            rw [norm_sub_rev]
        _ ≤ ∑ b : Fin N, ‖liftedPoints N d m j (σ j k₀) - liftedPoints N d m b (σ b k₀)‖ ^ 2 :=
            Finset.single_le_sum (f := fun b : Fin N ↦
              ‖liftedPoints N d m j (σ j k₀) - liftedPoints N d m b (σ b k₀)‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have hbig : (N : ℝ) * 990025 ≤ quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i k₀)) := by
    rw [quadraticMultiCost_apply]
    calc (N : ℝ) * 990025 = ∑ _j : Fin N, (990025 : ℝ) := by simp
      _ ≤ ∑ j : Fin N, ∑ b : Fin N,
            ‖liftedPoints N d m j (σ j k₀) - liftedPoints N d m b (σ b k₀)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hterm_j j
  have hm2 := counterexampleMoment2_le
  have hN3_le : ((N - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 3
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith only [h3_le, hsingle, hbig, hm2, hN3_le, hN3]

private lemma lifted_perm_cost_false_of_unmixed {N d m : ℕ}
    (hN : 3 ≤ N) (hd : 2 ≤ d) (hm : 3 ≤ m)
    (σ : Fin N → Equiv.Perm (Fin m)) (hσ₀ : σ ⟨0, by omega⟩ = 1)
    (h3_le : ∑ r : Fin 3,
      quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i ⟨r.1, by omega⟩)) ≤
      3 * (102041290439 / 750000000) +
        6 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 +
        720 * (10 : ℝ) ^ (-6 : ℤ))
    (hmix : ∀ (r₀ : Fin 3) (j₀ : Fin N), (σ j₀ ⟨r₀.1, by omega⟩).1 < 3) : False := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let τ : Fin N → Equiv.Perm (Fin 3) := fun i ↦
    Equiv.ofBijective (fun r : Fin 3 ↦ (⟨(σ i ⟨r.1, by omega⟩).1, hmix r i⟩ : Fin 3))
      ((Finite.injective_iff_bijective).mp fun r₁ r₂ hr ↦ by
        have heq : σ i ⟨r₁.1, by omega⟩ = σ i ⟨r₂.1, by omega⟩ :=
          Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hr)
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) ((σ i).injective heq)))
  have hτ_apply : ∀ (i : Fin N) (r : Fin 3),
      σ i ⟨r.1, by omega⟩ = ⟨(τ i r).1, by omega⟩ := fun i r ↦ by ext; rfl
  have hτ₀ : τ i₀ = 1 := by ext r; simp [τ, i₀, hσ₀]
  let τ3 : Fin 3 → Equiv.Perm (Fin 3) := fun a ↦ τ ⟨a.1, by omega⟩
  have hlow_r : ∀ r : Fin 3,
      tripleCostVal (τ3 0 r) (τ3 1 r) (τ3 2 r) +
        2 * ((N - 3 : ℕ) : ℝ) *
          ((∑ a : Fin 3, ‖counterexamplePoints a (τ3 a r)‖ ^ 2) -
            108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) ≤
        quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i ⟨r.1, by omega⟩)) := by
    intro r
    rw [quad_cost_split_three hN]
    have ha_eq : ∀ a : Fin 3,
        liftedPoints N d m ⟨a.1, by omega⟩ (σ ⟨a.1, by omega⟩ ⟨r.1, by omega⟩) =
          embed2ToD (counterexamplePoints a (τ3 a r)) := fun a ↦ by
      rw [hτ_apply]; simp [liftedPoints, (τ3 a r).2, a.2, τ3]
    have hb_eq : ∀ b : Fin (N - 3),
        liftedPoints N d m ⟨b.1 + 3, by omega⟩ (σ ⟨b.1 + 3, by omega⟩ ⟨r.1, by omega⟩) =
          tinyPoint N (τ ⟨b.1 + 3, by omega⟩ r) := fun b ↦ by
      rw [hτ_apply]
      have hb : ¬ (⟨b.1 + 3, by omega⟩ : Fin N).1 < 3 := by dsimp; omega
      simp [liftedPoints, (τ ⟨b.1 + 3, by omega⟩ r).2, hb]
    have hb1 : (∑ a : Fin 3, ∑ b : Fin 3,
        ‖liftedPoints N d m ⟨a.1, by omega⟩ (σ ⟨a.1, by omega⟩ ⟨r.1, by omega⟩) -
          liftedPoints N d m ⟨b.1, by omega⟩ (σ ⟨b.1, by omega⟩ ⟨r.1, by omega⟩)‖ ^ 2) =
        tripleCostVal (τ3 0 r) (τ3 1 r) (τ3 2 r) := by
      simp_rw [ha_eq, norm_embed2ToD_sub_sq hd]; rw [tripleCostVal, quadraticMultiCost_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      congr 2
      fin_cases a <;> fin_cases b <;> simp [counterexampleAtom]
    have hcross : 2 * ((N - 3 : ℕ) : ℝ) *
        ((∑ a : Fin 3, ‖counterexamplePoints a (τ3 a r)‖ ^ 2) -
          108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) ≤
        (∑ a : Fin 3, ∑ b : Fin (N - 3),
          ‖liftedPoints N d m ⟨a.1, by omega⟩ (σ ⟨a.1, by omega⟩ ⟨r.1, by omega⟩) -
            liftedPoints N d m ⟨b.1 + 3, by omega⟩
              (σ ⟨b.1 + 3, by omega⟩ ⟨r.1, by omega⟩)‖ ^ 2) +
        (∑ a : Fin (N - 3), ∑ b : Fin 3,
          ‖liftedPoints N d m ⟨a.1 + 3, by omega⟩ (σ ⟨a.1 + 3, by omega⟩ ⟨r.1, by omega⟩) -
            liftedPoints N d m ⟨b.1, by omega⟩ (σ ⟨b.1, by omega⟩ ⟨r.1, by omega⟩)‖ ^ 2) := by
      simp_rw [ha_eq, hb_eq]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin (N - 3)))]
      simp_rw [norm_sub_rev (tinyPoint N _)]; rw [← two_mul]
      have hinner : ∀ b : Fin (N - 3),
          (∑ a : Fin 3, ‖counterexamplePoints a (τ3 a r)‖ ^ 2) -
            108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)) ≤
          ∑ a : Fin 3, ‖embed2ToD (d := d) (counterexamplePoints a (τ3 a r)) -
            tinyPoint N (τ ⟨b.1 + 3, by omega⟩ r)‖ ^ 2 := fun b ↦ by
        calc (∑ a : Fin 3, ‖counterexamplePoints a (τ3 a r)‖ ^ 2) -
              108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))
            = ∑ a : Fin 3, (‖counterexamplePoints a (τ3 a r)‖ ^ 2 -
                36 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ a : Fin 3, ‖embed2ToD (d := d) (counterexamplePoints a (τ3 a r)) -
                tinyPoint N (τ ⟨b.1 + 3, by omega⟩ r)‖ ^ 2 :=
            Finset.sum_le_sum fun a _ ↦
              (norm_embed_sub_tiny_sq_bounds hd hN _ (counterexamplePoints_norm_sq_le a _) _).1
      calc 2 * ((N - 3 : ℕ) : ℝ) * ((∑ a : Fin 3, ‖counterexamplePoints a (τ3 a r)‖ ^ 2) -
            108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)))
          = 2 * ∑ _b : Fin (N - 3), ((∑ a : Fin 3, ‖counterexamplePoints a (τ3 a r)‖ ^ 2) -
              108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ 2 * ∑ b : Fin (N - 3), ∑ a : Fin 3,
              ‖embed2ToD (d := d) (counterexamplePoints a (τ3 a r)) -
                tinyPoint N (τ ⟨b.1 + 3, by omega⟩ r)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hinner b) (by norm_num)
        _ = 2 * ∑ a : Fin 3, ∑ b : Fin (N - 3),
              ‖embed2ToD (d := d) (counterexamplePoints a (τ3 a r)) -
                tinyPoint N (τ ⟨b.1 + 3, by omega⟩ r)‖ ^ 2 := by rw [Finset.sum_comm]
    have hb4 : 0 ≤ ∑ a : Fin (N - 3), ∑ b : Fin (N - 3),
        ‖liftedPoints N d m ⟨a.1 + 3, by omega⟩ (σ ⟨a.1 + 3, by omega⟩ ⟨r.1, by omega⟩) -
          liftedPoints N d m ⟨b.1 + 3, by omega⟩ (σ ⟨b.1 + 3, by omega⟩ ⟨r.1, by omega⟩)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hb1]; linarith only [hcross, hb4]
  have hmmc := perm_cost_ge_mmc (τ3 1) (τ3 2)
  have hτ3_0 : ∀ r : Fin 3, τ3 0 r = r := fun r ↦ by
    change τ i₀ r = r; rw [hτ₀]; rfl
  have hsum_mmc : 3 * (13612991851 / 100000000) ≤
      ∑ r : Fin 3, tripleCostVal (τ3 0 r) (τ3 1 r) (τ3 2 r) := by
    simp_rw [hτ3_0]
    simp only [Fin.sum_univ_three] at hmmc ⊢; linarith only [hmmc]
  have hsum_cross : 6 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 -
      648 * (10 : ℝ) ^ (-6 : ℤ) ≤
      ∑ r : Fin 3, 2 * ((N - 3 : ℕ) : ℝ) *
        ((∑ a : Fin 3, ‖counterexamplePoints a (τ3 a r)‖ ^ 2) -
          108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_perm_norm_sq τ3]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have herr : 2 * ((N - 3 : ℕ) : ℝ) * (3 * (108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ)))) ≤
        648 * (10 : ℝ) ^ (-6 : ℤ) := by
      have h1 := sub_three_mul_div_le hN (324 * (10 : ℝ) ^ (-6 : ℤ)) (by positivity)
      calc 2 * ((N - 3 : ℕ) : ℝ) * (3 * (108 * ((10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))))
          = 2 * (((N - 3 : ℕ) : ℝ) * (324 * (10 : ℝ) ^ (-6 : ℤ) / (N : ℝ))) := by ring
        _ ≤ 2 * (324 * (10 : ℝ) ^ (-6 : ℤ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 648 * (10 : ℝ) ^ (-6 : ℤ) := by ring
    set M := ((N - 3 : ℕ) : ℝ)
    set C2 := counterexampleMoment2
    set E := (10 : ℝ) ^ (-6 : ℤ)
    linarith only [herr]
  have htot := Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hlow_r r
  rw [Finset.sum_add_distrib] at htot
  linarith only [h3_le, htot, hsum_mmc, hsum_cross]

private lemma not_hasMongeSolution_liftedMarginals {N d m : ℕ}
    (hN : 3 ≤ N) (hd : 2 ≤ d) (hm : 3 ≤ m) :
    ¬ @HasMongeSolution N d ⟨by omega⟩ quadraticMultiCost (liftedMarginals N d m) := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let i₀ : Fin N := ⟨0, by omega⟩
  rw [@hasMongeSolution_iff N d ⟨by omega⟩]
  rintro ⟨γ, hγ⟩
  obtain ⟨hmonge, hopt⟩ := isMongeSolution_iff.mp hγ
  change IsMongeMultiCoupling (fun i ↦ empiricalMeasure (liftedPoints N d m i)) γ at hmonge
  rw [@isMongeMultiCoupling_empiricalMeasure_iff_exists_perm N m d ⟨by omega⟩ ⟨by omega⟩
      (liftedPoints N d m) (liftedPoints_injective hN hd i₀)] at hmonge
  obtain ⟨σ, hσ₀, rfl⟩ := hmonge
  have hσ₀' : σ ⟨0, by omega⟩ = 1 := by
    have : (⟨0, by omega⟩ : Fin N) = 0 := Fin.ext rfl
    rw [this, hσ₀]
  have hle := hopt.integral_le (isMultiCoupling_liftedNonMongePlan hm)
    (integrable_of_isMultiCoupling_empiricalMeasure (isMultiCoupling_liftedNonMongePlan hm)
      quadraticMultiCost)
  rw [integral_permMultiPlan, smul_eq_mul] at hle
  have hmul : ∑ k : Fin m, quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i k)) ≤
      3 * (102041290439 / 750000000) +
        6 * ((N - 3 : ℕ) : ℝ) * counterexampleMoment2 +
        720 * (10 : ℝ) ^ (-6 : ℤ) :=
    (mul_le_mul_iff_right₀ (inv_pos.mpr hmpos)).mp
      (le_trans hle (integral_quadraticMultiCost_liftedNonMongePlan_le hN hd hm))
  have hlow3 : ∑ r : Fin 3,
      quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i ⟨r.1, by omega⟩)) ≤
      ∑ k : Fin m, quadraticMultiCost (fun i ↦ liftedPoints N d m i (σ i k)) := by
    rw [sum_fin_split hm]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by
      rw [quadraticMultiCost_apply]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h3_le := le_trans hlow3 hmul
  by_cases hmix : ∃ (r₀ : Fin 3) (j₀ : Fin N), ¬ (σ j₀ ⟨r₀.1, by omega⟩).1 < 3
  · exact lifted_perm_cost_false_of_mix hN hd hm σ hσ₀' h3_le hmix
  · push Not at hmix
    exact lifted_perm_cost_false_of_unmixed hN hd hm σ hσ₀' h3_le hmix

/-- For every $N \ge 3$, $d \ge 2$, and $m \ge 3$, there exist $m$-empirical marginals
$\mu_1, \dots, \mu_N$ in $\mathbb{R}^d$ (with $\mu_1$ strict $m$-empirical) for which the
multi-marginal optimal transport problem with `quadraticMultiCost` admits **no** Monge solution. -/
theorem not_hasMongeSolution_of_three_le {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d) (hm : 3 ≤ m) :
    ∃ μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)),
      μ ⟨0, by omega⟩ ∈ strictEmpiricalMeasures m d ∧
      (∀ i, μ i ∈ empiricalMeasures m d) ∧
      ¬ @HasMongeSolution N d ⟨by omega⟩ quadraticMultiCost μ := by
  let i₀ : Fin N := ⟨0, by omega⟩
  refine ⟨liftedMarginals N d m, ?_, fun i ↦ empiricalMeasure_mem_empiricalMeasures _,
    not_hasMongeSolution_liftedMarginals hN hd hm⟩
  rw [mem_strictEmpiricalMeasures_iff]
  exact ⟨liftedPoints N d m i₀, liftedPoints_injective hN hd i₀, rfl⟩

private def liftedDualPotential {d : ℕ} (i : Fin 3) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if y = embed2ToD (counterexamplePoints i 0) then dualCoeff i 0
  else if y = embed2ToD (counterexamplePoints i 1) then dualCoeff i 1
  else if y = embed2ToD (counterexamplePoints i 2) then dualCoeff i 2
  else 0

private lemma measurable_liftedDualPotential {d : ℕ} (i : Fin 3) :
    Measurable (liftedDualPotential (d := d) i) := by
  unfold liftedDualPotential
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

private lemma liftedDualPotential_apply_point {d m : ℕ} (hd : 2 ≤ d) (i : Fin 3) (k : Fin m) :
    liftedDualPotential (d := d) i (liftedPoints 3 d m i k) =
      if hk : k.1 < 3 then dualCoeff i ⟨k.1, hk⟩ else 0 := by
  by_cases hk : k.1 < 3
  · simp only [liftedPoints, hk, i.2, ↓reduceDIte]
    have hinj : Function.Injective
        (fun r : Fin 3 ↦ embed2ToD (d := d) (counterexamplePoints i r)) :=
      fun r s hrs ↦ counterexamplePoints_injective_coord0 i r s <| by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) hrs
        rwa [embed2ToD_coord0 hd, embed2ToD_coord0 hd] at h0
    have hfin : (⟨k.1, hk⟩ : Fin 3) = 0 ∨ (⟨k.1, hk⟩ : Fin 3) = 1 ∨
        (⟨k.1, hk⟩ : Fin 3) = 2 := by
      match k.1, hk with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr rfl)
    rcases hfin with hr | hr | hr
    · rw [hr]; simp [liftedDualPotential]
    · rw [hr]; simp [liftedDualPotential, hinj.ne (by decide : (1 : Fin 3) ≠ 0)]
    · rw [hr]; simp [liftedDualPotential, hinj.ne (by decide : (2 : Fin 3) ≠ 0),
        hinj.ne (by decide : (2 : Fin 3) ≠ 1)]
  · simp only [liftedPoints, hk, ↓reduceDIte]
    have hne : ∀ r : Fin 3, farPoint (d := d) (k.1 - 3) ≠ embed2ToD (counterexamplePoints i r) := by
      intro r heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) heq
      rw [farPoint_coord0 hd, embed2ToD_coord0 hd] at h0
      have hb := abs_le.mp (counterexamplePoints_coord0_abs_le i r)
      have : (0 : ℝ) ≤ ((k.1 - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    simp [liftedDualPotential, hne 0, hne 1, hne 2]

private lemma liftedDualPotential_le_150 {d : ℕ} (i : Fin 3) (y : EuclideanSpace ℝ (Fin d)) :
    liftedDualPotential i y ≤ 150 := by
  unfold liftedDualPotential dualCoeff; split_ifs <;> fin_cases i <;> norm_num

private lemma isOptimalMultiCoupling_liftedNonMongePlan_three {d m : ℕ}
    (hd : 2 ≤ d) (hm : 3 ≤ m) :
    IsOptimalMultiCoupling quadraticMultiCost (liftedMarginals 3 d m)
      (liftedNonMongePlan 3 d m hm) := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  unfold liftedMarginals
  rw [isOptimalMultiCoupling_empiricalMeasure_iff]
  refine ⟨isMultiCoupling_liftedNonMongePlan hm, fun γ' hγ' ↦ ?_⟩
  have hsupp : ∀ᵐ z ∂γ', ∀ i : Fin 3, z i ∈ Set.range (liftedPoints 3 d m i) := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    have hmeas : MeasurableSet (Set.range (liftedPoints 3 d m i))ᶜ :=
      (Set.finite_range (liftedPoints 3 d m i)).isClosed.measurableSet.compl
    change γ' (Function.eval i ⁻¹' (Set.range (liftedPoints 3 d m i))ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply i) hmeas, hγ'.marginal_eq i,
      empiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_apply hmeas]
    simp [Set.indicator_of_notMem]
  have hae_le : (fun z : Fin 3 → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin 3, liftedDualPotential i (z i)) ≤ᵐ[γ'] quadraticMultiCost := by
    filter_upwards [hsupp] with z hz
    choose k hk using hz
    have hz_eq : ∀ i : Fin 3, z i = liftedPoints 3 d m i (k i) := fun i ↦ (hk i).symm
    have hz_fun : z = fun i ↦ liftedPoints 3 d m i (k i) := funext hz_eq
    rw [hz_fun]; simp_rw [liftedDualPotential_apply_point hd]
    by_cases hall_lo : ∀ i : Fin 3, (k i).1 < 3
    · have hk0 := hall_lo 0; have hk1 := hall_lo 1; have hk2 := hall_lo 2
      simp only [hk0, hk1, hk2, ↓reduceDIte, Fin.sum_univ_three]
      have hcost : quadraticMultiCost (fun i ↦ liftedPoints 3 d m i (k i)) =
          tripleCostVal ⟨(k 0).1, hk0⟩ ⟨(k 1).1, hk1⟩ ⟨(k 2).1, hk2⟩ := by
        rw [tripleCostVal, quadraticMultiCost_apply, quadraticMultiCost_apply]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have ha : liftedPoints 3 d m a (k a) =
            embed2ToD (counterexampleAtom ⟨(k 0).1, hk0⟩ ⟨(k 1).1, hk1⟩ ⟨(k 2).1, hk2⟩ a) := by
          fin_cases a <;> simp [liftedPoints, hk0, hk1, hk2, counterexampleAtom]
        have hb : liftedPoints 3 d m b (k b) =
            embed2ToD (counterexampleAtom ⟨(k 0).1, hk0⟩ ⟨(k 1).1, hk1⟩ ⟨(k 2).1, hk2⟩ b) := by
          fin_cases b <;> simp [liftedPoints, hk0, hk1, hk2, counterexampleAtom]
        rw [ha, hb, norm_embed2ToD_sub_sq hd]
      rw [hcost]; exact dualCoeff_le_tripleCostVal _ _ _
    · by_cases hall_hi : ∀ i : Fin 3, ¬ (k i).1 < 3
      · simp only [Fin.sum_univ_three, hall_hi 0, hall_hi 1, hall_hi 2, ↓reduceDIte, add_zero]
        rw [quadraticMultiCost_apply]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · push Not at hall_lo hall_hi
        obtain ⟨i_hi, hi_hi⟩ := hall_lo
        obtain ⟨i_lo, hi_lo⟩ := hall_hi
        have hi_hi' : ¬ (k i_hi).1 < 3 := Nat.not_lt.mpr hi_hi
        have hlhs : (∑ i : Fin 3, if hk : (k i).1 < 3 then dualCoeff i ⟨(k i).1, hk⟩ else 0) ≤
            450 := by
          calc (∑ i : Fin 3, if hk : (k i).1 < 3 then dualCoeff i ⟨(k i).1, hk⟩ else 0)
              ≤ ∑ _i : Fin 3, (150 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                rw [← liftedDualPotential_apply_point hd]; exact liftedDualPotential_le_150 i _
            _ = 450 := by simp; norm_num
        have hrhs : (1980050 : ℝ) ≤
            quadraticMultiCost (fun i ↦ liftedPoints 3 d m i (k i)) := by
          rw [quadraticMultiCost_apply]
          have hpair : (1980050 : ℝ) ≤
              ‖liftedPoints 3 d m i_lo (k i_lo) - liftedPoints 3 d m i_hi (k i_hi)‖ ^ 2 +
              ‖liftedPoints 3 d m i_hi (k i_hi) - liftedPoints 3 d m i_lo (k i_lo)‖ ^ 2 := by
            rw [norm_sub_rev (liftedPoints 3 d m i_hi (k i_hi))]
            linarith [low_high_dist_sq_ge (le_refl 3) hd (i := i_lo) (j := i_hi) hi_lo hi_hi']
          have hne : i_lo ≠ i_hi := fun h ↦ hi_hi' (h ▸ hi_lo)
          have h1 := Finset.single_le_sum (f := fun b : Fin 3 ↦
              ‖liftedPoints 3 d m i_lo (k i_lo) - liftedPoints 3 d m b (k b)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i_hi)
          have h2 := Finset.single_le_sum (f := fun b : Fin 3 ↦
              ‖liftedPoints 3 d m i_hi (k i_hi) - liftedPoints 3 d m b (k b)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i_lo)
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i_lo),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i_hi⟩)]
          have hrest : 0 ≤ ∑ a ∈ (Finset.univ.erase i_lo).erase i_hi, ∑ b : Fin 3,
              ‖liftedPoints 3 d m a (k a) - liftedPoints 3 d m b (k b)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith only [hpair, h1, h2, hrest]
        linarith only [hlhs, hrhs]
  have hint_dual_i : ∀ i : Fin 3, Integrable (fun z ↦ liftedDualPotential i (z i)) γ' := fun i ↦
    integrable_of_isMultiCoupling_empiricalMeasure hγ' _
  have hdual_int : ∫ z, (∑ i : Fin 3, liftedDualPotential i (z i)) ∂γ' =
      (m : ℝ)⁻¹ * (3 * (102041290439 / 750000000)) := by
    rw [integral_finsetSum _ fun i _ ↦ hint_dual_i i]
    have hterm : ∀ i : Fin 3, ∫ z, liftedDualPotential i (z i) ∂γ' =
        (m : ℝ)⁻¹ * ∑ r : Fin 3, dualCoeff i r := fun i ↦ by
      rw [hγ'.integral_comp_eval i (f := liftedDualPotential i)
        (measurable_liftedDualPotential i).aestronglyMeasurable,
        integral_empiricalMeasure, smul_eq_mul, sum_fin_split hm]
      simp_rw [liftedDualPotential_apply_point hd]
      have hlo : ∀ r : Fin 3, (if hk : (⟨r.1, by omega⟩ : Fin m).1 < 3 then
          dualCoeff i ⟨(⟨r.1, by omega⟩ : Fin m).1, hk⟩ else 0) = dualCoeff i r := fun r ↦ by
        simp [r.2]
      have hhi : ∀ r : Fin (m - 3), (if hk : (⟨r.1 + 3, by omega⟩ : Fin m).1 < 3 then
          dualCoeff i ⟨(⟨r.1 + 3, by omega⟩ : Fin m).1, hk⟩ else 0) = 0 := fun r ↦ by
        have hnot : ¬ (⟨r.1 + 3, by omega⟩ : Fin m).1 < 3 := by dsimp; omega
        simp [hnot]
      simp_rw [hlo, hhi, Finset.sum_const_zero, add_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum := dualCoeff_sum_eq
    have hsum3 : ∑ i : Fin 3, ∑ r : Fin 3, dualCoeff i r = 3 * (102041290439 / 750000000) := by
      linarith only [hsum]
    rw [hsum3]
  have hcost_opt : ∫ z, quadraticMultiCost z ∂liftedNonMongePlan 3 d m hm =
      (m : ℝ)⁻¹ * (3 * (102041290439 / 750000000)) := by
    rw [integral_liftedNonMongePlan_quadraticMultiCost hm]
    have hlow : ∀ s : Fin 6, quadraticMultiCost (liftedLowAtom 3 d m hm s) =
        tripleCostVal (sixTriples s).1 (sixTriples s).2.1 (sixTriples s).2.2 := fun s ↦ by
      rw [tripleCostVal, quadraticMultiCost_apply, quadraticMultiCost_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have ha : liftedLowAtom 3 d m hm s a =
          embed2ToD (counterexampleAtom (sixTriples s).1 (sixTriples s).2.1
            (sixTriples s).2.2 a) := by
        fin_cases a <;> simp [liftedLowAtom, liftedPoints, counterexampleAtom]
      have hb : liftedLowAtom 3 d m hm s b =
          embed2ToD (counterexampleAtom (sixTriples s).1 (sixTriples s).2.1
            (sixTriples s).2.2 b) := by
        fin_cases b <;> simp [liftedLowAtom, liftedPoints, counterexampleAtom]
      rw [ha, hb, norm_embed2ToD_sub_sq hd]
    simp_rw [hlow, sum_sixTriples_cost]; field_simp [hmpos.ne']; ring
  calc ∫ z, quadraticMultiCost z ∂liftedNonMongePlan 3 d m hm
      = (m : ℝ)⁻¹ * (3 * (102041290439 / 750000000)) := hcost_opt
    _ = ∫ z, (∑ i : Fin 3, liftedDualPotential i (z i)) ∂γ' := hdual_int.symm
    _ ≤ ∫ z, quadraticMultiCost z ∂γ' :=
        integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hint_dual_i i)
          (integrable_of_isMultiCoupling_empiricalMeasure hγ' quadraticMultiCost) hae_le

private lemma barycentric_counterexample_three {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) :
    (∀ i : Fin 3, liftedMarginals 3 d m i ∈ strictEmpiricalMeasures m d) ∧
    (∀ i : Fin 3, liftedMarginals 3 d m i ∈ empiricalMeasures m d) ∧
    IsWassersteinBarycenter (liftedMarginals 3 d m)
      ((liftedNonMongePlan 3 d m hm).map (fun x ↦ (3 : ℝ)⁻¹ • ∑ i : Fin 3, x i)) := by
  have : NeZero m := ⟨by omega⟩
  have hμ_strict : ∀ i : Fin 3, liftedMarginals 3 d m i ∈ strictEmpiricalMeasures m d := fun i ↦ by
    rw [mem_strictEmpiricalMeasures_iff]
    exact ⟨liftedPoints 3 d m i, liftedPoints_injective (le_refl 3) hd i, rfl⟩
  have hμ_emp : ∀ i : Fin 3, liftedMarginals 3 d m i ∈ empiricalMeasures m d :=
    fun i ↦ strictEmpiricalMeasures_subset_empiricalMeasures m d (hμ_strict i)
  have hμ_prob : ∀ i : Fin 3, IsProbabilityMeasure (liftedMarginals 3 d m i) :=
    fun i ↦ by dsimp [liftedMarginals]; infer_instance
  have hμ_mem : ∀ i : Fin 3, MemLp id 2 (liftedMarginals 3 d m i) :=
    fun i ↦ by dsimp [liftedMarginals]; exact memLp_id_two_empiricalMeasure _
  exact ⟨hμ_strict, hμ_emp, isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling hμ_mem
    (isOptimalMultiCoupling_liftedNonMongePlan_three hd hm)⟩

/-- For every $d \ge 2$ and $m \ge 3$, the set `strictEmpiricalMeasures m d` of strict
$m$-empirical measures on $\mathbb{R}^d$ is **not** barycentrically convex. -/
theorem not_isBarycentricallyConvex_strictEmpiricalMeasures {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) :
    ¬ IsBarycentricallyConvex (strictEmpiricalMeasures m d) := by
  intro hconv
  rw [isBarycentricallyConvex_iff] at hconv
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hμ_strict, hμ_emp, hbary⟩ := barycentric_counterexample_three hd hm
  have hmem_strict := hconv 3 (liftedMarginals 3 d m) hμ_strict _ hbary
  exact not_hasMongeSolution_liftedMarginals (le_refl 3) hd hm
    (hasMongeSolution_of_empirical_isWassersteinBarycenter hμ_emp (hμ_strict 0) hbary
      (strictEmpiricalMeasures_subset_empiricalMeasures m d hmem_strict))

/-- For every $d \ge 2$ and $m \ge 3$, the set `empiricalMeasures m d` of $m$-empirical measures
on $\mathbb{R}^d$ is **not** barycentrically convex. -/
theorem not_isBarycentricallyConvex_empiricalMeasures {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) :
    ¬ IsBarycentricallyConvex (empiricalMeasures m d) := by
  intro hconv
  rw [isBarycentricallyConvex_iff] at hconv
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hμ_strict, hμ_emp, hbary⟩ := barycentric_counterexample_three hd hm
  have hmem_emp := hconv 3 (liftedMarginals 3 d m) hμ_emp _ hbary
  exact not_hasMongeSolution_liftedMarginals (le_refl 3) hd hm
    (hasMongeSolution_of_empirical_isWassersteinBarycenter hμ_emp (hμ_strict 0) hbary hmem_emp)

end Papers.arxiv_2401_12417
