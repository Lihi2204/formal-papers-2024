module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v2),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.GaussianTesting
public import Papers.arxiv_2408_06166.MarkovGenerator
public import Papers.arxiv_2408_06166.NonAdaptiveHypercube
public import Papers.arxiv_2408_06166.SphereAttack
public import Papers.arxiv_2408_06166.SphereAttackOne

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Main Theorems and Geometric Corollaries for `arXiv:2408.06166v2`

This module presents the unified main theorems, geometric Minkowski-sum corollaries, Section 2
counterexamples, and joint intended-domain inhabitation checks of Gleb Smirnov, *Detecting
adversarial attacks on random samples* (`arXiv:2408.06166v2`).

Specifically, we unify the dimension cases `n = 1` (`SphereAttackOne`) and `2 ≤ n` (`SphereAttack`)
for adaptive `ℓ₂` sphere attacks (Proposition 3 / `\label{t_sphere}`) and Gaussian Minkowski-sum
sphere volume bounds (Corollary 2) across all `1 ≤ n`, re-export unified Proposition 1
(`\label{t_main}`), Proposition 2 (`\label{t_cube}`), and Corollary 1 (`= Proposition \ref{t_cube}`)
phase transitions, verify joint non-vacuity on concrete intended-domain parameters, and formalize
explicit counterexamples showing why the unrefined Section 2 construction attains equality at
`Ω = closedBall 0 (R / 2)` and has empty `(n - 2)`-sphere intersections when `n = 1`.

## Main declarations

* `Papers.«arxiv-2408.06166».exists_sphere_attack` and
  `Papers.«arxiv-2408.06166».exists_sphere_attack_rv`: adaptive `ℓ₂`-sphere attack undetectability
  for all dimensions `1 ≤ n` and radii `0 < R` (Proposition 3, `\label{t_sphere}`).
* `Papers.«arxiv-2408.06166».add_measureReal_sphere_gt`: Gaussian Minkowski-sum volume lower bound
  `1 - γ(B_{R/2}) < γ(Ωᶜ) + γ(Ω + S_R)` for all `1 ≤ n`, `0 < R`, and Borel `Ω` (Corollary 2).
* `Papers.«arxiv-2408.06166».proposition_sparse_attacks`: combined phase-transition statement for
  sparse ternary perturbations `{-a, 0, a}^n` (Proposition 1, `\label{t_main}`).
* `Papers.«arxiv-2408.06166».proposition_hypercube` and
  `Papers.«arxiv-2408.06166».corollary_hypercube_minkowski`: combined phase-transition and
  Gaussian Minkowski-sum statements for hypercube vertex perturbations `{-a, a}^n` at scale
  `a = c / √(ln n)` (Proposition 2, `\label{t_cube}`, and Corollary 1).
* `Papers.«arxiv-2408.06166».section2_sphere_attack_ball_eq`,
  `Papers.«arxiv-2408.06166».unrefinedSphereAttackKernel`,
  `Papers.«arxiv-2408.06166».unrefinedSphereAttackKernel_apply_sphere_eq_one`,
  `Papers.«arxiv-2408.06166».unrefined_sphere_attack_closedBall_eq`, and
  `Papers.«arxiv-2408.06166».section2_one_dim_sphere_intersection_empty`: explicit Section 2
  counterexamples witnessing equality `FNR + FAR = 1 - γ(B_{R/2})` for every Section 2 kernel at
  `Ω = ball 0 (R / 2)` (and for `unrefinedSphereAttackKernel` at `Ω = closedBall 0 (R / 2)`) and
  empty `1`-dimensional sphere intersection (`README.md#formalization-notes`).
* `Papers.«arxiv-2408.06166».joint_main_theorems_nonvacuous`: simultaneous concrete inhabitation of
  Proposition 1's parameter window and Proposition 3's sphere attack at `n = 2`, `a = 2`,
  `ε = 1 / 100`, `R = 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06166v2`):

* Section 1 (`\label{intro}`):
  - Proposition 1 (`\label{t_main}`, lines 206–235): `proposition_sparse_attacks`.
  - Proposition 2 (`\label{t_cube}`, lines 246–271): `proposition_hypercube`.
  - Corollary 1 (`= Proposition \ref{t_cube}`, lines 276–297): `corollary_hypercube_minkowski`.
  - Corollary 2 (`= Proposition \ref{t_sphere}`, lines 300–314): `add_measureReal_sphere_gt`.
* Section 2 (`\label{ell2}`):
  - Proposition 3 (`\label{t_sphere}`, lines 346–369): `exists_sphere_attack`,
    `exists_sphere_attack_rv`.
-/

public section

namespace Papers.arxiv_2408_06166

open Filter MeasureTheory Metric Set Topology
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

section SphereUnified

/-- Adaptive `ℓ₂`-sphere attack undetectability for every positive dimension `1 ≤ n` and radius
`0 < R` (Proposition 3, `\label{t_sphere}`): there exists an adaptive Markov attack kernel `κ`
taking perturbations on `Metric.sphere 0 R` almost surely such that for every Borel acceptance
region `Ω`, `1 - γ(B_{R/2}) < falseNegativeRate γ κ Ω + falseAlarmRate γ Ω`. -/
theorem exists_sphere_attack {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      IsMarkovKernel κ ∧
      (∀ x, κ x {x' | x' - x ∈ Metric.sphere 0 R} = 1) ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
        1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 (R / 2)) <
          falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ Ω +
            falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact exists_sphere_attack_of_one hR
  · exact exists_sphere_attack_of_two_le hgt hR

/-- Strict Minkowski-sum Gaussian volume inequality for Euclidean spheres across all positive
dimensions `1 ≤ n` and radii `0 < R` (Corollary 2, `= Proposition \ref{t_sphere}`):
for every Borel set `Ω ⊆ EuclideanSpace ℝ (Fin n)`,
`1 - γ(B_{R/2}) < γ(Ωᶜ) + γ(Ω + S_R)`. -/
theorem add_measureReal_sphere_gt {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 (R / 2)) <
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real Ωᶜ +
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Ω + Metric.sphere 0 R) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact add_measureReal_sphere_gt_of_one hR hΩ
  · exact add_measureReal_sphere_gt_of_two_le hgt hR hΩ

/-- Random-variable formulation of Proposition 3 (`\label{t_sphere}`) across all dimensions
`1 ≤ n` and radii `0 < R`: on the canonical product sample space `W = E × E`, there exist a
probability measure `P`, a standard Gaussian vector `X`, and an adaptive perturbation `θ` with
`θ ω ∈ S_R` almost surely forcing `1 - γ(B_{R/2}) < P(X + θ ∈ Ω) + P(X ∉ Ω)` across every Borel
`Ω`. -/
theorem exists_sphere_attack_rv {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (_ : IsProbabilityMeasure P)
      (X θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P ∧
      (∀ᵐ ω ∂P, θ ω ∈ Metric.sphere 0 R) ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
        1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 (R / 2)) <
          P.real {ω | X ω + θ ω ∈ Ω} + P.real {ω | X ω ∉ Ω} := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  obtain ⟨κ, hmarkov, hsupp, hgt⟩ := exists_sphere_attack hn hR
  have : IsMarkovKernel κ := hmarkov
  let P : Measure (E × E) := γ ⊗ₘ κ
  have hP : IsProbabilityMeasure P := inferInstance
  refine ⟨P, hP, Prod.fst, fun p ↦ p.2 - p.1, ?_, ?_, ?_⟩
  · refine ⟨measurable_fst.aemeasurable, ?_⟩
    exact Measure.fst_compProd γ κ
  · have hmeas : MeasurableSet {p : E × E | p.2 - p.1 ∈ Metric.sphere (0 : E) R} :=
      (continuous_snd.sub continuous_fst).measurable isClosed_sphere.measurableSet
    refine Measure.ae_compProd_of_ae_ae hmeas (ae_of_all _ fun x ↦ ?_)
    have hSx : MeasurableSet {x' : E | x' - x ∈ Metric.sphere (0 : E) R} :=
      (continuous_sub_right x).measurable isClosed_sphere.measurableSet
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hSx).mpr (hsupp x)
  · intro Ω hΩ
    have hfnr : P.real {ω | Prod.fst ω + (ω.2 - ω.1) ∈ Ω} = falseNegativeRate γ κ Ω := by
      have hset : {ω : E × E | Prod.fst ω + (ω.2 - ω.1) ∈ Ω} = Prod.snd ⁻¹' Ω := by
        ext p; simp
      have hsnd : P.map Prod.snd = γ.bind κ := Measure.snd_compProd γ κ
      rw [hset, falseNegativeRate_def, measureReal_def, measureReal_def, ← hsnd,
        Measure.map_apply measurable_snd hΩ]
    have hfar : P.real {ω | Prod.fst ω ∉ Ω} = falseAlarmRate γ Ω := by
      have hset : {ω : E × E | Prod.fst ω ∉ Ω} = Prod.fst ⁻¹' Ωᶜ := rfl
      have hmp : P.map Prod.fst = γ := Measure.fst_compProd γ κ
      rw [hset, falseAlarmRate_def, measureReal_def, measureReal_def, ← hmp,
        Measure.map_apply measurable_fst hΩ.compl]
    rw [hfnr, hfar]
    exact hgt Ω hΩ

end SphereUnified

section PhaseTransitions

/-- **Proposition 1 (Sparse attacks, `\label{t_main}`)**: for `a > 0` and `ε > 0` with
`0 < thresholdG a - ε` and `thresholdG a + ε < 1`:
1. Against sparse ternary perturbations `θ ∈ sparsePerturbationSet n a (thresholdG a - ε)`,
   every `α > 0` admits Borel tests `Ω n` whose Type I and worst-case adaptive Type II error
   rates are both at most `α` for all sufficiently large `n`.
2. Slightly above the threshold at sparsity `thresholdG a + ε`, there exist `C > 0` and adaptive
   Markov attacks in `sparsePerturbationSet n a (thresholdG a + ε)` for every `n > 0` such that
   every Borel test `Ω` satisfies
   `falseNegativeRate γ κ Ω + falseAlarmRate γ Ω > 1 - C exp(-n ε²)`, where every perturbation has
   sparsity ratio `< thresholdG a + ε < 1` (so at least one coordinate is nonzero). -/
theorem proposition_sparse_attacks {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hlo : 0 < thresholdG a - ε) (hhi : thresholdG a + ε < 1) :
    (∀ α : ℝ, 0 < α →
      ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
        (∀ n, MeasurableSet (Ω n)) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) (Ω n) ≤ α ∧
          ∀ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
            IsMarkovKernel κ →
            (∀ x, κ x {x' | x' - x ∈ sparsePerturbationSet n a (thresholdG a - ε)} = 1) →
            falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ (Ω n) ≤ α) ∧
    (∃ C > 0, ∀ n : ℕ, 0 < n →
      ∃ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        IsMarkovKernel κ ∧
        (∀ x, κ x {x' | x' - x ∈ sparsePerturbationSet n a (thresholdG a + ε)} = 1) ∧
        (∀ θ ∈ sparsePerturbationSet n a (thresholdG a + ε), θ ≠ 0) ∧
        ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
          1 - C * Real.exp (-(n : ℝ) * ε ^ 2) <
            falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ Ω +
              falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω) := by
  refine ⟨fun _ hα ↦ exists_test_sparse_of_lt_thresholdG_sub ha hε hlo hα, ?_⟩
  obtain ⟨C, hC, hattack⟩ := exists_sparse_attack_gt_one_sub_bigO ha hε
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨κ, hmarkov, hsupp, hgt⟩ := hattack n hn
  refine ⟨κ, hmarkov, hsupp, fun θ hθ hθ0 ↦ ?_, hgt⟩
  have hsr := (mem_sparsePerturbationSet_iff.mp hθ).2
  rw [hθ0, sparsityRatio_zero hn] at hsr
  linarith

/-- **Proposition 2 (Hypercube, `\label{t_cube}`)**: at scaling `a = c / √(ln n)` over
`hypercubePerturbationSet n (c / √(ln n))`:
1. If `c > π`, consistent Borel hypothesis testing is possible for every `α > 0` for all
   sufficiently large `n`.
2. If `0 < c < π / √2`, there exists `C > 0` such that for all `n ≥ 2`, an adaptive attack forces
   `falseNegativeRate γ κ Ω + falseAlarmRate γ Ω > 1 - C * n ^ (1 - π^2 / (2 c^2))` for every
   Borel test `Ω`. -/
theorem proposition_hypercube :
    (∀ {c α : ℝ}, Real.pi < c → 0 < α →
      ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
        (∀ n, MeasurableSet (Ω n)) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) (Ω n) ≤ α ∧
          ∀ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
            IsMarkovKernel κ →
            (∀ x,
              κ x {x' | x' - x ∈
                hypercubePerturbationSet n (c / Real.sqrt (Real.log n))} = 1) →
            falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ (Ω n) ≤ α) ∧
    (∀ {c : ℝ}, 0 < c → c < Real.pi / Real.sqrt 2 →
      ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
        ∃ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
          IsMarkovKernel κ ∧
          (∀ x,
            κ x {x' | x' - x ∈
              hypercubePerturbationSet n (c / Real.sqrt (Real.log n))} = 1) ∧
          ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
            1 - C * (n : ℝ) ^ (1 - Real.pi ^ 2 / (2 * c ^ 2)) <
              falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ Ω +
                falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω) :=
  ⟨fun hc hα ↦ exists_test_hypercube_of_pi_lt hc hα,
    fun hc0 hc ↦ exists_hypercube_attack_gt_one_sub_rpow hc0 hc⟩

/-- **Corollary 1 (`= Proposition \ref{t_cube}`)**: Minkowski-sum Gaussian volume formulation for
`hypercubePerturbationSet n (c / √(ln n))`:
1. If `c > π`, then for every `α > 0` there exist Borel `Ω n` such that eventually in `n`,
   `γ((Ω n)ᶜ) ≤ α` and `γ(Ω n + Θ) ≤ α`.
2. If `0 < c < π / √2`, there exists `C > 0` such that for every `n ≥ 2` and every Borel `Ω`,
   `γ(Ωᶜ) + γ(Ω + Θ) > 1 - C * n ^ (1 - π^2 / (2 c^2))`. -/
theorem corollary_hypercube_minkowski :
    (∀ {c α : ℝ}, Real.pi < c → 0 < α →
      ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
        (∀ n, MeasurableSet (Ω n)) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Ω n)ᶜ ≤ α ∧
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real
            (Ω n + hypercubePerturbationSet n (c / Real.sqrt (Real.log n))) ≤ α) ∧
    (∀ {c : ℝ}, 0 < c → c < Real.pi / Real.sqrt 2 →
      ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
        ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
          1 - C * (n : ℝ) ^ (1 - Real.pi ^ 2 / (2 * c ^ 2)) <
            (stdGaussian (EuclideanSpace ℝ (Fin n))).real Ωᶜ +
              (stdGaussian (EuclideanSpace ℝ (Fin n))).real
                (Ω + hypercubePerturbationSet n (c / Real.sqrt (Real.log n)))) :=
  ⟨fun hc hα ↦ exists_borel_test_hypercubePerturbationSet hc hα,
    fun hc0 hc ↦ add_measureReal_hypercubePerturbationSet_gt hc0 hc⟩

end PhaseTransitions

section ErrataAndSanity

/-- Section 2 `n = 1` intersection degeneracy witness: for `n = 1`, `R = 2`, and `x = coord(3)`
(norm `3 ≠ R / 2`), there is no point `y` satisfying both `‖y‖ = ‖x‖` and `‖y - x‖ = R`. -/
theorem section2_one_dim_sphere_intersection_empty :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 : ℝ))
    ¬ ∃ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = ‖x‖ ∧ ‖y - x‖ = 2 := by
  intro x ⟨y, hy_norm, hy_dist⟩
  have hnorm_x : ‖x‖ = 3 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton, x]
    rw [show (3 : ℝ) ^ 2 = 3 ^ 2 by rfl, Real.sqrt_sq (by norm_num)]
  have hnorm_y : ‖y‖ = |y 0| := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton]
    exact Real.sqrt_sq_eq_abs (y 0)
  have hnorm_diff : ‖y - x‖ = |y 0 - 3| := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs, Finset.sum_singleton, x]
    exact Real.sqrt_sq_eq_abs (y 0 - 3)
  have hy_abs : |y 0| = 3 := by linarith
  have hdiff_abs : |y 0 - 3| = 2 := by linarith
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3) |>.mp hy_abs with hy3 | hym3
  · rw [hy3] at hdiff_abs; norm_num at hdiff_abs
  · rw [hym3] at hdiff_abs; norm_num at hdiff_abs

/-- The unrefined Section 2 sphere attack kernel (`2 ≤ n`), following `sphereIntersectionKernel`
outside `closedBall 0 (R / 2)` and stepping radially outward by distance `R` inside
`closedBall 0 (R / 2)`. -/
noncomputable def unrefinedSphereAttackKernel (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact Kernel.piecewise
    (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := R / 2))
    (Kernel.deterministic (outwardSphereStep hn R) (measurable_outwardSphereStep hn R))
    (sphereIntersectionKernel n hn R)

/-- Unfolding identity for `unrefinedSphereAttackKernel` evaluated at `x`. -/
theorem unrefinedSphereAttackKernel_def (n : ℕ) (hn : 2 ≤ n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    unrefinedSphereAttackKernel n hn R x =
      by
        classical
        exact if x ∈ closedBall 0 (R / 2) then
          Measure.dirac (outwardSphereStep hn R x)
        else
          sphereIntersectionKernel n hn R x := by
  classical
  unfold unrefinedSphereAttackKernel
  rw [Kernel.piecewise_apply]
  by_cases hx : x ∈ closedBall 0 (R / 2)
  · rw [ite_eq_left hx, ite_eq_left hx]; rfl
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- `unrefinedSphereAttackKernel` is a Markov kernel. -/
instance instIsMarkovKernelUnrefinedSphereAttackKernel (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    IsMarkovKernel (unrefinedSphereAttackKernel n hn R) := by
  classical
  unfold unrefinedSphereAttackKernel
  infer_instance

/-- For `0 < R`, `unrefinedSphereAttackKernel n hn R x` concentrates on perturbations in
`Metric.sphere 0 R` for every `x`. -/
theorem unrefinedSphereAttackKernel_apply_sphere_eq_one {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) :
    unrefinedSphereAttackKernel n hn R x {x' | x' - x ∈ Metric.sphere 0 R} = 1 := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x' | x' - x ∈ Metric.sphere 0 R}
  have hS : MeasurableSet S := (continuous_sub_right x).measurable isClosed_sphere.measurableSet
  rw [unrefinedSphereAttackKernel_def]
  by_cases hx : x ∈ closedBall 0 (R / 2)
  · rw [ite_eq_left hx, Measure.dirac_apply' _ hS,
      Set.indicator_of_mem (show outwardSphereStep hn R x ∈ S from
        mem_sphere_zero_iff_norm.mpr (norm_outwardSphereStep_sub hn hR.le x)),
      Pi.one_apply]
  · rw [ite_eq_right hx]
    have hx_gt : R / 2 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
    exact sphereIntersectionKernel_apply_sphere_eq_one hn hR.le hx_gt

/-- Universal Section 2 boundary equality on `Ω = Metric.ball 0 (R / 2)`
(`README.md#formalization-notes`): for
**every** Markov kernel `κ` on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) that takes perturbations on
`Metric.sphere 0 R` almost surely inside `Metric.closedBall 0 (R / 2)` and agrees with
`sphereIntersectionKernel n hn R` outside `Metric.closedBall 0 (R / 2)` (matching the Section 2
proof recipe on `main.tex` line 363 regardless of how `X'` is chosen at distance `R` from `X`
inside `B_{R/2}`), the reverse triangle inequality forces `κ x (ball 0 (R / 2)) = 0` everywhere,
so `FNR + FAR = 1 - γ(closedBall 0 (R / 2))` rather than strict inequality `>`. -/
theorem section2_sphere_attack_ball_eq {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} [IsMarkovKernel κ]
    (hsphere : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 2),
      κ x {x' | x' - x ∈ Metric.sphere 0 R} = 1)
    (houtside : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 2),
      κ x = sphereIntersectionKernel n hn R x) :
    falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ (Metric.ball 0 (R / 2)) +
      falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) (Metric.ball 0 (R / 2)) =
      1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 (R / 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  let U : Set E := Metric.ball 0 (R / 2)
  let B₀ : Set E := Metric.closedBall 0 (R / 2)
  have hE : Nontrivial E := nontrivial_euclideanSpace_of_pos (by omega)
  have hU : MeasurableSet U := measurableSet_ball
  have hB₀ : MeasurableSet B₀ := measurableSet_closedBall
  have hfnr0 : falseNegativeRate γ κ U = 0 := by
    rw [falseNegativeRate_def, Measure.real, Measure.bind_apply hU κ.aemeasurable]
    have hzero : ∀ x : E, κ x U = 0 := fun x ↦ by
      by_cases hx : x ∈ B₀
      · have hSx : MeasurableSet {x' : E | x' - x ∈ Metric.sphere 0 R} :=
          (continuous_sub_right x).measurable isClosed_sphere.measurableSet
        have hcompl : κ x {x' : E | x' - x ∈ Metric.sphere 0 R}ᶜ = 0 :=
          (prob_compl_eq_zero_iff hSx).mpr (hsphere x hx)
        have hsub : U ⊆ {x' : E | x' - x ∈ Metric.sphere 0 R}ᶜ := fun x' hx'U hx'S ↦ by
          have hnorm_lt : ‖x'‖ < R / 2 := by simpa [U, mem_ball_zero_iff] using hx'U
          have hnorm_le : ‖x‖ ≤ R / 2 := by simpa [B₀, mem_closedBall_zero_iff] using hx
          have hnorm_sub : ‖x' - x‖ = R := by simpa [mem_sphere_zero_iff_norm] using hx'S
          have htri : ‖x' - x‖ ≤ ‖x'‖ + ‖x‖ := by
            simpa [sub_eq_add_neg] using norm_add_le x' (-x)
          linarith
        exact measure_mono_null hsub hcompl
      · rw [houtside x hx, sphereIntersectionKernel_apply,
          Measure.map_apply (measurable_sphereStepMap hn R x) hU]
        have hempty : sphereStepMap hn R x ⁻¹' U = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hw
          have hlt : ‖sphereStepMap hn R x w‖ < R / 2 := by simpa [U, mem_ball_zero_iff] using hw
          rw [norm_sphereStepMap hn hR.le] at hlt
          exact hx (mem_closedBall_zero_iff.mpr hlt.le)
        rw [hempty, measure_empty]
    simp [hzero]
  have hball_eq_closedBall : γ.real U = γ.real B₀ := by
    let C : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
    let φ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C * Real.exp (-‖x‖ ^ 2 / 2))
    have hγ : γ = (volume : Measure E).withDensity φ := by
      simpa [γ, E, C, φ] using (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n))
    have hdiff_vol : (volume : Measure E) (B₀ \ U) = 0 := by
      have hsub : B₀ \ U ⊆ Metric.sphere (0 : E) (R / 2) := fun x hx ↦ by
        have hle : ‖x‖ ≤ R / 2 := by simpa [B₀, mem_closedBall_zero_iff] using hx.1
        have hge : R / 2 ≤ ‖x‖ := not_lt.mp (by simpa [U, mem_ball_zero_iff] using hx.2)
        exact mem_sphere_zero_iff_norm.mpr (le_antisymm hle hge)
      exact measure_mono_null hsub ((volume : Measure E).addHaar_sphere (0 : E) (R / 2))
    have hdiff_γ : γ (B₀ \ U) = 0 := by
      rw [hγ]
      exact withDensity_absolutelyContinuous volume φ hdiff_vol
    have hmeas_eq : γ U = γ B₀ := measure_eq_measure_of_null_sdiff ball_subset_closedBall hdiff_γ
    simp [Measure.real, hmeas_eq]
  change falseNegativeRate γ κ U + falseAlarmRate γ U = 1 - γ.real B₀
  rw [hfnr0, zero_add, falseAlarmRate_eq_one_sub hU, hball_eq_closedBall]

/-- Section 2 unrefined-kernel boundary equality witness (`README.md#formalization-notes`): because
`outwardSphereStep hn R` carries every `x ∈ closedBall 0 (R / 2)` strictly outside
`closedBall 0 (R / 2)` (to norm `‖x‖ + R ≥ R > R / 2`) and `sphereIntersectionKernel` preserves
norms, the Borel test `Ω = closedBall 0 (R / 2)` achieves exact equality
`FNR + FAR = 1 - γ(B_{R/2})` against `unrefinedSphereAttackKernel` rather than the strict
inequality `>` stated in Proposition 3 (`\label{t_sphere}`). -/
theorem unrefined_sphere_attack_closedBall_eq {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n)))
        (unrefinedSphereAttackKernel n hn R) (Metric.closedBall 0 (R / 2)) +
      falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) (Metric.closedBall 0 (R / 2)) =
      1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 (R / 2)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  let B₀ : Set E := Metric.closedBall 0 (R / 2)
  have hB₀ : MeasurableSet B₀ := measurableSet_closedBall
  have hfnr0 : falseNegativeRate γ (unrefinedSphereAttackKernel n hn R) B₀ = 0 := by
    rw [falseNegativeRate_def, Measure.real,
      Measure.bind_apply hB₀ (unrefinedSphereAttackKernel n hn R).aemeasurable]
    have hzero : ∀ x : E, unrefinedSphereAttackKernel n hn R x B₀ = 0 := fun x ↦ by
      rw [unrefinedSphereAttackKernel_def]
      by_cases hx : x ∈ closedBall 0 (R / 2)
      · rw [ite_eq_left hx, Measure.dirac_apply' _ hB₀, Set.indicator_of_notMem]
        change outwardSphereStep hn R x ∉ closedBall 0 (R / 2)
        rw [mem_closedBall_zero_iff, outwardSphereStep_def]
        by_cases hx0 : x = 0
        · rw [ite_eq_left hx0, norm_smul, norm_sphereBaseVec, mul_one, Real.norm_of_nonneg hR.le]
          linarith
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          rw [ite_eq_right hx0, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hnorm_eq : (1 + R / ‖x‖) * ‖x‖ = ‖x‖ + R := by field_simp
          linarith
      · rw [ite_eq_right hx, sphereIntersectionKernel_apply,
          Measure.map_apply (measurable_sphereStepMap hn R x) hB₀]
        have hempty : sphereStepMap hn R x ⁻¹' B₀ = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hw
          change sphereStepMap hn R x w ∈ closedBall 0 (R / 2) at hw
          rw [mem_closedBall_zero_iff, norm_sphereStepMap hn hR.le] at hw
          exact hx (mem_closedBall_zero_iff.mpr hw)
        rw [hempty, measure_empty]
    simp [hzero]
  change falseNegativeRate γ (unrefinedSphereAttackKernel n hn R) B₀ + falseAlarmRate γ B₀ =
    1 - γ.real B₀
  rw [hfnr0, zero_add, falseAlarmRate_eq_one_sub hB₀]

private lemma one_sub_pow_le_one_sub_half_mul {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 ≤ u)
    (hnu : (n : ℝ) * u ≤ 1) :
    (1 - u) ^ n ≤ 1 - (1 / 2 : ℝ) * ((n : ℝ) * u) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hu1 : u ≤ 1 := by nlinarith
  have hbase : 1 - u ≤ Real.exp (-u) := by
    have h := Real.add_one_le_exp (-u)
    linarith
  have hpow : (1 - u) ^ n ≤ Real.exp (-(n : ℝ) * u) := by
    calc (1 - u) ^ n
      _ ≤ (Real.exp (-u)) ^ n := pow_le_pow_left₀ (by linarith) hbase n
      _ = Real.exp ((n : ℝ) * (-u)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(n : ℝ) * u) := by congr 1; ring
  have hy0 : 0 ≤ (n : ℝ) * u := by positivity
  have hexp_ge : 1 + (n : ℝ) * u ≤ Real.exp ((n : ℝ) * u) := by
    have h := Real.add_one_le_exp ((n : ℝ) * u)
    linarith
  have hinv : Real.exp (-(n : ℝ) * u) ≤ (1 + (n : ℝ) * u)⁻¹ := by
    rw [show -(n : ℝ) * u = -((n : ℝ) * u) by ring, Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_ge
  have hquad : (1 + (n : ℝ) * u)⁻¹ ≤ 1 - (1 / 2 : ℝ) * ((n : ℝ) * u) := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact hpow.trans (hinv.trans hquad)

/-- Asymptotic counterexample for Section 5 Eq. `\eqref{cube_O}` (`main.tex` line 664,
`README.md#formalization-notes`):
for any `0 < c < π / √2` and any constant `C : ℝ`, for all sufficiently large `n`, both
`(1 - (4 / π) n^{-π^2 / (2 c^2)})^n` and `(1 - G(c / √(ln n)))^n` are strictly less than
`1 - C n^{-π^2 / (2 c^2)}`. -/
theorem eventually_subcritical_cube_O_lt {c : ℝ} (hc0 : 0 < c)
    (hc : c < Real.pi / Real.sqrt 2) (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - (4 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) ^ n <
        1 - C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) ∧
      (1 - thresholdG (c / Real.sqrt (Real.log n))) ^ n <
        1 - C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by
  have h2c : 2 * c ^ 2 < Real.pi ^ 2 := by
    have hmul : c * Real.sqrt 2 < Real.pi := (lt_div_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hc
    have hsq : (c * Real.sqrt 2) ^ 2 < Real.pi ^ 2 :=
      sq_lt_sq' (by nlinarith [Real.sqrt_nonneg 2, Real.pi_pos]) hmul
    rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq
    linarith
  have hexp_neg : 1 - Real.pi ^ 2 / (2 * c ^ 2) < 0 := by
    have hgt : 1 < Real.pi ^ 2 / (2 * c ^ 2) := (one_lt_div (by positivity)).mpr h2c
    linarith
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_zero :
      Tendsto (fun n : ℕ ↦ (4 / Real.pi) * Real.exp ((1 - Real.pi ^ 2 / (2 * c ^ 2)) *
        Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp ((1 - Real.pi ^ 2 / (2 * c ^ 2)) *
        Real.log (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hlog_atTop.const_mul_atTop_of_neg hexp_neg)
    simpa only [mul_zero] using h0.const_mul (4 / Real.pi)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (4 / Real.pi) * Real.exp ((1 - Real.pi ^ 2 / (2 * c ^ 2)) * Real.log (n : ℝ)) ≤ 1 :=
    (tendsto_order.mp hrpow_zero).2 1 one_pos |>.mono fun _ h ↦ h.le
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.pi * max C 1)
  filter_upwards [eventually_ge_atTop (max 2 N₀), hsmall] with n hn hle
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 N₀) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right 2 N₀) hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hrpow_pos : 0 < (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := Real.rpow_pos_of_pos hn0 _
  have hrpow_mul :
      (n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) =
        Real.exp ((1 - Real.pi ^ 2 / (2 * c ^ 2)) * Real.log (n : ℝ)) := by
    calc (n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-Real.pi ^ 2 / (2 * c ^ 2))) := (Real.rpow_add hn0 _ _).symm
      _ = Real.exp (Real.log (n : ℝ) * (1 - Real.pi ^ 2 / (2 * c ^ 2))) := by
          rw [Real.rpow_def_of_pos hn0, sub_eq_add_neg, neg_div]
      _ = Real.exp ((1 - Real.pi ^ 2 / (2 * c ^ 2)) * Real.log (n : ℝ)) := by rw [mul_comm]
  have hC_lt : C < (n : ℝ) / Real.pi := by
    have hn_gt : Real.pi * max C 1 < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hnN)
    have hmax : max C 1 < (n : ℝ) / Real.pi := (lt_div_iff₀' Real.pi_pos).mpr hn_gt
    exact (le_max_left C 1).trans_lt hmax
  let u₁ : ℝ := (4 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))
  have hnu₁ : (n : ℝ) * u₁ ≤ 1 := by
    have heq : (n : ℝ) * u₁ =
        (4 / Real.pi) * Real.exp ((1 - Real.pi ^ 2 / (2 * c ^ 2)) * Real.log (n : ℝ)) := by
      simp only [u₁]
      rw [← hrpow_mul]
      ring
    rwa [heq]
  have hbound₁ :
      (1 - u₁) ^ n ≤ 1 - (2 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) := by
    have h := one_sub_pow_le_one_sub_half_mul (by omega) (by positivity) hnu₁
    have heq : (1 / 2 : ℝ) * ((n : ℝ) * u₁) =
        (2 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) := by
      simp only [u₁]; ring
    rwa [heq] at h
  have hlt₁ : (1 - u₁) ^ n < 1 - C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by
    have hC2 : C < 2 * ((n : ℝ) / Real.pi) := by
      have : 0 < (n : ℝ) / Real.pi := div_pos hn0 Real.pi_pos
      linarith
    have hmul : C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) <
        (2 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) := by
      have h' := mul_lt_mul_of_pos_right hC2 hrpow_pos
      have h_rhs : 2 * ((n : ℝ) / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) =
          (2 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) := by ring
      linarith
    linarith
  let a : ℝ := c / Real.sqrt (Real.log (n : ℝ))
  have ha : 0 < a := div_pos hc0 (Real.sqrt_pos.mpr hlog)
  have hexp_eq :
      Real.exp (-Real.pi ^ 2 / (2 * a ^ 2)) = (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by
    rw [Real.rpow_def_of_pos hn0]
    congr 1
    simp only [a, div_pow, Real.sq_sqrt hlog.le]
    field_simp [hc0.ne', hlog.ne']
  have hG_lower : (2 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) < thresholdG a := by
    have hlow := four_div_pi_mul_exp_mul_lt_thresholdG ha
    rw [hexp_eq] at hlow
    have hexp_le : Real.exp (-4 * Real.pi ^ 2 / a ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Real.pi])
        (sq_nonneg a))
    have hfrac : (2 / 3 : ℝ) ≤ 1 - 1 / 3 * Real.exp (-4 * Real.pi ^ 2 / a ^ 2) := by linarith
    have hmid : (2 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) <
        4 / Real.pi * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) * (2 / 3) := by
      have hpos : 0 < (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) / Real.pi :=
        div_pos hrpow_pos Real.pi_pos
      have heq1 : (2 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) =
          2 * ((n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) / Real.pi) := by ring
      have heq2 : 4 / Real.pi * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) * (2 / 3) =
          (8 / 3 : ℝ) * ((n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) / Real.pi) := by ring
      linarith
    have hmul : 4 / Real.pi * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) * (2 / 3) ≤
        4 / Real.pi * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) *
          (1 - 1 / 3 * Real.exp (-4 * Real.pi ^ 2 / a ^ 2)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    exact hmid.trans (hmul.trans_lt hlow)
  let u₂ : ℝ := (2 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))
  have hnu₂ : (n : ℝ) * u₂ ≤ 1 := by
    have hpos : 0 ≤ (n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) / Real.pi := by positivity
    have heq : (n : ℝ) * u₂ ≤ (n : ℝ) * u₁ := by
      have h1 :
          (n : ℝ) * u₂ = 2 * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) / Real.pi) := by
        simp only [u₂]; ring
      have h2 :
          (n : ℝ) * u₁ = 4 * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) / Real.pi) := by
        simp only [u₁]; ring
      linarith
    exact heq.trans hnu₁
  have hG_lt_one : thresholdG a < 1 := thresholdG_lt_one ha
  have hpow₂ : (1 - thresholdG a) ^ n < (1 - u₂) ^ n :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have hbound₂ :
      (1 - u₂) ^ n ≤ 1 - (1 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) := by
    have h := one_sub_pow_le_one_sub_half_mul (by omega) (by positivity) hnu₂
    have heq : (1 / 2 : ℝ) * ((n : ℝ) * u₂) =
        (1 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) := by
      simp only [u₂]; ring
    rwa [heq] at h
  have hlt₂ : (1 - thresholdG a) ^ n < 1 - C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by
    have hmul : C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) <
        (1 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) := by
      have h' := mul_lt_mul_of_pos_right hC_lt hrpow_pos
      have h_rhs : (n : ℝ) / Real.pi * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) =
          (1 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) := by ring
      linarith
    linarith
  exact ⟨hlt₁, hlt₂⟩

/-- Concrete `n ≥ 2` counterexample witness for Section 5 Eq. `\eqref{cube_O}` (`main.tex` line
664, `README.md#formalization-notes`): for any `0 < c < π / √2` and any constant `C : ℝ`, there
exists `n ≥ 2` with
both `(1 - (4 / π) n^{-π^2 / (2 c^2)})^n < 1 - C n^{-π^2 / (2 c^2)}` and
`(1 - G(c / √(ln n)))^n < 1 - C n^{-π^2 / (2 c^2)}`. -/
theorem subcritical_hypercube_cube_O_counterexample {c : ℝ} (hc0 : 0 < c)
    (hc : c < Real.pi / Real.sqrt 2) (C : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧
      (1 - (4 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) ^ n <
        1 - C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) ∧
      (1 - thresholdG (c / Real.sqrt (Real.log n))) ^ n <
        1 - C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by
  obtain ⟨n, hn2, hlt⟩ :=
    ((eventually_ge_atTop 2).and (eventually_subcritical_cube_O_lt hc0 hc C)).exists
  exact ⟨n, hn2, hlt.1, hlt.2⟩

/-- Direct refutation of the `1 - O(n^{-\pi^2 / (2 c^2)})` bound written in Section 5 Eq.
`\eqref{cube_O}` (`main.tex` line 664, `README.md#formalization-notes`): for `0 < c < π / √2`, no
constant `C : ℝ`
satisfies `1 - C n^{-π^2 / (2 c^2)} ≤ (1 - (4 / π) n^{-π^2 / (2 c^2)})^n` eventually. -/
theorem not_cube_O_asymptotic {c : ℝ} (hc0 : 0 < c) (hc : c < Real.pi / Real.sqrt 2) :
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      1 - C * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) ≤
        (1 - (4 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))) ^ n := by
  rintro ⟨C, hle⟩
  obtain ⟨n, hlt, hge⟩ := ((eventually_subcritical_cube_O_lt hc0 hc C).and hle).exists
  linarith [hlt.1]

/-- Joint intended-domain inhabitation check (`n = 2`, `a = 2`, `ε = 1 / 100`, `R = 2`):
verifies simultaneously that Proposition 1's parameter window (`0 < thresholdG 2 - ε` and
`thresholdG 2 + ε < 1`), Proposition 1's testing/attack conclusions, and Proposition 3's adaptive
sphere attack hold on concrete non-degenerate Euclidean Gaussian spaces. -/
theorem joint_main_theorems_nonvacuous :
    0 < thresholdG 2 - (1 / 100 : ℝ) ∧ thresholdG 2 + (1 / 100 : ℝ) < 1 ∧
      ∃ κ : Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
        IsMarkovKernel κ ∧
        (∀ x, κ x {x' | x' - x ∈ Metric.sphere 0 2} = 1) ∧
        ∀ Ω : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet Ω →
          1 - (stdGaussian (EuclideanSpace ℝ (Fin 2))).real (Metric.closedBall 0 (2 / 2)) <
            falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin 2))) κ Ω +
              falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin 2))) Ω := by
  have hpi_sq_lt : Real.pi ^ 2 < 16 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hpi_sq_gt : 9 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_three]
  have hlo := four_div_pi_mul_exp_mul_lt_thresholdG (by norm_num : (0 : ℝ) < 2)
  have hup := thresholdG_lt_four_div_pi_mul_exp (by norm_num : (0 : ℝ) < 2)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    have hpos : (0 : ℝ) < 1 + (-(1 / 2 : ℝ)) := by norm_num
    have hlt : 1 + (-(1 / 2 : ℝ)) < Real.exp (-(1 / 2 : ℝ)) := by linarith
    have hinv : (Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ (1 + (-(1 / 2 : ℝ)))⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) hpos).mpr hlt.le
    rw [Real.exp_neg, inv_inv] at hinv
    norm_num at hinv
    exact hinv
  have hexp2 : Real.exp (2 : ℝ) ≤ 16 := by
    have h4 : (2 : ℝ) = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) + ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
    have he1 : Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) ≤ 4 := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [h4, Real.exp_add]; nlinarith [Real.exp_pos ((1 / 2 : ℝ) + (1 / 2 : ℝ))]
  have hexp_lo : (1 / 16 : ℝ) ≤ Real.exp (-Real.pi ^ 2 / (2 * (2 : ℝ) ^ 2)) := by
    have h1 : Real.exp (-2 : ℝ) ≤ Real.exp (-Real.pi ^ 2 / (2 * (2 : ℝ) ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 16 : ℝ) ≤ Real.exp (-2 : ℝ) := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (Real.exp_pos _) hexp2).trans' (by norm_num)
    exact h2.trans h1
  have hexp4 : Real.exp (-4 * Real.pi ^ 2 / (2 : ℝ) ^ 2) ≤ 1 / 10 := by
    have h10 : (10 : ℝ) ≤ Real.exp (4 * Real.pi ^ 2 / 2 ^ 2) := by
      have h := Real.add_one_le_exp (4 * Real.pi ^ 2 / 2 ^ 2)
      linarith
    rw [show -4 * Real.pi ^ 2 / (2 : ℝ) ^ 2 = -(4 * Real.pi ^ 2 / 2 ^ 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h10).trans (by norm_num)
  have hgt_lo : (4 / Real.pi) * (1 / 16) * (1 - 1 / 3 * (1 / 10)) ≤
      4 / Real.pi * Real.exp (-Real.pi ^ 2 / (2 * 2 ^ 2)) *
        (1 - 1 / 3 * Real.exp (-4 * Real.pi ^ 2 / 2 ^ 2)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_lo (by positivity))
      (by linarith) (by positivity) (by positivity)
  have h4pi_gt : (1 : ℝ) < 4 / Real.pi := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
  have hG_gt : (1 / 100 : ℝ) < thresholdG 2 := by
    have hmid : (1 / 100 : ℝ) < 4 / Real.pi * (1 / 16) * (1 - 1 / 3 * (1 / 10)) := by
      linarith
    exact hmid.trans (hgt_lo.trans_lt hlo)
  have hexp_up : Real.exp (-Real.pi ^ 2 / (2 * (2 : ℝ) ^ 2)) ≤ 8 / 17 := by
    have h17 : (17 / 8 : ℝ) ≤ Real.exp (Real.pi ^ 2 / 8) := by
      have h := Real.add_one_le_exp (Real.pi ^ 2 / 8)
      linarith
    rw [show -Real.pi ^ 2 / (2 * (2 : ℝ) ^ 2) = -(Real.pi ^ 2 / 8) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h17).trans (by norm_num)
  have h4pi_lt : 4 / Real.pi < 4 / 3 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
    linarith [Real.pi_gt_three]
  have hG_lt : thresholdG 2 < 99 / 100 := by
    have hmul : 4 / Real.pi * Real.exp (-Real.pi ^ 2 / (2 * (2 : ℝ) ^ 2)) < 4 / 3 * (8 / 17) :=
      calc 4 / Real.pi * Real.exp (-Real.pi ^ 2 / (2 * (2 : ℝ) ^ 2))
        _ ≤ 4 / Real.pi * (8 / 17) := mul_le_mul_of_nonneg_left hexp_up (by positivity)
        _ < 4 / 3 * (8 / 17) := mul_lt_mul_of_pos_right h4pi_lt (by norm_num)
    linarith
  exact ⟨by linarith, by linarith, exists_sphere_attack (by norm_num) (by norm_num)⟩

end ErrataAndSanity

end Papers.arxiv_2408_06166

end
