module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu,
   Han Liu, Mladen Kolar, "Communication-Efficient Adaptive Batch Size Strategies for
   Distributed Local Gradient Methods", arXiv:2406.13936 (v1), https://arxiv.org/abs/2406.13936v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2406_13936.Assumptions

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count

/-!
# Exponent Counterexample and Concrete Adaptive Minibatch Local SGD (`arXiv:2406.13936v1`)

This module establishes two concrete genuine-carrier results under standard Lean axioms for
Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu, Han Liu, and Mladen Kolar,
*Communication-Efficient Adaptive Batch Size Strategies for Distributed Local Gradient Methods*
(`arXiv:2406.13936v1`):

1. A scalar smooth strongly convex counterexample refuting the unrepaired factor of $10$ in the
   exponential decay rate $-\frac{\mu K}{10 L (H M + \eta^2)}$ printed in Theorem 1, uniformly
   across all admissible step sizes
   $0 < \alpha \le \frac{1}{10 L (H M + \eta^2)}$ and all polylogarithmic factors.
2. A genuine multi-worker, multi-epoch, two-dimensional adaptive finite-sum Local SGD instance
   ($d = 2$, $M = 2$, $H = 2$, $n = 3$, $\eta = 1/2$) on an infinite product probability space
   `Measure.infinitePi`, verifying `IsSmoothObjective`, `StrongConvexOn` (both $\mu = 1$ and
   $\mu = 0$), `IsLocalSGDWithNormTest`, strictly positive initial gradient-noise variance,
   strictly positive inter-worker consensus drift between communication rounds, and exact
   consensus synchronization at communication rounds.

## Main declarations

* `Papers.arxiv_2406_13936.scalarQuadObjective`,
  `Papers.arxiv_2406_13936.scalarUnitPoint`,
  `Papers.arxiv_2406_13936.unitFiltration`,
  `Papers.arxiv_2406_13936.scalarExactGrad`,
  `Papers.arxiv_2406_13936.scalar_unrepaired_exponent_lower_bound`,
  `Papers.arxiv_2406_13936.not_conv_strong_convex_unrepaired_exponent`:
  genuine smooth strongly convex Local SGD counterexample refuting the unrepaired exponent in
  `\label{thm:conv_strong_cvx}`.
* `Papers.arxiv_2406_13936.concreteSample`,
  `Papers.arxiv_2406_13936.concreteSampleLoss`,
  `Papers.arxiv_2406_13936.concreteObjective`,
  `Papers.arxiv_2406_13936.StepDraw`,
  `Papers.arxiv_2406_13936.stepDrawMeasure`,
  `Papers.arxiv_2406_13936.ConcreteSampleSpace`,
  `Papers.arxiv_2406_13936.concreteMeasure`,
  `Papers.arxiv_2406_13936.concreteFiltration`,
  `Papers.arxiv_2406_13936.concreteBatch`,
  `Papers.arxiv_2406_13936.concreteGradProcess`,
  `Papers.arxiv_2406_13936.concrete_isLocalSGDWithNormTest`:
  concrete multi-worker adaptive finite-sum Local SGD instance satisfying the filtered
  exact-variance norm test on `Measure.infinitePi`.
* `Papers.arxiv_2406_13936.concreteInit`,
  `Papers.arxiv_2406_13936.concrete_grad_variance_zero`,
  `Papers.arxiv_2406_13936.concrete_consensus_drift_one_eq`,
  `Papers.arxiv_2406_13936.concrete_consensus_drift_one_pos`,
  `Papers.arxiv_2406_13936.concrete_consensus_sync_two`:
  explicit non-degeneracy witnesses for stochastic gradient variance, local consensus drift, and
  communication-round reset.

## Source correspondence

* Sections 3–4 (`main_batch_local.tex:761-899`), `\label{eqn:exact_norm_actual}`: instantiated
  on a concrete
  two-worker three-sample empirical objective by `concreteObjective`, `concreteBatch`,
  `concreteGradProcess`, and `concrete_isLocalSGDWithNormTest`.
* Section 5 (`main_batch_local.tex:926-934`), `\label{thm:conv_strong_cvx}`: exponent sharpness
  analysis in `scalar_unrepaired_exponent_lower_bound` and
  `not_conv_strong_convex_unrepaired_exponent`.

## Formalization Notes

* Theorem 1 (`\label{thm:conv_strong_cvx}`, `main_batch_local.tex:926-934`, `arXiv:2406.13936v1`)
  states the exponential convergence factor $\exp\bigl(-\frac{\mu K}{10 L (H M + \eta^2)}\bigr)$
  under the step-size bound $\alpha \le \frac{1}{10 L (H M + \eta^2)}$ and geometric output
  weights proportional to $(1 - \mu \alpha / 2)^{-k}$. As noted in the paper's own proof
  (`main_batch_local.tex:1477`), $\alpha \le \frac{1}{10 L (H M + \eta^2)}$ implies
  $1 - \frac{\mu \alpha}{2} \ge 1 - \frac{\mu}{20 L (H M + \eta^2)}$ (with denominator $20$
  rather than $10$). Consequently, the $k = 0$ weight in `geometricOutputMeasure` alone prevents
  decay faster than $(1 - \mu \alpha / 2)^K$. For $d = M = H = 1$, $L = \mu = 1$, $\eta = 1/2$,
  and $F(x) = \frac{1}{2}\|x\|^2$, any admissible $0 < \alpha \le \frac{2}{25}$ gives
  $1 - \frac{\alpha}{2} \ge \frac{24}{25} > \frac{25}{27} \ge \exp(-2/25)$, refuting the printed
  denominator $10$ uniformly across all $K \ge 1$ and polylogarithmic factors
  (`not_conv_strong_convex_unrepaired_exponent`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_13936

private lemma localSGDProcess_eq_iterate {d M : ℕ} {Ω : Type*}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (m : Fin M) (ω : Ω) :
    localSGDProcess H x₀ α g k m ω = localSGDIterate H x₀ α (fun j m' ↦ g j m' ω) k m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih => rw [localSGDProcess_succ, localSGDIterate_succ]; split_ifs <;> simp [ih]

private lemma virtualAvgProcess_eq_iterate {d M : ℕ} {Ω : Type*}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    virtualAvgProcess x₀ α g k ω = virtualAvgIterate x₀ α (fun j m' ↦ g j m' ω) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [virtualAvgProcess_succ, virtualAvgIterate_succ, ih]

private lemma hasGradientAt_half_norm_sub_sq_add {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖y - z‖ ^ 2 + c) (x - z) x := by
  have hsq := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - z)).comp x
    ((hasFDerivAt_id x).sub_const z)
  have hadd : HasFDerivAt (fun y ↦ ‖y - z‖ ^ 2 / 2 + c) (innerSL ℝ (x - z)) x := hsq.add_const c
  have hfn : (fun y ↦ (1 / 2 : ℝ) * ‖y - z‖ ^ 2 + c) = fun y ↦ ‖y - z‖ ^ 2 / 2 + c := by
    funext y; ring
  have hdual : innerSL ℝ (x - z) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x - z) := by ext v; simp
  rw [hfn]; rw [hdual] at hadd
  exact hasGradientAt_iff_hasFDerivAt.mpr hadd

/-! ### Part 1: Genuine-carrier counterexample to the unrepaired exponent in Theorem 1 -/

section UnrepairedExponentCounterexample

/-- Scalar quadratic objective $F(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^1$. -/
noncomputable def scalarQuadObjective (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

@[simp]
theorem scalarQuadObjective_apply (x : EuclideanSpace ℝ (Fin 1)) :
    scalarQuadObjective x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

private lemma hasGradientAt_scalarQuadObjective (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt scalarQuadObjective x x := by
  have h := hasGradientAt_half_norm_sub_sq_add (0 : EuclideanSpace ℝ (Fin 1)) 0 x
  have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 + 0) =
      scalarQuadObjective := by funext y; simp
  rw [hfn, sub_zero] at h; exact h

@[simp]
theorem gradient_scalarQuadObjective (x : EuclideanSpace ℝ (Fin 1)) :
    gradient scalarQuadObjective x = x :=
  (hasGradientAt_scalarQuadObjective x).gradient

/-- `scalarQuadObjective` satisfies `IsSmoothObjective` with $L = 1$ and minimizer $x^\star = 0$. -/
theorem isSmoothObjective_scalarQuadObjective :
    IsSmoothObjective 1 scalarQuadObjective 0 := by
  rw [isSmoothObjective_iff_hasLipschitzGrad]
  refine ⟨by norm_num, isMinOn_univ_iff.mpr fun x ↦ ?_, ?_⟩
  · simp only [scalarQuadObjective_apply, norm_zero]; nlinarith [sq_nonneg ‖x‖]
  · have hg : gradient scalarQuadObjective = id := funext gradient_scalarQuadObjective
    have hf : scalarQuadObjective = fun x ↦ ‖x‖ ^ 2 / 2 := by funext x; simp; ring
    rw [hg, hf]; exact TauCeti.hasLipschitzGrad_half_norm_sq

/-- `scalarQuadObjective` is $1$-strongly convex on $\mathbb{R}^1$. -/
theorem strongConvexOn_scalarQuadObjective :
    StrongConvexOn Set.univ 1 scalarQuadObjective := by
  rw [strongConvexOn_univ_iff_first_order fun x ↦
    (hasGradientAt_scalarQuadObjective x).differentiableAt]
  intro x y
  rw [gradient_scalarQuadObjective, scalarQuadObjective_apply, scalarQuadObjective_apply,
    norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
  linarith

/-- Unit initial iterate $e_0 \in \mathbb{R}^1$ with $\|x_0 - 0\|^2 = 1$. -/
noncomputable def scalarUnitPoint : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)

@[simp]
theorem norm_scalarUnitPoint : ‖scalarUnitPoint‖ = 1 := by simp [scalarUnitPoint]

/-- Constant full filtration on the one-point sample space `Unit`. -/
def unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := inferInstance
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

/-- Exact noiseless Local SGD gradient process on `Unit` for `scalarQuadObjective`. -/
noncomputable def scalarExactGrad (α : ℝ) (k : ℕ) (m : Fin 1) (_ : Unit) :
    EuclideanSpace ℝ (Fin 1) :=
  gradient scalarQuadObjective
    (localSGDBatchIterate 1 scalarUnitPoint (fun _ ↦ α)
      (fun (_ : ℕ) (_ : Fin 1) ↦ gradient scalarQuadObjective) k m)

/-- For every step size $\alpha \in \mathbb{R}$, `scalarExactGrad α` satisfies the filtered
exact-variance local norm test with $\eta = 1/2$ on `(Unit, Measure.dirac (), unitFiltration)`. -/
theorem scalarExactGrad_isLocalSGDWithNormTest (α : ℝ) :
    IsLocalSGDWithNormTest 1 scalarUnitPoint (fun _ ↦ α) (fun _ ↦ (1 / 2 : ℝ))
      scalarQuadObjective unitFiltration (Measure.dirac ()) (scalarExactGrad α) := by
  have hproc : ∀ k m ω,
      localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) (scalarExactGrad α) k m ω =
        localSGDBatchIterate 1 scalarUnitPoint (fun _ ↦ α)
          (fun (_ : ℕ) (_ : Fin 1) ↦ gradient scalarQuadObjective) k m := by
    intro k m ω; rw [localSGDProcess_eq_iterate]
    have heq := localSGDBatchIterate_eq_localSGDIterate 1 scalarUnitPoint (fun _ ↦ α)
      (fun (_ : ℕ) (_ : Fin 1) ↦ gradient scalarQuadObjective)
    exact congrFun (congrFun heq.symm k) m
  have hg_eq : ∀ k m, scalarExactGrad α k m =
      fun ω ↦ gradient scalarQuadObjective
        (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) (scalarExactGrad α) k m ω) := by
    intro k m; ext ω; simp [scalarExactGrad, hproc]
  have hnorm_each : ∀ k (m : Fin 1),
      (Measure.dirac ())[fun ω ↦
        ‖scalarExactGrad α k m ω - gradient scalarQuadObjective
          (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) (scalarExactGrad α) k m ω)‖ ^ 2 |
        unitFiltration k] ≤ᵐ[Measure.dirac ()]
      fun ω ↦ (1 / 2 : ℝ) ^ 2 * ‖gradient scalarQuadObjective
        (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) (scalarExactGrad α) k m ω)‖ ^ 2 := by
    intro k m
    have hzero : (fun ω : Unit ↦
        ‖scalarExactGrad α k m ω - gradient scalarQuadObjective
          (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) (scalarExactGrad α) k m ω)‖ ^ 2) = 0 := by
      ext ω; simp [congrFun (hg_eq k m) ω]
    rw [hzero, condExp_zero]
    exact Filter.Eventually.of_forall fun _ ↦ by positivity
  rw [isLocalSGDWithNormTest_iff]
  refine ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ memLp_const _, ?_, ?_, ?_⟩
  · intro k m; rw [← hg_eq k m]
    exact Filter.Eventually.of_forall
      (congrFun (condExp_const (μ := Measure.dirac ()) (unitFiltration.le k) _))
  · intro _ m₁ m₂ hne; exact absurd (Subsingleton.elim m₁ m₂) hne
  · exact isHeterogeneousLocalNormTest_iff.mpr hnorm_each

private lemma localSGDProcess_scalar_eq_pow {α : ℝ}
    {g : ℕ → Fin 1 → Unit → EuclideanSpace ℝ (Fin 1)}
    (hg : IsLocalSGDWithNormTest 1 scalarUnitPoint (fun _ ↦ α) (fun _ ↦ (1 / 2 : ℝ))
      scalarQuadObjective unitFiltration (Measure.dirac ()) g)
    (k : ℕ) (m : Fin 1) :
    localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) g k m () =
      (1 - α) ^ k • scalarUnitPoint := by
  have hg_exact : ∀ j (m' : Fin 1),
      g j m' () = localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) g j m' () := by
    intro j m'
    have hcond := (isLocalSGDWithNormTest_iff.mp hg).2.2.1 j m'
    have hconst : g j m' = fun _ : Unit ↦ g j m' () := by ext u; cases u; rfl
    rw [hconst, condExp_const (unitFiltration.le j)] at hcond
    have hmeas : MeasurableSet
        {ω : Unit | g j m' () = gradient scalarQuadObjective
          (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) g j m' ω)} := trivial
    simpa using (ae_dirac_iff hmeas).mp hcond
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
      rw [localSGDProcess_succ]
      simp only [one_dvd, ↓reduceIte, Nat.cast_one, inv_one, one_smul, Fin.sum_univ_one]
      rw [hg_exact k 0, ih 0, pow_succ, smul_smul, ← sub_smul]; congr 1; ring

private lemma one_sub_nsmul_le_pow {α : ℝ} (h1 : α ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * α ≤ (1 - α) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - α)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [pow_succ]; push_cast; nlinarith [mul_nonneg hn0 (sq_nonneg α)]

private lemma geom_sum_inv_lower {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 2 / 25) (K : ℕ) :
    (α / 2) * (1 - α / 2) ^ K * (∑ k ∈ Finset.range K, ((1 - α / 2)⁻¹) ^ k) ≤ 1 := by
  set q : ℝ := 1 - α / 2
  set r : ℝ := q⁻¹
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hr_ge_one : 1 ≤ r := (one_le_inv₀ hq_pos).mpr (by dsimp [q]; linarith)
  have hqr : r * q = 1 := inv_mul_cancel₀ hq_pos.ne'
  have hr_sub : α / 2 ≤ r - 1 := by
    have hid : r - 1 = r * (α / 2) := by
      calc r - 1 = r - r * q := by rw [hqr]
        _ = r * (α / 2) := by dsimp [q]; ring
    nlinarith
  have hgeom : (r - 1) * ∑ k ∈ Finset.range K, r ^ k = r ^ K - 1 := by rw [mul_comm, geom_sum_mul]
  have hstep1 : (α / 2) * ∑ k ∈ Finset.range K, r ^ k ≤ r ^ K := by
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range K, r ^ k :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg (by linarith) k
    linarith [mul_le_mul_of_nonneg_right hr_sub hsum0]
  calc (α / 2) * q ^ K * ∑ k ∈ Finset.range K, r ^ k
      = q ^ K * ((α / 2) * ∑ k ∈ Finset.range K, r ^ k) := by ring
    _ ≤ q ^ K * r ^ K := mul_le_mul_of_nonneg_left hstep1 (pow_nonneg hq_pos.le K)
    _ = (r * q) ^ K := by rw [← mul_pow, mul_comm]
    _ = 1 := by rw [hqr, one_pow]

/-- Uniform lower bound on the geometrically weighted expected optimality gap of
`scalarQuadObjective` for every $K \ge 1$, every admissible step size $0 < \alpha \le 2/25$, and
every filtered Local SGD gradient process `g` satisfying `IsLocalSGDWithNormTest`. -/
theorem scalar_unrepaired_exponent_lower_bound {K : ℕ} (hK : 1 ≤ K)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (2 / 25))
    {g : ℕ → Fin 1 → Unit → EuclideanSpace ℝ (Fin 1)}
    (hg : IsLocalSGDWithNormTest 1 scalarUnitPoint (fun _ ↦ α) (fun _ ↦ (1 / 2 : ℝ))
      scalarQuadObjective unitFiltration (Measure.dirac ()) g) :
    (1 / (120 * (K : ℝ))) * (24 / 25 : ℝ) ^ K ≤
      ∫ q, scalarQuadObjective
          (randomizedOutput (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) g) q)
        ∂((Measure.dirac ()).prod (geometricOutputMeasure K 1 ((1 - 1 * α / 2)⁻¹))) -
      scalarQuadObjective 0 := by
  rcases hα with ⟨hα0, hα_hi⟩
  set r : ℝ := (1 - α / 2)⁻¹
  have hq_pos : 0 < 1 - α / 2 := by linarith
  have hr_pos : 0 < r := inv_pos.mpr hq_pos
  have hK_pos : 0 < K := Nat.pos_of_ne_zero (by omega)
  have hint : ∀ (k : Fin K) (m : Fin 1),
      Integrable (fun ω : Unit ↦ scalarQuadObjective
        (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) g (k : ℕ) m ω))
        (Measure.dirac ()) := by
    intro k m
    have hc : (fun ω : Unit ↦ scalarQuadObjective
        (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) g (k : ℕ) m ω)) =
        fun _ ↦ scalarQuadObjective
          (localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) g (k : ℕ) m ()) := by
      funext u; cases u; rfl
    rw [hc]; exact integrable_const _
  have hr_eq : (1 - 1 * α / 2)⁻¹ = r := by dsimp [r]; ring
  rw [hr_eq, integral_randomizedOutput_geometric hK_pos zero_lt_one hr_pos hint]
  simp only [Nat.cast_one, one_mul, Fin.sum_univ_one, integral_dirac,
    scalarQuadObjective_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero]
  have hterm : ∀ k : ℕ,
      (1 / 2 : ℝ) * ‖localSGDProcess 1 scalarUnitPoint (fun _ ↦ α) g k 0 ()‖ ^ 2 =
        (1 / 2 : ℝ) * (1 - α) ^ (2 * k) := fun k ↦ by
    rw [localSGDProcess_scalar_eq_pow hg k 0, norm_smul, norm_scalarUnitPoint, mul_one,
      Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm k 2]
  simp_rw [hterm]
  set Z : ℝ := ∑ k ∈ Finset.range K, r ^ k
  have hZ_pos : 0 < Z := Finset.sum_pos (fun k _ ↦ pow_pos hr_pos k)
    (Finset.nonempty_range_iff.mpr hK_pos.ne')
  by_cases hsmall : α ≤ 1 / (30 * (K : ℝ))
  · have hK_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    have hlow_each : ∀ k ∈ Finset.range K,
        r ^ k * (7 / 15 : ℝ) ≤ r ^ k * ((1 / 2 : ℝ) * (1 - α) ^ (2 * k)) := by
      intro k hk
      have hk_lt : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hk))
      have hbern := one_sub_nsmul_le_pow (α := α) (by linarith) (2 * k)
      have h2kα : ((2 * k : ℕ) : ℝ) * α ≤ 1 / 15 := by
        push_cast
        have h1 : (2 : ℝ) * (k : ℝ) * α ≤ 2 * (K : ℝ) * (1 / (30 * (K : ℝ))) := by gcongr
        have hK_ne : (K : ℝ) ≠ 0 := by positivity
        have h2 : 2 * (K : ℝ) * (1 / (30 * (K : ℝ))) = 1 / 15 := by field_simp; ring
        linarith
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr_pos.le k)
    have hsum_ge : Z * (7 / 15 : ℝ) ≤
        ∑ k ∈ Finset.range K, r ^ k * ((1 / 2 : ℝ) * (1 - α) ^ (2 * k)) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum hlow_each
    have hval_ge : (7 / 15 : ℝ) ≤
        Z⁻¹ * ∑ k ∈ Finset.range K, r ^ k * ((1 / 2 : ℝ) * (1 - α) ^ (2 * k)) := by
      calc (7 / 15 : ℝ) = Z⁻¹ * (Z * (7 / 15 : ℝ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hZ_pos.ne', one_mul]
        _ ≤ Z⁻¹ * ∑ k ∈ Finset.range K, r ^ k * ((1 / 2 : ℝ) * (1 - α) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hZ_pos.le)
    have hpow_le_one : (24 / 25 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hinv_le : 1 / (120 * (K : ℝ)) ≤ (1 / 120 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have htarget_le : (1 / (120 * (K : ℝ))) * (24 / 25 : ℝ) ^ K ≤ 7 / 15 := by
      calc (1 / (120 * (K : ℝ))) * (24 / 25 : ℝ) ^ K
          ≤ (1 / 120 : ℝ) * 1 := mul_le_mul hinv_le hpow_le_one (by positivity) (by norm_num)
        _ ≤ 7 / 15 := by norm_num
    exact htarget_le.trans hval_ge
  · push Not at hsmall
    have hnonneg : ∀ k ∈ Finset.range K, 0 ≤ r ^ k * ((1 / 2 : ℝ) * (1 - α) ^ (2 * k)) := by
      intro k _
      have h2 : 0 ≤ (1 - α) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
      positivity
    have hsum_ge_half : (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.range K, r ^ k * ((1 / 2 : ℝ) * (1 - α) ^ (2 * k)) := by
      simpa using Finset.single_le_sum hnonneg (Finset.mem_range.mpr hK_pos)
    have hZ_inv_ge : (α / 2) * (1 - α / 2) ^ K ≤ Z⁻¹ := by
      have hmul : ((α / 2) * (1 - α / 2) ^ K) * Z ≤ 1 := geom_sum_inv_lower hα0 hα_hi K
      calc (α / 2) * (1 - α / 2) ^ K
          = (((α / 2) * (1 - α / 2) ^ K) * Z) * Z⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hZ_pos.ne', mul_one]
        _ ≤ 1 * Z⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hZ_pos.le)
        _ = Z⁻¹ := one_mul _
    have hpow_ge : (24 / 25 : ℝ) ^ K ≤ (1 - α / 2) ^ K :=
      pow_le_pow_left₀ (by norm_num) (by linarith) K
    calc (1 / (120 * (K : ℝ))) * (24 / 25 : ℝ) ^ K
        = (1 / 2 : ℝ) * ((1 / (30 * (K : ℝ)) / 2) * (24 / 25 : ℝ) ^ K) := by ring
      _ ≤ (1 / 2 : ℝ) * ((α / 2) * (1 - α / 2) ^ K) := by gcongr
      _ ≤ (1 / 2 : ℝ) * Z⁻¹ := by gcongr
      _ = Z⁻¹ * (1 / 2 : ℝ) := mul_comm _ _
      _ ≤ Z⁻¹ * ∑ k ∈ Finset.range K, r ^ k * ((1 / 2 : ℝ) * (1 - α) ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hsum_ge_half (inv_nonneg.mpr hZ_pos.le)

/-- Counterexample on genuine smooth strongly convex Local SGD carriers refuting the unrepaired
exponent $-\frac{\mu K}{10 L (H M + \eta^2)}$ in `\label{thm:conv_strong_cvx}`: there exist
$d = M = H = 1$, $L = \mu = 1$, $\eta = 1/2 \in (0, 1)$, $F = \text{`scalarQuadObjective`}$,
$x^\star = 0$, $x_0 = e_0 \ne x^\star$, and a filtered probability space admitting valid
`IsLocalSGDWithNormTest` processes for every constant learning rate $\alpha$, such that no
constants $C > 0$ and $p \in \mathbb{N}$ satisfy the unrepaired bound for all $K \ge 1$. -/
theorem not_conv_strong_convex_unrepaired_exponent :
    ∃ (d M H : ℕ) (L μ η : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
      (xStar x₀ : EuclideanSpace ℝ (Fin d))
      (P : Measure Unit) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)),
      0 < M ∧ 0 < H ∧ η ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < μ ∧ x₀ ≠ xStar ∧
      IsSmoothObjective L F xStar ∧ StrongConvexOn Set.univ μ F ∧
      IsProbabilityMeasure P ∧
      (∀ α : ℝ, ∃ g : ℕ → Fin M → Unit → EuclideanSpace ℝ (Fin d),
        IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P g) ∧
      ¬ ∃ (C : ℝ) (p : ℕ), 0 < C ∧
        ∀ K : ℕ, 1 ≤ K →
          ∃ α ∈ Set.Ioc (0 : ℝ) (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))),
          ∃ g : ℕ → Fin M → Unit → EuclideanSpace ℝ (Fin d),
            IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P g ∧
            ∫ q, F (randomizedOutput (localSGDProcess H x₀ (fun _ ↦ α) g) q)
                ∂(P.prod (geometricOutputMeasure K M ((1 - μ * α / 2)⁻¹))) - F xStar ≤
              C * (Real.log ((K : ℝ) + 2)) ^ p * L * ((H : ℝ) * (M : ℝ) + η ^ 2) *
                Real.exp (-μ * (K : ℝ) / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))) *
                ‖x₀ - xStar‖ ^ 2 := by
  refine ⟨1, 1, 1, 1, 1, 1 / 2, scalarQuadObjective, 0, scalarUnitPoint,
    Measure.dirac (), unitFiltration, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, ?_,
    isSmoothObjective_scalarQuadObjective, strongConvexOn_scalarQuadObjective, inferInstance,
    fun α ↦ ⟨scalarExactGrad α, scalarExactGrad_isLocalSGDWithNormTest α⟩, ?_⟩
  · intro h0
    have hn : ‖scalarUnitPoint‖ = 0 := by simp [h0]
    linarith [norm_scalarUnitPoint]
  · rintro ⟨C, p, hC, hbound⟩
    set M₀ : ℝ := (5 / 4 : ℝ) * C * (2 : ℝ) ^ p
    have htend : Tendsto (fun K : ℕ ↦ M₀ * ((K : ℝ) ^ (p + 1) / (648 / 625 : ℝ) ^ K))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt (p + 1)
        (by norm_num : (1 : ℝ) < 648 / 625)).const_mul M₀
    rcases eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 120))) with ⟨K₀, hK₀⟩
    let K : ℕ := max 1 K₀
    have hK1 : 1 ≤ K := le_max_left 1 K₀
    have hsmall : M₀ * ((K : ℝ) ^ (p + 1) / (648 / 625 : ℝ) ^ K) < 1 / 120 :=
      hK₀ K (le_max_right 1 K₀)
    obtain ⟨α, hα_mem, g, hg_test, hle⟩ := hbound K hK1
    have hα_range : α ∈ Set.Ioc (0 : ℝ) (2 / 25) := by convert hα_mem using 2; norm_num
    have hlow := scalar_unrepaired_exponent_lower_bound hK1 hα_range hg_test
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
    have hlog_pow : (Real.log ((K : ℝ) + 2)) ^ p ≤ (2 : ℝ) ^ p * (K : ℝ) ^ p := by
      have hlog_le : Real.log ((K : ℝ) + 2) ≤ 2 * (K : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (K : ℝ) + 2)]
      calc (Real.log ((K : ℝ) + 2)) ^ p ≤ (2 * (K : ℝ)) ^ p :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le p
        _ = (2 : ℝ) ^ p * (K : ℝ) ^ p := mul_pow 2 (K : ℝ) p
    have hexp_step : Real.exp (-(2 / 25 : ℝ)) ≤ 25 / 27 := by
      rw [Real.exp_neg]
      have h27 : (27 / 25 : ℝ) ≤ Real.exp (2 / 25 : ℝ) := by
        linarith [Real.add_one_le_exp (2 / 25 : ℝ)]
      exact (inv_anti₀ (by norm_num) h27).trans_eq (by norm_num)
    have hcoef : (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) + (1 / 2 : ℝ) ^ 2) = 5 / 4 := by norm_num
    have hexp_K : Real.exp (-1 * (K : ℝ) / (10 * 1 * (5 / 4 : ℝ))) ≤ (25 / 27 : ℝ) ^ K := by
      have harg : -1 * (K : ℝ) / (10 * 1 * (5 / 4 : ℝ)) = (K : ℝ) * (-(2 / 25 : ℝ)) := by ring
      rw [harg, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp_step K
    have hnorm_diff : ‖scalarUnitPoint - 0‖ ^ 2 = 1 := by
      rw [sub_zero, norm_scalarUnitPoint, one_pow]
    have hupper : C * (Real.log ((K : ℝ) + 2)) ^ p * 1 *
        (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) + (1 / 2 : ℝ) ^ 2) *
        Real.exp (-1 * (K : ℝ) / (10 * 1 * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) + (1 / 2 : ℝ) ^ 2))) *
        ‖scalarUnitPoint - 0‖ ^ 2 ≤ M₀ * (K : ℝ) ^ p * (25 / 27 : ℝ) ^ K := by
      rw [hnorm_diff, mul_one, hcoef]
      calc C * (Real.log ((K : ℝ) + 2)) ^ p * 1 * (5 / 4) *
              Real.exp (-1 * (K : ℝ) / (10 * 1 * (5 / 4)))
          ≤ C * ((2 : ℝ) ^ p * (K : ℝ) ^ p) * 1 * (5 / 4) * (25 / 27 : ℝ) ^ K := by gcongr
        _ = M₀ * (K : ℝ) ^ p * (25 / 27 : ℝ) ^ K := by dsimp [M₀]; ring
    have hcomb : (1 / (120 * (K : ℝ))) * (24 / 25 : ℝ) ^ K ≤
        M₀ * (K : ℝ) ^ p * (25 / 27 : ℝ) ^ K := (hlow.trans hle).trans hupper
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have h24_pos : (0 : ℝ) < (24 / 25 : ℝ) ^ K := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hK_pos.le h24_pos.le)
    have hlhs : ((K : ℝ) / (24 / 25 : ℝ) ^ K) *
        ((1 / (120 * (K : ℝ))) * (24 / 25 : ℝ) ^ K) = 1 / 120 := by field_simp
    have hrhs : ((K : ℝ) / (24 / 25 : ℝ) ^ K) *
        (M₀ * (K : ℝ) ^ p * (25 / 27 : ℝ) ^ K) =
          M₀ * ((K : ℝ) ^ (p + 1) / (648 / 625 : ℝ) ^ K) := by
      have hratio : (25 / 27 : ℝ) ^ K / (24 / 25 : ℝ) ^ K = ((648 / 625 : ℝ) ^ K)⁻¹ := by
        rw [← div_pow, ← inv_pow]; congr 1; norm_num
      rw [pow_succ]
      calc ((K : ℝ) / (24 / 25 : ℝ) ^ K) * (M₀ * (K : ℝ) ^ p * (25 / 27 : ℝ) ^ K)
          = M₀ * ((K : ℝ) ^ p * (K : ℝ)) * ((25 / 27 : ℝ) ^ K / (24 / 25 : ℝ) ^ K) := by ring
        _ = M₀ * ((K : ℝ) ^ p * (K : ℝ)) * ((648 / 625 : ℝ) ^ K)⁻¹ := by rw [hratio]
        _ = M₀ * (((K : ℝ) ^ p * (K : ℝ)) / (648 / 625 : ℝ) ^ K) := by ring
    linarith

end UnrepairedExponentCounterexample

/-! ### Part 2: Concrete multi-worker adaptive finite-sum minibatch Local SGD -/

section ConcreteAdaptiveMinibatch

/-- Three-point dataset $\xi_0 = e_0$, $\xi_1 = -e_0$, $\xi_2 = 0$ in $\mathbb{R}^2$. -/
noncomputable def concreteSample (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then EuclideanSpace.single 0 (1 : ℝ)
  else if i = 1 then EuclideanSpace.single 0 (-1 : ℝ)
  else 0

@[simp]
theorem concreteSample_zero : concreteSample 0 = EuclideanSpace.single 0 (1 : ℝ) := by rfl

@[simp]
theorem concreteSample_one : concreteSample 1 = EuclideanSpace.single 0 (-1 : ℝ) := by
  simp [concreteSample]

@[simp]
theorem concreteSample_two : concreteSample 2 = 0 := by simp [concreteSample]

private lemma sum_concreteSample : (∑ i : Fin 3, concreteSample i) = 0 := by
  rw [Fin.sum_univ_three, concreteSample_zero, concreteSample_one, concreteSample_two, add_zero]
  ext j; fin_cases j <;> simp

private lemma sum_norm_sq_concreteSample : (∑ i : Fin 3, ‖concreteSample i‖ ^ 2) = 2 := by
  rw [Fin.sum_univ_three, concreteSample_zero, concreteSample_one, concreteSample_two]
  simp; norm_num

/-- Squared-distance per-sample loss $f(x; z) = \frac{1}{2}\|x - z\|^2$ on $\mathbb{R}^2$. -/
noncomputable def concreteSampleLoss (x z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - z‖ ^ 2

@[simp]
theorem concreteSampleLoss_apply (x z : EuclideanSpace ℝ (Fin 2)) :
    concreteSampleLoss x z = (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by rfl

theorem gradient_concreteSampleLoss (x z : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ concreteSampleLoss y z) x = x - z := by
  have h := hasGradientAt_half_norm_sub_sq_add z 0 x
  have hfn : (fun y ↦ (1 / 2 : ℝ) * ‖y - z‖ ^ 2 + 0) = fun y ↦ concreteSampleLoss y z := by
    funext y; simp
  rw [hfn] at h
  exact h.gradient

/-- Homogeneous two-worker empirical global objective
$F(x) = \frac{1}{2} \sum_{m=1}^2 \frac{1}{3} \sum_{i=1}^3 f(x; \xi_i)$ on $\mathbb{R}^2$. -/
noncomputable def concreteObjective : EuclideanSpace ℝ (Fin 2) → ℝ :=
  empiricalGlobalObjective (M := 2) (fun _ ↦ concreteSampleLoss) (fun _ ↦ concreteSample)

/-- Explicit quadratic form $F(x) = \frac{1}{2}\|x\|^2 + \frac{1}{3}$ of `concreteObjective`. -/
theorem concreteObjective_eq (x : EuclideanSpace ℝ (Fin 2)) :
    concreteObjective x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + 1 / 3 := by
  rw [concreteObjective, empiricalGlobalObjective_homogeneous (by decide : 0 < 2),
    empiricalLocalObjective_def]
  simp only [Nat.cast_ofNat, concreteSampleLoss_apply]
  have hexp : ∀ i : Fin 3,
      (1 / 2 : ℝ) * ‖x - concreteSample i‖ ^ 2 =
        (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, concreteSample i⟫ + (1 / 2 : ℝ) * ‖concreteSample i‖ ^ 2 :=
    fun i ↦ by rw [norm_sub_sq_real]; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← inner_sum, sum_concreteSample, inner_zero_right,
    ← Finset.mul_sum, sum_norm_sq_concreteSample]
  ring

private lemma hasGradientAt_concreteObjective (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt concreteObjective x x := by
  have h := hasGradientAt_half_norm_sub_sq_add (0 : EuclideanSpace ℝ (Fin 2)) (1 / 3 : ℝ) x
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 + (1 / 3 : ℝ)) =
      concreteObjective := by funext y; rw [concreteObjective_eq, sub_zero]
  rw [hfn, sub_zero] at h; exact h

@[simp]
theorem gradient_concreteObjective (x : EuclideanSpace ℝ (Fin 2)) :
    gradient concreteObjective x = x :=
  (hasGradientAt_concreteObjective x).gradient

/-- `concreteObjective` satisfies `IsSmoothObjective` with $L = 1$ and minimizer $x^\star = 0$. -/
theorem isSmoothObjective_concreteObjective :
    IsSmoothObjective 1 concreteObjective 0 := by
  rw [isSmoothObjective_iff_hasLipschitzGrad]
  refine ⟨by norm_num, isMinOn_univ_iff.mpr fun x ↦ ?_, by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [concreteObjective_eq, concreteObjective_eq, norm_zero]
    nlinarith [sq_nonneg ‖x‖]
  · rw [gradient_concreteObjective]
    have h := (hasGradientAt_concreteObjective x).hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x = innerSL ℝ x := by
      ext v; simp
    rwa [hdual] at h
  · simp [gradient_concreteObjective]

/-- `concreteObjective` is $1$-strongly convex on $\mathbb{R}^2$. -/
theorem strongConvexOn_one_concreteObjective :
    StrongConvexOn Set.univ 1 concreteObjective := by
  rw [strongConvexOn_univ_iff_first_order fun x ↦
    (hasGradientAt_concreteObjective x).differentiableAt]
  intro x y
  rw [gradient_concreteObjective, concreteObjective_eq, concreteObjective_eq,
    norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
  linarith

/-- `concreteObjective` is $0$-strongly convex (convex) on $\mathbb{R}^2$. -/
theorem strongConvexOn_zero_concreteObjective :
    StrongConvexOn Set.univ 0 concreteObjective := by
  have hdiff : Differentiable ℝ concreteObjective :=
    fun x ↦ (hasGradientAt_concreteObjective x).differentiableAt
  rw [strongConvexOn_univ_iff_first_order hdiff]
  intro x y
  have h1 := (strongConvexOn_univ_iff_first_order hdiff).mp
    strongConvexOn_one_concreteObjective x y
  nlinarith [sq_nonneg ‖x - y‖]

/-- Per-step worker draw type `Fin 2 → Fin 3` indexing the excluded sample for each worker. -/
abbrev StepDraw : Type := Fin 2 → Fin 3

/-- Uniform discrete probability measure on `StepDraw` assigning mass $1/9$ to each draw pair. -/
noncomputable def stepDrawMeasure : Measure StepDraw :=
  (9 : ℝ≥0∞)⁻¹ • Measure.count

private lemma stepDrawMeasure_singleton (u : StepDraw) :
    stepDrawMeasure {u} = (9 : ℝ≥0∞)⁻¹ := by simp [stepDrawMeasure]

instance isProbabilityMeasure_stepDrawMeasure : IsProbabilityMeasure stepDrawMeasure := by
  refine ⟨?_⟩
  have hcard : Fintype.card StepDraw = 9 := by decide
  simp [stepDrawMeasure, smul_apply, hcard, ENNReal.inv_mul_cancel]

/-- Infinite-horizon product sample space `ℕ → StepDraw` for multi-worker Local SGD. -/
abbrev ConcreteSampleSpace : Type := ℕ → StepDraw

/-- Product probability measure $\bigotimes_{k \in \mathbb{N}} \text{`stepDrawMeasure`}$ on
`ConcreteSampleSpace`. -/
noncomputable def concreteMeasure : Measure ConcreteSampleSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ stepDrawMeasure)

instance isProbabilityMeasure_concreteMeasure : IsProbabilityMeasure concreteMeasure := by
  unfold concreteMeasure; infer_instance

/-- Natural prefix filtration $\mathcal{F}_k = \sigma(\omega_0, \dots, \omega_{k-1})$ on
`ConcreteSampleSpace`. -/
def concreteFiltration : Filtration ℕ (inferInstance : MeasurableSpace ConcreteSampleSpace) where
  seq k := MeasurableSpace.comap
    (fun ω : ConcreteSampleSpace ↦ fun j : Fin k ↦ ω j.val)
    (⊤ : MeasurableSpace (Fin k → StepDraw))
  mono' k l hkl := by
    rintro _ ⟨S, _, rfl⟩
    exact ⟨(fun h : Fin l → StepDraw ↦ fun j : Fin k ↦ h ⟨j.val, j.isLt.trans_le hkl⟩) ⁻¹' S,
      trivial, rfl⟩
  le' k := by
    classical
    rintro _ ⟨S, _, rfl⟩
    have hdecomp : (fun ω : ConcreteSampleSpace ↦ fun j : Fin k ↦ ω j.val) ⁻¹' S =
        ⋃ h ∈ (Finset.univ.filter fun h : Fin k → StepDraw ↦ h ∈ S),
          ⋂ j : Fin k, (Function.eval j.val) ⁻¹' ({h j} : Set StepDraw) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter, Set.mem_singleton_iff]
      exact ⟨fun hm ↦ ⟨fun j ↦ ω j.val, hm, fun _ ↦ rfl⟩,
        fun ⟨h, hS, hω⟩ ↦ (funext hω : (fun j : Fin k ↦ ω j.val) = h).symm ▸ hS⟩
    rw [hdecomp]
    exact Finset.measurableSet_biUnion _ fun h _ ↦ MeasurableSet.iInter fun j ↦
      measurable_pi_apply j.val (MeasurableSet.singleton (h j))

private def cylPrefix (k : ℕ) (h : Fin k → StepDraw) : Set ConcreteSampleSpace :=
  {ω | (fun j : Fin k ↦ ω j.val) = h}

private lemma measurableSet_cylPrefix (k : ℕ) (h : Fin k → StepDraw) :
    MeasurableSet[concreteFiltration k] (cylPrefix k h) := ⟨{h}, trivial, rfl⟩

private lemma concreteMeasure_real_cylPrefix (k : ℕ) (h : Fin k → StepDraw) :
    concreteMeasure.real (cylPrefix k h) = (9 : ℝ)⁻¹ ^ k := by
  have hpi : cylPrefix k h =
      (Finset.range k : Set ℕ).pi
        (fun i ↦ if hi : i < k then ({h ⟨i, hi⟩} : Set StepDraw) else Set.univ) := by
    ext ω
    constructor
    · intro hω i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hval := congrFun hω ⟨i, hik⟩
      simp [hik, hval]
    · intro hω
      funext j
      have hj := hω j.val (Finset.mem_range.mpr j.isLt)
      simpa [j.isLt] using hj
  have hm : concreteMeasure (cylPrefix k h) = ((9 : ℝ≥0∞)⁻¹) ^ k := by
    rw [hpi, concreteMeasure, Measure.infinitePi_pi]
    · have hterm : ∀ i ∈ Finset.range k,
          stepDrawMeasure (if hi : i < k then ({h ⟨i, hi⟩} : Set StepDraw) else Set.univ) =
            (9 : ℝ≥0∞)⁻¹ := fun i hi ↦ by simp [Finset.mem_range.mp hi, stepDrawMeasure_singleton]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
    · intro i _; by_cases hi : i < k <;> simp [hi]
  rw [measureReal_def, hm, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private def extHist {k : ℕ} (h : Fin k → StepDraw) (u : StepDraw) (j : Fin (k + 1)) : StepDraw :=
  if hj : j.val < k then h ⟨j.val, hj⟩ else u

private lemma cylPrefix_succ_extHist (k : ℕ) (h : Fin k → StepDraw) (u : StepDraw) :
    cylPrefix (k + 1) (extHist h u) = cylPrefix k h ∩ {ω | ω k = u} := by
  ext ω
  constructor
  · intro hω
    refine ⟨funext fun j ↦ ?_, ?_⟩
    · have hj := congrFun hω ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      simpa [extHist, j.isLt] using hj
    · have hk := congrFun hω ⟨k, Nat.lt_succ_self k⟩
      simpa [extHist] using hk
  · rintro ⟨hh, hu⟩
    funext ⟨j, hj⟩
    by_cases hjk : j < k
    · simpa [extHist, hjk] using congrFun hh ⟨j, hjk⟩
    · have hjeq : j = k := by omega
      subst hjeq; simpa [extHist] using hu

private lemma sum_indicator_cylPrefix_eq {E : Type*} [AddCommMonoid E]
    (k : ℕ) (φ : (Fin k → StepDraw) → E) (ω : ConcreteSampleSpace) :
    (∑ h : Fin k → StepDraw, (cylPrefix k h).indicator (fun _ ↦ φ h) ω) =
      φ (fun j : Fin k ↦ ω j.val) := by
  rw [Finset.sum_eq_single (fun j : Fin k ↦ ω j.val)]
  · exact Set.indicator_of_mem rfl _
  · intro h _ hh
    exact Set.indicator_of_notMem (fun hmem : (fun j : Fin k ↦ ω j.val) = h ↦ hh hmem.symm) _
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma sum_indicator_step_eq {E : Type*} [AddCommMonoid E]
    (k : ℕ) (Ψ : (Fin k → StepDraw) → StepDraw → E) (ω : ConcreteSampleSpace) :
    (∑ h : Fin k → StepDraw, ∑ u : StepDraw,
      (cylPrefix (k + 1) (extHist h u)).indicator (fun _ ↦ Ψ h u) ω) =
        Ψ (fun j : Fin k ↦ ω j.val) (ω k) := by
  simp_rw [cylPrefix_succ_extHist]
  rw [Finset.sum_eq_single (fun j : Fin k ↦ ω j.val)]
  · rw [Finset.sum_eq_single (ω k)]
    · have hmem : ω ∈ cylPrefix k (fun j : Fin k ↦ ω j.val) ∩ {ω' | ω' k = ω k} := ⟨rfl, rfl⟩
      exact Set.indicator_of_mem hmem _
    · intro u _ hu
      exact Set.indicator_of_notMem
        (fun hmem : ω ∈ cylPrefix k _ ∩ {ω' | ω' k = u} ↦ hu hmem.2.symm) _
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro h _ hh
    refine Finset.sum_eq_zero fun u _ ↦ Set.indicator_of_notMem ?_ _
    exact fun hmem : ω ∈ cylPrefix k h ∩ {ω' | ω' k = u} ↦ hh hmem.1.symm
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma stronglyMeasurable_step_fn {E : Type*} [NormedAddCommGroup E]
    (k : ℕ) (Ψ : (Fin k → StepDraw) → StepDraw → E) :
    StronglyMeasurable[concreteFiltration (k + 1)]
      (fun ω : ConcreteSampleSpace ↦ Ψ (fun j : Fin k ↦ ω j.val) (ω k)) := by
  have hdecomp : (fun ω : ConcreteSampleSpace ↦ Ψ (fun j : Fin k ↦ ω j.val) (ω k)) =
      ∑ h : Fin k → StepDraw, ∑ u : StepDraw,
        (cylPrefix (k + 1) (extHist h u)).indicator (fun _ ↦ Ψ h u) := by
    ext ω; simp only [Finset.sum_apply]; exact (sum_indicator_step_eq k Ψ ω).symm
  rw [hdecomp]
  refine Finset.stronglyMeasurable_sum _ fun h _ ↦ Finset.stronglyMeasurable_sum _ fun u _ ↦ ?_
  exact stronglyMeasurable_const.indicator (measurableSet_cylPrefix (k + 1) (extHist h u))

private lemma memLp_step_fn {E : Type*} [NormedAddCommGroup E]
    (k : ℕ) (Ψ : (Fin k → StepDraw) → StepDraw → E) :
    MemLp (fun ω : ConcreteSampleSpace ↦ Ψ (fun j : Fin k ↦ ω j.val) (ω k)) 2 concreteMeasure := by
  have hsm := (stronglyMeasurable_step_fn k Ψ).mono (concreteFiltration.le (k + 1))
  refine MemLp.of_bound hsm.aestronglyMeasurable
    (∑ h : Fin k → StepDraw, ∑ u : StepDraw, ‖Ψ h u‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (Finset.single_le_sum (fun u _ ↦ norm_nonneg _) (Finset.mem_univ (ω k))).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ (fun j : Fin k ↦ ω j.val)))

private lemma condExp_concreteFiltration {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (Ψ : (Fin k → StepDraw) → StepDraw → E) :
    concreteMeasure[fun ω ↦ Ψ (fun j : Fin k ↦ ω j.val) (ω k) | concreteFiltration k]
      =ᵐ[concreteMeasure]
      fun ω ↦ (9 : ℝ)⁻¹ • ∑ u : StepDraw, Ψ (fun j : Fin k ↦ ω j.val) u := by
  have hf_int : Integrable (fun ω ↦ Ψ (fun j : Fin k ↦ ω j.val) (ω k)) concreteMeasure :=
    (memLp_step_fn k Ψ).integrable one_le_two
  have hg_pt : (fun ω : ConcreteSampleSpace ↦
      (9 : ℝ)⁻¹ • ∑ u : StepDraw, Ψ (fun j : Fin k ↦ ω j.val) u) =
      fun ω ↦ ∑ h : Fin k → StepDraw,
        (cylPrefix k h).indicator (fun _ ↦ (9 : ℝ)⁻¹ • ∑ u : StepDraw, Ψ h u) ω :=
    funext fun ω ↦
      (sum_indicator_cylPrefix_eq k (fun h ↦ (9 : ℝ)⁻¹ • ∑ u : StepDraw, Ψ h u) ω).symm
  have hf_pt : (fun ω : ConcreteSampleSpace ↦ Ψ (fun j : Fin k ↦ ω j.val) (ω k)) =
      fun ω ↦ ∑ h : Fin k → StepDraw, ∑ u : StepDraw,
        (cylPrefix (k + 1) (extHist h u)).indicator (fun _ ↦ Ψ h u) ω :=
    funext fun ω ↦ (sum_indicator_step_eq k Ψ ω).symm
  have hg_sm : StronglyMeasurable[concreteFiltration k]
      (fun ω : ConcreteSampleSpace ↦
        (9 : ℝ)⁻¹ • ∑ u : StepDraw, Ψ (fun j : Fin k ↦ ω j.val) u) := by
    have hg_sum : (fun ω : ConcreteSampleSpace ↦
        (9 : ℝ)⁻¹ • ∑ u : StepDraw, Ψ (fun j : Fin k ↦ ω j.val) u) =
        ∑ h : Fin k → StepDraw,
          (cylPrefix k h).indicator (fun _ ↦ (9 : ℝ)⁻¹ • ∑ u : StepDraw, Ψ h u) := by
      ext ω; simp only [Finset.sum_apply]; exact congrFun hg_pt ω
    rw [hg_sum]
    exact Finset.stronglyMeasurable_sum _ fun h _ ↦
      stronglyMeasurable_const.indicator (measurableSet_cylPrefix k h)
  have hg_int : Integrable (fun ω : ConcreteSampleSpace ↦
      (9 : ℝ)⁻¹ • ∑ u : StepDraw, Ψ (fun j : Fin k ↦ ω j.val) u) concreteMeasure := by
    rw [hg_pt]
    exact integrable_finsetSum _ fun h _ ↦
      (integrable_const _).indicator (concreteFiltration.le k _ (measurableSet_cylPrefix k h))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (concreteFiltration.le k) hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
  rcases hs with ⟨S, _, rfl⟩
  set preS : Set ConcreteSampleSpace :=
    (fun ω : ConcreteSampleSpace ↦ fun j : Fin k ↦ ω j.val) ⁻¹' S
  have hpreS_meas : MeasurableSet preS := concreteFiltration.le k preS ⟨S, trivial, rfl⟩
  rw [hg_pt, hf_pt, integral_finsetSum _ fun h _ ↦
      ((integrable_const _).indicator
        (concreteFiltration.le k _ (measurableSet_cylPrefix k h))).integrableOn,
    integral_finsetSum _ fun h _ ↦
      (integrable_finsetSum _ fun u _ ↦
        (integrable_const _).indicator
          (concreteFiltration.le (k + 1) _
            (measurableSet_cylPrefix (k + 1) (extHist h u)))).integrableOn]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [integral_finsetSum _ fun u _ ↦
    ((integrable_const _).indicator
      (concreteFiltration.le (k + 1) _
        (measurableSet_cylPrefix (k + 1) (extHist h u)))).integrableOn]
  have hm_cyl : MeasurableSet (cylPrefix k h) :=
    concreteFiltration.le k _ (measurableSet_cylPrefix k h)
  rw [← integral_indicator hpreS_meas, Set.indicator_indicator,
    integral_indicator (hpreS_meas.inter hm_cyl), setIntegral_const]
  have hterm_f : ∀ u : StepDraw,
      ∫ ω in preS, (cylPrefix (k + 1) (extHist h u)).indicator (fun _ ↦ Ψ h u) ω
        ∂concreteMeasure =
        concreteMeasure.real (preS ∩ cylPrefix (k + 1) (extHist h u)) • Ψ h u := fun u ↦ by
    have hm_ext : MeasurableSet (cylPrefix (k + 1) (extHist h u)) :=
      concreteFiltration.le (k + 1) _ (measurableSet_cylPrefix (k + 1) (extHist h u))
    rw [← integral_indicator hpreS_meas, Set.indicator_indicator,
      integral_indicator (hpreS_meas.inter hm_ext), setIntegral_const]
  simp_rw [hterm_f]
  by_cases hh : h ∈ S
  · have hinter_k : preS ∩ cylPrefix k h = cylPrefix k h :=
      Set.inter_eq_right.mpr fun ω hω ↦ show (fun j : Fin k ↦ ω j.val) ∈ S from hω.symm ▸ hh
    have hinter_succ : ∀ u : StepDraw,
        preS ∩ cylPrefix (k + 1) (extHist h u) = cylPrefix (k + 1) (extHist h u) := fun u ↦ by
      rw [cylPrefix_succ_extHist, ← Set.inter_assoc, hinter_k]
    simp_rw [hinter_k, hinter_succ, concreteMeasure_real_cylPrefix, pow_succ, smul_smul,
      ← Finset.smul_sum]
  · have hinter_k : preS ∩ cylPrefix k h = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hmem, heq⟩ ↦ hh (heq ▸ hmem)
    have hinter_succ : ∀ u : StepDraw, preS ∩ cylPrefix (k + 1) (extHist h u) = ∅ := fun u ↦ by
      rw [cylPrefix_succ_extHist, ← Set.inter_assoc, hinter_k, Set.empty_inter]
    simp [hinter_k, hinter_succ]

/-- Adaptive minibatch selection rule choosing size-$2$ subset `Finset.univ.erase r` when
$\|x\|^2 \ge 2/3$ and augmenting to the full local dataset `Finset.univ` (size $3$) when
$\|x\|^2 < 2/3$. -/
noncomputable def concreteBatch (x : EuclideanSpace ℝ (Fin 2)) (r : Fin 3) : Finset (Fin 3) :=
  if (2 / 3 : ℝ) ≤ ‖x‖ ^ 2 then Finset.univ.erase r else Finset.univ

theorem concreteBatch_def (x : EuclideanSpace ℝ (Fin 2)) (r : Fin 3) :
    concreteBatch x r = if (2 / 3 : ℝ) ≤ ‖x‖ ^ 2 then Finset.univ.erase r else Finset.univ := by
  rfl

private noncomputable def concreteNoiseVec (x : EuclideanSpace ℝ (Fin 2)) (r : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  if (2 / 3 : ℝ) ≤ ‖x‖ ^ 2 then (1 / 2 : ℝ) • concreteSample r else 0

private lemma localBatchGrad_concreteBatch_eq
    (x : EuclideanSpace ℝ (Fin 2)) (r : Fin 3) :
    localBatchGrad concreteSampleLoss concreteSample (concreteBatch x r) x =
      x + concreteNoiseVec x r := by
  rw [concreteBatch_def, concreteNoiseVec]
  split_ifs with hx
  · rw [localBatchGrad_def]
    have hcard : #(Finset.univ.erase r) = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have hsum : (∑ i ∈ Finset.univ.erase r,
        gradient (fun y ↦ concreteSampleLoss y (concreteSample i)) x) =
        (2 : ℝ) • x + concreteSample r := by
      simp_rw [gradient_concreteSampleLoss]
      have hfull : (∑ i : Fin 3, (x - concreteSample i)) = (3 : ℝ) • x := by
        rw [Finset.sum_sub_distrib, sum_concreteSample, sub_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        norm_num
      have herase := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
        (fun i ↦ x - concreteSample i) (Finset.mem_univ r)
      rw [hfull] at herase
      rw [eq_sub_of_add_eq' herase]
      ext j; simp; ring
    rw [hcard, hsum, Nat.cast_ofNat, smul_add, smul_smul]; norm_num
  · rw [localBatchGrad_def]
    simp_rw [gradient_concreteSampleLoss]
    rw [Finset.card_univ, Fintype.card_fin, Finset.sum_sub_distrib, sum_concreteSample, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num

private lemma sum_concreteNoiseVec (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ r : Fin 3, concreteNoiseVec x r) = 0 := by
  simp only [concreteNoiseVec]
  split_ifs
  · rw [← Finset.smul_sum, sum_concreteSample, smul_zero]
  · simp

private def stepDrawEquiv : Fin 3 × Fin 3 ≃ StepDraw where
  toFun p i := if i = 0 then p.1 else p.2
  invFun u := (u 0, u 1)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv u := by ext i; fin_cases i <;> simp

private lemma sum_stepDraw_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m : Fin 2) (φ : Fin 3 → E) :
    (∑ u : StepDraw, φ (u m)) = (3 : ℝ) • ∑ r : Fin 3, φ r := by
  rw [← stepDrawEquiv.sum_comp]
  fin_cases m
  · simp [stepDrawEquiv, Fintype.sum_prod_type, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]
  · simp [stepDrawEquiv, Fintype.sum_prod_type_right, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]

/-- Adaptive finite-sum stochastic Local SGD gradient process generated along
`localSGDBatchIterate` with period $H = 2$ on `ConcreteSampleSpace`. -/
noncomputable def concreteGradProcess (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (m : Fin 2) (ω : ConcreteSampleSpace) : EuclideanSpace ℝ (Fin 2) :=
  let xk := localSGDBatchIterate 2 x₀ α
    (fun j m' x ↦ localBatchGrad concreteSampleLoss concreteSample
      (concreteBatch x (ω j m')) x) k m
  localBatchGrad concreteSampleLoss concreteSample (concreteBatch xk (ω k m)) xk

/-- Feedback identity expressing `concreteGradProcess` directly at the Local SGD iterate
`localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m ω`. -/
theorem concreteGradProcess_eq (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (m : Fin 2) (ω : ConcreteSampleSpace) :
    concreteGradProcess α x₀ k m ω =
      localBatchGrad concreteSampleLoss concreteSample
        (concreteBatch (localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m ω) (ω k m))
        (localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m ω) := by
  have heq := localSGDBatchIterate_eq_localSGDIterate 2 x₀ α
    (fun j m' x ↦ localBatchGrad concreteSampleLoss concreteSample
      (concreteBatch x (ω j m')) x)
  have hproc : localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m ω =
      localSGDBatchIterate 2 x₀ α
        (fun j m' x ↦ localBatchGrad concreteSampleLoss concreteSample
          (concreteBatch x (ω j m')) x) k m := by
    rw [localSGDProcess_eq_iterate]
    exact congrFun (congrFun heq.symm k) m
  simp only [concreteGradProcess, hproc]

private noncomputable def concreteHistIterate (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (k : ℕ) → (Fin k → StepDraw) → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0, _, _ => x₀
  | k + 1, h, m =>
      let xk := concreteHistIterate α x₀ k
        (fun j : Fin k ↦ h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      let gk := fun m' : Fin 2 ↦ localBatchGrad concreteSampleLoss concreteSample
        (concreteBatch (xk m') (h ⟨k, Nat.lt_succ_self k⟩ m')) (xk m')
      if 2 ∣ (k + 1) then
        (2 : ℝ)⁻¹ • ∑ m' : Fin 2, (xk m' - α k • gk m')
      else
        xk m - α k • gk m

private lemma localSGDProcess_concrete_eq_hist (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (m : Fin 2) (ω : ConcreteSampleSpace) :
    localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m ω =
      concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m := by
  induction k generalizing m with
  | zero => simp [concreteHistIterate]
  | succ k ih =>
      rw [localSGDProcess_succ]
      simp only [concreteHistIterate]
      have hgk : ∀ m' : Fin 2,
          concreteGradProcess α x₀ k m' ω =
            localBatchGrad concreteSampleLoss concreteSample
              (concreteBatch (concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m') (ω k m'))
              (concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m') :=
        fun m' ↦ by rw [concreteGradProcess_eq, ih m']
      split_ifs <;> simp [ih, hgk]

/-- For every step-size schedule $\alpha : \mathbb{N} \to \mathbb{R}$ and initial point
$x_0 \in \mathbb{R}^2$, `concreteGradProcess α x₀` satisfies `IsLocalSGDWithNormTest` with
$H = 2$ and $\eta = 1/2$ on `(ConcreteSampleSpace, concreteMeasure, concreteFiltration)`. -/
theorem concrete_isLocalSGDWithNormTest (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsLocalSGDWithNormTest 2 x₀ α (fun _ ↦ (1 / 2 : ℝ))
      concreteObjective concreteFiltration concreteMeasure (concreteGradProcess α x₀) := by
  have hg_step : ∀ k m, concreteGradProcess α x₀ k m =
      fun ω ↦ concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m +
        concreteNoiseVec (concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m) (ω k m) := by
    intro k m; ext ω
    rw [concreteGradProcess_eq, localSGDProcess_concrete_eq_hist, localBatchGrad_concreteBatch_eq]
  have hnorm_each : ∀ k (m : Fin 2),
      concreteMeasure[fun ω ↦
        ‖concreteGradProcess α x₀ k m ω - gradient concreteObjective
          (localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m ω)‖ ^ 2 |
        concreteFiltration k] ≤ᵐ[concreteMeasure]
      fun ω ↦ (1 / 2 : ℝ) ^ 2 * ‖gradient concreteObjective
        (localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m ω)‖ ^ 2 := by
    intro k m
    have hfn : (fun ω : ConcreteSampleSpace ↦
        ‖concreteGradProcess α x₀ k m ω - gradient concreteObjective
          (localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m ω)‖ ^ 2) =
        fun ω ↦ ‖concreteNoiseVec
          (concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m) (ω k m)‖ ^ 2 := by
      ext ω; simp [congrFun (hg_step k m) ω, gradient_concreteObjective,
        localSGDProcess_concrete_eq_hist]
    rw [hfn]
    refine (condExp_concreteFiltration k
      (fun h u ↦ ‖concreteNoiseVec (concreteHistIterate α x₀ k h m) (u m)‖ ^ 2)).mono
      fun ω hω ↦ ?_
    dsimp only at hω ⊢
    rw [hω, gradient_concreteObjective, localSGDProcess_concrete_eq_hist]
    set xk := concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m
    rw [sum_stepDraw_apply m (fun r ↦ ‖concreteNoiseVec xk r‖ ^ 2), smul_eq_mul, smul_eq_mul]
    by_cases hx : (2 / 3 : ℝ) ≤ ‖xk‖ ^ 2
    · have hsq : ∀ r : Fin 3, ‖concreteNoiseVec xk r‖ ^ 2 = (1 / 4 : ℝ) * ‖concreteSample r‖ ^ 2 :=
        fun r ↦ by
          simp only [concreteNoiseVec, hx, ↓reduceIte, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
          ring
      simp_rw [hsq]; rw [← Finset.mul_sum, sum_norm_sq_concreteSample]; linarith
    · have hsq : ∀ r : Fin 3, ‖concreteNoiseVec xk r‖ ^ 2 = 0 := fun r ↦ by
        simp [concreteNoiseVec, hx]
      simp_rw [hsq]; simp only [Finset.sum_const_zero, mul_zero]; positivity
  rw [isLocalSGDWithNormTest_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k m; rw [hg_step k m]
    exact stronglyMeasurable_step_fn k fun h u ↦
      concreteHistIterate α x₀ k h m + concreteNoiseVec (concreteHistIterate α x₀ k h m) (u m)
  · intro k m; rw [hg_step k m]
    exact memLp_step_fn k fun h u ↦
      concreteHistIterate α x₀ k h m + concreteNoiseVec (concreteHistIterate α x₀ k h m) (u m)
  · intro k m; rw [hg_step k m]
    refine (condExp_concreteFiltration k fun h u ↦
      concreteHistIterate α x₀ k h m +
        concreteNoiseVec (concreteHistIterate α x₀ k h m) (u m)).mono fun ω hω ↦ ?_
    dsimp only at hω ⊢
    rw [hω, gradient_concreteObjective, localSGDProcess_concrete_eq_hist]
    set xk := concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card StepDraw = 9 := by decide
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℝ,
      sum_stepDraw_apply m (fun r ↦ concreteNoiseVec xk r), sum_concreteNoiseVec,
      smul_zero, add_zero, smul_smul]
    norm_num
  · intro k m₁ m₂ hne
    have hfn : (fun ω : ConcreteSampleSpace ↦
        ⟪concreteGradProcess α x₀ k m₁ ω - gradient concreteObjective
            (localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m₁ ω),
          concreteGradProcess α x₀ k m₂ ω - gradient concreteObjective
            (localSGDProcess 2 x₀ α (concreteGradProcess α x₀) k m₂ ω)⟫) =
        fun ω ↦ ⟪concreteNoiseVec
            (concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m₁) (ω k m₁),
          concreteNoiseVec
            (concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m₂) (ω k m₂)⟫ := by
      ext ω
      simp [congrFun (hg_step k m₁) ω, congrFun (hg_step k m₂) ω, gradient_concreteObjective,
        localSGDProcess_concrete_eq_hist]
    rw [hfn]
    refine (condExp_concreteFiltration k fun h u ↦
      ⟪concreteNoiseVec (concreteHistIterate α x₀ k h m₁) (u m₁),
        concreteNoiseVec (concreteHistIterate α x₀ k h m₂) (u m₂)⟫).mono fun ω hω ↦ ?_
    dsimp only at hω ⊢
    rw [hω]
    set x₁ := concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m₁
    set x₂ := concreteHistIterate α x₀ k (fun j : Fin k ↦ ω j.val) m₂
    have hsum0 : (∑ u : StepDraw,
        ⟪concreteNoiseVec x₁ (u m₁), concreteNoiseVec x₂ (u m₂)⟫) = 0 := by
      rw [← stepDrawEquiv.sum_comp]
      fin_cases m₁ <;> fin_cases m₂
      · exact absurd rfl hne
      · simp [stepDrawEquiv, Fintype.sum_prod_type, ← inner_sum, sum_concreteNoiseVec]
      · simp [stepDrawEquiv, Fintype.sum_prod_type, ← sum_inner, sum_concreteNoiseVec]
      · exact absurd rfl hne
    change (9 : ℝ)⁻¹ • ∑ u : StepDraw,
      ⟪concreteNoiseVec x₁ (u m₁), concreteNoiseVec x₂ (u m₂)⟫ = 0
    rw [hsum0, smul_zero]
  · exact isHeterogeneousLocalNormTest_iff.mpr hnorm_each

/-- Non-degenerate initial point $x_0 = (2, 1) \in \mathbb{R}^2$ with $\|x_0\|^2 = 5 \ge 2/3$. -/
noncomputable def concreteInit : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)

@[simp]
theorem norm_sq_concreteInit : ‖concreteInit‖ ^ 2 = 5 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [concreteInit, Fin.sum_univ_two]; norm_num

theorem concreteInit_ne_zero : concreteInit ≠ 0 := by
  intro h0; have hn : ‖concreteInit‖ ^ 2 = 0 := by simp [h0]
  linarith [norm_sq_concreteInit]

/-- At step $k = 0$ and worker $m = 0$, the stochastic minibatch gradient variance at
`concreteInit` equals $1/6 > 0$. -/
theorem concrete_grad_variance_zero (α : ℕ → ℝ) :
    ∫ ω, ‖concreteGradProcess α concreteInit 0 0 ω -
        gradient concreteObjective
          (localSGDProcess 2 concreteInit α (concreteGradProcess α concreteInit) 0 0 ω)‖ ^ 2
      ∂concreteMeasure = 1 / 6 := by
  have hfn : (fun ω : ConcreteSampleSpace ↦
      ‖concreteGradProcess α concreteInit 0 0 ω - gradient concreteObjective
        (localSGDProcess 2 concreteInit α (concreteGradProcess α concreteInit) 0 0 ω)‖ ^ 2) =
      fun ω ↦ ‖(1 / 2 : ℝ) • concreteSample (ω 0 0)‖ ^ 2 := by
    ext ω
    rw [localSGDProcess_zero, concreteGradProcess_eq, localSGDProcess_zero,
      localBatchGrad_concreteBatch_eq, gradient_concreteObjective, add_sub_cancel_left]
    simp [concreteNoiseVec]; norm_num
  rw [hfn, ← integral_condExp (concreteFiltration.le 0),
    integral_congr_ae (condExp_concreteFiltration 0
      (fun _ u ↦ ‖(1 / 2 : ℝ) • concreteSample (u 0)‖ ^ 2)),
    integral_const, probReal_univ, one_smul]
  rw [sum_stepDraw_apply 0 (fun r ↦ ‖(1 / 2 : ℝ) • concreteSample r‖ ^ 2), smul_eq_mul, smul_eq_mul]
  have hsq : ∀ r : Fin 3,
      ‖(1 / 2 : ℝ) • concreteSample r‖ ^ 2 = (1 / 4 : ℝ) * ‖concreteSample r‖ ^ 2 := fun r ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]; ring
  simp_rw [hsq]; rw [← Finset.mul_sum, sum_norm_sq_concreteSample]; norm_num

/-- Exact inter-worker consensus drift at local step $k = 1$:
$\mathbb{E}\|x_1^0 - \bar{x}_1\|^2 = \frac{1}{12} \alpha_0^2$. -/
theorem concrete_consensus_drift_one_eq (α : ℕ → ℝ) :
    ∫ ω, ‖localSGDProcess 2 concreteInit α (concreteGradProcess α concreteInit) 1 0 ω -
        virtualAvgProcess concreteInit α (concreteGradProcess α concreteInit) 1 ω‖ ^ 2
      ∂concreteMeasure = (1 / 12 : ℝ) * (α 0) ^ 2 := by
  have hfn : (fun ω : ConcreteSampleSpace ↦
      ‖localSGDProcess 2 concreteInit α (concreteGradProcess α concreteInit) 1 0 ω -
        virtualAvgProcess concreteInit α (concreteGradProcess α concreteInit) 1 ω‖ ^ 2) =
      fun ω ↦ ‖(-(α 0 / 4)) • (concreteSample (ω 0 0) - concreteSample (ω 0 1))‖ ^ 2 := by
    ext ω
    have hg0 : ∀ m : Fin 2,
        concreteGradProcess α concreteInit 0 m ω =
          concreteInit + (1 / 2 : ℝ) • concreteSample (ω 0 m) := fun m ↦ by
      rw [concreteGradProcess_eq, localSGDProcess_zero, localBatchGrad_concreteBatch_eq]
      simp [concreteNoiseVec]; norm_num
    have hndvd : ¬ (2 ∣ 1) := by decide
    rw [localSGDProcess_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, localSGDProcess_zero,
      virtualAvgProcess_succ, virtualAvgProcess_zero, Fin.sum_univ_two, hg0 0, hg0 1]
    congr 2; ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hfn, ← integral_condExp (concreteFiltration.le 0),
    integral_congr_ae (condExp_concreteFiltration 0
      (fun _ u ↦ ‖(-(α 0 / 4)) • (concreteSample (u 0) - concreteSample (u 1))‖ ^ 2)),
    integral_const, probReal_univ, one_smul, ← stepDrawEquiv.sum_comp]
  have hprod : (∑ p : Fin 3 × Fin 3,
      ‖(-(α 0 / 4)) • (concreteSample (stepDrawEquiv p 0) -
        concreteSample (stepDrawEquiv p 1))‖ ^ 2) =
      ∑ r₀ : Fin 3, ∑ r₁ : Fin 3,
        ‖(-(α 0 / 4)) • (concreteSample r₀ - concreteSample r₁)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
    simp [stepDrawEquiv]
  rw [hprod, smul_eq_mul]
  have hterm : ∀ r₀ r₁ : Fin 3,
      ‖(-(α 0 / 4)) • (concreteSample r₀ - concreteSample r₁)‖ ^ 2 =
        ((α 0) ^ 2 / 16) * ‖concreteSample r₀ - concreteSample r₁‖ ^ 2 := fun r₀ r₁ ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hpair_sum : (∑ r₀ : Fin 3, ∑ r₁ : Fin 3,
      ‖concreteSample r₀ - concreteSample r₁‖ ^ 2) = 12 := by
    have hsq_ij : ∀ r₀ r₁ : Fin 3,
        ‖concreteSample r₀ - concreteSample r₁‖ ^ 2 =
          (concreteSample r₀ 0 - concreteSample r₁ 0) ^ 2 +
            (concreteSample r₀ 1 - concreteSample r₁ 1) ^ 2 := fun r₀ r₁ ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    simp_rw [hsq_ij, Fin.sum_univ_three]
    simp [concreteSample_zero, concreteSample_one, concreteSample_two]; norm_num
  rw [hpair_sum]; ring

/-- Whenever $\alpha_0 \ne 0$, inter-worker consensus drift at local step $k = 1$ is strictly
positive. -/
theorem concrete_consensus_drift_one_pos {α : ℕ → ℝ} (hα : α 0 ≠ 0) :
    0 < ∫ ω, ‖localSGDProcess 2 concreteInit α (concreteGradProcess α concreteInit) 1 0 ω -
        virtualAvgProcess concreteInit α (concreteGradProcess α concreteInit) 1 ω‖ ^ 2
      ∂concreteMeasure := by
  rw [concrete_consensus_drift_one_eq]
  have hsq : 0 < (α 0) ^ 2 := sq_pos_of_ne_zero hα
  positivity

/-- At synchronization step $k = 2$ ($H = 2 \mid 2$), every worker's iterate coincides
pathwise with the virtual averaged iterate $\bar{x}_2(\omega)$. -/
theorem concrete_consensus_sync_two (α : ℕ → ℝ) (m : Fin 2) (ω : ConcreteSampleSpace) :
    localSGDProcess 2 concreteInit α (concreteGradProcess α concreteInit) 2 m ω =
      virtualAvgProcess concreteInit α (concreteGradProcess α concreteInit) 2 ω := by
  rw [localSGDProcess_eq_iterate, virtualAvgProcess_eq_iterate]
  exact localSGDIterate_eq_virtualAvgIterate_of_dvd (by decide : 0 < 2) concreteInit α
    (fun j m' ↦ concreteGradProcess α concreteInit j m' ω) (dvd_refl 2) m

end ConcreteAdaptiveMinibatch

end Papers.arxiv_2406_13936
