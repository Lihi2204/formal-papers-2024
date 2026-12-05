module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance",
   arXiv:2412.10276, https://arxiv.org/abs/2412.10276. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10276.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Empirical Measures, Compact Index Space, and Normalized Process (Sections 2 & 6)

Formalization of the empirical measure setup, dual supremum identity (Equation (6.1)), and
normalized empirical process in Sections 2 and 6 of Bobkov and Götze, *Quantified Cramér–Wold
Continuity Theorem for the Kantorovich Transport Distance* (`arXiv:2412.10276`):

- Empirical probability measures $\mu_n = \frac{1}{n} \sum_{k=1}^n \delta_{X_k}$ and
  one-dimensional projected empirical measures
  $\mu_{n,\theta} = \frac{1}{n} \sum_{k=1}^n \delta_{\langle X_k, \theta \rangle}$
  (Equations (2.1)–(2.2)).
- Compact metric space $U_1([-1, 1])$ (`UnitIntervalLipBall`) of $1$-Lipschitz functions
  vanishing at $0$ via Arzelà–Ascoli, product metric space $T = U_1([-1, 1]) \times S^{d-1}$
  (`MaxSlicedEmpiricalIndex`) of diameter $\le 4$, and dual supremum identity (Equation (6.1)).
- Normalized empirical process
  $$\xi(t, \omega) = \frac{1}{\sqrt{n}} \sum_{k=1}^n \left(u(\langle X_k(\omega), \theta \rangle) -
    \mathbb{E}[u(\langle X_k, \theta \rangle)]\right)$$
  (`empiricalSlicedProcess`) and its continuity, measurability, and uniform bounds.

## Main declarations

- `Papers.arxiv_2412_10276.empiricalMeasureVec`
- `Papers.arxiv_2412_10276.projectedEmpiricalMeasure`
- `Papers.arxiv_2412_10276.UnitIntervalLipBall`
- `Papers.arxiv_2412_10276.MaxSlicedEmpiricalIndex`
- `Papers.arxiv_2412_10276.evalMaxSlicedIndex`
- `Papers.arxiv_2412_10276.unitSphereMaxSlicedW1_empiricalMeasure_eq_iSup`
- `Papers.arxiv_2412_10276.empiricalSlicedProcess`
- `Papers.arxiv_2412_10276.unitSphereMaxSlicedW1_empiricalMeasure_eq_inv_sqrt_mul_iSup`

## Source correspondence

- `Cramer-Wold9-update.tex`:
  - Section 2, Equations (2.1)–(2.2).
  - Section 6, index space $T = U \times S^{d-1}$, Equation (6.1), and empirical process $\xi(t)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_10276

/-! ### 1. Empirical Measures and One-Dimensional Projections (Equations (2.1)–(2.2)) -/

section EmpiricalMeasures

variable {Ω : Type*}

/-- Empirical measure $\mu_n = \frac{1}{n} \sum_{k=1}^n \delta_{X_k}$ of $n$ random vectors
in $\mathbb{R}^d$ (Equation (2.1)). -/
def empiricalMeasureVec {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.empiricalFiniteMeasure fun k ↦ X k ω : Measure _)

/-- Definitional expansion of `empiricalMeasureVec`. -/
theorem empiricalMeasureVec_def {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    empiricalMeasureVec X ω =
      (TauCeti.Probability.empiricalFiniteMeasure fun k ↦ X k ω : Measure _) := rfl

/-- For $n \ge 1$, `empiricalMeasureVec` agrees with
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem empiricalMeasureVec_eq_empiricalMeasureOfFintype {d n : ℕ} [NeZero n]
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    empiricalMeasureVec X ω =
      (TauCeti.Probability.empiricalMeasureOfFintype fun k ↦ X k ω : Measure _) := by
  simp [empiricalMeasureVec_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    TauCeti.Probability.empiricalFiniteMeasure_toMeasure]

instance isProbabilityMeasure_empiricalMeasureVec {d n : ℕ} [NeZero n]
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    IsProbabilityMeasure (empiricalMeasureVec X ω) :=
  TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure _

/-- Integrating a strongly measurable function against `empiricalMeasureVec` averages over the
sample $X_1(\omega), \dots, X_n(\omega)$. -/
theorem integral_empiricalMeasureVec {d n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂empiricalMeasureVec X ω = (n : ℝ)⁻¹ * ∑ k : Fin n, f (X k ω) := by
  rw [empiricalMeasureVec_def, TauCeti.Probability.integral_empiricalFiniteMeasure hf]
  simp [smul_eq_mul]

/-- Projected one-dimensional empirical measure
$\mu_{n,\theta} = \frac{1}{n} \sum_{k=1}^n \delta_{\langle X_k, \theta \rangle}$
(Equation (2.2)). -/
def projectedEmpiricalMeasure {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (ω : Ω) : Measure ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure fun k ↦ ⟪X k ω, θ⟫ : Measure _)

/-- Definitional expansion of `projectedEmpiricalMeasure`. -/
theorem projectedEmpiricalMeasure_def {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    projectedEmpiricalMeasure X θ ω =
      (TauCeti.Probability.empiricalFiniteMeasure fun k ↦ ⟪X k ω, θ⟫ : Measure _) := rfl

/-- For $n \ge 1$, `projectedEmpiricalMeasure` agrees with
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem projectedEmpiricalMeasure_eq_empiricalMeasureOfFintype {d n : ℕ} [NeZero n]
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    projectedEmpiricalMeasure X θ ω =
      (TauCeti.Probability.empiricalMeasureOfFintype fun k ↦ ⟪X k ω, θ⟫ : Measure _) := by
  simp [projectedEmpiricalMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    TauCeti.Probability.empiricalFiniteMeasure_toMeasure]

instance isProbabilityMeasure_projectedEmpiricalMeasure {d n : ℕ} [NeZero n]
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    IsProbabilityMeasure (projectedEmpiricalMeasure X θ ω) :=
  TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure _

/-- `projectedEmpiricalMeasure X θ ω` equals the pushforward of `empiricalMeasureVec X ω` under
$x \mapsto \langle x, \theta \rangle$. -/
theorem projectedEmpiricalMeasure_eq_map {d n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    projectedEmpiricalMeasure X θ ω =
      (empiricalMeasureVec X ω).map (fun x ↦ ⟪x, θ⟫) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, θ⟫) := by fun_prop
  rw [projectedEmpiricalMeasure_def, empiricalMeasureVec_def,
    ← FiniteMeasure.toMeasure_map, TauCeti.Probability.map_empiricalFiniteMeasure hmeas]
  rfl

/-- Integrating a strongly measurable function against `projectedEmpiricalMeasure` averages over
the projected sample
$\langle X_1(\omega), \theta \rangle, \dots, \langle X_n(\omega), \theta \rangle$. -/
theorem integral_projectedEmpiricalMeasure {d n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (ω : Ω)
    {u : ℝ → ℝ} (hu : StronglyMeasurable u) :
    ∫ t, u t ∂projectedEmpiricalMeasure X θ ω =
      (n : ℝ)⁻¹ * ∑ k : Fin n, u ⟪X k ω, θ⟫ := by
  rw [projectedEmpiricalMeasure_def, TauCeti.Probability.integral_empiricalFiniteMeasure hu]
  simp [smul_eq_mul]

end EmpiricalMeasures

/-! ### 2. Compact Index Space $T = U_1([-1, 1]) \times S^{d-1}$ (Section 6) -/

section IndexSpace

/-- The compact metric space $U_1([-1, 1])$ of $1$-Lipschitz functions
$u : [-1, 1] \to \mathbb{R}$ with $u(0) = 0$ equipped with the uniform metric. -/
@[ext]
structure UnitIntervalLipBall : Type where
  /-- Underlying bounded continuous function on $[-1, 1]$. -/
  toFun : Set.Icc (-1 : ℝ) 1 →ᵇ ℝ
  /-- Lipschitz constant at most $1$. -/
  lipschitz' : LipschitzWith 1 toFun
  /-- Normalization $u(0) = 0$. -/
  map_zero' : toFun ⟨0, by norm_num⟩ = 0

instance : MetricSpace UnitIntervalLipBall :=
  MetricSpace.induced UnitIntervalLipBall.toFun (fun _ _ h ↦ UnitIntervalLipBall.ext h)
    inferInstance

theorem unitIntervalLipBall_dist_def (u v : UnitIntervalLipBall) :
    dist u v = dist u.toFun v.toFun := rfl

instance : Zero UnitIntervalLipBall :=
  ⟨⟨0, (LipschitzWith.const 0).weaken zero_le_one, rfl⟩⟩

instance : Nonempty UnitIntervalLipBall := ⟨0⟩

@[simp]
theorem unitIntervalLipBall_zero_toFun : (0 : UnitIntervalLipBall).toFun = 0 := rfl

/-- Pointwise bound $|u(x)| \le |x| \le 1$ for $u \in U_1([-1, 1])$. -/
theorem UnitIntervalLipBall.abs_apply_le_abs (u : UnitIntervalLipBall)
    (x : Set.Icc (-1 : ℝ) 1) : |u.toFun x| ≤ |x.1| := by
  have h := u.lipschitz'.dist_le_mul x ⟨0, by norm_num⟩
  rwa [Real.dist_eq, u.map_zero', sub_zero, NNReal.coe_one, one_mul, Subtype.dist_eq,
    Real.dist_eq, sub_zero] at h

/-- Uniform bound $|u(x)| \le 1$ for $u \in U_1([-1, 1])$. -/
theorem UnitIntervalLipBall.abs_apply_le_one (u : UnitIntervalLipBall)
    (x : Set.Icc (-1 : ℝ) 1) : |u.toFun x| ≤ 1 :=
  (u.abs_apply_le_abs x).trans (abs_le.2 ⟨x.2.1, x.2.2⟩)

/-- Pointwise increment bound $|u(x) - v(x)| \le \mathrm{dist}(u, v)$ on $U_1([-1, 1])$. -/
theorem UnitIntervalLipBall.abs_sub_apply_le_dist (u v : UnitIntervalLipBall)
    (x : Set.Icc (-1 : ℝ) 1) : |u.toFun x - v.toFun x| ≤ dist u v := by
  rw [← Real.dist_eq, unitIntervalLipBall_dist_def]
  exact BoundedContinuousFunction.dist_coe_le_dist x

/-- Diameter bound $\mathrm{dist}(u, v) \le 2$ for all $u, v \in U_1([-1, 1])$. -/
theorem UnitIntervalLipBall.dist_le_two (u v : UnitIntervalLipBall) : dist u v ≤ 2 := by
  rw [unitIntervalLipBall_dist_def, BoundedContinuousFunction.dist_le (by norm_num)]
  intro x; rw [Real.dist_eq]
  linarith [abs_sub (u.toFun x) (v.toFun x), u.abs_apply_le_one x, v.abs_apply_le_one x]

/-- Arzelà–Ascoli compactness of $U_1([-1, 1])$. -/
instance : CompactSpace UnitIntervalLipBall := by
  rw [← isCompact_univ_iff]
  let A : Set (Set.Icc (-1 : ℝ) 1 →ᵇ ℝ) := {f | LipschitzWith 1 f ∧ f ⟨0, by norm_num⟩ = 0}
  have hA : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-1 : ℝ) 1) isCompact_Icc A ?_ ?_ ?_
    · have h1 : IsClosed {f : Set.Icc (-1 : ℝ) 1 →ᵇ ℝ | ∀ x y, dist (f x) (f y) ≤ dist x y} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le
          (((continuous_apply x).comp BoundedContinuousFunction.continuous_coe).dist
            ((continuous_apply y).comp BoundedContinuousFunction.continuous_coe)) continuous_const
      have h2 : IsClosed {f : Set.Icc (-1 : ℝ) 1 →ᵇ ℝ |
          f (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1) = 0} :=
        isClosed_eq ((continuous_apply (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)).comp
          BoundedContinuousFunction.continuous_coe) continuous_const
      have heq : A = {f : Set.Icc (-1 : ℝ) 1 →ᵇ ℝ | ∀ x y, dist (f x) (f y) ≤ dist x y} ∩
          {f : Set.Icc (-1 : ℝ) 1 →ᵇ ℝ | f (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1) = 0} := by
        ext f; simp [A, LipschitzWith, edist_dist, dist_nonneg]
      rw [heq]; exact h1.inter h2
    · intro f x hf
      exact abs_le.1 ((⟨f, hf.1, hf.2⟩ : UnitIntervalLipBall).abs_apply_le_one x)
    · refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_)
      refine ⟨ε, hε, fun x y hxy f ↦ ?_⟩
      have h := f.2.1.dist_le_mul x y; rw [NNReal.coe_one, one_mul] at h; exact h.trans_lt hxy
  have himg : UnitIntervalLipBall.toFun '' Set.univ = A := by
    ext f; simp only [mem_image, mem_univ, true_and, A, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨u.lipschitz', u.map_zero'⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨f, h1, h2⟩, rfl⟩⟩
  rw [(Topology.IsInducing.mk rfl).isCompact_iff, himg]; exact hA

/-- Product index space $T = U_1([-1, 1]) \times S^{d-1}$ for max-sliced empirical processes
(Section 6). -/
@[ext]
structure MaxSlicedEmpiricalIndex (d : ℕ) where
  /-- Test function $u \in U_1([-1, 1])$. -/
  func : UnitIntervalLipBall
  /-- Unit direction $\theta \in S^{d-1}$. -/
  dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

instance (d : ℕ) : MetricSpace (MaxSlicedEmpiricalIndex d) where
  dist t s := dist t.func s.func + dist t.dir s.dir
  dist_self t := by simp only [dist_self, add_zero]
  dist_comm t s := by simp only [dist_comm]
  dist_triangle t s r := by
    linarith [dist_triangle t.func s.func r.func, dist_triangle t.dir s.dir r.dir]
  eq_of_dist_eq_zero {t s} h := by
    have h1 : 0 ≤ dist t.func s.func := dist_nonneg
    have h2 : 0 ≤ dist t.dir s.dir := dist_nonneg
    exact MaxSlicedEmpiricalIndex.ext
      (eq_of_dist_eq_zero (by linarith)) (eq_of_dist_eq_zero (by linarith))

theorem maxSlicedEmpiricalIndex_dist_def {d : ℕ} (t s : MaxSlicedEmpiricalIndex d) :
    dist t s = dist t.func s.func + dist t.dir s.dir := rfl

instance (d : ℕ) [NeZero d] : Nonempty (MaxSlicedEmpiricalIndex d) := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using Nat.pos_of_ne_zero (NeZero.ne d)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨θ, hθ⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).2 (by norm_num)
  exact ⟨⟨0, ⟨θ, hθ⟩⟩⟩

/-- Compactness of $T = U_1([-1, 1]) \times S^{d-1}$ under the $\ell^1$ product metric. -/
instance (d : ℕ) : CompactSpace (MaxSlicedEmpiricalIndex d) := by
  let e : MaxSlicedEmpiricalIndex d ≃ₜ
      UnitIntervalLipBall × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    { toFun := fun t ↦ (t.func, t.dir), invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := Metric.continuous_iff.2 fun t ε hε ↦ ⟨ε, hε, fun s hs ↦ by
        rw [Prod.dist_eq, max_lt_iff]; rw [maxSlicedEmpiricalIndex_dist_def] at hs
        exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right dist_nonneg) hs,
          lt_of_le_of_lt (le_add_of_nonneg_left dist_nonneg) hs⟩⟩,
      continuous_invFun := Metric.continuous_iff.2 fun p ε hε ↦ ⟨ε / 2, half_pos hε, fun q hq ↦ by
        rw [Prod.dist_eq, max_lt_iff] at hq; rw [maxSlicedEmpiricalIndex_dist_def]; linarith⟩ }
  exact e.symm.compactSpace

/-- Diameter bound $\rho(t, s) \le 4$ on $T = U_1([-1, 1]) \times S^{d-1}$ (Section 6). -/
theorem MaxSlicedEmpiricalIndex.dist_le_four {d : ℕ} (t s : MaxSlicedEmpiricalIndex d) :
    dist t s ≤ 4 := by
  rw [maxSlicedEmpiricalIndex_dist_def]
  have h2 : dist t.dir s.dir ≤ 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have ht : ‖t.dir.1‖ = 1 := by simp
    have hs : ‖s.dir.1‖ = 1 := by simp
    linarith [norm_sub_le t.dir.1 s.dir.1]
  linarith [t.func.dist_le_two s.func]

/-- Clamped evaluation $x \mapsto u(\mathrm{proj}_{[-1, 1]}(\langle x, \theta \rangle))$ of an index
$t = (u, \theta) \in T$ on $\mathbb{R}^d$. For $\|x\| \le 1$, $\langle x, \theta \rangle \in
[-1, 1]$ so this coincides with $u(\langle x, \theta \rangle)$. -/
def evalMaxSlicedIndex {d : ℕ} (t : MaxSlicedEmpiricalIndex d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  t.func.toFun (Set.projIcc (-1) 1 (by norm_num) ⟪x, t.dir.1⟫)

/-- Definitional expansion of `evalMaxSlicedIndex`. -/
theorem evalMaxSlicedIndex_def {d : ℕ} (t : MaxSlicedEmpiricalIndex d)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMaxSlicedIndex t x =
      t.func.toFun (Set.projIcc (-1) 1 (by norm_num) ⟪x, t.dir.1⟫) := rfl

@[simp]
theorem evalMaxSlicedIndex_zero_func {d : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) : evalMaxSlicedIndex ⟨0, θ⟩ x = 0 := rfl

private lemma abs_inner_dir_le_one {d : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) : |⟪x, θ.1⟫| ≤ 1 := by
  have hθ : ‖θ.1‖ = 1 := by simp
  calc |⟪x, θ.1⟫| ≤ ‖x‖ * ‖θ.1‖ := abs_real_inner_le_norm x θ.1
    _ ≤ 1 * 1 := mul_le_mul hx hθ.le (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- When $\|x\| \le 1$, $|\langle x, \theta \rangle| \le 1$, so `evalMaxSlicedIndex t x` evaluates
$u$ directly at $\langle x, \theta \rangle$. -/
theorem evalMaxSlicedIndex_of_norm_le_one {d : ℕ} (t : MaxSlicedEmpiricalIndex d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    evalMaxSlicedIndex t x =
      t.func.toFun ⟨⟪x, t.dir.1⟫, abs_le.1 (by
        have hθ : ‖t.dir.1‖ = 1 := by simp
        calc |⟪x, t.dir.1⟫| ≤ ‖x‖ * ‖t.dir.1‖ := abs_real_inner_le_norm x t.dir.1
          _ ≤ 1 * 1 := mul_le_mul hx hθ.le (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1)⟩ := by
  rw [evalMaxSlicedIndex_def]; congr 1; apply Subtype.ext; rw [Set.coe_projIcc]
  rcases abs_le.1 (abs_inner_dir_le_one t.dir hx) with ⟨hl, hu⟩
  rw [min_eq_right hu, max_eq_right hl]

/-- `evalMaxSlicedIndex t` is $1$-Lipschitz on $\mathbb{R}^d$. -/
theorem lipschitzWith_evalMaxSlicedIndex {d : ℕ} (t : MaxSlicedEmpiricalIndex d) :
    LipschitzWith 1 (evalMaxSlicedIndex t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, evalMaxSlicedIndex_def, evalMaxSlicedIndex_def]
  have h1 := t.func.lipschitz'.dist_le_mul
    (Set.projIcc (-1) 1 (by norm_num) ⟪x, t.dir.1⟫)
    (Set.projIcc (-1) 1 (by norm_num) ⟪y, t.dir.1⟫)
  have h2 := (LipschitzWith.projIcc (show (-1 : ℝ) ≤ 1 by norm_num)).dist_le_mul
    ⟪x, t.dir.1⟫ ⟪y, t.dir.1⟫
  rw [NNReal.coe_one, one_mul] at h1 h2
  have hθ : ‖t.dir.1‖ = 1 := by simp
  refine h1.trans (h2.trans ?_)
  rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm]
  calc |⟪x - y, t.dir.1⟫| ≤ ‖x - y‖ * ‖t.dir.1‖ := abs_real_inner_le_norm _ _
    _ = ‖x - y‖ := by rw [hθ, mul_one]

/-- Uniform bound $|t(x)| \le 1$ for all $t \in T$ and $x \in \mathbb{R}^d$. -/
theorem abs_evalMaxSlicedIndex_le_one {d : ℕ} (t : MaxSlicedEmpiricalIndex d)
    (x : EuclideanSpace ℝ (Fin d)) : |evalMaxSlicedIndex t x| ≤ 1 :=
  t.func.abs_apply_le_one _

/-- Increment bound $|u(\langle x, \theta \rangle) - v(\langle x, \theta' \rangle)| \le \rho(t, s)$
whenever $\|x\| \le 1$ (Section 6). -/
theorem abs_evalMaxSlicedIndex_sub_le_dist {d : ℕ} (t s : MaxSlicedEmpiricalIndex d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    |evalMaxSlicedIndex t x - evalMaxSlicedIndex s x| ≤ dist t s := by
  rw [evalMaxSlicedIndex_of_norm_le_one t hx, evalMaxSlicedIndex_of_norm_le_one s hx,
    maxSlicedEmpiricalIndex_dist_def]
  set rx : Set.Icc (-1 : ℝ) 1 := ⟨⟪x, t.dir.1⟫, abs_le.1 (abs_inner_dir_le_one t.dir hx)⟩
  set ry : Set.Icc (-1 : ℝ) 1 := ⟨⟪x, s.dir.1⟫, abs_le.1 (abs_inner_dir_le_one s.dir hx)⟩
  have h2 : |s.func.toFun rx - s.func.toFun ry| ≤ dist t.dir s.dir := by
    have hlip := s.func.lipschitz'.dist_le_mul rx ry
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hlip
    refine hlip.trans ?_
    change |⟪x, t.dir.1⟫ - ⟪x, s.dir.1⟫| ≤ dist t.dir s.dir
    rw [← inner_sub_right, Subtype.dist_eq, dist_eq_norm]
    calc |⟪x, t.dir.1 - s.dir.1⟫| ≤ ‖x‖ * ‖t.dir.1 - s.dir.1‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖t.dir.1 - s.dir.1‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = ‖t.dir.1 - s.dir.1‖ := one_mul _
  exact (abs_sub_le _ (s.func.toFun rx) _).trans
    (add_le_add (t.func.abs_sub_apply_le_dist s.func rx) h2)

/-- For fixed $x \in \mathbb{R}^d$, $t \mapsto t(x)$ is $\max(1, \|x\|)$-Lipschitz on $T$. -/
theorem lipschitzWith_evalMaxSlicedIndex_swap {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (Real.toNNReal (max 1 ‖x‖))
      (fun t : MaxSlicedEmpiricalIndex d ↦ evalMaxSlicedIndex t x) := by
  refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), evalMaxSlicedIndex_def, evalMaxSlicedIndex_def,
    maxSlicedEmpiricalIndex_dist_def, Real.dist_eq]
  set rx := Set.projIcc (-1) 1 (by norm_num) ⟪x, t.dir.1⟫
  set ry := Set.projIcc (-1) 1 (by norm_num) ⟪x, s.dir.1⟫
  have h2 : |s.func.toFun rx - s.func.toFun ry| ≤ ‖x‖ * dist t.dir s.dir := by
    have hlip := s.func.lipschitz'.dist_le_mul rx ry
    have hproj := (LipschitzWith.projIcc (show (-1 : ℝ) ≤ 1 by norm_num)).dist_le_mul
      ⟪x, t.dir.1⟫ ⟪x, s.dir.1⟫
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip hproj
    refine hlip.trans (hproj.trans ?_)
    rw [← inner_sub_right, Subtype.dist_eq, dist_eq_norm]; exact abs_real_inner_le_norm _ _
  calc |t.func.toFun rx - s.func.toFun ry|
      ≤ |t.func.toFun rx - s.func.toFun rx| + |s.func.toFun rx - s.func.toFun ry| :=
        abs_sub_le _ (s.func.toFun rx) _
    _ ≤ dist t.func s.func + ‖x‖ * dist t.dir s.dir :=
        add_le_add (t.func.abs_sub_apply_le_dist s.func rx) h2
    _ ≤ max 1 ‖x‖ * dist t.func s.func + max 1 ‖x‖ * dist t.dir s.dir :=
        add_le_add (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    _ = max 1 ‖x‖ * (dist t.func s.func + dist t.dir s.dir) := by ring

end IndexSpace

/-! ### 3. Dual Supremum Representation of Max-Sliced Empirical Distance (Equation (6.1)) -/

section DualSupremum

private def extendUnitLip (u : UnitIntervalLipBall) (r : ℝ) : ℝ :=
  u.toFun (Set.projIcc (-1) 1 (by norm_num) r)

private lemma lipschitzWith_extendUnitLip (u : UnitIntervalLipBall) :
    LipschitzWith 1 (extendUnitLip u) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, extendUnitLip, extendUnitLip]
  have h1 := u.lipschitz'.dist_le_mul
    (Set.projIcc (-1) 1 (by norm_num) a) (Set.projIcc (-1) 1 (by norm_num) b)
  have h2 := (LipschitzWith.projIcc (show (-1 : ℝ) ≤ 1 by norm_num)).dist_le_mul a b
  rw [NNReal.coe_one, one_mul] at h1 h2; exact h1.trans h2

private def restrictUnitLip {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hf0 : f 0 = 0) :
    UnitIntervalLipBall :=
  ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Set.Icc (-1 : ℝ) 1 ↦ f x.1, hf.continuous.comp continuous_subtype_val⟩,
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      change dist (f x.1) (f y.1) ≤ 1 * dist x y; exact hf.dist_le_mul x.1 y.1,
    hf0⟩

private lemma inner_mem_Icc_unit {d : ℕ} {x θ : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ 1) (hθ : ‖θ‖ = 1) : ⟪x, θ⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  apply abs_le.1
  calc |⟪x, θ⟫| ≤ ‖x‖ * ‖θ‖ := abs_real_inner_le_norm x θ
    _ ≤ 1 * 1 := mul_le_mul hx hθ.le (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma abs_evalMaxSlicedIndex_sub_integral_le_two {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (t : MaxSlicedEmpiricalIndex d) (x : EuclideanSpace ℝ (Fin d)) :
    |evalMaxSlicedIndex t x - ∫ y, evalMaxSlicedIndex t y ∂μ| ≤ 2 := by
  have hint : Integrable (evalMaxSlicedIndex t) μ :=
    Integrable.of_bound (lipschitzWith_evalMaxSlicedIndex t).continuous.aestronglyMeasurable 1
      (ae_of_all _ (abs_evalMaxSlicedIndex_le_one t))
  have h2 : |∫ y, evalMaxSlicedIndex t y ∂μ| ≤ 1 :=
    (abs_integral_le_integral_abs).trans <|
      (integral_mono hint.abs (integrable_const 1) (abs_evalMaxSlicedIndex_le_one t)).trans_eq
        (by simp)
  linarith [abs_sub (evalMaxSlicedIndex t x) (∫ y, evalMaxSlicedIndex t y ∂μ),
    abs_evalMaxSlicedIndex_le_one t x]

private lemma hasFiniteMoment_one_of_ae_norm_le_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    TauCeti.HasFiniteMoment 1 μ :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : EuclideanSpace ℝ (Fin d))
    (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1))
    (hμ.mono fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

private lemma hasFiniteMoment_one_proj {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    TauCeti.HasFiniteMoment 1 (ν.map fun x ↦ ⟪x, θ.1⟫) := by
  have hθ : ‖θ.1‖ = 1 := by simp
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, θ.1⟫) := by fun_prop
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (isBounded_Icc (-1) 1)
    ((ae_map_iff hproj_meas.aemeasurable measurableSet_Icc).2
      (hν.mono fun _ hx ↦ inner_mem_Icc_unit hx hθ))

/-- Almost-everywhere unit-ball support of the empirical measure when each sample point satisfies
$\|X_k(\omega)\| \le 1$. -/
theorem ae_norm_le_one_empiricalMeasureVec {d n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) {ω : Ω} (hXω : ∀ k : Fin n, ‖X k ω‖ ≤ 1) :
    ∀ᵐ x ∂empiricalMeasureVec X ω, ‖x‖ ≤ 1 := by
  rw [empiricalMeasureVec_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    ae_finsetSum_measure_iff]
  intro k _; refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_iff (p := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ≤ 1)
    (isClosed_le continuous_norm continuous_const).measurableSet]
  exact hXω k

private lemma wassersteinEDist_empiricalMeasureVec_ne_top {d n : ℕ} [NeZero n] {Ω : Type*}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) {ω : Ω} (hXω : ∀ k : Fin n, ‖X k ω‖ ≤ 1) :
    TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hasFiniteMoment_one_of_ae_norm_le_one (ae_norm_le_one_empiricalMeasureVec X hXω))).mp
    (hasFiniteMoment_one_of_ae_norm_le_one hμ)

private lemma integral_projected_sub_eq {d n : ℕ} [NeZero n]
    {Ω : Type*} {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) {ω : Ω} (hXω : ∀ k : Fin n, ‖X k ω‖ ≤ 1)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (u : UnitIntervalLipBall) {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hfu : ∀ r : Set.Icc (-1 : ℝ) 1, f r.1 = u.toFun r) :
    ∫ r, f r ∂((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) -
      ∫ r, f r ∂(μ.map fun x ↦ ⟪x, θ.1⟫) =
      (n : ℝ)⁻¹ * ∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
        ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ) := by
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, θ.1⟫) := by fun_prop
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hint_hat : ∫ r, f r ∂((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) =
      (n : ℝ)⁻¹ * ∑ k : Fin n, evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) := by
    rw [← projectedEmpiricalMeasure_eq_map,
      integral_projectedEmpiricalMeasure X θ.1 ω hf.continuous.stronglyMeasurable]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalMaxSlicedIndex_of_norm_le_one ⟨u, θ⟩ (hXω k)]; exact hfu ⟨_, _⟩
  have hint_proj : ∫ r, f r ∂(μ.map fun x ↦ ⟪x, θ.1⟫) =
      ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ := by
    rw [integral_map hproj_meas.aemeasurable hf.continuous.aestronglyMeasurable]
    exact integral_congr_ae (hμ.mono fun x hx ↦ by
      rw [evalMaxSlicedIndex_of_norm_le_one ⟨u, θ⟩ hx]; exact hfu ⟨_, _⟩)
  rw [hint_hat, hint_proj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma wassersteinEDist_projectedEmpirical_le_iSup {d n : ℕ} [NeZero n]
    {Ω : Type*} {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) {ω : Ω} (hXω : ∀ k : Fin n, ‖X k ω‖ ≤ 1)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (TauCeti.wassersteinEDist 1
      ((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫)
      (μ.map fun x ↦ ⟪x, θ.1⟫)).toReal ≤
      ⨆ u : UnitIntervalLipBall, (n : ℝ)⁻¹ *
        |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
          ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)| := by
  have hm_hat := hasFiniteMoment_one_proj (ae_norm_le_one_empiricalMeasureVec X hXω) θ
  have hm_proj := hasFiniteMoment_one_proj hμ θ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hbdd : BddAbove (range fun u : UnitIntervalLipBall ↦ (n : ℝ)⁻¹ *
      |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
        ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)|) := by
    refine ⟨2, ?_⟩; rintro _ ⟨u, rfl⟩
    have hsum_le : |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
        ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)| ≤ 2 * (n : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ (2 : ℝ)) fun k _ ↦
          abs_evalMaxSlicedIndex_sub_integral_le_two ⟨u, θ⟩ (X k ω)).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_comm (n : ℝ) 2])
    calc (n : ℝ)⁻¹ * |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
          ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)|
        ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 := by field_simp [hn_pos.ne']
  refine ENNReal.toReal_le_of_le_ofReal (Real.iSup_nonneg fun _ ↦ by positivity) ?_
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hm_hat hm_proj (0 : ℝ)]
  refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_projected_sub_eq hμ hXω θ (restrictUnitLip hf hf0) hf
    fun _ ↦ by dsimp only [restrictUnitLip]; simp]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (le_ciSup hbdd (restrictUnitLip hf hf0))

private lemma iSup_le_wassersteinEDist_projectedEmpirical {d n : ℕ} [NeZero n]
    {Ω : Type*} {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) {ω : Ω} (hXω : ∀ k : Fin n, ‖X k ω‖ ≤ 1)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (⨆ u : UnitIntervalLipBall, (n : ℝ)⁻¹ *
      |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
        ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)|) ≤
      (TauCeti.wassersteinEDist 1
        ((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫)
        (μ.map fun x ↦ ⟪x, θ.1⟫)).toReal := by
  have hm_hat := hasFiniteMoment_one_proj (ae_norm_le_one_empiricalMeasureVec X hXω) θ
  have hm_proj := hasFiniteMoment_one_proj hμ θ
  have hfin : TauCeti.wassersteinEDist 1
      ((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) (μ.map fun x ↦ ⟪x, θ.1⟫) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hm_hat).mp hm_proj
  refine ciSup_le fun u ↦ ?_
  let f : ℝ → ℝ := extendUnitLip u
  have hf : LipschitzWith 1 f := lipschitzWith_extendUnitLip u
  have hdiff := integral_projected_sub_eq hμ hXω θ u hf
    fun r ↦ by dsimp only [f, extendUnitLip]; exact congrArg u.toFun (Set.projIcc_val _ r)
  have habs_eq : (n : ℝ)⁻¹ * |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
      ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)| =
      |∫ r, f r ∂((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) -
        ∫ r, f r ∂(μ.map fun x ↦ ⟪x, θ.1⟫)| := by
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n) : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  rw [habs_eq, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := (empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) (ν := μ.map fun x ↦ ⟪x, θ.1⟫)
      hf.neg (hm_hat.integrable_of_lipschitzWith hf).neg
      (hm_proj.integrable_of_lipschitzWith hf).neg
    rw [show ∫ r, (-f) r ∂((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) -
        ∫ r, (-f) r ∂(μ.map fun x ↦ ⟪x, θ.1⟫) =
        -(∫ r, f r ∂((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) -
          ∫ r, f r ∂(μ.map fun x ↦ ⟪x, θ.1⟫)) by simp [integral_neg]; ring] at h1
    have h3 := ENNReal.toReal_mono hfin h1
    by_cases hnn : 0 ≤ -(∫ r, f r ∂((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) -
        ∫ r, f r ∂(μ.map fun x ↦ ⟪x, θ.1⟫))
    · rw [ENNReal.toReal_ofReal hnn] at h3; linarith
    · push Not at hnn; linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1
        ((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) (μ.map fun x ↦ ⟪x, θ.1⟫))]
  · have h3 := ENNReal.toReal_mono hfin
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (μ := (empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) (ν := μ.map fun x ↦ ⟪x, θ.1⟫)
        hf (hm_hat.integrable_of_lipschitzWith hf) (hm_proj.integrable_of_lipschitzWith hf))
    by_cases hnn : 0 ≤ ∫ r, f r ∂((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) -
        ∫ r, f r ∂(μ.map fun x ↦ ⟪x, θ.1⟫)
    · rwa [ENNReal.toReal_ofReal hnn] at h3
    · push Not at hnn; linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1
        ((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫) (μ.map fun x ↦ ⟪x, θ.1⟫))]

/-- Equation (6.1) for a fixed unit direction $\theta$: the $1$-Wasserstein distance between the
projected empirical measure and $\langle \cdot, \theta \rangle_\# \mu$ equals the supremum over
$u \in U_1([-1, 1])$. -/
theorem wassersteinEDist_projectedEmpirical_eq_iSup {d n : ℕ} [NeZero n]
    {Ω : Type*} {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) {ω : Ω} (hXω : ∀ k : Fin n, ‖X k ω‖ ≤ 1)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (TauCeti.wassersteinEDist 1
      ((empiricalMeasureVec X ω).map fun x ↦ ⟪x, θ.1⟫)
      (μ.map fun x ↦ ⟪x, θ.1⟫)).toReal =
      ⨆ u : UnitIntervalLipBall, (n : ℝ)⁻¹ *
        |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
          ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)| :=
  le_antisymm (wassersteinEDist_projectedEmpirical_le_iSup hμ hXω θ)
    (iSup_le_wassersteinEDist_projectedEmpirical hμ hXω θ)

/-- **Equation (6.1)**: for $n \ge 1$ and $\|X_k(\omega)\| \le 1$,
$$\sup_{\|\theta\| = 1} W_1(\mu_{n,\theta}, \mu_\theta) =
  \frac{1}{n} \sup_{(u, \theta) \in T} \left|\sum_{k=1}^n \left(u(\langle X_k, \theta \rangle) -
  \int u(\langle x, \theta \rangle)\,d\mu(x)\right)\right|.$$ -/
theorem unitSphereMaxSlicedW1_empiricalMeasure_eq_iSup {d n : ℕ} [NeZero n]
    {Ω : Type*} {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) {ω : Ω} (hXω : ∀ k : Fin n, ‖X k ω‖ ≤ 1) :
    unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ =
      (n : ℝ)⁻¹ * ⨆ t : MaxSlicedEmpiricalIndex d,
        |∑ k : Fin n, (evalMaxSlicedIndex t (X k ω) -
          ∫ x, evalMaxSlicedIndex t x ∂μ)| := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [unitSphereMaxSlicedW1_zero_dim]
    have hemp : IsEmpty (MaxSlicedEmpiricalIndex 0) := ⟨fun t ↦ by
      have h1 : ‖t.dir.1‖ = 1 := by simp
      rw [Subsingleton.elim t.dir.1 0, norm_zero] at h1; exact zero_ne_one h1⟩
    simp
  · have : NeZero d := ⟨hd⟩
    have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨(inferInstance : Nonempty (MaxSlicedEmpiricalIndex d)).some.dir⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
    have hbdd_T_val : ∀ t : MaxSlicedEmpiricalIndex d,
        |∑ k : Fin n, (evalMaxSlicedIndex t (X k ω) -
          ∫ x, evalMaxSlicedIndex t x ∂μ)| ≤ 2 * (n : ℝ) := fun t ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ (2 : ℝ)) fun k _ ↦
          abs_evalMaxSlicedIndex_sub_integral_le_two t (X k ω)).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_comm (n : ℝ) 2])
    have hbdd_T : BddAbove (range fun t : MaxSlicedEmpiricalIndex d ↦
        |∑ k : Fin n, (evalMaxSlicedIndex t (X k ω) - ∫ x, evalMaxSlicedIndex t x ∂μ)|) :=
      ⟨2 * (n : ℝ), by rintro _ ⟨t, rfl⟩; exact hbdd_T_val t⟩
    have hbdd_u : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        BddAbove (range fun u : UnitIntervalLipBall ↦
          |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
            ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)|) := fun θ ↦
      ⟨2 * (n : ℝ), by rintro _ ⟨u, rfl⟩; exact hbdd_T_val ⟨u, θ⟩⟩
    have hbdd_θ : BddAbove (range fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⨆ u : UnitIntervalLipBall, |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
          ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)|) :=
      ⟨2 * (n : ℝ), by rintro _ ⟨θ, rfl⟩; exact ciSup_le fun u ↦ hbdd_T_val ⟨u, θ⟩⟩
    have hprod_eq : (⨆ t : MaxSlicedEmpiricalIndex d,
        |∑ k : Fin n, (evalMaxSlicedIndex t (X k ω) - ∫ x, evalMaxSlicedIndex t x ∂μ)|) =
        ⨆ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ⨆ u : UnitIntervalLipBall,
          |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
            ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)| :=
      le_antisymm (ciSup_le fun t ↦ (le_ciSup (hbdd_u t.dir) t.func).trans (le_ciSup hbdd_θ t.dir))
        (ciSup_le fun θ ↦ ciSup_le fun u ↦ le_ciSup hbdd_T ⟨u, θ⟩)
    rw [hprod_eq, Real.mul_iSup_of_nonneg (by positivity)]
    have hbdd_sph : BddAbove (range fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (n : ℝ)⁻¹ * ⨆ u : UnitIntervalLipBall,
          |∑ k : Fin n, (evalMaxSlicedIndex ⟨u, θ⟩ (X k ω) -
            ∫ x, evalMaxSlicedIndex ⟨u, θ⟩ x ∂μ)|) :=
      ⟨(n : ℝ)⁻¹ * (2 * (n : ℝ)), by
        rintro _ ⟨θ, rfl⟩; exact mul_le_mul_of_nonneg_left (ciSup_le fun u ↦ hbdd_T_val ⟨u, θ⟩)
          (by positivity)⟩
    refine le_antisymm ?_ ?_
    · refine unitSphereMaxSlicedW1_le (Real.iSup_nonneg fun _ ↦
        mul_nonneg (by positivity) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)) fun θ hθ ↦ ?_
      let θs : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨θ, by simp [hθ]⟩
      rw [wassersteinEDist_projectedEmpirical_eq_iSup hμ hXω θs,
        ← Real.mul_iSup_of_nonneg (by positivity)]
      exact le_ciSup hbdd_sph θs
    · refine ciSup_le fun θs ↦ ?_
      rw [Real.mul_iSup_of_nonneg (by positivity),
        ← wassersteinEDist_projectedEmpirical_eq_iSup hμ hXω θs]
      exact le_unitSphereMaxSlicedW1 (wassersteinEDist_empiricalMeasureVec_ne_top X hμ hXω)
        (by simp)

end DualSupremum

/-! ### 4. Normalized Empirical Process $\xi(t)$ (Section 6) -/

section EmpiricalProcess

variable {Ω : Type*}

/-- Normalized empirical process
$$\xi(t, \omega) = \frac{1}{\sqrt{n}} \sum_{k=1}^n \left(u(\langle X_k(\omega), \theta \rangle) -
  \mathbb{E}[u(\langle X_k, \theta \rangle)]\right)$$
indexed by $t = (u, \theta) \in T = U_1([-1, 1]) \times S^{d-1}$ (Section 6). -/
def empiricalSlicedProcess {d n : ℕ} [MeasurableSpace Ω]
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (t : MaxSlicedEmpiricalIndex d) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k : Fin n,
    (evalMaxSlicedIndex t (X k ω) - ∫ ω', evalMaxSlicedIndex t (X k ω') ∂P)

/-- Definitional expansion of `empiricalSlicedProcess`. -/
theorem empiricalSlicedProcess_def {d n : ℕ} [MeasurableSpace Ω]
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (t : MaxSlicedEmpiricalIndex d) (ω : Ω) :
    empiricalSlicedProcess X P t ω =
      (Real.sqrt n)⁻¹ * ∑ k : Fin n,
        (evalMaxSlicedIndex t (X k ω) - ∫ ω', evalMaxSlicedIndex t (X k ω') ∂P) := rfl

@[simp]
theorem empiricalSlicedProcess_zero_func {d n : ℕ} [MeasurableSpace Ω]
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ω : Ω) :
    empiricalSlicedProcess X P ⟨0, θ⟩ ω = 0 := by simp [empiricalSlicedProcess_def]

/-- Measurability of `empiricalSlicedProcess X P t` when each $X_k$ is measurable. -/
theorem measurable_empiricalSlicedProcess {d n : ℕ} [MeasurableSpace Ω]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    (P : Measure Ω) (t : MaxSlicedEmpiricalIndex d) :
    Measurable (empiricalSlicedProcess X P t) := by
  rw [funext (empiricalSlicedProcess_def X P t)]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    ((lipschitzWith_evalMaxSlicedIndex t).continuous.measurable.comp (hX k)).sub measurable_const)

/-- Uniform bound $|\xi(t, \omega)| \le 2\sqrt{n}$ for a probability measure $P$. -/
theorem abs_empiricalSlicedProcess_le {d n : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    (t : MaxSlicedEmpiricalIndex d) (ω : Ω) :
    |empiricalSlicedProcess X P t ω| ≤ 2 * Real.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalSlicedProcess_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    rw [empiricalSlicedProcess_def, abs_mul, abs_of_nonneg (inv_nonneg.2 hsqrt_pos.le)]
    have hsum : |∑ k : Fin n,
        (evalMaxSlicedIndex t (X k ω) - ∫ ω', evalMaxSlicedIndex t (X k ω') ∂P)| ≤
        2 * (n : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ (2 : ℝ)) fun k _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_comm (n : ℝ) 2])
      have hint : Integrable (fun ω' ↦ evalMaxSlicedIndex t (X k ω')) P :=
        Integrable.of_bound
          ((lipschitzWith_evalMaxSlicedIndex t).continuous.measurable.comp
            (hX k)).aestronglyMeasurable 1
          (ae_of_all _ fun ω' ↦ abs_evalMaxSlicedIndex_le_one t (X k ω'))
      have h2 : |∫ ω', evalMaxSlicedIndex t (X k ω') ∂P| ≤ 1 :=
        (abs_integral_le_integral_abs).trans <|
          (integral_mono hint.abs (integrable_const 1)
            (fun ω' ↦ abs_evalMaxSlicedIndex_le_one t (X k ω'))).trans_eq (by simp)
      linarith [abs_sub (evalMaxSlicedIndex t (X k ω))
        (∫ ω', evalMaxSlicedIndex t (X k ω') ∂P), abs_evalMaxSlicedIndex_le_one t (X k ω)]
    calc (Real.sqrt n)⁻¹ * |∑ k : Fin n,
          (evalMaxSlicedIndex t (X k ω) - ∫ ω', evalMaxSlicedIndex t (X k ω') ∂P)|
        ≤ (Real.sqrt n)⁻¹ * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hsqrt_pos.le)
      _ = 2 * ((n : ℝ) / Real.sqrt n) := by ring
      _ = 2 * Real.sqrt n := by rw [Real.div_sqrt]

/-- Connection between `unitSphereMaxSlicedW1` and the supremum of `|empiricalSlicedProcess|`
for identically distributed observations $X_k \sim \mu$ supported on $B_1$. -/
theorem unitSphereMaxSlicedW1_empiricalMeasure_eq_inv_sqrt_mul_iSup {d n : ℕ} [NeZero n]
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    (hdist : ∀ k, Measure.map (X k) P = μ)
    {ω : Ω} (hXω : ∀ k : Fin n, ‖X k ω‖ ≤ 1) :
    unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ =
      (Real.sqrt n)⁻¹ * ⨆ t : MaxSlicedEmpiricalIndex d,
        |empiricalSlicedProcess X P t ω| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  rw [unitSphereMaxSlicedW1_empiricalMeasure_eq_iSup hμ hXω]
  have heq_proc : ∀ t : MaxSlicedEmpiricalIndex d,
      |empiricalSlicedProcess X P t ω| =
        (Real.sqrt n)⁻¹ * |∑ k : Fin n, (evalMaxSlicedIndex t (X k ω) -
          ∫ x, evalMaxSlicedIndex t x ∂μ)| := by
    intro t
    rw [empiricalSlicedProcess_def, abs_mul, abs_of_nonneg (inv_nonneg.2 hsqrt_pos.le)]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [← hdist k, integral_map (hX k).aemeasurable
      (lipschitzWith_evalMaxSlicedIndex t).continuous.aestronglyMeasurable]
  simp_rw [heq_proc, ← Real.mul_iSup_of_nonneg (inv_nonneg.2 hsqrt_pos.le), ← mul_assoc]
  congr 1; rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]

end EmpiricalProcess

end Papers.arxiv_2412_10276
