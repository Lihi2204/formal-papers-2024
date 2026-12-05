module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Javad Lavaei, "Prevailing
   against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the
   $l_1$-norm Estimator", arXiv:2410.03218 (v1), https://arxiv.org/abs/2410.03218, DOI:
   https://doi.org/10.23919/ACC63710.2025.11107807. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2410_03218.SubGaussian

/-!
# Linear System Identification Model, Assumptions, and Deterministic Optimality Condition

This module formalizes the linear time-invariant system dynamics, the filtration and standing
assumptions on adversarial noncentral disturbances, the $l_1$-norm estimator, finite-time exact
recovery, and the deterministic sufficient condition for exact recovery (`Theorem 1`), along with
the boundary remarks on unidirectional adversarial deception and zero-excitation non-uniqueness.

## Main declarations

* `Papers.arxiv_2410_03218.stateSeq` and `Papers.arxiv_2410_03218.stateSeq_eq_sum`: state
  trajectory $x_{t+1} = A^* x_t + w_t$ and its closed-form expansion.
* `Papers.arxiv_2410_03218.canonicalFiltration`: the natural filtration
  $\mathcal{F}_t = \sigma\{x_0, w_0, \dots, w_{t-1}\}$.
* `Papers.arxiv_2410_03218.IsStableMatrix`, `Papers.arxiv_2410_03218.HasBoundedCondPsi2`,
  `Papers.arxiv_2410_03218.HasProbabilisticAttack`,
  `Papers.arxiv_2410_03218.IsNonDegenerateAttack`,
  `Papers.arxiv_2410_03218.IsSignRestrictedAttack`: Assumptions 1–5.
* `Papers.arxiv_2410_03218.l1EstimatorObj`, `Papers.arxiv_2410_03218.l1EstimatorSolutions`,
  `Papers.arxiv_2410_03218.AchievesFiniteTimeExactRecovery`: $l_1$-norm estimator and
  finite-time exact recovery (`Definition 4`).
* `Papers.arxiv_2410_03218.zVar` and
  `Papers.arxiv_2410_03218.exactRecovery_of_forall_sphere_pos`: deterministic exact recovery
  condition (`Theorem 1`).
* `Papers.arxiv_2410_03218.scalar_unidirectional_attack_deception` and
  `Papers.arxiv_2410_03218.zero_trajectory_nonunique`: remarks on necessity of symmetry and
  role of excitation.

## Source correspondence

* Equations `sysd`, `l1est`, `1no`, `zpl`, `alpbet`, `alpha`; Assumptions `stability`, `maxnorm`,
  `null`, `nondg`, `advnon`; Definition `fer`; Theorem `optim`; and Remarks on symmetry and
  `roleattack` in `ACC.tex` (arXiv:2410.03218v1).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2410_03218

section DynamicsAndEstimator

variable {d : ℕ}

/-- Entrywise (Hadamard) product `x ∘ y` of two vectors in `EuclideanSpace ℝ (Fin d)`. -/
def hadamardProd (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ x i * y i

@[simp]
lemma hadamardProd_apply (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamardProd x y i = x i * y i :=
  rfl

/-- The `l₁`-norm `‖x‖₁ = ∑ i, |x i|` on `EuclideanSpace ℝ (Fin d)`. -/
def l1VecNorm (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |x i|

@[simp]
lemma l1VecNorm_zero : l1VecNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l1VecNorm]

lemma l1VecNorm_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1VecNorm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Deterministic state recursion `x_{t+1} = A^* x_t + w_t` (`eq. sysd`). -/
noncomputable def detStateSeq (A_star : Matrix (Fin d) (Fin d) ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | t + 1 => Matrix.toEuclideanLin A_star (detStateSeq A_star x0 w t) + w t

@[simp]
lemma detStateSeq_zero (A_star : Matrix (Fin d) (Fin d) ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) :
    detStateSeq A_star x0 w 0 = x0 :=
  rfl

@[simp]
lemma detStateSeq_succ (A_star : Matrix (Fin d) (Fin d) ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detStateSeq A_star x0 w (t + 1) =
      Matrix.toEuclideanLin A_star (detStateSeq A_star x0 w t) + w t :=
  rfl

/-- Closed-form unrolling of the linear system state:
`x_t = (A^*)^t x_0 + ∑_{k=0}^{t-1} (A^*)^{t-1-k} w_k`. -/
theorem detStateSeq_eq_sum (A_star : Matrix (Fin d) (Fin d) ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detStateSeq A_star x0 w t =
      Matrix.toEuclideanLin (A_star ^ t) x0 +
        ∑ k ∈ Finset.range t, Matrix.toEuclideanLin (A_star ^ (t - 1 - k)) (w k) := by
  induction t with
  | zero =>
    simp [Matrix.toLpLin_one]
  | succ t ih =>
    rw [detStateSeq_succ, ih, map_add, map_sum]
    have hpow0 : Matrix.toEuclideanLin A_star (Matrix.toEuclideanLin (A_star ^ t) x0) =
        Matrix.toEuclideanLin (A_star ^ (t + 1)) x0 := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, ← pow_succ']
    rw [hpow0, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.toLpLin_one, LinearMap.id_apply, ← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, ← pow_succ']
    congr 3
    omega

/-- Stochastic state trajectory `x_t(ω)` generated by `x_{t+1} = A^* x_t + w_t`. -/
noncomputable def stateSeq {Ω : Type*} (A_star : Matrix (Fin d) (Fin d) ℝ)
    (x0 : Ω → EuclideanSpace ℝ (Fin d)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  detStateSeq A_star (x0 ω) (fun k ↦ w k ω) t

@[simp]
lemma stateSeq_zero {Ω : Type*} (A_star : Matrix (Fin d) (Fin d) ℝ)
    (x0 : Ω → EuclideanSpace ℝ (Fin d)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    stateSeq A_star x0 w 0 ω = x0 ω :=
  rfl

@[simp]
lemma stateSeq_succ {Ω : Type*} (A_star : Matrix (Fin d) (Fin d) ℝ)
    (x0 : Ω → EuclideanSpace ℝ (Fin d)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    stateSeq A_star x0 w (t + 1) ω =
      Matrix.toEuclideanLin A_star (stateSeq A_star x0 w t ω) + w t ω :=
  rfl

/-- Closed-form unrolling of the stochastic state trajectory. -/
theorem stateSeq_eq_sum {Ω : Type*} (A_star : Matrix (Fin d) (Fin d) ℝ)
    (x0 : Ω → EuclideanSpace ℝ (Fin d)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    stateSeq A_star x0 w t ω =
      Matrix.toEuclideanLin (A_star ^ t) (x0 ω) +
        ∑ k ∈ Finset.range t, Matrix.toEuclideanLin (A_star ^ (t - 1 - k)) (w k ω) :=
  detStateSeq_eq_sum A_star (x0 ω) (fun k ↦ w k ω) t

/-- Objective function of the `l₁`-norm estimator (`eq. l1est`):
`∑_{t=0}^{T-1} ‖x_{t+1} - A x_t‖₁`. -/
noncomputable def l1EstimatorObj (x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, l1VecNorm (x (t + 1) - Matrix.toEuclideanLin A (x t))

/-- The set `S_T` of global minimizers of the `l₁`-norm estimator at time `T`. -/
def l1EstimatorSolutions (x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | ∀ B : Matrix (Fin d) (Fin d) ℝ, l1EstimatorObj x T A ≤ l1EstimatorObj x T B}

/-- **Definition 4** (`fer`): finite-time exact recovery of `A^*` by the `l₁`-norm estimator. -/
def AchievesFiniteTimeExactRecovery {Ω : Type*} [MeasurableSpace Ω]
    (A_star : Matrix (Fin d) (Fin d) ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ t_δ : ℕ, 0 < t_δ ∧ ∀ T : ℕ, t_δ ≤ T →
      1 - δ ≤ μ.real {ω | l1EstimatorSolutions (fun t ↦ x t ω) T = {A_star}}

/-- Auxiliary directional variable `z_t^i(y)` (`eq. zpl`):
`|y^T x_t|` if `w_t^i = 0`, and `(y^T x_t) · sgn(w_t^i)` otherwise. -/
noncomputable def zVar (x w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if w t i = 0 then |inner ℝ y (x t)| else inner ℝ y (x t) * Real.sign (w t i)

lemma zVar_of_eq_zero {x w : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ} {i : Fin d}
    (hw : w t i = 0) (y : EuclideanSpace ℝ (Fin d)) :
    zVar x w t i y = |inner ℝ y (x t)| := by
  simp [zVar, hw]

lemma zVar_of_ne_zero {x w : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ} {i : Fin d}
    (hw : w t i ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    zVar x w t i y = inner ℝ y (x t) * Real.sign (w t i) := by
  simp [zVar, hw]

/-- Key coordinate lower bound: for any perturbation vector `Δ_i ∈ ℝ^d` and scalar `v ∈ ℝ`,
`|Δ_i^T x_t + v| ≥ |v| + (if v = 0 then |Δ_i^T x_t| else (Δ_i^T x_t) * sgn(v))`. -/
private lemma abs_add_ge_abs_add_signed (u v : ℝ) :
    |v| + (if v = 0 then |u| else u * Real.sign v) ≤ |u + v| := by
  split_ifs with hv
  · simp [hv]
  · obtain hv_pos | hv_neg := lt_or_gt_of_ne hv
    · have hs : Real.sign v = -1 := Real.sign_of_neg hv_pos
      rw [hs, abs_of_neg hv_pos]
      have h1 : -(u + v) ≤ |u + v| := neg_le_abs (u + v)
      linarith
    · have hs : Real.sign v = 1 := Real.sign_of_pos hv_neg
      rw [hs, abs_of_pos hv_neg]
      have h1 : u + v ≤ |u + v| := le_abs_self (u + v)
      linarith

/-- **Theorem 1** (`optim`): `A^*` is the unique minimizer of the `l₁`-norm estimator at time `T`
if `∑_{t=0}^{T-1} z_t^i(y) > 0` for every `i ∈ {1, ..., d}` and every unit vector `y ∈ 𝕊^{d-1}`. -/
theorem exactRecovery_of_forall_sphere_pos (A_star : Matrix (Fin d) (Fin d) ℝ)
    (x w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hdyn : ∀ t < T, x (t + 1) = Matrix.toEuclideanLin A_star (x t) + w t)
    (hpos : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      0 < ∑ t ∈ Finset.range T, zVar x w t i y) :
    l1EstimatorSolutions x T = {A_star} := by
  have hobj_eq : ∀ B : Matrix (Fin d) (Fin d) ℝ,
      l1EstimatorObj x T B =
        ∑ i : Fin d, ∑ t ∈ Finset.range T,
          |inner ℝ (WithLp.toLp 2 fun j ↦ (A_star - B) i j) (x t) + w t i| := by
    intro B
    simp only [l1EstimatorObj, l1VecNorm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    rw [hdyn t ht]
    congr 1
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Matrix.mulVec,
      Matrix.sub_apply]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrow_diff : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin d),
      (∑ t ∈ Finset.range T, |w t i|) +
        ‖(WithLp.toLp 2 fun j ↦ (A_star - B) i j : EuclideanSpace ℝ (Fin d))‖ *
          (∑ t ∈ Finset.range T, zVar x w t i
            (‖(WithLp.toLp 2 fun j ↦ (A_star - B) i j : EuclideanSpace ℝ (Fin d))‖⁻¹ •
              (WithLp.toLp 2 fun j ↦ (A_star - B) i j : EuclideanSpace ℝ (Fin d)))) ≤
        ∑ t ∈ Finset.range T,
          |inner ℝ (WithLp.toLp 2 fun j ↦ (A_star - B) i j) (x t) + w t i| := by
    intro B i
    set Δi : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (A_star - B) i j
    by_cases hΔ : Δi = 0
    · simp [hΔ]
    · have hnorm_pos : 0 < ‖Δi‖ := norm_pos_iff.mpr hΔ
      set y : EuclideanSpace ℝ (Fin d) := ‖Δi‖⁻¹ • Δi
      have hΔ_eq : Δi = ‖Δi‖ • y := by
        simp only [y, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hscale : ‖Δi‖ * zVar x w t i y =
          if w t i = 0 then |inner ℝ Δi (x t)| else inner ℝ Δi (x t) * Real.sign (w t i) := by
        conv_rhs => rw [hΔ_eq]
        rw [inner_smul_left, RCLike.conj_to_real]
        split_ifs with hw
        · rw [zVar_of_eq_zero hw, abs_mul, abs_of_pos hnorm_pos]
        · rw [zVar_of_ne_zero hw]
          ring
      rw [hscale]
      exact abs_add_ge_abs_add_signed _ _
  ext B
  simp only [l1EstimatorSolutions, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hmin
    by_contra hne
    have hsub_ne : A_star - B ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hex_row : ∃ i₀ : Fin d,
        (WithLp.toLp 2 fun j ↦ (A_star - B) i₀ j : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hsub_ne
      ext i j
      exact congr_fun (congr_arg WithLp.ofLp (hall i)) j
    obtain ⟨i₀, hi₀⟩ := hex_row
    have hlt : l1EstimatorObj x T A_star < l1EstimatorObj x T B := by
      rw [hobj_eq A_star, hobj_eq B]
      simp only [sub_self, Matrix.zero_apply]
      refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · intro i _
        have hd := hrow_diff B i
        set Δi : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (A_star - B) i j
        by_cases hΔ : Δi = 0
        · have hzero_vec : (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) =
              (0 : EuclideanSpace ℝ (Fin d)) := rfl
          simp only [hzero_vec, inner_zero_left, zero_add]
          exact Finset.sum_le_sum fun t _ ↦ by rw [hΔ]; simp
        · have hnorm_pos : 0 < ‖Δi‖ := norm_pos_iff.mpr hΔ
          have hy_sphere : (‖Δi‖⁻¹ • Δi) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
          have hz := hpos i (‖Δi‖⁻¹ • Δi) hy_sphere
          have hmul_pos : 0 < ‖Δi‖ * ∑ t ∈ Finset.range T, zVar x w t i (‖Δi‖⁻¹ • Δi) :=
            mul_pos hnorm_pos hz
          have hzero_vec : (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) =
              (0 : EuclideanSpace ℝ (Fin d)) := rfl
          simp only [hzero_vec, inner_zero_left, zero_add]
          linarith
      · have hd := hrow_diff B i₀
        set Δi : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (A_star - B) i₀ j
        have hnorm_pos : 0 < ‖Δi‖ := norm_pos_iff.mpr hi₀
        have hy_sphere : (‖Δi‖⁻¹ • Δi) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
        have hz := hpos i₀ (‖Δi‖⁻¹ • Δi) hy_sphere
        have hmul_pos : 0 < ‖Δi‖ * ∑ t ∈ Finset.range T, zVar x w t i₀ (‖Δi‖⁻¹ • Δi) :=
          mul_pos hnorm_pos hz
        have hzero_vec : (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) =
            (0 : EuclideanSpace ℝ (Fin d)) := rfl
        simp only [hzero_vec, inner_zero_left, zero_add]
        linarith
    exact not_lt_of_ge (hmin A_star) hlt
  · intro hB B
    rw [hB, hobj_eq A_star, hobj_eq B]
    simp only [sub_self, Matrix.zero_apply]
    have hzero_vec : (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) =
        (0 : EuclideanSpace ℝ (Fin d)) := rfl
    simp only [hzero_vec, inner_zero_left, zero_add]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd := hrow_diff B i
    set Δi : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (A_star - B) i j
    by_cases hΔ : Δi = 0
    · simp [hΔ]
    · have hnorm_pos : 0 < ‖Δi‖ := norm_pos_iff.mpr hΔ
      have hy_sphere : (‖Δi‖⁻¹ • Δi) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      have hz := hpos i (‖Δi‖⁻¹ • Δi) hy_sphere
      linarith [mul_pos hnorm_pos hz]

end DynamicsAndEstimator

section StochasticAssumptions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

/-- The canonical filtration `ℱ_t = σ{x_0, w_0, ..., w_{t-1}}` generated by the initial state and
disturbances prior to time `t`. -/
def canonicalFiltration {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, Measurable (w k)) :
    Filtration ℕ mΩ where
  seq t := MeasurableSpace.comap x0 inferInstance ⊔
    ⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (w k) inferInstance
  mono' _ _ hij :=
    sup_le le_sup_left
      (le_sup_of_le_right (iSup₂_mono' fun k hk ↦ ⟨k, lt_of_lt_of_le hk hij, le_rfl⟩))
  le' _ := sup_le hx0.comap_le (iSup₂_le fun k _ ↦ (hw k).comap_le)

omit [StandardBorelSpace Ω] in
/-- The state trajectory `stateSeq A_star x0 w t` is measurable with respect to
`(canonicalFiltration hx0 hw) t`. -/
lemma stateSeq_measurable (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, Measurable (w k)) (t : ℕ) :
    Measurable[(canonicalFiltration hx0 hw) t] (stateSeq A_star x0 w t) := by
  induction t with
  | zero =>
    exact (comap_measurable x0).mono le_sup_left le_rfl
  | succ t ih =>
    have hx_meas : Measurable[(canonicalFiltration hx0 hw) (t + 1)] (stateSeq A_star x0 w t) :=
      ih.mono ((canonicalFiltration hx0 hw).mono (Nat.le_succ t)) le_rfl
    have hw_meas : Measurable[(canonicalFiltration hx0 hw) (t + 1)] (w t) :=
      (comap_measurable (w t)).mono
        (le_sup_of_le_right (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)) le_rfl
    have hlin_cont : Continuous (Matrix.toEuclideanLin A_star) :=
      (Matrix.toEuclideanLin A_star).toContinuousLinearMap.continuous
    exact (hlin_cont.measurable.comp hx_meas).add hw_meas

omit [StandardBorelSpace Ω] in
/-- The state trajectory `stateSeq A_star x0 w` is strongly adapted to `canonicalFiltration`. -/
lemma stateSeq_stronglyAdapted (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, Measurable (w k)) :
    StronglyAdapted (canonicalFiltration hx0 hw) (stateSeq A_star x0 w) :=
  fun t ↦ (stateSeq_measurable A_star hx0 hw t).stronglyMeasurable

/-- **Assumption 1** (`stability`): the true system matrix `A^*` satisfies `‖A^*‖₂ < 1`. -/
def IsStableMatrix (A_star : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ‖A_star‖ < 1

/-- **Assumption 2** (`maxnorm`): `‖x_0‖_{ψ₂} ≤ σ_w` and `‖w_t‖_{ψ₂} ≤ σ_w` conditioned on `ℱ_t`
for all `t ≥ 0`. -/
def HasBoundedCondPsi2 (ℱ : Filtration ℕ mΩ) (x0 : Ω → EuclideanSpace ℝ (Fin d))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (σ_w : ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Prop :=
  0 < σ_w ∧ IsSubgaussianVec x0 μ ∧ vecPsi2Norm x0 μ ≤ σ_w ∧
    ∀ t : ℕ, ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
      IsSubgaussianVec (w t) (condExpKernel μ (ℱ t) ω₀) ∧
        vecPsi2Norm (w t) (condExpKernel μ (ℱ t) ω₀) ≤ σ_w

/-- **Assumption 3** (`null`): conditioned on `ℱ_t`, `ℙ(w_t = 0 | ℱ_t) = 1 - p` with `0 < p < 1`. -/
def HasProbabilisticAttack (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  0 < p ∧ p < 1 ∧
    ∀ t : ℕ, ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
      (condExpKernel μ (ℱ t) ω₀).real {ω | w t ω = 0} = 1 - p

/-- The set of attack times `𝒦_T = {0 ≤ t ≤ T - 1 : w_t ≠ 0}` (`Assumption 3`). -/
noncomputable def attackSet (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (ω : Ω) : Finset ℕ :=
  by
    classical
    exact (Finset.range T).filter fun t ↦ w t ω ≠ 0

omit mΩ [StandardBorelSpace Ω] in
@[simp]
lemma attackSet_zero (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    attackSet w 0 ω = ∅ := by
  classical
  simp [attackSet]

omit mΩ [StandardBorelSpace Ω] in
lemma card_attackSet_eq_sum (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (ω : Ω) :
    ((attackSet w T ω).card : ℝ) =
      ∑ k ∈ Finset.range T, {ω' | w k ω' ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  simp [attackSet, Finset.card_filter, Set.indicator_apply]

/-- The count `N_T = |{1 ≤ t ≤ T - 1 : w_t = 0, w_{t-1} ≠ 0}|` of non-attack times immediately
preceded by an attack (`Lemma 3`). -/
noncomputable def attackThenIdleCount (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (ω : Ω) : ℕ :=
  by
    classical
    exact ((Finset.Ico 1 T).filter fun t ↦ w t ω = 0 ∧ w (t - 1) ω ≠ 0).card

omit mΩ [StandardBorelSpace Ω] in
lemma attackThenIdleCount_def (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (ω : Ω) :
    attackThenIdleCount w T ω =
      @Finset.card ℕ (@Finset.filter ℕ (fun t ↦ w t ω = 0 ∧ w (t - 1) ω ≠ 0)
        (Classical.decPred _) (Finset.Ico 1 T)) := by
  classical
  simp [attackThenIdleCount]

/-- **Assumption 4** (`nondg`): conditioned on `ℱ_t` and an attack `{w_t ≠ 0}`,
`𝔼[(x + w_t)(x + w_t)^T | ℱ_t, w_t ≠ 0] ⪰ λ^2 I_d` for every `x ∈ ℝ^d`. -/
def IsNonDegenerateAttack (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  0 < lam ∧
    ∀ (t : ℕ) (x y : EuclideanSpace ℝ (Fin d)), ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
      p * lam ^ 2 * ‖y‖ ^ 2 ≤
        ∫ ω in {ω | w t ω ≠ 0}, (inner ℝ y (x + w t ω)) ^ 2 ∂(condExpKernel μ (ℱ t) ω₀)

/-- **Assumption 5** (`advnon`): sign-restricted disturbances `w_t = α_t ∘ β_t` where `α_t` is a
sub-Gaussian vector symmetric around `0` conditioned on `ℱ_t` and `0 < β_t^i` for all `i`. -/
def IsSignRestrictedAttack (ℱ : Filtration ℕ mΩ)
    (w α β : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Prop :=
  (∀ t ω, w t ω = hadamardProd (α t ω) (β t ω)) ∧
    (∀ t ω i, 0 < β t ω i) ∧
    ∀ t : ℕ, ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
      IsSubgaussianVec (α t) (condExpKernel μ (ℱ t) ω₀) ∧
        ∀ i : Fin d,
          (condExpKernel μ (ℱ t) ω₀).real {ω | 0 < α t ω i} =
            (condExpKernel μ (ℱ t) ω₀).real {ω | α t ω i < 0}

end StochasticAssumptions

section BoundaryRemarks

/-- **Remark (Necessity of symmetry assumption)** (`ACC.tex` lines 463–471):
In the scalar system `x_{t+1} = a^* x_t + w_t` with `0 < a^* < 1` and `0 < x_0 < 1`, the
unidirectional feedback attack `w_t = -sgn(x_t)` causes `x_t` to alternate signs (`0 < x_t < 1`
for even `t` and `-1 < x_t < 0` for odd `t`), so no nonnegative estimate `â ≥ 0` can minimize the
`l₁`-norm objective (`Matrix.of (fun _ _ ↦ â) ∉ l1EstimatorSolutions x T`). -/
theorem scalar_unidirectional_attack_deception {a_star x0_val : ℝ}
    (ha0 : 0 < a_star) (ha1 : a_star < 1) (hx0_pos : 0 < x0_val) (hx0_lt : x0_val < 1) :
    let A_star : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a_star
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ x0_val
    let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
      Nat.rec x0 fun _ prev ↦
        Matrix.toEuclideanLin A_star prev +
          WithLp.toLp 2 fun _ ↦ -Real.sign (prev 0)
    (∀ k : ℕ, 0 < x (2 * k) 0 ∧ x (2 * k) 0 < 1) ∧
    (∀ k : ℕ, -1 < x (2 * k + 1) 0 ∧ x (2 * k + 1) 0 < 0) ∧
    (∀ (T : ℕ) (a_hat : ℝ), 1 ≤ T → 0 ≤ a_hat →
      Matrix.of (fun _ _ : Fin 1 ↦ a_hat) ∉ l1EstimatorSolutions x T) := by
  intro A_star x0 x
  have hstep : ∀ t : ℕ, x (t + 1) 0 = a_star * x t 0 - Real.sign (x t 0) := by
    intro t
    simp [x, A_star, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  have halt : ∀ k : ℕ,
      (0 < x (2 * k) 0 ∧ x (2 * k) 0 < 1) ∧
      (-1 < x (2 * k + 1) 0 ∧ x (2 * k + 1) 0 < 0) := by
    intro k
    induction k with
    | zero =>
      have hx0_eq : x 0 0 = x0_val := rfl
      have h1 : x 1 0 = a_star * x0_val - 1 := by
        have hs0 := hstep 0
        simp only [Nat.zero_add, hx0_eq, Real.sign_of_pos hx0_pos] at hs0
        exact hs0
      refine ⟨⟨by simpa [hx0_eq] using hx0_pos, by simpa [hx0_eq] using hx0_lt⟩, ?_, ?_⟩
      · simpa [h1] using (by nlinarith : -1 < a_star * x0_val - 1)
      · simpa [h1] using (by nlinarith : a_star * x0_val - 1 < 0)
    | succ k ih =>
      obtain ⟨_, hodd_gt, hodd_lt⟩ := ih
      have heven_eq : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      have heven : x (2 * (k + 1)) 0 = a_star * x (2 * k + 1) 0 + 1 := by
        rw [heven_eq, hstep (2 * k + 1), Real.sign_of_neg hodd_lt]
        ring
      have heven_pos : 0 < x (2 * (k + 1)) 0 := by rw [heven]; nlinarith
      have heven_lt : x (2 * (k + 1)) 0 < 1 := by rw [heven]; nlinarith
      have hodd_eq : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by ring
      have hodd : x (2 * (k + 1) + 1) 0 = a_star * x (2 * (k + 1)) 0 - 1 := by
        rw [hodd_eq, hstep (2 * (k + 1)), Real.sign_of_pos heven_pos]
      refine ⟨⟨heven_pos, heven_lt⟩, ?_, ?_⟩
      · rw [hodd]; nlinarith
      · rw [hodd]; nlinarith
  have hobj_formula : ∀ (T : ℕ) (a : ℝ),
      l1EstimatorObj x T (Matrix.of fun _ _ : Fin 1 ↦ a) =
        ∑ t ∈ Finset.range T, |x (t + 1) 0 - a * x t 0| := by
    intro T a
    simp [l1EstimatorObj, l1VecNorm, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine ⟨fun k ↦ (halt k).1, fun k ↦ (halt k).2, fun T a_hat hT ha_hat hmem ↦ ?_⟩
  have hge_zero :
      l1EstimatorObj x T 0 ≤ l1EstimatorObj x T (Matrix.of fun _ _ : Fin 1 ↦ a_hat) := by
    have hmat0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ) := by
      ext; simp
    rw [hmat0, hobj_formula, hobj_formula]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simp only [zero_mul, sub_zero]
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      obtain ⟨he_pos, _⟩ := (halt k).1
      obtain ⟨_, ho_lt⟩ := (halt k).2
      rw [abs_of_neg ho_lt, abs_of_neg (by nlinarith)]
      nlinarith
    · obtain ⟨_, ho_lt⟩ := (halt k).2
      have he_eq : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      have he_pos : 0 < x (2 * k + 1 + 1) 0 := by rw [he_eq]; exact (halt (k + 1)).1.1
      have hsub_pos : 0 < x (2 * k + 1 + 1) 0 - a_hat * x (2 * k + 1) 0 := by nlinarith
      have habs1 : |x (2 * k + 1 + 1) 0| = x (2 * k + 1 + 1) 0 := abs_of_pos he_pos
      have habs2 : |x (2 * k + 1 + 1) 0 - a_hat * x (2 * k + 1) 0| =
          x (2 * k + 1 + 1) 0 - a_hat * x (2 * k + 1) 0 := abs_of_pos hsub_pos
      have hprod : a_hat * x (2 * k + 1) 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_hat ho_lt.le
      simp only [habs1, habs2]
      linarith
  set a_neg : ℝ := -(1 - a_star) / 2
  have ha_neg_lt : a_neg < 0 := by simp only [a_neg]; linarith
  have hlt_neg : l1EstimatorObj x T (Matrix.of fun _ _ : Fin 1 ↦ a_neg) < l1EstimatorObj x T 0 := by
    have hmat0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ) := by
      ext; simp
    rw [hmat0, hobj_formula, hobj_formula]
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨0, Finset.mem_range.mpr hT, ?_⟩
    · simp only [zero_mul, sub_zero]
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]
        obtain ⟨he_pos, he_lt⟩ := (halt k).1
        obtain ⟨_, ho_lt⟩ := (halt k).2
        have hstep_k : x (2 * k + 1) 0 = a_star * x (2 * k) 0 - 1 := by
          rw [hstep (2 * k), Real.sign_of_pos he_pos]
        have hsub_neg : x (2 * k + 1) 0 - a_neg * x (2 * k) 0 < 0 := by
          simp only [a_neg]
          rw [hstep_k]
          nlinarith
        rw [abs_of_neg ho_lt, abs_of_neg hsub_neg]
        nlinarith
      · obtain ⟨ho_gt, ho_lt⟩ := (halt k).2
        have he_eq : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
        have he_pos : 0 < x (2 * k + 1 + 1) 0 := by rw [he_eq]; exact (halt (k + 1)).1.1
        have hstep_k : x (2 * k + 1 + 1) 0 = a_star * x (2 * k + 1) 0 + 1 := by
          rw [hstep (2 * k + 1), Real.sign_of_neg ho_lt]; ring
        have hsub_pos : 0 < x (2 * k + 1 + 1) 0 - a_neg * x (2 * k + 1) 0 := by
          simp only [a_neg]
          rw [hstep_k]
          nlinarith
        have habs0 : |x (2 * k + 1 + 1) 0| = x (2 * k + 1 + 1) 0 := abs_of_pos he_pos
        have habs1 : |x (2 * k + 1 + 1) 0 - a_neg * x (2 * k + 1) 0| =
            x (2 * k + 1 + 1) 0 - a_neg * x (2 * k + 1) 0 := abs_of_pos hsub_pos
        have hprod : 0 < a_neg * x (2 * k + 1) 0 := mul_pos_of_neg_of_neg ha_neg_lt ho_lt
        simp only [habs0, habs1]
        linarith
    · simp only [zero_mul, sub_zero]
      obtain ⟨hx0_p, hx0_l⟩ := (halt 0).1
      obtain ⟨_, hx1_n⟩ := (halt 0).2
      have hstep0 : x 1 0 = a_star * x 0 0 - 1 := by
        have hs0 := hstep 0
        simp only [Nat.zero_add, Real.sign_of_pos hx0_p] at hs0
        exact hs0
      have hsub_neg : x 1 0 - a_neg * x 0 0 < 0 := by
        simp only [a_neg]
        rw [hstep0]
        nlinarith
      have hx1_neg_zero : (x (0 + 1)).ofLp 0 < 0 := hx1_n
      rw [abs_of_neg (by simpa using hsub_neg), abs_of_neg hx1_neg_zero]
      nlinarith
  have hmin := hmem (Matrix.of fun _ _ : Fin 1 ↦ a_neg)
  linarith

/-- **Remark 1 (`roleattack`)** (`ACC.tex` lines 681–684): when the initial state and all
disturbances are identically zero (`x_0 = 0`, `w_t = 0`), every matrix `A` achieves zero
`l₁`-norm objective, so `A^*` is not the unique solution (`S_T = Set.univ`). -/
theorem zero_trajectory_nonunique {d : ℕ} (A_star : Matrix (Fin d) (Fin d) ℝ) (T : ℕ) :
    l1EstimatorSolutions (detStateSeq A_star 0 (fun _ ↦ 0)) T = Set.univ := by
  have hx_zero : ∀ t : ℕ, detStateSeq A_star 0 (fun _ ↦ 0) t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [detStateSeq_succ, ih]
  ext A
  simp only [l1EstimatorSolutions, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro B
  simp [l1EstimatorObj, hx_zero]

end BoundaryRemarks

end Papers.arxiv_2410_03218
