module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.LyapunovDrift

/-!
# Adapted Subspace-Clipped PIHT Process and Lyapunov Drift Constants

This module sets up the trajectory gradient bound, adapted subspace-clipped PIHT algorithm
specification, and explicit Lyapunov drift constants for Section 4 of
Bergamaschi–Cristofari–Kungurtsev–Rinaldi (`arXiv:2409.01413`) in Lean with standard axioms.

## Main declarations

- **Bounded gradient on smooth trajectories**:
  `Papers.arxiv_2409_01413.HasBoundedSmoothTrajectory.norm_gradient_le`.
- **Adapted subspace-clipped PIHT algorithm specification**:
  `Papers.arxiv_2409_01413.measurable_norm_subspaceProj`,
  `Papers.arxiv_2409_01413.measurableSet_isAcceptedLiteral`,
  `Papers.arxiv_2409_01413.IsAdaptedSubspacePIHT`,
  `Papers.arxiv_2409_01413.IsAdaptedSubspacePIHT.mem_sparseSet`.
- **Lyapunov drift constants and Remark 1**:
  `Papers.arxiv_2409_01413.driftZeta`, `Papers.arxiv_2409_01413.driftNu`,
  `Papers.arxiv_2409_01413.driftThreshold`, `Papers.arxiv_2409_01413.driftNu_bounds`,
  `Papers.arxiv_2409_01413.exists_prob_thresholds`.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 4:
- Algorithm 1 (`\label{alg:iht}`, lines 542–560) adapted specification: `IsAdaptedSubspacePIHT`.
- Remark 1 (lines 1043–1045): `exists_prob_thresholds`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2409_01413

/-! ### 1. Trajectory gradient bound and acceptance measurability -/

section TrajectoryAndAlgorithm

/-- Measurability of the Euclidean norm of the subspace projection `subspaceProj (I ω) (V ω)`. -/
lemma measurable_norm_subspaceProj {Ω : Type*} {n : ℕ} (m : MeasurableSpace Ω)
    {I : Ω → Finset (Fin n)} {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hI : Measurable[m] I) (hV : Measurable[m] V) :
    Measurable[m] (fun ω ↦ ‖subspaceProj (I ω) (V ω)‖) := by
  have hsub : ∀ ω, ‖subspaceProj (I ω) (V ω)‖ =
      Real.sqrt (∑ i ∈ I ω, (V ω i) ^ 2) := fun ω ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_subspaceProj_sq]
  simp_rw [hsub]
  refine Measurable.sqrt ?_
  have hfin : (fun ω ↦ ∑ i ∈ I ω, (V ω i) ^ 2) =
      fun ω ↦ ∑ i : Fin n, if i ∈ I ω then (V ω i) ^ 2 else 0 := by
    ext ω; rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hfin]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hi_set : MeasurableSet[m] {ω | i ∈ I ω} := by
    have heq : {ω | i ∈ I ω} = I ⁻¹' {S : Finset (Fin n) | i ∈ S} := rfl
    rw [heq]
    exact hI MeasurableSet.of_discrete
  have hcoord : Measurable[m] (fun ω ↦ (V ω i) ^ 2) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp hV).pow_const 2
  exact hcoord.ite hi_set measurable_const

/-- Under `HasBoundedSmoothTrajectory L f X δmax` with `0 < δmax`, the gradient of `f` at every
iterate `X k ω` has Euclidean norm at most `L`. -/
theorem HasBoundedSmoothTrajectory.norm_gradient_le {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δmax : ℝ}
    (h : HasBoundedSmoothTrajectory L f X δmax) (hδmax : 0 < δmax) (k : ℕ) (ω : Ω) :
    ‖gradient f (X k ω)‖ ≤ L := by
  by_contra hlt
  have hL_lt : L < ‖gradient f (X k ω)‖ := not_le.mp hlt
  set x := X k ω
  set g := gradient f x
  have hg_pos : 0 < ‖g‖ := lt_of_le_of_lt h.L_pos.le hL_lt
  have hε : 0 < (‖g‖ - L) / 2 := half_pos (sub_pos.mpr hL_lt)
  have hx_mem : x ∈ iterateNeighborhood X δmax :=
    closedBall_subset_iterateNeighborhood X δmax k ω (Metric.mem_closedBall_self hδmax.le)
  have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (hasGradientAt_iff_hasFDerivAt.mp (h.hasGradientAt hx_mem))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Asymptotics.isLittleO_iff.mp ho hε)
  set t := min (r / (2 * ‖g‖)) (δmax / ‖g‖)
  have ht_pos : 0 < t :=
    lt_min (div_pos hr_pos (mul_pos zero_lt_two hg_pos)) (div_pos hδmax hg_pos)
  have htg_ball : t • g ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : t * ‖g‖ ≤ (r / (2 * ‖g‖)) * ‖g‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hg_pos.le
    have h2 : (r / (2 * ‖g‖)) * ‖g‖ = r / 2 := by
      rw [← div_div, div_mul_cancel₀ _ hg_pos.ne']
    linarith only [h1, h2, hr_pos]
  have htg_err : ‖f (x + t • g) - f x - (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n)) g) (t • g)‖ ≤ (‖g‖ - L) / 2 * ‖t • g‖ :=
    hr_sub htg_ball
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs]
    at htg_err
  have hy_ball : x + t • g ∈ Metric.closedBall x δmax := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    exact (le_div_iff₀ hg_pos).mp (min_le_right _ _)
  have hlip := h.lipschitzOn_f.dist_le_mul (x + t • g)
    (closedBall_subset_iterateNeighborhood X δmax k ω hy_ball) x hx_mem
  rw [Real.coe_toNNReal L h.L_pos.le, Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip
  have hfx_le : f (x + t • g) - f x ≤ L * (t * ‖g‖) := (abs_le.mp hlip).2
  have hdiff_ge : t * ‖g‖ ^ 2 - L * (t * ‖g‖) ≤ |f (x + t • g) - f x - t * ‖g‖ ^ 2| :=
    le_trans (by linarith only [hfx_le]) (neg_le_abs _)
  have hcomb : t * ‖g‖ * (‖g‖ - L) ≤ t * ‖g‖ * ((‖g‖ - L) / 2) := by
    have heq1 : t * ‖g‖ * (‖g‖ - L) = t * ‖g‖ ^ 2 - L * (t * ‖g‖) := by ring
    have heq2 : t * ‖g‖ * ((‖g‖ - L) / 2) = (‖g‖ - L) / 2 * (t * ‖g‖) := by ring
    linarith only [hdiff_ge, htg_err, heq1, heq2]
  have hle : ‖g‖ - L ≤ (‖g‖ - L) / 2 :=
    le_of_mul_le_mul_left hcomb (mul_pos ht_pos hg_pos)
  linarith only [hle, hε]

/-- Measurability of the literal step-acceptance event under `F.start (k + 1)`. -/
lemma measurableSet_isAcceptedLiteral {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (F : TwoStageFiltration mΩ)
    {G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {k : ℕ}
    (hG : StronglyMeasurable[F.mid k] (G k))
    (hΔ : StronglyMeasurable[F.start k] (Δ k))
    (hI : Measurable[F.start k] (I k))
    (hF0 : StronglyMeasurable[F.start (k + 1)] (F0 k))
    (hFs : StronglyMeasurable[F.start (k + 1)] (Fs k))
    (η₁ η₂ : ℝ) :
    MeasurableSet[F.start (k + 1)]
      {ω | IsAcceptedLiteral η₁ η₂ (Δ k ω) (I k ω) (G k ω) (F0 k ω) (Fs k ω)} := by
  let mNext := F.start (k + 1)
  have hle : F.start k ≤ mNext := (F.start_le_mid k).trans (F.mid_le_succ k)
  have hG_m : Measurable[mNext] (G k) := hG.measurable.mono (F.mid_le_succ k) le_rfl
  have hΔ_m : Measurable[mNext] (Δ k) := hΔ.measurable.mono hle le_rfl
  have hI_m : Measurable[mNext] (I k) := hI.mono hle le_rfl
  have hnorm_m : Measurable[mNext] (fun ω ↦ ‖subspaceProj (I k ω) (G k ω)‖) :=
    measurable_norm_subspaceProj mNext hI_m hG_m
  have hF0_m : Measurable[mNext] (F0 k) := hF0.measurable
  have hFs_m : Measurable[mNext] (Fs k) := hFs.measurable
  have hratio_m : Measurable[mNext]
      (fun ω ↦ (F0 k ω - Fs k ω) / (‖subspaceProj (I k ω) (G k ω)‖ * Δ k ω)) :=
    (hF0_m.sub hFs_m).div (hnorm_m.mul hΔ_m)
  have h1 : MeasurableSet[mNext]
      {ω | η₁ ≤ (F0 k ω - Fs k ω) / (‖subspaceProj (I k ω) (G k ω)‖ * Δ k ω)} :=
    measurableSet_le measurable_const hratio_m
  have h2 : MeasurableSet[mNext] {ω | η₂ * Δ k ω ≤ ‖subspaceProj (I k ω) (G k ω)‖} :=
    measurableSet_le (measurable_const.mul hΔ_m) hnorm_m
  simpa only [isAcceptedLiteral_iff, Set.ofPred_and] using h1.inter h2

/-- Adapted subspace-clipped PIHT algorithm specification on a two-stage filtration `F`:
at each iteration `k`, `X k`, `Δ k`, and the support `I k` (with `|I k| ≤ K` and
`inactiveSet (X k) ⊆ I k`) are `F.start k`-measurable, `G k` is `F.mid k`-measurable, `F0 k`,
`Fs k`, and the literal acceptance flag `Acc k` are `F.start (k + 1)`-measurable, `X 0 ∈ C_K`,
`0 < Δ k ≤ δmax`, and `X (k + 1)`, `Δ (k + 1)` follow `nextIterate` and `nextRadius`. -/
def IsAdaptedSubspacePIHT {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} (K : ℕ)
    (F : TwoStageFiltration mΩ)
    (X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (Δ F0 Fs : ℕ → Ω → ℝ)
    (I : ℕ → Ω → Finset (Fin n)) (Acc : ℕ → Ω → Bool)
    (α γ δmax η₁ η₂ : ℝ) : Prop :=
  0 < α ∧ 1 < γ ∧ 0 < δmax ∧ 0 < η₁ ∧ η₁ < 1 ∧ 0 < η₂ ∧
    (∀ k, StronglyMeasurable[F.start k] (X k)) ∧
    (∀ k, StronglyMeasurable[F.mid k] (G k)) ∧
    (∀ k, StronglyMeasurable[F.start k] (Δ k)) ∧
    (∀ k, Measurable[F.start k] (I k)) ∧
    (∀ k, StronglyMeasurable[F.start (k + 1)] (F0 k)) ∧
    (∀ k, StronglyMeasurable[F.start (k + 1)] (Fs k)) ∧
    (∀ k, Measurable[F.start (k + 1)] (Acc k)) ∧
    (∀ ω, X 0 ω ∈ sparseSet n K) ∧
    (∀ k ω, (I k ω).card ≤ K) ∧
    (∀ k ω, inactiveSet (X k ω) ⊆ I k ω) ∧
    (∀ k ω, 0 < Δ k ω ∧ Δ k ω ≤ δmax) ∧
    (∀ k ω, Acc k ω = true ↔
      IsAcceptedLiteral η₁ η₂ (Δ k ω) (I k ω) (G k ω) (F0 k ω) (Fs k ω)) ∧
    (∀ k ω, X (k + 1) ω =
      nextIterate (X k ω) (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω))
        (Acc k ω)) ∧
    (∀ k ω, Δ (k + 1) ω = nextRadius γ δmax (Δ k ω) (Acc k ω))

/-- Definitional unfolding of `IsAdaptedSubspacePIHT`. -/
lemma isAdaptedSubspacePIHT_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} (K : ℕ)
    (F : TwoStageFiltration mΩ)
    (X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (Δ F0 Fs : ℕ → Ω → ℝ)
    (I : ℕ → Ω → Finset (Fin n)) (Acc : ℕ → Ω → Bool)
    (α γ δmax η₁ η₂ : ℝ) :
    IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂ =
      (0 < α ∧ 1 < γ ∧ 0 < δmax ∧ 0 < η₁ ∧ η₁ < 1 ∧ 0 < η₂ ∧
        (∀ k, StronglyMeasurable[F.start k] (X k)) ∧
        (∀ k, StronglyMeasurable[F.mid k] (G k)) ∧
        (∀ k, StronglyMeasurable[F.start k] (Δ k)) ∧
        (∀ k, Measurable[F.start k] (I k)) ∧
        (∀ k, StronglyMeasurable[F.start (k + 1)] (F0 k)) ∧
        (∀ k, StronglyMeasurable[F.start (k + 1)] (Fs k)) ∧
        (∀ k, Measurable[F.start (k + 1)] (Acc k)) ∧
        (∀ ω, X 0 ω ∈ sparseSet n K) ∧
        (∀ k ω, (I k ω).card ≤ K) ∧
        (∀ k ω, inactiveSet (X k ω) ⊆ I k ω) ∧
        (∀ k ω, 0 < Δ k ω ∧ Δ k ω ≤ δmax) ∧
        (∀ k ω, Acc k ω = true ↔
          IsAcceptedLiteral η₁ η₂ (Δ k ω) (I k ω) (G k ω) (F0 k ω) (Fs k ω)) ∧
        (∀ k ω, X (k + 1) ω =
          nextIterate (X k ω) (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω))
            (Acc k ω)) ∧
        (∀ k ω, Δ (k + 1) ω = nextRadius γ δmax (Δ k ω) (Acc k ω))) := by rfl

lemma isAdaptedSubspacePIHT_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ}
    {F : TwoStageFiltration mΩ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ : ℝ} :
    IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂ ↔
      0 < α ∧ 1 < γ ∧ 0 < δmax ∧ 0 < η₁ ∧ η₁ < 1 ∧ 0 < η₂ ∧
        (∀ k, StronglyMeasurable[F.start k] (X k)) ∧
        (∀ k, StronglyMeasurable[F.mid k] (G k)) ∧
        (∀ k, StronglyMeasurable[F.start k] (Δ k)) ∧
        (∀ k, Measurable[F.start k] (I k)) ∧
        (∀ k, StronglyMeasurable[F.start (k + 1)] (F0 k)) ∧
        (∀ k, StronglyMeasurable[F.start (k + 1)] (Fs k)) ∧
        (∀ k, Measurable[F.start (k + 1)] (Acc k)) ∧
        (∀ ω, X 0 ω ∈ sparseSet n K) ∧
        (∀ k ω, (I k ω).card ≤ K) ∧
        (∀ k ω, inactiveSet (X k ω) ⊆ I k ω) ∧
        (∀ k ω, 0 < Δ k ω ∧ Δ k ω ≤ δmax) ∧
        (∀ k ω, Acc k ω = true ↔
          IsAcceptedLiteral η₁ η₂ (Δ k ω) (I k ω) (G k ω) (F0 k ω) (Fs k ω)) ∧
        (∀ k ω, X (k + 1) ω =
          nextIterate (X k ω) (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω))
            (Acc k ω)) ∧
        (∀ k ω, Δ (k + 1) ω = nextRadius γ δmax (Δ k ω) (Acc k ω)) := by rfl

section AdaptedProjections

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ}
  {F : TwoStageFiltration mΩ}
  {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
  {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
  {α γ δmax η₁ η₂ : ℝ}

lemma IsAdaptedSubspacePIHT.alpha_pos
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) : 0 < α := h.1

lemma IsAdaptedSubspacePIHT.gamma_gt_one
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) : 1 < γ := h.2.1

lemma IsAdaptedSubspacePIHT.deltaMax_pos
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) : 0 < δmax := h.2.2.1

lemma IsAdaptedSubspacePIHT.eta1_pos
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) : 0 < η₁ := h.2.2.2.1

lemma IsAdaptedSubspacePIHT.eta1_lt_one
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) : η₁ < 1 := h.2.2.2.2.1

lemma IsAdaptedSubspacePIHT.eta2_pos
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) : 0 < η₂ := h.2.2.2.2.2.1

lemma IsAdaptedSubspacePIHT.stronglyMeasurable_X
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) :
    StronglyMeasurable[F.start k] (X k) := h.2.2.2.2.2.2.1 k

lemma IsAdaptedSubspacePIHT.stronglyMeasurable_G
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) :
    StronglyMeasurable[F.mid k] (G k) := h.2.2.2.2.2.2.2.1 k

lemma IsAdaptedSubspacePIHT.stronglyMeasurable_delta
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) :
    StronglyMeasurable[F.start k] (Δ k) := h.2.2.2.2.2.2.2.2.1 k

lemma IsAdaptedSubspacePIHT.measurable_I
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) :
    Measurable[F.start k] (I k) := h.2.2.2.2.2.2.2.2.2.1 k

lemma IsAdaptedSubspacePIHT.stronglyMeasurable_F0
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) :
    StronglyMeasurable[F.start (k + 1)] (F0 k) := h.2.2.2.2.2.2.2.2.2.2.1 k

lemma IsAdaptedSubspacePIHT.stronglyMeasurable_Fs
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) :
    StronglyMeasurable[F.start (k + 1)] (Fs k) := h.2.2.2.2.2.2.2.2.2.2.2.1 k

lemma IsAdaptedSubspacePIHT.measurable_acc
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) :
    Measurable[F.start (k + 1)] (Acc k) := h.2.2.2.2.2.2.2.2.2.2.2.2.1 k

lemma IsAdaptedSubspacePIHT.x0_mem
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (ω : Ω) :
    X 0 ω ∈ sparseSet n K := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ω

lemma IsAdaptedSubspacePIHT.card_I_le
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) (ω : Ω) :
    (I k ω).card ≤ K := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ω

lemma IsAdaptedSubspacePIHT.inactive_subset
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) (ω : Ω) :
    inactiveSet (X k ω) ⊆ I k ω := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ω

lemma IsAdaptedSubspacePIHT.delta_pos
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) (ω : Ω) :
    0 < Δ k ω := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ω).1

lemma IsAdaptedSubspacePIHT.delta_le
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) (ω : Ω) :
    Δ k ω ≤ δmax := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ω).2

lemma IsAdaptedSubspacePIHT.acc_iff
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) (ω : Ω) :
    Acc k ω = true ↔ IsAcceptedLiteral η₁ η₂ (Δ k ω) (I k ω) (G k ω) (F0 k ω) (Fs k ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ω

lemma IsAdaptedSubspacePIHT.X_succ
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) (ω : Ω) :
    X (k + 1) ω =
      nextIterate (X k ω) (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω))
        (Acc k ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ω

lemma IsAdaptedSubspacePIHT.delta_succ
    (h : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) (ω : Ω) :
    Δ (k + 1) ω = nextRadius γ δmax (Δ k ω) (Acc k ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k ω

end AdaptedProjections

/-- All iterates of an adapted subspace-clipped PIHT sequence stay in `sparseSet n K`. -/
theorem IsAdaptedSubspacePIHT.mem_sparseSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ}
    {F : TwoStageFiltration mΩ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂) (k : ℕ) (ω : Ω) :
    X k ω ∈ sparseSet n K := by
  induction k with
  | zero => exact hAlg.x0_mem ω
  | succ k ih =>
    rw [hAlg.X_succ k ω]
    exact nextIterate_mem_sparseSet ih
      (subspaceClippedTrialPoint_mem_sparseSet (hAlg.card_I_le k ω) _ _) _

end TrajectoryAndAlgorithm

/-! ### 2. Explicit Lyapunov drift constants and Remark 1 -/

section DriftConstants

/-- Gradient-to-radius switching ratio $\zeta$ for Case 1 vs. Case 2 in Theorem 3. -/
noncomputable def driftZeta (η₁ η₂ εf κf' κg : ℝ) : ℝ :=
  2 * κg + max (4 * κf') (max η₂ ((2 * εf + κf') / (1 - η₁))) + 1

lemma driftZeta_def (η₁ η₂ εf κf' κg : ℝ) :
    driftZeta η₁ η₂ εf κf' κg =
      2 * κg + max (4 * κf') (max η₂ ((2 * εf + κf') / (1 - η₁))) + 1 := by rfl

/-- Lyapunov weight $\nu \in (0, 1)$ balancing objective decrease against squared radius change. -/
noncomputable def driftNu (α γ η₁ η₂ εf κf' κg : ℝ) : ℝ :=
  let ζ := driftZeta η₁ η₂ εf κf' κg
  let cAcc := η₁ * η₂ - 2 * εf
  let cA := min 1 (α * η₂) * (η₂ / 2)
  let mv := min cAcc cA
  let R := max (8 * (γ ^ 2 - 1) / ζ) ((γ ^ 2 - γ⁻¹ ^ 2) / mv) + 1
  R / (1 + R)

lemma driftNu_def (α γ η₁ η₂ εf κf' κg : ℝ) :
    driftNu α γ η₁ η₂ εf κf' κg =
      let ζ := driftZeta η₁ η₂ εf κf' κg
      let cAcc := η₁ * η₂ - 2 * εf
      let cA := min 1 (α * η₂) * (η₂ / 2)
      let mv := min cAcc cA
      let R := max (8 * (γ ^ 2 - 1) / ζ) ((γ ^ 2 - γ⁻¹ ^ 2) / mv) + 1
      R / (1 + R) := by rfl

/-- Probability threshold $\theta_0 \in (7 / 8, 1)$ required of $\theta$ and $\beta$ in Theorem
3 and Remark 1. -/
noncomputable def driftThreshold (L α γ η₁ η₂ εf κf' κg : ℝ) : ℝ :=
  let ζ := driftZeta η₁ η₂ εf κf' κg
  let ν := driftNu α γ η₁ η₂ εf κf' κg
  let CL := 1 + L / (2 * ζ)
  let Mp := 8 * CL + (ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 + 1
  max (7 / 8 : ℝ) (1 - 1 / (2 * Mp))

lemma driftThreshold_def (L α γ η₁ η₂ εf κf' κg : ℝ) :
    driftThreshold L α γ η₁ η₂ εf κf' κg =
      let ζ := driftZeta η₁ η₂ εf κf' κg
      let ν := driftNu α γ η₁ η₂ εf κf' κg
      let CL := 1 + L / (2 * ζ)
      let Mp := 8 * CL + (ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 + 1
      max (7 / 8 : ℝ) (1 - 1 / (2 * Mp)) := by rfl

lemma driftZeta_pos {η₁ η₂ εf κf' κg : ℝ} (hη₂ : 0 < η₂) (hκg : 0 ≤ κg) :
    0 < driftZeta η₁ η₂ εf κf' κg := by
  have hmax : 0 ≤ max (4 * κf') (max η₂ ((2 * εf + κf') / (1 - η₁))) :=
    le_max_of_le_right (le_max_of_le_left hη₂.le)
  have h2κg : 0 ≤ 2 * κg := mul_nonneg zero_le_two hκg
  rw [driftZeta]
  linarith only [h2κg, hmax]

/-- Positivity and Lyapunov drift inequality bounds satisfied by `driftNu` and `driftZeta`. -/
lemma driftNu_bounds {α γ η₁ η₂ εf κf' κg : ℝ}
    (hα : 0 < α) (hγ : 1 < γ) (hη₂ : 0 < η₂) (hκg : 0 ≤ κg) (hεf_lt : εf < η₁ * η₂ / 2) :
    let ζ := driftZeta η₁ η₂ εf κf' κg
    let ν := driftNu α γ η₁ η₂ εf κf' κg
    let cAcc := η₁ * η₂ - 2 * εf
    let cA := min 1 (α * η₂) * (η₂ / 2)
    0 < ν ∧ ν < 1 ∧
      (1 - ν) * (γ ^ 2 - 1) ≤ (ν / 8) * ζ ∧
      -ν * cAcc + (1 - ν) * (γ ^ 2 - 1) ≤ -(1 - ν) * (1 - γ⁻¹ ^ 2) ∧
      -ν * cA + (1 - ν) * (γ ^ 2 - 1) ≤ -(1 - ν) * (1 - γ⁻¹ ^ 2) := by
  intro ζ ν cAcc cA
  have hζ_pos : 0 < ζ := driftZeta_pos hη₂ hκg
  have hcAcc_pos : 0 < cAcc := by linarith only [hεf_lt]
  have hcA_pos : 0 < cA := mul_pos (lt_min zero_lt_one (mul_pos hα hη₂)) (half_pos hη₂)
  set mv := min cAcc cA
  have hmv_pos : 0 < mv := lt_min hcAcc_pos hcA_pos
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_sq : 1 < γ ^ 2 := one_lt_pow₀ hγ (by norm_num)
  have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
  have hγ_inv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hγ_inv_sq_lt : γ⁻¹ ^ 2 < 1 := pow_lt_one₀ hγ_inv_pos.le hγ_inv_lt (by norm_num)
  have hγ_diff_pos : 0 < γ ^ 2 - γ⁻¹ ^ 2 := by linarith only [hγ_sq, hγ_inv_sq_lt]
  set R := max (8 * (γ ^ 2 - 1) / ζ) ((γ ^ 2 - γ⁻¹ ^ 2) / mv) + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ 8 * (γ ^ 2 - 1) / ζ :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hγ_sq.le)) hζ_pos.le
    have h2 : 0 ≤ max (8 * (γ ^ 2 - 1) / ζ) ((γ ^ 2 - γ⁻¹ ^ 2) / mv) := le_max_of_le_left h1
    dsimp only [R]; linarith only [h2]
  have h1pR_pos : 0 < 1 + R := by linarith only [hR_pos]
  have hν_eq : ν = R / (1 + R) := rfl
  have hν_pos : 0 < ν := div_pos hR_pos h1pR_pos
  have hν_lt : ν < 1 := (div_lt_one h1pR_pos).mpr (by linarith only)
  have h1mν_eq : 1 - ν = 1 / (1 + R) := by
    rw [hν_eq, one_sub_div h1pR_pos.ne']; ring
  have h1mν_pos : 0 < 1 - ν := sub_pos.mpr hν_lt
  have h1mν_mul_R : (1 - ν) * R = ν := by
    rw [h1mν_eq, hν_eq, div_mul_eq_mul_div, one_mul]
  have hR1 : 8 * (γ ^ 2 - 1) / ζ ≤ R := (le_max_left _ _).trans (by dsimp only [R]; linarith only)
  have hR2 : (γ ^ 2 - γ⁻¹ ^ 2) / mv ≤ R :=
    (le_max_right _ _).trans (by dsimp only [R]; linarith only)
  have hstep1 : (1 - ν) * (8 * (γ ^ 2 - 1) / ζ) ≤ ν := by
    calc (1 - ν) * (8 * (γ ^ 2 - 1) / ζ)
        ≤ (1 - ν) * R := mul_le_mul_of_nonneg_left hR1 h1mν_pos.le
      _ = ν := h1mν_mul_R
  have hbound1 : (1 - ν) * (γ ^ 2 - 1) ≤ (ν / 8) * ζ := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 hζ_pos.le
    have hid : (1 - ν) * (8 * (γ ^ 2 - 1) / ζ) * ζ = 8 * ((1 - ν) * (γ ^ 2 - 1)) := by
      rw [mul_assoc, div_mul_cancel₀ _ hζ_pos.ne']; ring
    rw [hid] at hmul
    linarith only [hmul]
  have hstep2 : (1 - ν) * ((γ ^ 2 - γ⁻¹ ^ 2) / mv) ≤ ν := by
    calc (1 - ν) * ((γ ^ 2 - γ⁻¹ ^ 2) / mv)
        ≤ (1 - ν) * R := mul_le_mul_of_nonneg_left hR2 h1mν_pos.le
      _ = ν := h1mν_mul_R
  have hmv_mul : (1 - ν) * (γ ^ 2 - γ⁻¹ ^ 2) ≤ ν * mv := by
    have hmul := mul_le_mul_of_nonneg_right hstep2 hmv_pos.le
    have hid : (1 - ν) * ((γ ^ 2 - γ⁻¹ ^ 2) / mv) * mv = (1 - ν) * (γ ^ 2 - γ⁻¹ ^ 2) := by
      rw [mul_assoc, div_mul_cancel₀ _ hmv_pos.ne']
    rwa [hid] at hmul
  have hcAcc_mul : (1 - ν) * (γ ^ 2 - γ⁻¹ ^ 2) ≤ ν * cAcc :=
    hmv_mul.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν_pos.le)
  have hcA_mul : (1 - ν) * (γ ^ 2 - γ⁻¹ ^ 2) ≤ ν * cA :=
    hmv_mul.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hν_pos.le)
  have hsplit : (1 - ν) * (γ ^ 2 - γ⁻¹ ^ 2) = (1 - ν) * (γ ^ 2 - 1) + (1 - ν) * (1 - γ⁻¹ ^ 2) := by
    ring
  refine ⟨hν_pos, hν_lt, hbound1, by linarith only [hcAcc_mul, hsplit],
    by linarith only [hcA_mul, hsplit]⟩

private lemma driftThreshold_mem_Ioo {L α γ η₁ η₂ εf κf' κg : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hγ : 1 < γ) (hη₂ : 0 < η₂)
    (hκg : 0 ≤ κg) (hεf_lt : εf < η₁ * η₂ / 2) :
    let θ₀ := driftThreshold L α γ η₁ η₂ εf κf' κg
    0 < θ₀ ∧ θ₀ < 1 := by
  intro θ₀
  have hζ_pos : 0 < driftZeta η₁ η₂ εf κf' κg := driftZeta_pos hη₂ hκg
  obtain ⟨hν0, hν1, -, -, -⟩ := driftNu_bounds (κf' := κf') hα hγ hη₂ hκg hεf_lt
  have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr (zero_lt_one.trans hγ)
  have hγ_inv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hγ_inv_sq_lt : γ⁻¹ ^ 2 < 1 := pow_lt_one₀ hγ_inv_pos.le hγ_inv_lt (by norm_num)
  set CL := 1 + L / (2 * driftZeta η₁ η₂ εf κf' κg)
  have hCL_pos : 0 < CL := add_pos zero_lt_one (div_pos hL (mul_pos two_pos hζ_pos))
  set Mp := 8 * CL + (driftNu α γ η₁ η₂ εf κf' κg * CL * driftZeta η₁ η₂ εf κf' κg) /
    ((1 - driftNu α γ η₁ η₂ εf κf' κg) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 + 1
  have hMp_pos : 0 < Mp := by
    have h1 : 0 ≤ (driftNu α γ η₁ η₂ εf κf' κg * CL * driftZeta η₁ η₂ εf κf' κg) /
        ((1 - driftNu α γ η₁ η₂ εf κf' κg) * (1 - γ⁻¹ ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg hν0.le hCL_pos.le) hζ_pos.le)
        (mul_nonneg (sub_pos.mpr hν1).le (sub_pos.mpr hγ_inv_sq_lt).le)
    dsimp only [Mp]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCL_pos.le) h1) (sq_nonneg γ))
      zero_lt_one
  have hrec_pos : 0 < 1 / (2 * Mp) := one_div_pos.mpr (mul_pos two_pos hMp_pos)
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  exact max_lt (by norm_num) (by linarith only [hrec_pos])

/-- **Remark 1**: For any valid smooth-trajectory and accuracy parameters, there exists an explicit
probability threshold $\theta_0 \in (0, 1)$ (namely `driftThreshold`) such that any pair
$\theta, \beta \in [\theta_0, 1)$ satisfies both threshold inequalities of Theorem 3. -/
theorem exists_prob_thresholds {L α γ η₁ η₂ εf κf' κg : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hγ : 1 < γ) (hη₂ : 0 < η₂)
    (hκg : 0 ≤ κg) (hεf_lt : εf < η₁ * η₂ / 2) :
    ∃ θ₀ ∈ Set.Ioo (0 : ℝ) 1,
      θ₀ = driftThreshold L α γ η₁ η₂ εf κf' κg ∧
      ∀ θ β : ℝ, θ₀ ≤ θ → θ ≤ 1 → θ₀ ≤ β → β ≤ 1 →
        let ζ := driftZeta η₁ η₂ εf κf' κg
        let ν := driftNu α γ η₁ η₂ εf κf' κg
        let CL := 1 + L / (2 * ζ)
        let Mp := 8 * CL + (ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 + 1
        1 / 2 < θ * β ∧ (1 - θ) * (1 - β) * Mp ≤ 1 / 16 := by
  have hmem := driftThreshold_mem_Ioo (L := L) (κf' := κf') hL hα hγ hη₂ hκg hεf_lt
  refine ⟨driftThreshold L α γ η₁ η₂ εf κf' κg, hmem, rfl, fun θ β hθ0 hθ1 hβ0 hβ1 ↦ ?_⟩
  have hθ_78 : 7 / 8 ≤ θ := (le_max_left _ _).trans hθ0
  have hβ_78 : 7 / 8 ≤ β := (le_max_left _ _).trans hβ0
  have hθ_mp : 1 - 1 / (2 * (8 * (1 + L / (2 * driftZeta η₁ η₂ εf κf' κg)) +
      (driftNu α γ η₁ η₂ εf κf' κg * (1 + L / (2 * driftZeta η₁ η₂ εf κf' κg)) *
        driftZeta η₁ η₂ εf κf' κg) /
        ((1 - driftNu α γ η₁ η₂ εf κf' κg) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 + 1)) ≤ θ :=
    (le_max_right _ _).trans hθ0
  set Mp := 8 * (1 + L / (2 * driftZeta η₁ η₂ εf κf' κg)) +
    (driftNu α γ η₁ η₂ εf κf' κg * (1 + L / (2 * driftZeta η₁ η₂ εf κf' κg)) *
      driftZeta η₁ η₂ εf κf' κg) /
      ((1 - driftNu α γ η₁ η₂ εf κf' κg) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 + 1
  have hζ_pos : 0 < driftZeta η₁ η₂ εf κf' κg := driftZeta_pos hη₂ hκg
  obtain ⟨hν0, hν1, -, -, -⟩ := driftNu_bounds (κf' := κf') hα hγ hη₂ hκg hεf_lt
  have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr (zero_lt_one.trans hγ)
  have hγ_inv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hγ_inv_sq_lt : γ⁻¹ ^ 2 < 1 := pow_lt_one₀ hγ_inv_pos.le hγ_inv_lt (by norm_num)
  have hCL_pos : 0 < 1 + L / (2 * driftZeta η₁ η₂ εf κf' κg) :=
    add_pos zero_lt_one (div_pos hL (mul_pos two_pos hζ_pos))
  have hMp_pos : 0 < Mp := by
    have hdiv : 0 ≤ (driftNu α γ η₁ η₂ εf κf' κg *
        (1 + L / (2 * driftZeta η₁ η₂ εf κf' κg)) * driftZeta η₁ η₂ εf κf' κg) /
        ((1 - driftNu α γ η₁ η₂ εf κf' κg) * (1 - γ⁻¹ ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg hν0.le hCL_pos.le) hζ_pos.le)
        (mul_nonneg (sub_pos.mpr hν1).le (sub_pos.mpr hγ_inv_sq_lt).le)
    dsimp only [Mp]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCL_pos.le) hdiv) (sq_nonneg γ))
      zero_lt_one
  have hprod_ge : (7 / 8 : ℝ) * (7 / 8) ≤ θ * β :=
    mul_le_mul hθ_78 hβ_78 (by norm_num) (by linarith only [hθ_78])
  refine ⟨by linarith only [hprod_ge], ?_⟩
  have h1θ : 1 - θ ≤ 1 / (2 * Mp) := by linarith only [hθ_mp]
  have h1β : 1 - β ≤ 1 / 8 := by linarith only [hβ_78]
  have hprod : (1 - θ) * (1 - β) ≤ (1 / (2 * Mp)) * (1 / 8) :=
    mul_le_mul h1θ h1β (sub_nonneg.mpr hβ1) (one_div_nonneg.mpr (mul_nonneg zero_le_two hMp_pos.le))
  calc (1 - θ) * (1 - β) * Mp
      ≤ ((1 / (2 * Mp)) * (1 / 8)) * Mp := mul_le_mul_of_nonneg_right hprod hMp_pos.le
    _ = ((1 / 16 : ℝ) / Mp) * Mp := by
        rw [div_mul_div_comm, one_mul, mul_comm (2 * Mp) 8, ← mul_assoc,
          show (8 * 2 : ℝ) = 16 by norm_num, ← div_div]
    _ = 1 / 16 := div_mul_cancel₀ _ hMp_pos.ne'

end DriftConstants

end Papers.arxiv_2409_01413
