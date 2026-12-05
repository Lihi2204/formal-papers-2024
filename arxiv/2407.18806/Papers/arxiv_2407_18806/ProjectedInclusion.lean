module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce, "Exploiting Device Heterogeneity in Grant-Free
Random Access: A Data-Driven Approach", arXiv:2407.18806 (v1), https://arxiv.org/abs/2407.18806v1
(IEEE Transactions on Vehicular Technology, 2024, DOI: 10.1109/TVT.2024.3396825). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_18806/README.md. -/

public import PaperLib.Analysis.ODE.PerturbedInclusion
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import Papers.arxiv_2407_18806.BiasAndWeighting

/-!
# Projected Gradient Differential Inclusion and Lyapunov Analysis for Appendix A

This module constructs the continuous-time projected gradient-ascent differential inclusion
$\dot{\mathbf{A}} \in -H(\mathbf{A})$ on the feasible allocation simplex $\mathcal{H}$ underlying
Appendix A (`\label{app:proof}`, lines 519–553) of Alix Jeannerot, Malcolm Egan, and Jean-Marie
Gorce, *"Exploiting Device Heterogeneity in Grant-Free Random Access: A Data-Driven Approach"*
(`arXiv:2407.18806v1`), and establishes the Lyapunov and finite-horizon approximation tools used
to prove Theorem 1:

1. **Normal Cone & Marchaud Differential Inclusion**: Definition of the normal cone
   `allocNormalCone N K A` to $\mathcal{H}$, proof that its graph is closed and values are convex,
   and construction of the projected gradient-ascent Marchaud map
   `projectedThroughputInclusion P M₀`.
2. **Stationary Set & Strict Lyapunov Function**: Definition of the stationary set
   `stationaryAllocSetDist P` ($\mathcal{S}$) and proof that $-T(\cdot; P)$ is a strict
   differential-inclusion Lyapunov function on $\mathcal{H}$ relative to $\mathcal{S}$
   (`isDiffInclusionLyapunovOn_neg_expectedThroughputDist`) via conservative-field integration and
   normal-cone velocity orthogonality.
3. **Projection Reflection & Perturbed Approximation**: Normal-cone membership and norm bound for
   the Hilbert-projection reflection (`sgaProjReflection_neg_mem_allocNormalCone_and_norm_le`) and
   uniform finite-horizon approximation of nearby perturbed discrete trajectories by exact
   differential-inclusion solutions inside $\mathcal{H}$
   (`exists_stepsize_approx_diffInclusionSolOn_in_allocSimplex`).

## Main declarations

* `Papers.arxiv_2407_18806.allocNormalCone`: Normal cone $N_{\mathcal{H}}(\mathbf{A})$ to the
  feasible allocation simplex $\mathcal{H}$.
* `Papers.arxiv_2407_18806.projectedThroughputInclusion`: Projected gradient-ascent Marchaud
  set-valued map $H(\mathbf{A})$ on $\mathcal{H}$.
* `Papers.arxiv_2407_18806.stationaryAllocSetDist`,
  `Papers.arxiv_2407_18806.stationaryAllocSet`: Compact nonempty set $\mathcal{S}$ of
  first-order stationary allocations.
* `Papers.arxiv_2407_18806.stationaryAllocSetDist_nonempty_and_isClosed`: Nonemptiness and
  closedness of $\mathcal{S}(P)$ for $K > 0$.
* `Papers.arxiv_2407_18806.isDiffInclusionLyapunovOn_neg_expectedThroughputDist`: Strict
  differential-inclusion Lyapunov property of $-T(\cdot; P)$ on $\mathcal{H}$ relative to
  $\mathcal{S}(P)$.

## Source correspondence

* Appendix A, Eq. (20)–(23) and Kushner–Yin projected ODE (`\label{app:proof}`, lines 521–553):
  `Papers.arxiv_2407_18806.allocNormalCone`,
  `Papers.arxiv_2407_18806.projectedThroughputInclusion`,
  `Papers.arxiv_2407_18806.stationaryAllocSetDist`,
  `Papers.arxiv_2407_18806.stationaryAllocSet`,
  `Papers.arxiv_2407_18806.stationaryAllocSetDist_nonempty_and_isClosed`,
  `Papers.arxiv_2407_18806.isDiffInclusionLyapunovOn_neg_expectedThroughputDist`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators Gradient InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_18806

/-- Normal cone $N_{\mathcal{H}}(\mathbf{A}) =
\{\mathbf{v} \in \mathbb{R}^{N \times K} : \forall \mathbf{B} \in \mathcal{H},\;
\langle \mathbf{v}, \mathbf{B} - \mathbf{A} \rangle \le 0\}$ to the feasible allocation simplex
$\mathcal{H}$. -/
def allocNormalCone (N K : ℕ) (A : AllocMatrix N K) : Set (AllocMatrix N K) :=
  {v | ∀ B ∈ allocSimplex N K, ⟪v, B - A⟫_ℝ ≤ 0}

lemma hasClosedGraph_allocNormalCone (N K : ℕ) :
    ODE.HasClosedGraphSetValued (allocNormalCone N K) := by
  have heq : {p : AllocMatrix N K × AllocMatrix N K | p.2 ∈ allocNormalCone N K p.1} =
      ⋂ (B : AllocMatrix N K) (_ : B ∈ allocSimplex N K),
        {p : AllocMatrix N K × AllocMatrix N K | ⟪p.2, B - p.1⟫_ℝ ≤ 0} := by
    ext ⟨A, v⟩
    simp [allocNormalCone]
  rw [ODE.hasClosedGraphSetValued_iff, heq]
  refine isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (by fun_prop) continuous_const

lemma convex_allocNormalCone (N K : ℕ) (A : AllocMatrix N K) :
    Convex ℝ (allocNormalCone N K A) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb _ B hB
  change ⟪a • v₁ + b • v₂, B - A⟫_ℝ ≤ 0
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hv₁ B hB))
    (mul_nonpos_of_nonneg_of_nonpos hb (hv₂ B hB))

/-- Projected gradient-ascent set-valued map
$H(\mathbf{A}) = \{-\nabla_{\mathbf{A}} T(\mathbf{A}; P) + \mathbf{v} \mid
\mathbf{v} \in N_{\mathcal{H}}(\mathbf{A}) \cap \overline{B}(0, M_0)\}$
associated with the Kushner–Yin projected ODE $\dot{\mathbf{A}} \in -H(\mathbf{A})$. -/
noncomputable def projectedThroughputInclusion {N K : ℕ} (P : ActivityProfile N → ℝ)
    (M₀ : ℝ) (A : AllocMatrix N K) : Set (AllocMatrix N K) :=
  {w | ∃ v ∈ allocNormalCone N K A ∩ Metric.closedBall 0 M₀,
    w = -expectedGradientDist P A + v}

lemma isMarchaudMap_projectedThroughputInclusion {N K : ℕ}
    (P : ActivityProfile N → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ODE.IsMarchaudMap (projectedThroughputInclusion (K := K) P M₀) := by
  have hnorm : ODE.IsMarchaudMap
      (fun A : AllocMatrix N K ↦ allocNormalCone N K A ∩ Metric.closedBall 0 M₀) :=
    ODE.isMarchaudMap_inter_closedBall_of_hasClosedGraph
      (convex_allocNormalCone N K) (hasClosedGraph_allocNormalCone N K) continuous_const
      (fun A ↦ ⟨0, ⟨fun B _ ↦ by simp, by simp [hM₀]⟩⟩)
  have hadd := hnorm.add_continuous (f := fun A : AllocMatrix N K ↦ -expectedGradientDist P A)
    (continuous_expectedGradientDist P).neg
  convert hadd using 1
  ext A w
  simp only [projectedThroughputInclusion, Set.mem_ofPred_eq, Set.mem_image]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
    constructor <;> rintro rfl <;> abel

/-- Set $\mathcal{S}(P) = \{\mathbf{A} \in \mathcal{H} : \text{IsStationaryAllocDist } P\;
\mathbf{A}\}$ of first-order stationary points of `\eqref{eq:opt_prob}` under activity
distribution $P$. -/
def stationaryAllocSetDist {N K : ℕ} (P : ActivityProfile N → ℝ) : Set (AllocMatrix N K) :=
  {A ∈ allocSimplex N K | IsStationaryAllocDist P A}

@[simp]
lemma mem_stationaryAllocSetDist_iff {N K : ℕ} {P : ActivityProfile N → ℝ} {A : AllocMatrix N K} :
    A ∈ stationaryAllocSetDist P ↔ A ∈ allocSimplex N K ∧ IsStationaryAllocDist P A :=
  Iff.rfl

/-- Set $\mathcal{S}(\mathbf{p})$ of first-order stationary points of `\eqref{eq:opt_prob}` under
independent Bernoulli device activity $\mathbf{X} \sim \mathrm{Bernoulli}(\mathbf{p})$. -/
def stationaryAllocSet {N K : ℕ} (p : Fin N → ℝ) : Set (AllocMatrix N K) :=
  stationaryAllocSetDist (bernoulliJointDist p)

/-- For $K > 0$, the stationary set `stationaryAllocSetDist P` is nonempty and closed. -/
theorem stationaryAllocSetDist_nonempty_and_isClosed {N K : ℕ} (hK : 0 < K)
    (P : ActivityProfile N → ℝ) :
    (stationaryAllocSetDist (K := K) P).Nonempty ∧
      IsClosed (stationaryAllocSetDist (K := K) P) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A_star, hstat⟩ := exists_isStationaryAllocDist (N := N) hK P
    exact ⟨A_star, hstat.1, hstat⟩
  · have heq : stationaryAllocSetDist (K := K) P =
        allocSimplex N K ∩
          {A : AllocMatrix N K | expectedGradientDist P A ∈ allocNormalCone N K A} := by
      ext A
      simp [stationaryAllocSetDist, isStationaryAllocDist_iff_variational, allocNormalCone]
    rw [heq]
    refine (isClosed_allocSimplex N K).inter ?_
    exact (hasClosedGraph_allocNormalCone N K).preimage
      (continuous_id.prodMk (continuous_expectedGradientDist P))

/-- The negated expected throughput $\Psi(\mathbf{A}) = -T(\mathbf{A}; P)$ is a strict
differential-inclusion Lyapunov function on $\mathcal{H}$ relative to `stationaryAllocSetDist P`
for the projected gradient inclusion `projectedThroughputInclusion P M₀`. -/
theorem isDiffInclusionLyapunovOn_neg_expectedThroughputDist {N K : ℕ}
    (P : ActivityProfile N → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ODE.IsDiffInclusionLyapunovOn (projectedThroughputInclusion (K := K) P M₀)
      (allocSimplex N K) (stationaryAllocSetDist (K := K) P)
      (fun A ↦ -expectedThroughputDist P A) := by
  let H := projectedThroughputInclusion (K := K) P M₀
  let X := allocSimplex N K
  let A_set := stationaryAllocSetDist (K := K) P
  let Ψ : AllocMatrix N K → ℝ := fun A ↦ -expectedThroughputDist P A
  have hH : ODE.IsMarchaudMap H := isMarchaudMap_projectedThroughputInclusion P hM₀
  have hA_closed : IsClosed A_set := by
    have heq : A_set = allocSimplex N K ∩
        {A : AllocMatrix N K | expectedGradientDist P A ∈ allocNormalCone N K A} := by
      ext A
      simp [A_set, stationaryAllocSetDist, isStationaryAllocDist_iff_variational, allocNormalCone]
    rw [heq]
    exact (isClosed_allocSimplex N K).inter
      ((hasClosedGraph_allocNormalCone N K).preimage
        (continuous_id.prodMk (continuous_expectedGradientDist P)))
  have hΨ_cont : ContinuousOn Ψ X := (continuous_expectedThroughputDist P).neg.continuousOn
  have hcons : ODE.IsConservativeField (expectedThroughputDist (K := K) P)
      (fun A ↦ {expectedGradientDist P A}) :=
    ODE.isConservativeField_of_hasGradientAt (hasGradientAt_expectedThroughputDist P)
      (continuous_expectedGradientDist P)
  obtain ⟨M_H, _, hM_H⟩ :=
    hH.isLocallyBounded.exists_bound_on_isCompact (isCompact_allocSimplex N K)
  have hdiss : ∀ (T : ℝ) (hT : 0 < T) (γ : ℝ → AllocMatrix N K),
      ODE.IsDiffInclusionSolOn H T γ → (∀ t ∈ Set.Icc 0 T, γ t ∈ X) →
      ∃ v : ℝ → AllocMatrix N K, IntervalIntegrable v volume 0 T ∧
        (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), -v t ∈ H (γ t)) ∧
        IntervalIntegrable (fun t ↦ ⟪expectedGradientDist P (γ t), v t⟫_ℝ) volume 0 T ∧
        (∀ t ∈ Set.Icc 0 T,
          expectedThroughputDist P (γ t) =
            expectedThroughputDist P (γ 0) +
              ∫ s in (0 : ℝ)..t, ⟪expectedGradientDist P (γ s), v s⟫_ℝ) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          ⟪expectedGradientDist P (γ t), v t⟫_ℝ = ‖v t‖ ^ 2) := by
    intro T hT γ hγ hγX
    obtain ⟨v, hv_int, hrep, hae⟩ := hγ
    have hM_v : ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M := by
      refine ⟨M_H, ?_⟩
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rw [← norm_neg]
      exact hM_H (γ t) (hγX t htmem) (-v t) ht
    obtain ⟨hint_g, hrep_g⟩ := hcons.integral_eq_sub hT hM_v hv_int hrep
      (Eventually.of_forall fun _ ↦ Set.mem_singleton _)
    let γ_ext : ℝ → AllocMatrix N K := fun s ↦ γ (max 0 (min T s))
    have hγ_ext_X : ∀ s ∈ Set.Ici (0 : ℝ), γ_ext s ∈ X := fun s _ ↦
      hγX _ ⟨le_max_left 0 _, max_le hT.le (min_le_left T s)⟩
    have hae_pos : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ∈ Set.Ioo 0 T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      have hT_ne : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [h0, hT_ne] with t ht0 htT htmem
      exact ⟨lt_of_le_of_ne htmem.1 ht0.symm, lt_of_le_of_ne htmem.2 htT⟩
    have hae_deriv := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hrep
    refine ⟨v, hv_int, hrep, hae, hint_g, hrep_g, ?_⟩
    filter_upwards [hae, hae_deriv, hae_pos] with t ht hdt htIoo
    obtain ⟨n, hn, hvn⟩ := ht
    have hdt_ext : HasDerivAt γ_ext (v t) t := by
      refine hdt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
      dsimp only [γ_ext]
      rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
    have horth : ⟪n, v t⟫_ℝ = 0 := by
      refine ODE.inner_eq_zero_of_mem_normalCone_of_hasDerivAt htIoo.1 hγ_ext_X hdt_ext ?_
      intro B hB
      have heq_t : γ_ext t = γ t := by
        dsimp only [γ_ext]
        rw [min_eq_right htIoo.2.le, max_eq_right htIoo.1.le]
      rw [heq_t]
      exact hn.1 B hB
    have hgrad_eq : expectedGradientDist P (γ t) = v t + n := by
      have h1 : v t = expectedGradientDist P (γ t) - n := by
        have := congrArg Neg.neg hvn
        simpa [sub_eq_add_neg, add_comm] using this
      rw [h1]
      abel
    rw [hgrad_eq, inner_add_left, horth, add_zero, real_inner_self_eq_norm_sq]
  refine ⟨hA_closed, hΨ_cont, fun T hT γ hγ hγX h0 ↦ ?_, fun T hT γ hγ hγX _ ↦ ?_⟩
  · obtain ⟨v, hv_int, hrep, hae_H, hint_g, hrep_g, hae_norm⟩ := hdiss T hT γ hγ hγX
    have hnonneg_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        0 ≤ ⟪expectedGradientDist P (γ t), v t⟫_ℝ := by
      filter_upwards [hae_norm] with t ht
      rw [ht]
      positivity
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ⟪expectedGradientDist P (γ s), v s⟫_ℝ :=
      intervalIntegral.integral_nonneg_of_ae_restrict hT.le hnonneg_ae
    by_contra hnot_lt
    push Not at hnot_lt
    change -expectedThroughputDist P (γ 0) ≤ -expectedThroughputDist P (γ T) at hnot_lt
    have hT_eq := hrep_g T ⟨hT.le, le_rfl⟩
    have hint_zero : ∫ s in (0 : ℝ)..T, ⟪expectedGradientDist P (γ s), v s⟫_ℝ = 0 := by linarith
    have hint_set_zero : ∫ s in Set.Ioc 0 T, ⟪expectedGradientDist P (γ s), v s⟫_ℝ = 0 := by
      rwa [intervalIntegral.integral_of_le hT.le] at hint_zero
    have hae_zero_Ioc :
        ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ⟪expectedGradientDist P (γ t), v t⟫_ℝ = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hint_g.1).mp hint_set_zero
      exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hnonneg_ae
    have hae_v_zero : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae_norm ⊢
      rw [ae_restrict_iff' measurableSet_Ioc] at hae_zero_Ioc
      have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hae_norm, hae_zero_Ioc, hne0] with t hnorm hzero ht0 htmem
      have htIoc : t ∈ Set.Ioc 0 T := ⟨lt_of_le_of_ne htmem.1 ht0.symm, htmem.2⟩
      have hsq : ‖v t‖ ^ 2 = 0 := by
        rw [← hnorm htmem]
        exact hzero htIoc
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hγ_const : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 := by
      intro t ht
      rw [hrep t ht]
      have hint_v : ∫ s in (0 : ℝ)..t, v s = 0 := by
        have hae_s : ∀ᵐ s : ℝ, s ∈ Set.uIoc 0 t → v s = 0 := by
          rw [ae_restrict_iff' measurableSet_Icc] at hae_v_zero
          rw [Set.uIoc_of_le ht.1]
          filter_upwards [hae_v_zero] with s hs hsmem
          exact hs ⟨hsmem.1.le, hsmem.2.trans ht.2⟩
        rw [intervalIntegral.integral_congr_ae hae_s, intervalIntegral.integral_zero]
      rw [hint_v, add_zero]
    have hpos_vol : volume.restrict (Set.Icc (0 : ℝ) T) ≠ 0 := by
      intro hvol0
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Icc 0 T)) hvol0
      rw [Measure.restrict_apply_self, Real.volume_Icc, sub_zero, FunLike.coe_zero,
        Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
      linarith
    have : (ae (volume.restrict (Set.Icc (0 : ℝ) T))).NeBot := by
      rwa [neBot_iff, ne_eq, ae_eq_bot]
    obtain ⟨s₀, hs₀_H, hs₀_v, hs₀_mem⟩ :=
      (hae_H.and (hae_v_zero.and (ae_restrict_mem measurableSet_Icc))).exists
    rw [hs₀_v, neg_zero, hγ_const s₀ hs₀_mem] at hs₀_H
    obtain ⟨n₀, hn₀, hzero_eq⟩ := hs₀_H
    have hgrad_mem : expectedGradientDist P (γ 0) ∈ allocNormalCone N K (γ 0) := by
      have heq_n : expectedGradientDist P (γ 0) = n₀ := by
        have := congrArg (fun w ↦ w + expectedGradientDist P (γ 0)) hzero_eq
        simpa [sub_eq_add_neg, add_assoc, add_left_comm] using this
      rw [heq_n]
      exact hn₀.1
    exact h0 ⟨hγX 0 ⟨le_rfl, hT.le⟩,
      (isStationaryAllocDist_iff_variational P (γ 0)).mpr ⟨hγX 0 ⟨le_rfl, hT.le⟩, hgrad_mem⟩⟩
  · obtain ⟨v, _, _, _, _, hrep_g, hae_norm⟩ := hdiss T hT γ hγ hγX
    have hnonneg_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        0 ≤ ⟪expectedGradientDist P (γ t), v t⟫_ℝ := by
      filter_upwards [hae_norm] with t ht
      rw [ht]
      positivity
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ⟪expectedGradientDist P (γ s), v s⟫_ℝ :=
      intervalIntegral.integral_nonneg_of_ae_restrict hT.le hnonneg_ae
    have hT_eq := hrep_g T ⟨hT.le, le_rfl⟩
    dsimp only [Ψ]
    linarith

lemma sgaProjReflection_neg_mem_allocNormalCone_and_norm_le {N K : ℕ} (hK : 0 < K)
    {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K) {γ : ℝ} (hγ : 0 < γ)
    (w : AllocMatrix N K) :
    -sgaProjReflection hK A γ w ∈
        allocNormalCone N K
          (GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
            (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) (A + γ • w)) ∧
      ‖-sgaProjReflection hK A γ w‖ ≤ 2 * ‖w‖ := by
  let p := GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
    (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) (A + γ • w)
  have hneg_eq : -sgaProjReflection hK A γ w = γ⁻¹ • ((A + γ • w) - p) := by
    rw [sgaProjReflection_of_ne_zero hK A hγ.ne' w]
    calc
      -(γ⁻¹ • (p - A) - w) = γ⁻¹ • (γ • w) - γ⁻¹ • (p - A) := by
        rw [inv_smul_smul₀ hγ.ne']; abel
      _ = γ⁻¹ • ((A + γ • w) - p) := by
        rw [← smul_sub]
        congr 1
        abel
  refine ⟨fun B hB ↦ ?_, ?_⟩
  · rw [hneg_eq, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hγ.le)
      (GameTheory.inner_hilbertProjection_le_zero (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) (A + γ • w) hB)
  · have hpA : ‖p - A‖ ≤ γ * ‖w‖ := by
      have hlip := (GameTheory.lipschitzWith_one_hilbertProjection (allocSimplex N K)
        (allocSimplex_nonempty hK) (isClosed_allocSimplex N K).isComplete
        (convex_allocSimplex N K)).dist_le_mul (A + γ • w) A
      rw [GameTheory.hilbertProjection_eq_self (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) hA,
        NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hγ.le] at hlip
      exact hlip
    rw [hneg_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    have hdiff : ‖(A + γ • w) - p‖ ≤ 2 * (γ * ‖w‖) := by
      calc
        ‖(A + γ • w) - p‖ = ‖γ • w - (p - A)‖ := by congr 1; abel
        _ ≤ ‖γ • w‖ + ‖p - A‖ := norm_sub_le _ _
        _ ≤ γ * ‖w‖ + γ * ‖w‖ := by
            rw [norm_smul, Real.norm_of_nonneg hγ.le]
            exact add_le_add_right hpA _
        _ = 2 * (γ * ‖w‖) := by ring
    calc
      γ⁻¹ * ‖(A + γ • w) - p‖ ≤ γ⁻¹ * (2 * (γ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hγ.le)
      _ = 2 * ‖w‖ := by field_simp [hγ.ne']

lemma mem_cthickening_one_of_infDist_le {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hSne : S.Nonempty) {x : E} {r : ℝ} (hr : r ≤ 1) (hinf : Metric.infDist x S ≤ r) :
    x ∈ Metric.cthickening 1 S := by
  rw [Metric.mem_cthickening_iff]
  have hlt_top : Metric.infEDist x S ≠ ⊤ :=
    hSne.elim fun s hs ↦ ne_top_of_le_ne_top (edist_ne_top x s) (Metric.infEDist_le_edist_of_mem hs)
  rw [← ENNReal.ofReal_toReal hlt_top]
  exact ENNReal.ofReal_le_ofReal (hinf.trans hr)

lemma exists_stepsize_approx_diffInclusionSolOn_in_allocSimplex {N K : ℕ} (hK : 0 < K)
    (P : ActivityProfile N → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ ε_ub > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ r_close > (0 : ℝ),
      ∀ (z d : ℕ → AllocMatrix N K) (step : ℕ → ℝ),
        (∀ k, 0 < step k) → ¬ Summable step → (∀ k, step k ≤ ε_ub) →
        (∀ k, z (k + 1) = z k - step k • d k) →
        (∀ k, Metric.infDist (z k) (allocSimplex N K) ≤ r_close) →
        (∀ k, d k ∈ ODE.setValuedEnlargement (projectedThroughputInclusion (K := K) P M₀) δ (z k)) →
        ∃ γ : ℝ → AllocMatrix N K,
          ODE.IsDiffInclusionSolOn (projectedThroughputInclusion (K := K) P M₀) T γ ∧
          (∀ t ∈ Set.Icc 0 T, γ t ∈ allocSimplex N K) ∧
          ∀ t ∈ Set.Icc 0 T, dist (ProbabilityTheory.interpolatedPath step z t) (γ t) < η := by
  by_contra h
  push Not at h
  let r_n : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n, 0 < r_n n := fun n ↦ by dsimp [r_n]; positivity
  have hr_le_one : ∀ n, r_n n ≤ 1 := fun n ↦ by
    dsimp [r_n]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hr_zero : Tendsto r_n atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose zs ds steps hpos hdiv hle hstep hclose hpert hbad using
    fun n : ℕ ↦ h (r_n n) (hr_pos n) (r_n n) (hr_pos n) (r_n n) (hr_pos n)
  let H := projectedThroughputInclusion (K := K) P M₀
  let K_thick := Metric.cthickening 1 (allocSimplex N K)
  have hH : ODE.IsMarchaudMap H := isMarchaudMap_projectedThroughputInclusion P hM₀
  have hK_thick : IsCompact K_thick := (isCompact_allocSimplex N K).cthickening
  obtain ⟨φ, γ_lim, hφ_mono, hlim_sol, _, hlim_unif⟩ :=
    ODE.exists_subseq_tendstoUniformlyOn_isDiffInclusionSol_of_perturbed hH hK_thick
      hpos hdiv hle hr_zero hr_zero hstep
      (fun n k ↦ mem_cthickening_one_of_infDist_le (allocSimplex_nonempty hK) (hr_le_one n)
        (hclose n k))
      hpert
  obtain ⟨ρ₀, hρ₀, M_H, _, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK_thick
  have hδ_ev : ∀ᶠ m in atTop, r_n (φ m) ≤ ρ₀ := by
    have hcomp := hr_zero.comp hφ_mono.tendsto_atTop
    exact hcomp.eventually (ge_mem_nhds hρ₀)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hδ_ev
  have hd_bdd : ∀ m ≥ N₁, ∀ k, ‖ds (φ m) k‖ ≤ M_H + ρ₀ := fun m hm k ↦ by
    obtain ⟨y, hy, w, hw, hdw⟩ := hpert (φ m) k
    have hwM : ‖w‖ ≤ M_H := hM_nhds (zs (φ m) k)
      (mem_cthickening_one_of_infDist_le (allocSimplex_nonempty hK) (hr_le_one (φ m))
        (hclose (φ m) k))
      y (hy.trans (hN₁ m hm)) w hw
    have hd_sub : ‖ds (φ m) k - w‖ ≤ ρ₀ := by
      rw [← dist_eq_norm]; exact hdw.trans (hN₁ m hm)
    linarith [norm_sub_norm_le (ds (φ m) k) w]
  have hlim_in : ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ allocSimplex N K := by
    intro t ht
    let idx : ℕ → ℕ := fun m ↦ ProbabilityTheory.stepClockIndex (steps (φ m)) t
    have hcell_close :
        Tendsto (fun m ↦ dist (ProbabilityTheory.interpolatedPath (steps (φ m)) (zs (φ m)) t)
          (zs (φ m) (idx m))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        (by simpa only [mul_zero] using
          (hr_zero.comp hφ_mono.tendsto_atTop).const_mul (M_H + ρ₀))
      refine eventually_atTop.mpr ⟨N₁, fun m hm ↦ ?_⟩
      have hcell : t ∈ Set.Icc (ProbabilityTheory.stepClock (steps (φ m)) (idx m))
          (ProbabilityTheory.stepClock (steps (φ m)) (idx m + 1)) := by
        rcases eq_or_lt_of_le ht.1 with rfl | hpos_t
        · simp [idx, ProbabilityTheory.stepClock_succ, (hpos (φ m) 0).le]
        · exact ⟨(ProbabilityTheory.stepClockIndex_spec (hpos (φ m)) (hdiv (φ m)) hpos_t).1,
            (ProbabilityTheory.stepClockIndex_spec (hpos (φ m)) (hdiv (φ m)) hpos_t).2.le⟩
      rw [dist_eq_norm]
      calc
        ‖ProbabilityTheory.interpolatedPath (steps (φ m)) (zs (φ m)) t - zs (φ m) (idx m)‖
          ≤ ‖zs (φ m) (idx m + 1) - zs (φ m) (idx m)‖ :=
            ProbabilityTheory.norm_interpolatedPath_sub_le (hpos (φ m)) (zs (φ m)) hcell
        _ = steps (φ m) (idx m) * ‖ds (φ m) (idx m)‖ := by
            rw [hstep (φ m) (idx m), sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (hpos (φ m) _).le]
        _ ≤ r_n (φ m) * (M_H + ρ₀) :=
            mul_le_mul (hle (φ m) (idx m)) (hd_bdd m hm (idx m)) (norm_nonneg _)
              (hr_pos (φ m)).le
        _ = (M_H + ρ₀) * r_n (φ m) := mul_comm _ _
    have hzs_lim : Tendsto (fun m ↦ zs (φ m) (idx m)) atTop (𝓝 (γ_lim t)) := by
      have hpath := (hlim_unif T hT.le).tendsto_at ht
      rw [Metric.tendsto_atTop] at hpath hcell_close ⊢
      intro ε hε
      obtain ⟨M₁, hM₁⟩ := hpath (ε / 2) (half_pos hε)
      obtain ⟨M₂, hM₂⟩ := hcell_close (ε / 2) (half_pos hε)
      refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
      have h2 := hM₂ m ((le_max_right _ _).trans hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
      linarith [dist_triangle (zs (φ m) (idx m))
        (ProbabilityTheory.interpolatedPath (steps (φ m)) (zs (φ m)) t) (γ_lim t),
        dist_comm (zs (φ m) (idx m))
          (ProbabilityTheory.interpolatedPath (steps (φ m)) (zs (φ m)) t),
        hM₁ m ((le_max_left _ _).trans hm)]
    have hinf_zero : Metric.infDist (γ_lim t) (allocSimplex N K) = 0 :=
      le_antisymm
        (le_of_tendsto_of_tendsto
          ((Metric.continuous_infDist_pt (allocSimplex N K)).continuousAt.tendsto.comp hzs_lim)
          (hr_zero.comp hφ_mono.tendsto_atTop)
          (Eventually.of_forall fun m ↦ hclose (φ m) (idx m)))
        Metric.infDist_nonneg
    exact ((isClosed_allocSimplex N K).mem_iff_infDist_zero
      (allocSimplex_nonempty hK)).mpr hinf_zero
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hlim_unif T hT.le) η hη)
  obtain ⟨t, ht, hge⟩ := hbad (φ N₂) γ_lim (hlim_sol.2 T hT) hlim_in
  have hlt := hN₂ N₂ le_rfl t ht
  rw [dist_comm] at hlt
  linarith

end Papers.arxiv_2407_18806
