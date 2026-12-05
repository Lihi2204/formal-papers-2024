module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerstin Schneider, Helene Krieg,
   Dimitri Nowak, and Karl-Heinz Küfer, "An Adaptive Three-Stage Algorithm For Solving
   Adjustable Min-Max-Regret Problems", arXiv:2411.19174 (v1),
   https://arxiv.org/abs/2411.19174.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19174.LowerLevel
public import PaperLib.Analysis.Approximation.Korovkin

/-!
# Global Convergence and Finite Termination of the Adaptive Three-Stage Algorithm

Formalization of the discretization refinement, uniform modulus-of-continuity regret-gap bounds,
global convergence, finite `ε`-termination, and primal/dual objective bounds in Section 3.1 of
Kerstin Schneider, Helene Krieg, Dimitri Nowak, and Karl-Heinz Küfer, *An Adaptive Three-Stage
Algorithm For Solving Adjustable Min-Max-Regret Problems* (`arXiv:2411.19174v1`).

## Mathematical content

- **Refinement of adaptive discretizations
  (Lemma 3.5 / `\label{lemma:discretization_gets_finer}`)**:
  For any sequence `{uSeq k}` in a compact set `U ⊆ EuclideanSpace ℝ (Fin n_u)` and monotone
  augmentations `Udot (k + 1) = Udot k ∪ {uSeq k}`, for every `δ > 0` and every starting index
  `k₀` there exists `k ≥ k₀` such that some `u ∈ Udot k` satisfies `dist (uSeq k) u < δ` (indeed
  eventually for all `k`), and `Metric.infDist (uSeq k) (Udot k) → 0`.
- **Uniform modulus of continuity & regret-gap bounds
  (Lemma 3.6 / `\label{lemma:distance_bounds_regret}`)**:
  Right-limit vanishing `Metric.modulusOfContinuityOn g P.U δ → 0` as `δ → 0⁺` for
  `g = P.objectiveInPi π`, `g = P.optimalValue`, and `g = P.regret π`, together with the regret-gap
  estimates
  `0 ≤ P.regret π uStar - P.discretizedOptimalRegret Udot ≤
    modulusOfContinuityOn (P.objectiveInPi π) P.U δ + modulusOfContinuityOn P.optimalValue P.U δ`
  and `≤ modulusOfContinuityOn (P.regret π) P.U δ`, as well as the eventual Stage-3 trace bound
  `eventually_stage3_regret_gap_le_modulusOfContinuity_of_convex`.
- **Global convergence and finite `ε`-termination
  (Theorem 3.7 / `\label{thm:convergence_3_stage_algo}`)**:
  Under compactness and convexity of `X`, continuity of `f`, compactness of `XPi` (including the
  canonical bounded-adjustment set `P.XPi = P.canonicalXPi N`), and nonemptiness of `F(u)` on `U`,
  every Stage-1 iterate sequence `{πSeq k}` generated along an adaptive three-stage trace admits a
  topological accumulation point `πHat ∈ P.XPi` (`MapClusterPt πHat atTop πSeq`), every
  topological accumulation point is a global optimal solution `P.IsGlobalOptimal πHat`, and for
  every `ε > 0` the trace enters Stage 3 and satisfies the `ε`-termination criterion in finitely
  many iterations with `|P.globalOptimalRegret - P.discretizedOptimalRegret (Udot k)| < ε`.
- **Monotone Stage-1 lower bounds and best Stage-3 upper bound (Section 3.1, Remark 1)**:
  Monotonicity `k₁ ≤ k₂ → r^{k₁} ≤ r^{k₂}` of the Stage-1 discretized optimal regret values and
  the two-sided bound
  `P.discretizedOptimalRegret (Udot k) ≤ P.globalOptimalRegret ≤
    min_{l ∈ S} P.regret (πSeq l) (uSeq l)`
  across any nonempty finite set `S` of Stage-3 iterations.

## Main declarations

- `Papers.arxiv_2411_19174.discretization_gets_finer`
- `Papers.arxiv_2411_19174.eventually_exists_mem_dist_lt`
- `Papers.arxiv_2411_19174.discretization_dist_tendsto_zero`
- `AdjustableMinMaxRegretProblem.tendsto_modulusOfContinuityOn_objectiveInPi`
- `AdjustableMinMaxRegretProblem.tendsto_modulusOfContinuityOn_optimalValue_of_convex`
- `AdjustableMinMaxRegretProblem.tendsto_modulusOfContinuityOn_regret_of_convex`
- `AdjustableMinMaxRegretProblem.regret_gap_le_modulusOfContinuity`
- `AdjustableMinMaxRegretProblem.regret_gap_le_modulusOfContinuity_of_convex`
- `AdjustableMinMaxRegretProblem.eventually_stage3_regret_gap_le_modulusOfContinuity_of_convex`
- `AdjustableMinMaxRegretProblem.exists_clusterPt_of_isThreeStageTrace`
- `AdjustableMinMaxRegretProblem.isFeasible_of_clusterPt`
- `AdjustableMinMaxRegretProblem.tendsto_regret_gap_zero_stage3`
- `AdjustableMinMaxRegretProblem.finite_termination_of_eps_pos`
- `AdjustableMinMaxRegretProblem.finite_termination_of_convex`
- `AdjustableMinMaxRegretProblem.isGlobalOptimal_of_clusterPt`
- `AdjustableMinMaxRegretProblem.convergence_threeStage_of_convex`
- `AdjustableMinMaxRegretProblem.convergence_threeStage_canonicalXPi`
- `AdjustableMinMaxRegretProblem.discretizedOptimalRegret_trace_mono_of_convex`
- `AdjustableMinMaxRegretProblem.discretizedOptimalRegret_le_global_le_min_stage3_of_convex`

## Source correspondence

- `main.tex`:
  - Lemma 3.5: `discretization_gets_finer`,
    `eventually_exists_mem_dist_lt`, `discretization_dist_tendsto_zero`.
  - Lemma 3.6:
    `tendsto_modulusOfContinuityOn_objectiveInPi`,
    `tendsto_modulusOfContinuityOn_optimalValue_of_convex`,
    `tendsto_modulusOfContinuityOn_regret_of_convex`,
    `regret_gap_le_modulusOfContinuity`, `regret_gap_le_modulusOfContinuity_regret`,
    `regret_gap_le_modulusOfContinuity_of_convex`,
    `eventually_stage3_regret_gap_le_modulusOfContinuity_of_convex`.
  - Theorem 3.7:
    `exists_clusterPt_of_isThreeStageTrace`, `isFeasible_of_clusterPt`,
    `tendsto_regret_gap_zero_stage3`, `finite_termination_of_eps_pos`,
    `discretizedOptimalRegret_mono`, `discretizedMaxRegret_trace_mono`,
    `discretizedMaxRegret_le_maxRegret_global`, `maxRegret_global_le_regret_stage3`,
    `abs_global_sub_discretized_lt_eps`, `eventually_satisfiesFeasibilityCriterion`,
    `isGlobalOptimal_of_clusterPt`, `convergence_threeStage_of_convex`,
    `convergence_threeStage_canonicalXPi`, `finite_termination_of_convex`.
  - Section 3.1, Remark 1: `discretizedOptimalRegret_trace_mono_of_convex`,
    `discretizedMaxRegret_le_global_le_min_stage3`,
    `discretizedOptimalRegret_le_global_le_min_stage3_of_convex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19174

open Set Metric Filter
open scoped Matrix Topology BigOperators

/-! ### 1. Discretization Refinement on Compact Sets -/

section DiscretizationFiner

private lemma exists_finset_card_of_frequently_not {Q : ℕ → Prop}
    (hnot : ¬ ∀ᶠ k in atTop, Q k) (n : ℕ) :
    ∃ S : Finset ℕ, S.card = n ∧ ∀ k ∈ S, ¬ Q k := by
  rw [Filter.not_eventually] at hnot
  induction n with
  | zero => exact ⟨∅, rfl, fun _ hm ↦ by simp at hm⟩
  | succ n ih =>
    obtain ⟨S, hScard, hS⟩ := ih
    obtain ⟨k, hk1, hk2⟩ := (Filter.frequently_atTop.mp hnot) (S.sup id + 1)
    have hk_not : k ∉ S := fun hm ↦ by
      have hle := Finset.le_sup (f := id) hm
      change k ≤ S.sup id at hle
      omega
    refine ⟨insert k S, by rw [Finset.card_insert_of_notMem hk_not, hScard], fun m hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hmS
    · exact hk2
    · exact hS m hmS

/-- Strong asymptotic refinement: for every `δ > 0`, **eventually** all indices `k` satisfy
`∃ u ∈ Udot k, dist (uSeq k) u < δ` (because the set of `δ`-separated additions has cardinality
at most the size of a finite `(δ / 2)`-net of `U`). -/
theorem eventually_exists_mem_dist_lt {α : Type*} [PseudoMetricSpace α]
    {U : Set α} (hU_comp : IsCompact U)
    {Udot : ℕ → Set α} {uSeq : ℕ → α} (hstep : ∀ k, Udot (k + 1) = Udot k ∪ {uSeq k})
    (hu_mem : ∀ k, uSeq k ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∃ u ∈ Udot k, dist (uSeq k) u < δ := by
  classical
  have hcov : U ⊆ ⋃ v ∈ U, Metric.ball v (δ / 2) := fun u hu ↦
    Set.mem_biUnion hu (Metric.mem_ball_self (half_pos hδ))
  obtain ⟨_, _, hV_fin, hV_cov⟩ :=
    hU_comp.elim_finite_subcover_image (fun v _ ↦ Metric.isOpen_ball) hcov
  let Vfin : Finset α := hV_fin.toFinset
  have hmono : Monotone Udot := monotone_nat_of_le_succ fun n ↦ by
    rw [hstep n]; exact Set.subset_union_left
  have hmem_of_lt : ∀ {a b : ℕ}, a < b → uSeq a ∈ Udot b := fun {a b} hab ↦ by
    have h1 : uSeq a ∈ Udot (a + 1) := by
      rw [hstep a]; exact Set.mem_union_right _ (Set.mem_singleton _)
    exact hmono (Nat.succ_le_of_lt hab) h1
  have hex_center : ∀ k : ℕ, ∃ v ∈ Vfin, uSeq k ∈ Metric.ball v (δ / 2) := fun k ↦ by
    have hmem := hV_cov (hu_mem k)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨v, hv, hball⟩
    exact ⟨v, hV_fin.mem_toFinset.mpr hv, hball⟩
  choose center hcenter_mem hcenter_ball using hex_center
  let bad (k : ℕ) : Prop := ∀ u ∈ Udot k, δ ≤ dist (uSeq k) u
  have hbound : ∀ S : Finset ℕ, (∀ k ∈ S, bad k) → S.card ≤ Vfin.card := fun S hS ↦ by
    have hinj : Set.InjOn center (S : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      by_contra hne
      have hdist_lt : dist (uSeq k₁) (uSeq k₂) < δ := by
        have h1 : dist (uSeq k₁) (center k₁) < δ / 2 := Metric.mem_ball.mp (hcenter_ball k₁)
        have h2 : dist (center k₂) (uSeq k₂) < δ / 2 := by
          rw [dist_comm]; exact Metric.mem_ball.mp (hcenter_ball k₂)
        calc dist (uSeq k₁) (uSeq k₂)
            ≤ dist (uSeq k₁) (center k₁) + dist (center k₁) (uSeq k₂) := dist_triangle _ _ _
          _ = dist (uSeq k₁) (center k₁) + dist (center k₂) (uSeq k₂) := by rw [heq]
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := add_halves δ
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle := hS k₂ hk₂ (uSeq k₁) (hmem_of_lt hlt)
        rw [dist_comm] at hle
        linarith
      · have hle := hS k₁ hk₁ (uSeq k₂) (hmem_of_lt hgt)
        linarith
    have himg : S.image center ⊆ Vfin := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      exact hcenter_mem k
    calc S.card = (S.image center).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Vfin.card := Finset.card_le_card himg
  by_contra hnot
  obtain ⟨S, hScard, hSbad⟩ := exists_finset_card_of_frequently_not hnot (Vfin.card + 1)
  have := hbound S fun k hk u hu ↦ le_of_not_gt fun hlt ↦ hSbad k hk ⟨u, hu, hlt⟩
  omega

/-- For a compact set `U` in a pseudometric space and a sequence `{uSeq k}` in `U`
with `Udot (k + 1) = Udot k ∪ {uSeq k}`, for every `δ > 0` and every starting index `k₀` there
exists `k ≥ k₀` and `u ∈ Udot k` such that `dist (uSeq k) u < δ`. -/
theorem discretization_gets_finer {α : Type*} [PseudoMetricSpace α]
    {U : Set α} (hU_comp : IsCompact U)
    {Udot : ℕ → Set α}
    {uSeq : ℕ → α} (hstep : ∀ k, Udot (k + 1) = Udot k ∪ {uSeq k})
    (hu_mem : ∀ k, uSeq k ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ u ∈ Udot k, dist (uSeq k) u < δ := by
  intro k₀
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (eventually_exists_mem_dist_lt hU_comp hstep hu_mem hδ)
  exact ⟨max k₀ K, le_max_left k₀ K, hK (max k₀ K) (le_max_right k₀ K)⟩

/-- Convergence to zero of `Metric.infDist (uSeq k) (Udot k)`. -/
theorem discretization_dist_tendsto_zero {α : Type*} [PseudoMetricSpace α]
    {U : Set α} (hU_comp : IsCompact U)
    {Udot : ℕ → Set α} {uSeq : ℕ → α} (hstep : ∀ k, Udot (k + 1) = Udot k ∪ {uSeq k})
    (hu_mem : ∀ k, uSeq k ∈ U) :
    Tendsto (fun k ↦ Metric.infDist (uSeq k) (Udot k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (eventually_exists_mem_dist_lt hU_comp hstep hu_mem hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨u, hu_mem_k, hu_dist⟩ := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem hu_mem_k).trans_lt hu_dist

end DiscretizationFiner

/-! ### 2. Modulus of Continuity and Regret-Gap Bounds -/

namespace AdjustableMinMaxRegretProblem

variable {n_x n_u m : ℕ} (P : AdjustableMinMaxRegretProblem n_x n_u m)

/-- Nonnegativity of `P.regret π u` whenever `π.eval u ∈ P.X` and `P.IsFeasibleAt π u`
(because `π.eval u ∈ P.lowerLevelFeasible u`). -/
theorem regret_nonneg_of_eval_mem {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} (hX_comp : IsCompact P.X)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : π.eval u ∈ P.X) (hfeas : P.IsFeasibleAt π u) :
    0 ≤ P.regret π u := by
  have hmem : π.eval u ∈ P.lowerLevelFeasible u := P.eval_mem_lowerLevelFeasible hmap hfeas
  have hbdd : BddBelow (P.f '' P.lowerLevelFeasible u) :=
    (hX_comp.image_of_continuousOn hf_cont).bddBelow.mono (Set.image_mono fun _ hx ↦ hx.1)
  have hle : P.optimalValue u ≤ P.objectiveInPi π u :=
    csInf_le hbdd ⟨π.eval u, hmem, rfl⟩
  rw [regret_def]
  linarith

/-- Modulus-of-continuity bound for `f^π` and `φ`: for any `π ∈ P.XPi` and any `u ∈ Udot ⊆ P.U`
with `dist uStar u ≤ δ`, where `uStar` solves `P_{Max-Regret}(π, U)`,
`0 ≤ P.regret π uStar - P.discretizedMaxRegret Udot π ≤
  Metric.modulusOfContinuityOn (P.objectiveInPi π) P.U δ +
  Metric.modulusOfContinuityOn P.optimalValue P.U δ`. -/
theorem regret_gap_le_modulusOfContinuity
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hUdot_sub : Udot ⊆ P.U)
    {π : AffineDecisionRule n_x n_u} (hπ_XPi : π ∈ P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π' ∈ P.XPi, ∀ w ∈ P.U, π'.eval w ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    {uStar u : EuclideanSpace ℝ (Fin n_u)}
    (hmax : P.IsMaxRegretSol π uStar) (hu : u ∈ Udot)
    {δ : ℝ} (hdist : dist uStar u ≤ δ) :
    0 ≤ P.regret π uStar - P.discretizedMaxRegret Udot π ∧
      P.regret π uStar - P.discretizedMaxRegret Udot π ≤
        Metric.modulusOfContinuityOn (P.objectiveInPi π) P.U δ +
          Metric.modulusOfContinuityOn P.optimalValue P.U δ := by
  have hu_U : u ∈ P.U := hUdot_sub hu
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  have hreg_cont : ContinuousOn (P.regret π) P.U :=
    P.continuousOn_regret_right hπ_XPi hf_cont hmap hphi_cont
  have hbdd_reg_U : BddAbove (P.regret π '' P.U) :=
    (hU_comp.image_of_continuousOn hreg_cont).bddAbove
  have hbdd_reg_dot : BddAbove (P.regret π '' Udot) :=
    hbdd_reg_U.mono (Set.image_mono hUdot_sub)
  have hnonneg_gap : 0 ≤ P.regret π uStar - P.discretizedMaxRegret Udot π := by
    rw [sub_nonneg, P.discretizedMaxRegret_def]
    exact csSup_le ⟨P.regret π u, u, hu, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hmax.2 (hUdot_sub hw))
  have hfpi_cont : ContinuousOn (P.objectiveInPi π) P.U :=
    (P.continuousOn_objectiveInPi hf_cont hmap).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hw ↦ ⟨hπ_XPi, hw⟩)
  have hbdd_fpi : Bornology.IsBounded (P.objectiveInPi π '' P.U) :=
    (hU_comp.image_of_continuousOn hfpi_cont).isBounded
  have hbdd_phi : Bornology.IsBounded (P.optimalValue '' P.U) :=
    (hU_comp.image_of_continuousOn hphi_cont).isBounded
  have h1 : |P.objectiveInPi π uStar - P.objectiveInPi π u| ≤
      Metric.modulusOfContinuityOn (P.objectiveInPi π) P.U δ := by
    simpa [Real.norm_eq_abs] using
      Metric.norm_sub_le_modulusOfContinuityOn hbdd_fpi hmax.1 hu_U hdist
  have h2 : |P.optimalValue u - P.optimalValue uStar| ≤
      Metric.modulusOfContinuityOn P.optimalValue P.U δ := by
    rw [dist_comm] at hdist
    simpa [Real.norm_eq_abs] using
      Metric.norm_sub_le_modulusOfContinuityOn hbdd_phi hu_U hmax.1 hdist
  have hreg_u_le : P.regret π u ≤ P.discretizedMaxRegret Udot π := by
    rw [P.discretizedMaxRegret_def]
    exact le_csSup hbdd_reg_dot ⟨u, hu, rfl⟩
  have hupper : P.regret π uStar - P.discretizedMaxRegret Udot π ≤
      Metric.modulusOfContinuityOn (P.objectiveInPi π) P.U δ +
        Metric.modulusOfContinuityOn P.optimalValue P.U δ := by
    have hdiff_eq : P.regret π uStar - P.regret π u =
        (P.objectiveInPi π uStar - P.objectiveInPi π u) +
          (P.optimalValue u - P.optimalValue uStar) := by
      simp only [regret_def]
      ring
    have hle1 : P.objectiveInPi π uStar - P.objectiveInPi π u ≤
        Metric.modulusOfContinuityOn (P.objectiveInPi π) P.U δ :=
      (le_abs_self _).trans h1
    have hle2 : P.optimalValue u - P.optimalValue uStar ≤
        Metric.modulusOfContinuityOn P.optimalValue P.U δ :=
      (le_abs_self _).trans h2
    linarith
  exact ⟨hnonneg_gap, hupper⟩

/-- Direct modulus-of-continuity bound for the regret function `P.regret π`:
`P.regret π uStar - P.discretizedMaxRegret Udot π ≤
  Metric.modulusOfContinuityOn (P.regret π) P.U δ`. -/
theorem regret_gap_le_modulusOfContinuity_regret
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hUdot_sub : Udot ⊆ P.U)
    {π : AffineDecisionRule n_x n_u} (hπ_XPi : π ∈ P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π' ∈ P.XPi, ∀ w ∈ P.U, π'.eval w ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    {uStar u : EuclideanSpace ℝ (Fin n_u)}
    (hmax : P.IsMaxRegretSol π uStar) (hu : u ∈ Udot)
    {δ : ℝ} (hdist : dist uStar u ≤ δ) :
    P.regret π uStar - P.discretizedMaxRegret Udot π ≤
      Metric.modulusOfContinuityOn (P.regret π) P.U δ := by
  have hu_U : u ∈ P.U := hUdot_sub hu
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  have hreg_cont : ContinuousOn (P.regret π) P.U :=
    P.continuousOn_regret_right hπ_XPi hf_cont hmap hphi_cont
  have hbdd_reg_U : BddAbove (P.regret π '' P.U) :=
    (hU_comp.image_of_continuousOn hreg_cont).bddAbove
  have hbdd_reg_dot : BddAbove (P.regret π '' Udot) :=
    hbdd_reg_U.mono (Set.image_mono hUdot_sub)
  have hbdd_reg_bd : Bornology.IsBounded (P.regret π '' P.U) :=
    (hU_comp.image_of_continuousOn hreg_cont).isBounded
  have hmod : |P.regret π uStar - P.regret π u| ≤
      Metric.modulusOfContinuityOn (P.regret π) P.U δ := by
    have hnorm := Metric.norm_sub_le_modulusOfContinuityOn hbdd_reg_bd hmax.1 hu_U hdist
    rwa [Real.norm_eq_abs] at hnorm
  have hreg_u_le : P.regret π u ≤ P.discretizedMaxRegret Udot π := by
    rw [P.discretizedMaxRegret_def]
    exact le_csSup hbdd_reg_dot ⟨u, hu, rfl⟩
  have hle : P.regret π uStar - P.regret π u ≤
      Metric.modulusOfContinuityOn (P.regret π) P.U δ := (le_abs_self _).trans hmod
  exact (sub_le_sub_left hreg_u_le _).trans hle

/-- Right-limit vanishing of the uniform modulus of continuity of `P.objectiveInPi π` on `P.U`
as `δ → 0⁺`. -/
theorem tendsto_modulusOfContinuityOn_objectiveInPi
    {π : AffineDecisionRule n_x n_u} (hπ : π ∈ P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π' ∈ P.XPi, ∀ u ∈ P.U, π'.eval u ∈ P.X) :
    Tendsto (Metric.modulusOfContinuityOn (P.objectiveInPi π) P.U) (𝓝[>] 0) (𝓝 0) := by
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  have hfpi_cont : ContinuousOn (P.objectiveInPi π) P.U :=
    (P.continuousOn_objectiveInPi hf_cont hmap).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hw ↦ ⟨hπ, hw⟩)
  exact Metric.tendsto_modulusOfContinuityOn_of_isCompact hU_comp hfpi_cont

/-- Right-limit vanishing of the uniform modulus of continuity of the lower-level optimal value
mapping `P.optimalValue` on `P.U` as `δ → 0⁺` for compact convex `P.X`. -/
theorem tendsto_modulusOfContinuityOn_optimalValue_of_convex
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hf_cont : ContinuousOn P.f P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty) :
    Tendsto (Metric.modulusOfContinuityOn P.optimalValue P.U) (𝓝[>] 0) (𝓝 0) :=
  Metric.tendsto_modulusOfContinuityOn_of_isCompact
    (isCompact_intervalUncertaintySet P.uMin P.uMax)
    (P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne)

/-- Right-limit vanishing of the uniform modulus of continuity of `P.regret π` on `P.U`
as `δ → 0⁺` for compact convex `P.X`. -/
theorem tendsto_modulusOfContinuityOn_regret_of_convex
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    {π : AffineDecisionRule n_x n_u} (hπ : π ∈ P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π' ∈ P.XPi, ∀ u ∈ P.U, π'.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty) :
    Tendsto (Metric.modulusOfContinuityOn (P.regret π) P.U) (𝓝[>] 0) (𝓝 0) :=
  Metric.tendsto_modulusOfContinuityOn_of_isCompact
    (isCompact_intervalUncertaintySet P.uMin P.uMax)
    (P.continuousOn_regret_right hπ hf_cont hmap
      (P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne))

/-- For any optimal solution `π` of `P_{Min-Max-Regret}(Udot)`, the optimal value equals
`P.discretizedMaxRegret Udot π`. -/
lemma discretizedOptimalRegret_eq_of_isDiscretizedOptimal
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} {π : AffineDecisionRule n_x n_u}
    (hopt : P.IsDiscretizedOptimal Udot π) :
    P.discretizedOptimalRegret Udot = P.discretizedMaxRegret Udot π := by
  rw [P.discretizedOptimalRegret_def]
  exact IsLeast.csInf_eq ⟨⟨π, hopt.1, rfl⟩, fun _ ⟨_, hσ, hEq⟩ ↦ hEq ▸ hopt.2 hσ⟩

/-- For compact convex `P.X`, continuous `P.f` on `P.X`, nonempty `P.lowerLevelFeasible` on `P.U`,
any discretized optimal rule `π` on `Udot ⊆ P.U`, any max-regret scenario `uStar` for `π` on
`P.U`, and any `u ∈ Udot` with `dist uStar u ≤ δ`, the difference between `P.regret π uStar` and
`P.discretizedOptimalRegret Udot` is nonnegative and bounded above by the sum of the moduli of
continuity of `P.objectiveInPi π` and `P.optimalValue` on `P.U` at scale `δ`. -/
theorem regret_gap_le_modulusOfContinuity_of_convex
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π' ∈ P.XPi, ∀ w ∈ P.U, π'.eval w ∈ P.X)
    (hF_ne : ∀ w ∈ P.U, (P.lowerLevelFeasible w).Nonempty)
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hUdot_sub : Udot ⊆ P.U)
    {π : AffineDecisionRule n_x n_u} (hπ_opt : P.IsDiscretizedOptimal Udot π)
    {uStar u : EuclideanSpace ℝ (Fin n_u)}
    (hmax : P.IsMaxRegretSol π uStar) (hu : u ∈ Udot)
    {δ : ℝ} (hdist : dist uStar u ≤ δ) :
    0 ≤ P.regret π uStar - P.discretizedOptimalRegret Udot ∧
      P.regret π uStar - P.discretizedOptimalRegret Udot ≤
        Metric.modulusOfContinuityOn (P.objectiveInPi π) P.U δ +
          Metric.modulusOfContinuityOn P.optimalValue P.U δ := by
  rw [P.discretizedOptimalRegret_eq_of_isDiscretizedOptimal hπ_opt]
  exact P.regret_gap_le_modulusOfContinuity hUdot_sub hπ_opt.1.1 hf_cont hmap
    (P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne) hmax hu hdist

/-- Along any adaptive three-stage execution trace on compact convex `P.X` with continuous `P.f`
and nonempty lower-level feasible sets on `P.U`, for every `δ > 0`, eventually all Stage-3
iterations `k` satisfy
`0 ≤ P.regret (πSeq k) (uSeq k) - P.discretizedOptimalRegret (Udot k) ≤
  Metric.modulusOfContinuityOn (P.objectiveInPi (πSeq k)) P.U δ +
  Metric.modulusOfContinuityOn P.optimalValue P.U δ`. -/
theorem eventually_stage3_regret_gap_le_modulusOfContinuity_of_convex
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π' ∈ P.XPi, ∀ w ∈ P.U, π'.eval w ∈ P.X)
    (hF_ne : ∀ w ∈ P.U, (P.lowerLevelFeasible w).Nonempty)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) →
      0 ≤ P.regret (πSeq k) (uSeq k) - P.discretizedOptimalRegret (Udot k) ∧
        P.regret (πSeq k) (uSeq k) - P.discretizedOptimalRegret (Udot k) ≤
          Metric.modulusOfContinuityOn (P.objectiveInPi (πSeq k)) P.U δ +
            Metric.modulusOfContinuityOn P.optimalValue P.U δ := by
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  filter_upwards [eventually_exists_mem_dist_lt hU_comp h.step_discretization h.uSeq_mem_U hδ]
    with k ⟨u, hu_mem, hu_dist⟩ hcrit
  exact P.regret_gap_le_modulusOfContinuity_of_convex hX_comp hX_conv hf_cont hmap hF_ne
    (h.Udot_subset_U k) (h.stage1_opt k) (h.stage3_feasible_branch k hcrit) hu_mem hu_dist.le

/-! ### 3. Global Convergence and Finite Termination -/

/-- Any three-stage trace `{πSeq k}` in a compact set `P.XPi` admits an accumulation point
`πHat ∈ P.XPi` and a convergent subsequence `πSeq ∘ φ → πHat`. -/
theorem exists_clusterPt_of_isThreeStageTrace
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (hXPi_comp : IsCompact P.XPi)
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) :
    ∃ πHat ∈ P.XPi, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (πSeq ∘ φ) atTop (𝓝 πHat) := by
  have hmem : ∀ k, πSeq k ∈ P.XPi := fun k ↦ (h.stage1_opt k).1.1
  exact hXPi_comp.tendsto_subseq hmem

private lemma maxConstraintViolation_clusterPt_nonpos
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {πHat : AffineDecisionRule n_x n_u} {uHat : EuclideanSpace ℝ (Fin n_u)}
    {φ' : ℕ → ℕ} (hφ'_mono : StrictMono φ')
    (hπ_lim : Tendsto (fun l ↦ πSeq (φ' l)) atTop (𝓝 πHat))
    (hu_lim : Tendsto (fun l ↦ uSeq (φ' l)) atTop (𝓝 uHat)) :
    P.maxConstraintViolation πHat uHat ≤ 0 := by
  by_cases hm : 0 < m
  · rw [P.maxConstraintViolation_le_iff hm]
    intro j'
    have hπ_shift_lim : Tendsto (fun l ↦ πSeq (φ' (l + 1))) atTop (𝓝 πHat) :=
      hπ_lim.comp (tendsto_add_atTop_nat 1)
    have hshift_nonpos : ∀ l,
        P.constraintResidual (πSeq (φ' (l + 1))) (uSeq (φ' l)) j' ≤ 0 := by
      intro l
      have hlt : φ' l < φ' (l + 1) := hφ'_mono (Nat.lt_succ_self l)
      have hmem : uSeq (φ' l) ∈ Udot (φ' (l + 1)) := h.uSeq_mem_Udot_of_lt hlt
      exact (P.isFeasibleAt_iff_residual.mp ((h.stage1_opt (φ' (l + 1))).1.2 (uSeq (φ' l)) hmem)) j'
    by_contra hpos
    push Not at hpos
    have hε : 0 < P.constraintResidual πHat uHat j' / 2 := half_pos hpos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (P.continuous_constraintResidual j')
      (πHat, uHat) (P.constraintResidual πHat uHat j' / 2) hε
    obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp hπ_shift_lim δ hδ_pos
    obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp hu_lim δ hδ_pos
    let L := max L₁ L₂
    have h1 : dist (πSeq (φ' (L + 1))) πHat < δ := hL₁ L (le_max_left L₁ L₂)
    have h2 : dist (uSeq (φ' L)) uHat < δ := hL₂ L (le_max_right L₁ L₂)
    have hdist_pair : dist (πSeq (φ' (L + 1)), uSeq (φ' L)) (πHat, uHat) < δ :=
      max_lt h1 h2
    have hval := hδ (πSeq (φ' (L + 1)), uSeq (φ' L)) hdist_pair
    rw [Real.dist_eq, abs_lt] at hval
    have hle0 := hshift_nonpos L
    linarith
  · rw [P.maxConstraintViolation_of_not_pos hm]

/-- Every accumulation point `πHat` of `{πSeq k}` along a three-stage trace in closed `P.XPi`
is globally feasible (`πHat ∈ P.feasibleSet`). -/
theorem isFeasible_of_clusterPt
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (hXPi_closed : IsClosed P.XPi)
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {πHat : AffineDecisionRule n_x n_u} {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ) (hφ_lim : Tendsto (πSeq ∘ φ) atTop (𝓝 πHat)) :
    πHat ∈ P.feasibleSet := by
  refine ⟨hXPi_closed.mem_of_tendsto hφ_lim
      (Eventually.of_forall fun l ↦ (h.stage1_opt (φ l)).1.1), fun u hu ↦ ?_⟩
  rw [P.isFeasibleAt_iff_residual]
  intro j
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  have huSeq_mem : ∀ l, uSeq (φ l) ∈ P.U := fun l ↦ h.uSeq_mem_U (φ l)
  obtain ⟨uHat, _, ψ, hψ_mono, hψ_lim⟩ := hU_comp.tendsto_subseq huSeq_mem
  let φ' : ℕ → ℕ := φ ∘ ψ
  have hφ'_mono : StrictMono φ' := hφ_mono.comp hψ_mono
  have hπ_lim : Tendsto (fun l ↦ πSeq (φ' l)) atTop (𝓝 πHat) :=
    hφ_lim.comp hψ_mono.tendsto_atTop
  have hmax_nonpos : P.maxConstraintViolation πHat uHat ≤ 0 :=
    P.maxConstraintViolation_clusterPt_nonpos h hφ'_mono hπ_lim hψ_lim
  have hstep_le : ∀ l,
      P.constraintResidual (πSeq (φ' l)) u j ≤
        max (P.maxConstraintViolation (πSeq (φ' l)) (uSeq (φ' l))) 0 := by
    intro l
    by_cases hcrit : P.SatisfiesFeasibilityCriterion (πSeq (φ' l)) (uFeas (φ' l))
    · have hfeas := P.forall_isFeasibleAt_of_feasibilityCriterion (h.stage2_maxInfeas (φ' l)) hcrit
      exact ((P.isFeasibleAt_iff_residual.mp (hfeas u hu)) j).trans (le_max_right _ _)
    · have hu_eq : uSeq (φ' l) = uFeas (φ' l) := h.stage2_infeasible_branch (φ' l) hcrit
      rw [hu_eq]
      calc P.constraintResidual (πSeq (φ' l)) u j
          ≤ P.maxConstraintViolation (πSeq (φ' l)) u :=
            P.constraintResidual_le_maxConstraintViolation (πSeq (φ' l)) u j
        _ ≤ P.maxConstraintViolation (πSeq (φ' l)) (uFeas (φ' l)) :=
            (h.stage2_maxInfeas (φ' l)).2 hu
        _ ≤ max (P.maxConstraintViolation (πSeq (φ' l)) (uFeas (φ' l))) 0 :=
            le_max_left _ _
  by_contra hpos
  push Not at hpos
  let η : ℝ := P.constraintResidual πHat u j / 3
  have hη : 0 < η := by positivity
  have hc_lhs : Continuous (fun π : AffineDecisionRule n_x n_u ↦ P.constraintResidual π u j) :=
    (P.continuous_constraintResidual j).comp (continuous_id.prodMk continuous_const)
  have hc_rhs : Continuous (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
      max (P.maxConstraintViolation p.1 p.2) 0) :=
    P.continuous_maxConstraintViolation.max continuous_const
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp hc_lhs πHat η hη
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.mp hc_rhs (πHat, uHat) η hη
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp hπ_lim δ hδ_pos
  obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp hψ_lim δ hδ_pos
  let L := max L₁ L₂
  have h1 : dist (πSeq (φ' L)) πHat < δ := hL₁ L (le_max_left L₁ L₂)
  have h2 : dist (uSeq (φ' L)) uHat < δ := hL₂ L (le_max_right L₁ L₂)
  have hval1 := hδ₁ (πSeq (φ' L)) (h1.trans_le (min_le_left _ _))
  have hval2 := hδ₂ (πSeq (φ' L), uSeq (φ' L))
    (max_lt (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)))
  rw [Real.dist_eq, abs_lt] at hval1 hval2
  have hmax0 : max (P.maxConstraintViolation πHat uHat) 0 = 0 := max_eq_right hmax_nonpos
  rw [hmax0] at hval2
  have hstep := hstep_le L
  dsimp only [η] at hval1 hval2
  linarith

/-- Uniform vanishing of the Stage-3 regret gap: along any three-stage execution trace, for every
`ε > 0` there exists `K` such that every Stage-3 iterate `k ≥ K` satisfies
`0 ≤ P.regret (πSeq k) (uSeq k) - P.discretizedMaxRegret (Udot k) (πSeq k) < ε`. -/
theorem tendsto_regret_gap_zero_stage3
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (hXPi_comp : IsCompact P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K,
      P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) →
        0 ≤ P.regret (πSeq k) (uSeq k) - P.discretizedMaxRegret (Udot k) (πSeq k) ∧
          P.regret (πSeq k) (uSeq k) - P.discretizedMaxRegret (Udot k) (πSeq k) < ε := by
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  have hreg_cont : ContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U) :=
    P.continuousOn_regret hf_cont hmap hphi_cont
  have hunif : UniformContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U) :=
    (hXPi_comp.prod hU_comp).uniformContinuousOn_of_continuous hreg_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (eventually_exists_mem_dist_lt hU_comp h.step_discretization h.uSeq_mem_U hδ_pos)
  refine ⟨K, fun k hk hcrit ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_dist⟩ := hK k hk
  have hmax : P.IsMaxRegretSol (πSeq k) (uSeq k) := h.stage3_feasible_branch k hcrit
  have hπ_XPi : πSeq k ∈ P.XPi := (h.stage1_opt k).1.1
  have hU_sub : Udot k ⊆ P.U := h.Udot_subset_U k
  have hu_U : u ∈ P.U := hU_sub hu_mem
  have hreg_k : ContinuousOn (P.regret (πSeq k)) P.U :=
    P.continuousOn_regret_right hπ_XPi hf_cont hmap hphi_cont
  have hbdd_dot : BddAbove (P.regret (πSeq k) '' Udot k) :=
    ((hU_comp.image_of_continuousOn hreg_k).bddAbove).mono (Set.image_mono hU_sub)
  have hnonneg : 0 ≤ P.regret (πSeq k) (uSeq k) - P.discretizedMaxRegret (Udot k) (πSeq k) := by
    rw [sub_nonneg, P.discretizedMaxRegret_def]
    exact csSup_le ⟨P.regret (πSeq k) u, u, hu_mem, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hmax.2 (hU_sub hw))
  have hprod : dist (πSeq k, uSeq k) (πSeq k, u) < δ := by
    simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hu_dist
  have hdiff := (abs_sub_lt_iff.mp (by
    rw [← Real.dist_eq]
    exact hδ (πSeq k, uSeq k) ⟨hπ_XPi, hmax.1⟩ (πSeq k, u) ⟨hπ_XPi, hu_U⟩ hprod)).1
  have hle_dot : P.regret (πSeq k) u ≤ P.discretizedMaxRegret (Udot k) (πSeq k) := by
    rw [P.discretizedMaxRegret_def]
    exact le_csSup hbdd_dot ⟨u, hu_mem, rfl⟩
  change P.regret (πSeq k) (uSeq k) - P.regret (πSeq k) u < ε at hdiff
  exact ⟨hnonneg, by linarith⟩

/-- Finite termination: for every `ε > 0`, a three-stage execution trace enters Stage 3 and
satisfies the `ε`-termination criterion `r(π^k, u^k) - r^k < ε` after finitely many iterations. -/
theorem finite_termination_of_eps_pos
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (hXPi_comp : IsCompact P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) ∧
      P.SatisfiesEpsTerminationCriterion (Udot k) (πSeq k) (uSeq k) ε := by
  obtain ⟨K, hK⟩ :=
    P.tendsto_regret_gap_zero_stage3 hXPi_comp hf_cont hmap hphi_cont h ε hε
  obtain ⟨k, hk_ge, _, hcrit⟩ := P.exists_stage3_within_three_pow h K
  exact ⟨k, hcrit, (hK k hk_ge hcrit).2⟩

/-- For any global optimal solution `πStar` of `P_{Min-Max-Regret}`,
`P.globalOptimalRegret = P.maxRegret πStar`. -/
lemma globalOptimalRegret_eq_of_isGlobalOptimal
    {πStar : AffineDecisionRule n_x n_u} (hopt : P.IsGlobalOptimal πStar) :
    P.globalOptimalRegret = P.maxRegret πStar := by
  rw [P.globalOptimalRegret_def]
  exact IsLeast.csInf_eq ⟨⟨πStar, hopt.1, rfl⟩, fun _ ⟨_, hσ, hEq⟩ ↦ hEq ▸ hopt.2 hσ⟩

/-- Monotonicity of the discretized optimal regret lower bounds:
if `U₁ ⊆ U₂ ⊆ P.U` with `U₁` nonempty, and `π₁` is optimal on `U₁`, `π₂` on `U₂`, then
`P.discretizedMaxRegret U₁ π₁ ≤ P.discretizedMaxRegret U₂ π₂`. -/
theorem discretizedOptimalRegret_mono
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n_u))}
    (hU₁_ne : U₁.Nonempty) (hU₁₂ : U₁ ⊆ U₂) (hU₂_sub : U₂ ⊆ P.U)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    {π₁ π₂ : AffineDecisionRule n_x n_u}
    (hopt₁ : P.IsDiscretizedOptimal U₁ π₁) (hopt₂ : P.IsDiscretizedOptimal U₂ π₂) :
    P.discretizedMaxRegret U₁ π₁ ≤ P.discretizedMaxRegret U₂ π₂ := by
  have hπ₂_F₁ : π₂ ∈ P.discretizedFeasibleSet U₁ :=
    P.discretizedFeasibleSet_anti hU₁₂ hopt₂.1
  have hle1 : P.discretizedMaxRegret U₁ π₁ ≤ P.discretizedMaxRegret U₁ π₂ :=
    hopt₁.2 hπ₂_F₁
  have hreg_cont : ContinuousOn (P.regret π₂) P.U :=
    P.continuousOn_regret_right hopt₂.1.1 hf_cont hmap hphi_cont
  have hbdd_U : BddAbove (P.regret π₂ '' P.U) :=
    ((isCompact_intervalUncertaintySet P.uMin P.uMax).image_of_continuousOn hreg_cont).bddAbove
  have hbdd₂ : BddAbove (P.regret π₂ '' U₂) := hbdd_U.mono (Set.image_mono hU₂_sub)
  have hle2 : P.discretizedMaxRegret U₁ π₂ ≤ P.discretizedMaxRegret U₂ π₂ := by
    rw [P.discretizedMaxRegret_def, P.discretizedMaxRegret_def]
    exact csSup_le_csSup hbdd₂ (hU₁_ne.image _) (Set.image_mono hU₁₂)
  exact hle1.trans hle2

/-- Monotonicity along any three-stage trace: `k₁ ≤ k₂ → r^{k₁} ≤ r^{k₂}`. -/
theorem discretizedMaxRegret_trace_mono
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    P.discretizedMaxRegret (Udot k₁) (πSeq k₁) ≤
      P.discretizedMaxRegret (Udot k₂) (πSeq k₂) :=
  P.discretizedOptimalRegret_mono (h.Udot_nonempty k₁) (h.Udot_mono hk)
    (h.Udot_subset_U k₂) hf_cont hmap hphi_cont (h.stage1_opt k₁) (h.stage1_opt k₂)

/-- Monotonicity of the Stage-1 discretized optimal regret along any three-stage execution trace
whenever `P.X` is compact and convex, `P.f` is continuous on `P.X`, `P.XPi` maps `P.U` into
`P.X`, and `P.lowerLevelFeasible u` is nonempty on `P.U`:
`k₁ ≤ k₂ → P.discretizedOptimalRegret (Udot k₁) ≤ P.discretizedOptimalRegret (Udot k₂)`. -/
theorem discretizedOptimalRegret_trace_mono_of_convex
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    P.discretizedOptimalRegret (Udot k₁) ≤ P.discretizedOptimalRegret (Udot k₂) := by
  rw [P.discretizedOptimalRegret_eq_of_isDiscretizedOptimal (h.stage1_opt k₁),
    P.discretizedOptimalRegret_eq_of_isDiscretizedOptimal (h.stage1_opt k₂)]
  exact P.discretizedMaxRegret_trace_mono hf_cont hmap
    (P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne) h hk

/-- Every discretized optimal regret is a lower bound on the global optimal regret:
`r^k ≤ r^*`. -/
theorem discretizedMaxRegret_le_maxRegret_global
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_sub : Udot ⊆ P.U)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    {πk πStar : AffineDecisionRule n_x n_u}
    (hopt_k : P.IsDiscretizedOptimal Udot πk) (hopt_star : P.IsGlobalOptimal πStar) :
    P.discretizedMaxRegret Udot πk ≤ P.maxRegret πStar :=
  P.discretizedOptimalRegret_mono hU_ne hU_sub Subset.rfl hf_cont hmap hphi_cont
    hopt_k hopt_star

private lemma maxRegret_eq_of_isMaxRegretSol {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} (hπ : π ∈ P.XPi) (hmax : P.IsMaxRegretSol π u)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π' ∈ P.XPi, ∀ w ∈ P.U, π'.eval w ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U) :
    P.maxRegret π = P.regret π u := by
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  have hbdd : BddAbove (P.regret π '' P.U) :=
    (hU_comp.image_of_continuousOn
      (P.continuousOn_regret_right hπ hf_cont hmap hphi_cont)).bddAbove
  rw [P.maxRegret_def]
  refine le_antisymm ?_ (le_csSup hbdd ⟨u, hmax.1, rfl⟩)
  refine csSup_le ⟨P.regret π u, u, hmax.1, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hmax.2 hw

/-- Every Stage-3 iterate yields an upper bound on the global optimal regret:
`r^* ≤ R(π^k) = r(π^k, u^k)`. -/
theorem maxRegret_global_le_regret_stage3
    {πStar πk : AffineDecisionRule n_x n_u} {uFeas uk : EuclideanSpace ℝ (Fin n_u)}
    (hopt_star : P.IsGlobalOptimal πStar)
    (hπk_XPi : πk ∈ P.XPi)
    (hmaxFeas : P.IsMaxInfeasibilitySol πk uFeas)
    (hcrit : P.SatisfiesFeasibilityCriterion πk uFeas)
    (hmaxReg : P.IsMaxRegretSol πk uk)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U) :
    P.maxRegret πStar ≤ P.regret πk uk := by
  have hπk_feas : πk ∈ P.feasibleSet :=
    ⟨hπk_XPi, P.forall_isFeasibleAt_of_feasibilityCriterion hmaxFeas hcrit⟩
  exact (hopt_star.2 hπk_feas).trans_eq
    (P.maxRegret_eq_of_isMaxRegretSol hπk_XPi hmaxReg hf_cont hmap hphi_cont)

/-- `ε`-optimality in objective value upon Stage-3 termination:
if `(π^k, u^k)` is in Stage 3 and satisfies the `ε`-termination criterion, then
`|r^* - r^k| = r^* - r^k ≤ r(π^k, u^k) - r^k < ε` and `R(π^k) - r^* < ε`. -/
theorem abs_global_sub_discretized_lt_eps
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_sub : Udot ⊆ P.U)
    {πStar πk : AffineDecisionRule n_x n_u} {uFeas uk : EuclideanSpace ℝ (Fin n_u)}
    (hopt_star : P.IsGlobalOptimal πStar)
    (hopt_k : P.IsDiscretizedOptimal Udot πk)
    (hmaxFeas : P.IsMaxInfeasibilitySol πk uFeas)
    (hcrit : P.SatisfiesFeasibilityCriterion πk uFeas)
    (hmaxReg : P.IsMaxRegretSol πk uk)
    {ε : ℝ} (hterm : P.SatisfiesEpsTerminationCriterion Udot πk uk ε)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U) :
    |P.maxRegret πStar - P.discretizedMaxRegret Udot πk| < ε ∧
      P.maxRegret πk - P.maxRegret πStar < ε := by
  have hlow : P.discretizedMaxRegret Udot πk ≤ P.maxRegret πStar :=
    P.discretizedMaxRegret_le_maxRegret_global hU_ne hU_sub hf_cont hmap hphi_cont
      hopt_k hopt_star
  have hupp : P.maxRegret πStar ≤ P.regret πk uk :=
    P.maxRegret_global_le_regret_stage3 hopt_star hopt_k.1.1 hmaxFeas hcrit hmaxReg
      hf_cont hmap hphi_cont
  have hsup_eq : P.maxRegret πk = P.regret πk uk :=
    P.maxRegret_eq_of_isMaxRegretSol hopt_k.1.1 hmaxReg hf_cont hmap hphi_cont
  rw [satisfiesEpsTerminationCriterion_iff] at hterm
  have habs : |P.maxRegret πStar - P.discretizedMaxRegret Udot πk| =
      P.maxRegret πStar - P.discretizedMaxRegret Udot πk :=
    abs_of_nonneg (sub_nonneg.mpr hlow)
  rw [habs]
  exact ⟨by linarith, by rw [hsup_eq]; linarith⟩

/-- Monotone lower bounds and best Stage-3 upper bound: at any iteration `k` where `S` is a
nonempty finite set of Stage-3 indices, `r^k ≤ r^* ≤ min_{l ∈ S} r(π^l, u^l)`. -/
theorem discretizedMaxRegret_le_global_le_min_stage3
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {πStar : AffineDecisionRule n_x n_u} (hopt_star : P.IsGlobalOptimal πStar)
    (k : ℕ) {S : Finset ℕ} (hS_ne : S.Nonempty)
    (hS_crit : ∀ l ∈ S, P.SatisfiesFeasibilityCriterion (πSeq l) (uFeas l)) :
    P.discretizedMaxRegret (Udot k) (πSeq k) ≤ P.maxRegret πStar ∧
      P.maxRegret πStar ≤ S.inf' hS_ne (fun l ↦ P.regret (πSeq l) (uSeq l)) := by
  refine ⟨P.discretizedMaxRegret_le_maxRegret_global (h.Udot_nonempty k) (h.Udot_subset_U k)
      hf_cont hmap hphi_cont (h.stage1_opt k) hopt_star, ?_⟩
  rw [Finset.le_inf'_iff]
  intro l hl
  exact P.maxRegret_global_le_regret_stage3 hopt_star (h.stage1_opt l).1.1 (h.stage2_maxInfeas l)
    (hS_crit l hl) (h.stage3_feasible_branch l (hS_crit l hl)) hf_cont hmap hphi_cont

/-- Eventually every iterate of a three-stage trace satisfies the feasibility criterion
(since there are at most `3 ^ n_u` infeasible iterations in the entire trace). -/
theorem eventually_satisfiesFeasibilityCriterion
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) :
    ∀ᶠ k in atTop, P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) := by
  by_contra hnot
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_of_frequently_not hnot (3 ^ n_u + 1)
  have := P.card_infeasible_steps_le_three_pow h S hS
  omega

/-- Global optimality of accumulation points: every accumulation point `πHat` of `{πSeq k}` along a
three-stage execution trace is a global optimal solution of `P_{Min-Max-Regret}`. -/
theorem isGlobalOptimal_of_clusterPt
    (hle : P.uMin ≤ P.uMax) (hXPi_comp : IsCompact P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {πHat : AffineDecisionRule n_x n_u} {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ) (hφ_lim : Tendsto (πSeq ∘ φ) atTop (𝓝 πHat)) :
    P.IsGlobalOptimal πHat := by
  have hfeas : πHat ∈ P.feasibleSet :=
    P.isFeasible_of_clusterPt hXPi_comp.isClosed h hφ_mono hφ_lim
  refine ⟨hfeas, fun π hπ ↦ ?_⟩
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  have hreg_cont : ContinuousOn (Function.uncurry P.regret) (P.XPi ×ˢ P.U) :=
    P.continuousOn_regret hf_cont hmap hphi_cont
  have hmaxReg_cont : ContinuousOn P.maxRegret P.XPi :=
    P.continuousOn_maxRegret hle hXPi_comp hreg_cont
  have hval_lim : Tendsto (fun l ↦ P.maxRegret (πSeq (φ l))) atTop (𝓝 (P.maxRegret πHat)) :=
    (hmaxReg_cont.continuousWithinAt hfeas.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun l ↦ (h.stage1_opt (φ l)).1.1))
  have hev_crit := P.eventually_satisfiesFeasibilityCriterion h
  suffices hforall : ∀ ε > 0, P.maxRegret πHat ≤ P.maxRegret π + ε by
    change P.maxRegret πHat ≤ P.maxRegret π
    by_contra hlt
    push Not at hlt
    have hε : 0 < (P.maxRegret πHat - P.maxRegret π) / 2 := by linarith
    have := hforall _ hε
    linarith
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := P.tendsto_regret_gap_zero_stage3 hXPi_comp hf_cont hmap hphi_cont h ε hε
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp hev_crit
  have hev_le : ∀ᶠ l in atTop, P.maxRegret (πSeq (φ l)) ≤ P.maxRegret π + ε := by
    rw [Filter.eventually_atTop]
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
      (hφ_mono.tendsto_atTop.eventually_ge_atTop (max K₁ K₂))
    refine ⟨L, fun l hl ↦ ?_⟩
    have hge := hL l hl
    have hcrit := hK₂ (φ l) (le_trans (le_max_right K₁ K₂) hge)
    have hgap := (hK₁ (φ l) (le_trans (le_max_left K₁ K₂) hge) hcrit).2
    have hmaxReg := h.stage3_feasible_branch (φ l) hcrit
    have hsup_eq : P.maxRegret (πSeq (φ l)) = P.regret (πSeq (φ l)) (uSeq (φ l)) :=
      P.maxRegret_eq_of_isMaxRegretSol (h.stage1_opt (φ l)).1.1 hmaxReg hf_cont hmap hphi_cont
    have hπ_Fk : π ∈ P.discretizedFeasibleSet (Udot (φ l)) :=
      P.discretizedFeasibleSet_anti (h.Udot_subset_U (φ l)) hπ
    have hdisc_le : P.discretizedMaxRegret (Udot (φ l)) (πSeq (φ l)) ≤ P.maxRegret π := by
      have h1 : P.discretizedMaxRegret (Udot (φ l)) (πSeq (φ l)) ≤
          P.discretizedMaxRegret (Udot (φ l)) π := (h.stage1_opt (φ l)).2 hπ_Fk
      have hbdd_π : BddAbove (P.regret π '' P.U) :=
        (hU_comp.image_of_continuousOn
          (P.continuousOn_regret_right hπ.1 hf_cont hmap hphi_cont)).bddAbove
      have h2 : P.discretizedMaxRegret (Udot (φ l)) π ≤ P.maxRegret π := by
        rw [P.discretizedMaxRegret_def, P.maxRegret_def]
        exact csSup_le_csSup hbdd_π ((h.Udot_nonempty (φ l)).image _)
          (Set.image_mono (h.Udot_subset_U (φ l)))
      exact h1.trans h2
    linarith
  exact le_of_tendsto hval_lim hev_le

/-- Global convergence of the adaptive three-stage algorithm: when `P.uMin ≤ P.uMax`, `P.X` is
compact and convex, `P.XPi` is compact, `P.f` is continuous on `P.X`, every `π ∈ P.XPi` maps `P.U`
into `P.X`, and `P.lowerLevelFeasible u` is nonempty for all `u ∈ P.U`, any iterate sequence
`{πSeq k}` along a three-stage trace has a topological accumulation point `πHat ∈ P.XPi`
(`MapClusterPt πHat atTop πSeq`), and every topological accumulation point of `{πSeq k}` is a
global optimal solution of `P`. -/
theorem convergence_threeStage_of_convex
    (hle : P.uMin ≤ P.uMax)
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) :
    (∃ πHat ∈ P.XPi, MapClusterPt πHat atTop πSeq) ∧
      ∀ πHat, MapClusterPt πHat atTop πSeq → P.IsGlobalOptimal πHat := by
  have hphi_cont : ContinuousOn P.optimalValue P.U :=
    P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne
  constructor
  · obtain ⟨πHat, hπHat_mem, φ, hφ_mono, hφ_lim⟩ :=
      P.exists_clusterPt_of_isThreeStageTrace hXPi_comp h
    exact ⟨πHat, hπHat_mem, MapClusterPt.of_comp hφ_mono.tendsto_atTop hφ_lim.mapClusterPt⟩
  · intro πHat hcl
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcl.tendsto_subseq
    exact P.isGlobalOptimal_of_clusterPt hle hXPi_comp hf_cont hmap hphi_cont h hφ_mono hφ_lim

/-- Global convergence of the adaptive three-stage algorithm on the canonical bounded-adjustment
parameter space `P.XPi = P.canonicalXPi N`: when `P.uMin ≤ P.uMax`, `P.X` is compact and convex,
`P.f` is continuous on `P.X`, and `P.lowerLevelFeasible u` is nonempty for all `u ∈ P.U`, any
three-stage iterate sequence `{πSeq k}` admits an accumulation point `πHat ∈ P.XPi`, and every
accumulation point of `{πSeq k}` is globally optimal. -/
theorem convergence_threeStage_canonicalXPi
    (hle : P.uMin ≤ P.uMax)
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hf_cont : ContinuousOn P.f P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {N : ℝ} (hXPi : P.XPi = P.canonicalXPi N)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) :
    (∃ πHat ∈ P.XPi, MapClusterPt πHat atTop πSeq) ∧
      ∀ πHat, MapClusterPt πHat atTop πSeq → P.IsGlobalOptimal πHat := by
  have hXPi_comp : IsCompact P.XPi := hXPi ▸ P.isCompact_canonicalXPi hX_comp hle
  have hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X := fun π hπ u hu ↦
    (P.mem_canonicalXPi_iff.mp (hXPi ▸ hπ)).2 u hu
  exact P.convergence_threeStage_of_convex hle hX_comp hX_conv hXPi_comp hf_cont hmap hF_ne h

/-- Finite `ε`-termination and objective approximation under compactness and convexity of `P.X`:
for any `ε > 0`, a three-stage execution trace reaches an iteration `k` that satisfies both the
feasibility criterion and the `ε`-termination criterion, with discretized optimal value within `ε`
of the global optimal value `|P.globalOptimalRegret - P.discretizedOptimalRegret (Udot k)| < ε`. -/
theorem finite_termination_of_convex
    (hle : P.uMin ≤ P.uMax)
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) ∧
      P.SatisfiesEpsTerminationCriterion (Udot k) (πSeq k) (uSeq k) ε ∧
      |P.globalOptimalRegret - P.discretizedOptimalRegret (Udot k)| < ε := by
  have hphi_cont : ContinuousOn P.optimalValue P.U :=
    P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne
  obtain ⟨k, hcrit, hterm⟩ :=
    P.finite_termination_of_eps_pos hXPi_comp hf_cont hmap hphi_cont h hε
  have hfeas_ne : P.feasibleSet.Nonempty :=
    ⟨πSeq k, (h.stage1_opt k).1.1,
      P.forall_isFeasibleAt_of_feasibilityCriterion (h.stage2_maxInfeas k) hcrit⟩
  obtain ⟨πStar, hopt_star⟩ :=
    P.exists_isGlobalOptimal hle hXPi_comp hfeas_ne (P.continuousOn_regret hf_cont hmap hphi_cont)
  refine ⟨k, hcrit, hterm, ?_⟩
  rw [P.globalOptimalRegret_eq_of_isGlobalOptimal hopt_star,
    P.discretizedOptimalRegret_eq_of_isDiscretizedOptimal (h.stage1_opt k)]
  exact (P.abs_global_sub_discretized_lt_eps (h.Udot_nonempty k) (h.Udot_subset_U k)
    hopt_star (h.stage1_opt k) (h.stage2_maxInfeas k) hcrit
    (h.stage3_feasible_branch k hcrit) hterm hf_cont hmap hphi_cont).1

/-- Discretized lower bound and best Stage-3 upper bound on `P.globalOptimalRegret` under
compactness and convexity of `P.X`: for any iteration `k` and any nonempty finite set `S` of
iterations fulfilling the feasibility criterion,
`P.discretizedOptimalRegret (Udot k) ≤ P.globalOptimalRegret ≤
  S.inf' hS_ne (fun l ↦ P.regret (πSeq l) (uSeq l))`. -/
theorem discretizedOptimalRegret_le_global_le_min_stage3_of_convex
    (hle : P.uMin ≤ P.uMax)
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi)
    (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    (k : ℕ) {S : Finset ℕ} (hS_ne : S.Nonempty)
    (hS_crit : ∀ l ∈ S, P.SatisfiesFeasibilityCriterion (πSeq l) (uFeas l)) :
    P.discretizedOptimalRegret (Udot k) ≤ P.globalOptimalRegret ∧
      P.globalOptimalRegret ≤ S.inf' hS_ne (fun l ↦ P.regret (πSeq l) (uSeq l)) := by
  have hphi_cont : ContinuousOn P.optimalValue P.U :=
    P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne
  obtain ⟨l₀, hl₀⟩ := id hS_ne
  have hfeas_ne : P.feasibleSet.Nonempty :=
    ⟨πSeq l₀, (h.stage1_opt l₀).1.1,
      P.forall_isFeasibleAt_of_feasibilityCriterion (h.stage2_maxInfeas l₀) (hS_crit l₀ hl₀)⟩
  obtain ⟨πStar, hopt_star⟩ :=
    P.exists_isGlobalOptimal hle hXPi_comp hfeas_ne (P.continuousOn_regret hf_cont hmap hphi_cont)
  rw [P.discretizedOptimalRegret_eq_of_isDiscretizedOptimal (h.stage1_opt k),
    P.globalOptimalRegret_eq_of_isGlobalOptimal hopt_star]
  exact P.discretizedMaxRegret_le_global_le_min_stage3 hf_cont hmap hphi_cont h hopt_star k
    hS_ne hS_crit

end AdjustableMinMaxRegretProblem

end Papers.arxiv_2411_19174
