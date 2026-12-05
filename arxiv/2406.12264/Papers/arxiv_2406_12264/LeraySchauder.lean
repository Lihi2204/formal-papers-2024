module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, "Projection Methods for
   Operator Learning and Universal Approximation", arXiv:2406.12264 (v5),
   https://arxiv.org/abs/2406.12264. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Papers.arxiv_2406_12264.VectorNeuralNetwork

/-!
# Nonlinear Leray–Schauder Projections and Universal Operator Approximation

This module formalizes Section 2 of `arXiv:2406.12264v5` on general
real normed and Banach spaces via Leray–Schauder projections and finite-dimensional vector
feedforward neural networks:

1. **Separated compact ball covers and interpolating Schauder projections**:
   building on `Dynamics.schauderProjection`, we prove `exists_separated_fin_ball_cover` and
   `exists_separated_finset_ball_cover` for `ε`-separated open ball covers of compact sets, and
   establish `schauderProjection_apply_of_mem_of_separated` showing that
   `Dynamics.schauderProjection` fixes every center of an `ε`-separated net.
2. **Locally Lipschitz partition-of-unity approximation**:
   `exists_uniformContinuousOn_nhds_approx_compact` constructs a globally continuous,
   neighborhood-uniformly-continuous tent-partition-of-unity approximant of any map continuous on a
   compact set `K`.
3. **Projection-pair reduction and universal operator approximation**:
   `exists_singleHiddenLayerVec_approx_of_proj_pair` factors general projection-pair operator
   approximations through vector single-hidden-layer sigmoid networks, and
   `leraySchauderUniversal_of_uniformContinuousOn` (`Theorem 2.1`), `leraySchauderUniversal`
   (`Theorem 2.2`), and `leraySchauderUniversal_singleHiddenLayer` (`Corollary 2.3`) establish
   universal approximation of continuous nonlinear operators on compact subsets.

## Main declarations

- `Papers.arxiv_2406_12264.exists_separated_fin_ball_cover`,
  `Papers.arxiv_2406_12264.exists_separated_finset_ball_cover`,
  `Papers.arxiv_2406_12264.schauderProjection_apply_of_mem_of_separated`,
  `Papers.arxiv_2406_12264.exists_interpolating_schauderProjection_of_isCompact`.
- `Papers.arxiv_2406_12264.exists_uniformContinuousOn_nhds_approx_compact`,
  `Papers.arxiv_2406_12264.exists_singleHiddenLayerVec_approx_of_proj_pair`.
- `Papers.arxiv_2406_12264.leraySchauderUniversal_of_uniformContinuousOn`,
  `Papers.arxiv_2406_12264.leraySchauderUniversal`,
  `Papers.arxiv_2406_12264.leraySchauderUniversal_singleHiddenLayer`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`):

- Separated `ε`-ball covers and fixed-point property of Leray–Schauder projections
  (Section 2, lines 238–255): `Dynamics.schauderProjection`, `exists_separated_fin_ball_cover`,
  `exists_separated_finset_ball_cover`, `schauderProjection_apply_of_mem_of_separated`,
  `exists_interpolating_schauderProjection_of_isCompact`.
- `Theorem 2.1` (`\label{thm:Universal_uniform}`, including `\label{ineq:uniform}`, and
  `\label{ineq:NN_approx}`):
  `exists_singleHiddenLayerVec_approx_of_proj_pair`,
  `leraySchauderUniversal_of_uniformContinuousOn`.
- `Theorem 2.2`:
  `exists_uniformContinuousOn_nhds_approx_compact`, `leraySchauderUniversal`.
- `Corollary 2.3` (Section 2, lines 320–325):
  `leraySchauderUniversal_singleHiddenLayer`.
-/

public section

open scoped BigOperators
open NeuralNetwork

namespace Papers.arxiv_2406_12264

section SeparatedSchauder

variable {X : Type*} [NormedAddCommGroup X]

private lemma separated_fin_cons {ε : ℝ} {k : ℕ} {x : X} {pts : Fin k → X}
    (hx_not : x ∉ ⋃ i, Metric.ball (pts i) ε)
    (hsep : ∀ i j, i ≠ j → ε ≤ ‖pts i - pts j‖) :
    ∀ i j : Fin (k + 1), i ≠ j →
      ε ≤ ‖Fin.cons (α := fun _ ↦ X) x pts i - Fin.cons (α := fun _ ↦ X) x pts j‖ := by
  refine Fin.cases ?_ ?_
  · refine Fin.cases (fun h ↦ False.elim (h rfl)) fun j _ ↦ ?_
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hxj : x ∉ Metric.ball (pts j) ε := fun h ↦ hx_not (Set.mem_iUnion.mpr ⟨j, h⟩)
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hxj
    exact hxj
  · intro i
    refine Fin.cases (fun _ ↦ ?_) fun j hij ↦ ?_
    · simp only [Fin.cons_succ, Fin.cons_zero, norm_sub_rev]
      have hxi : x ∉ Metric.ball (pts i) ε := fun h ↦ hx_not (Set.mem_iUnion.mpr ⟨i, h⟩)
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hxi
      exact hxi
    · simp only [Fin.cons_succ]
      exact hsep i j fun h ↦ hij (congrArg Fin.succ h)

private lemma separated_pts_card_le {K : Set X} {ε : ℝ} {t : Finset X}
    (ht : K ⊆ ⋃ y ∈ t, Metric.ball y (ε / 2)) {m : ℕ} {pts : Fin m → X}
    (hmem : ∀ i, pts i ∈ K) (hsep : ∀ i j, i ≠ j → ε ≤ ‖pts i - pts j‖) :
    m ≤ t.card := by
  have hex : ∀ i : Fin m, ∃ y ∈ t, pts i ∈ Metric.ball y (ε / 2) := fun i ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using ht (hmem i)
  let f : Fin m → t := fun i ↦ ⟨Classical.choose (hex i), (Classical.choose_spec (hex i)).1⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hi : dist (pts i) (f i : X) < ε / 2 :=
      Metric.mem_ball.mp (Classical.choose_spec (hex i)).2
    have hj : dist (pts j) (f j : X) < ε / 2 :=
      Metric.mem_ball.mp (Classical.choose_spec (hex j)).2
    have heq : (f i : X) = (f j : X) := congrArg Subtype.val hij
    rw [← heq] at hj
    have hdist : ‖pts i - pts j‖ < ε := by
      rw [← dist_eq_norm]
      calc
        dist (pts i) (pts j) ≤ dist (pts i) (f i : X) + dist (f i : X) (pts j) :=
          dist_triangle _ _ _
        _ = dist (pts i) (f i : X) + dist (pts j) (f i : X) := by rw [dist_comm (f i : X)]
        _ < ε / 2 + ε / 2 := add_lt_add hi hj
        _ = ε := add_halves ε
    linarith [hsep i j hne]
  simpa using Fintype.card_le_of_injective f hf_inj

private lemma exists_separated_fin_ball_cover_aux {K : Set X} {ε : ℝ}
    (t : Finset X) (ht : K ⊆ ⋃ y ∈ t, Metric.ball y (ε / 2)) :
    ∀ (rem k : ℕ) (pts : Fin k → X),
      t.card - k ≤ rem →
      (∀ i, pts i ∈ K) →
      (∀ i j, i ≠ j → ε ≤ ‖pts i - pts j‖) →
      ∃ (k' : ℕ) (pts' : Fin k' → X),
        (∀ i, pts' i ∈ K) ∧
        K ⊆ (⋃ i, Metric.ball (pts' i) ε) ∧
        ∀ i j, i ≠ j → ε ≤ ‖pts' i - pts' j‖ := by
  intro rem
  induction rem with
  | zero =>
    intro k pts hrem hmem hsep
    by_cases hcov : K ⊆ ⋃ i, Metric.ball (pts i) ε
    · exact ⟨k, pts, hmem, hcov, hsep⟩
    · obtain ⟨x, hxK, hx_not⟩ := Set.not_subset.mp hcov
      let pts' : Fin (k + 1) → X := Fin.cons (α := fun _ ↦ X) x pts
      have hmem' : ∀ i : Fin (k + 1), pts' i ∈ K := Fin.cases hxK hmem
      have hle := separated_pts_card_le ht hmem' (separated_fin_cons hx_not hsep)
      omega
  | succ rem ih =>
    intro k pts hrem hmem hsep
    by_cases hcov : K ⊆ ⋃ i, Metric.ball (pts i) ε
    · exact ⟨k, pts, hmem, hcov, hsep⟩
    · obtain ⟨x, hxK, hx_not⟩ := Set.not_subset.mp hcov
      let pts' : Fin (k + 1) → X := Fin.cons (α := fun _ ↦ X) x pts
      have hmem' : ∀ i : Fin (k + 1), pts' i ∈ K := Fin.cases hxK hmem
      have hsep' := separated_fin_cons hx_not hsep
      have hle := separated_pts_card_le ht hmem' hsep'
      exact ih (k + 1) pts' (by omega) hmem' hsep'

/-- Every compact subset `K ⊆ X` of a normed space admits a finite `ε`-separated cover by open
`ε`-balls centered at points of `K`. -/
theorem exists_separated_fin_ball_cover {K : Set X} {ε : ℝ}
    (hK : IsCompact K) (hε : 0 < ε) :
    ∃ (k : ℕ) (pts : Fin k → X),
      (∀ i, pts i ∈ K) ∧
      K ⊆ (⋃ i, Metric.ball (pts i) ε) ∧
      ∀ i j, i ≠ j → ε ≤ ‖pts i - pts j‖ := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : X ↦ Metric.ball y (ε / 2))
    (fun _ ↦ Metric.isOpen_ball)
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos hε)⟩
  exact exists_separated_fin_ball_cover_aux t ht t.card 0 Fin.elim0 le_rfl
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

/-- `Finset` formulation of `exists_separated_fin_ball_cover`: every compact `K ⊆ X` admits a
finite subset `s ⊆ K` which is pairwise `ε`-separated and whose open `ε`-balls cover `K`. -/
theorem exists_separated_finset_ball_cover {K : Set X} {ε : ℝ}
    (hK : IsCompact K) (hε : 0 < ε) :
    ∃ s : Finset X,
      (s : Set X) ⊆ K ∧
      K ⊆ (⋃ a ∈ s, Metric.ball a ε) ∧
      (s : Set X).Pairwise fun a b ↦ ε ≤ ‖a - b‖ := by
  classical
  obtain ⟨k, pts, hmem, hcov, hsep⟩ := exists_separated_fin_ball_cover hK hε
  refine ⟨Finset.univ.image pts, ?_, ?_, ?_⟩
  · rintro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact hmem i
  · intro x hx
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩
    exact Set.mem_biUnion (Finset.mem_image_of_mem pts (Finset.mem_univ i)) hi
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    exact hsep i j fun hij ↦ hab (congrArg pts hij)

end SeparatedSchauder

section InterpolatingSchauder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `a ∈ s` has distance at least `ε > 0` from every other center `b ∈ s`, then the
Leray–Schauder projection `Dynamics.schauderProjection s ε` fixes `a`. -/
theorem schauderProjection_apply_of_mem_of_separated {s : Finset X} {ε : ℝ} {a : X}
    (hε : 0 < ε) (ha : a ∈ s) (hsep : ∀ b ∈ s, b ≠ a → ε ≤ ‖a - b‖) :
    Dynamics.schauderProjection s ε a = a := by
  rw [Dynamics.schauderProjection_def]
  have hzero : ∀ b ∈ s, b ≠ a → max (0 : ℝ) (ε - dist a b) = 0 := fun b hb hba ↦ by
    apply max_eq_left
    rw [dist_eq_norm]
    linarith [hsep b hb hba]
  have hsum_wt : (∑ b ∈ s, max (0 : ℝ) (ε - dist a b)) = ε := by
    rw [Finset.sum_eq_single a (fun b hb hba ↦ hzero b hb hba)
      (fun hna ↦ False.elim (hna ha)), dist_self, sub_zero, max_eq_right hε.le]
  have hsum_vec : (∑ b ∈ s, max (0 : ℝ) (ε - dist a b) • b) = ε • a := by
    rw [Finset.sum_eq_single a (fun b hb hba ↦ by rw [hzero b hb hba, zero_smul])
      (fun hna ↦ False.elim (hna ha)), dist_self, sub_zero, max_eq_right hε.le]
  rw [hsum_wt, hsum_vec, inv_smul_smul₀ hε.ne']

/-- Every compact subset `K ⊆ X` admits a finite `ε`-separated subset `s ⊆ K` whose
Leray–Schauder projection `Dynamics.schauderProjection s ε` is continuous on `K`, maps into
`Submodule.span ℝ (s : Set X)`, approximates every `x ∈ K` within `ε`, and fixes every `a ∈ s`. -/
theorem exists_interpolating_schauderProjection_of_isCompact {K : Set X} {ε : ℝ}
    (hK : IsCompact K) (hε : 0 < ε) :
    ∃ s : Finset X,
      (s : Set X) ⊆ K ∧
      K ⊆ (⋃ a ∈ s, Metric.ball a ε) ∧
      (s : Set X).Pairwise (fun a b ↦ ε ≤ ‖a - b‖) ∧
      ContinuousOn (Dynamics.schauderProjection s ε) K ∧
      (∀ x, Dynamics.schauderProjection s ε x ∈ Submodule.span ℝ (s : Set X)) ∧
      (∀ x ∈ K, ‖x - Dynamics.schauderProjection s ε x‖ < ε) ∧
      ∀ a ∈ s, Dynamics.schauderProjection s ε a = a := by
  obtain ⟨s, hsK, hcov, hsep⟩ := exists_separated_finset_ball_cover hK hε
  refine ⟨s, hsK, hcov, hsep, (Dynamics.continuousOn_schauderProjection s ε).mono hcov,
    Dynamics.schauderProjection_mem_span s ε, fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · rw [norm_sub_rev]
    exact Dynamics.norm_schauderProjection_sub_lt (hcov hx)
  · exact schauderProjection_apply_of_mem_of_separated hε ha fun b hb hba ↦ hsep ha hb hba.symm

end InterpolatingSchauder

/-! ### Locally Lipschitz Partition-of-Unity Uniform Approximation -/

section PartitionOfUnityApprox

private lemma abs_max_sub_max_le_add (a b c d : ℝ) :
    |max a b - max c d| ≤ |a - c| + |b - d| := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [max_eq_right hab, max_eq_right hcd]
    linarith [abs_nonneg (a - c)]
  · rw [max_eq_right hab, max_eq_left hcd, abs_le]
    constructor <;> linarith [le_abs_self (a - c), neg_abs_le (a - c),
      le_abs_self (b - d), neg_abs_le (b - d)]
  · rw [max_eq_left hab, max_eq_right hcd, abs_le]
    constructor <;> linarith [le_abs_self (a - c), neg_abs_le (a - c),
      le_abs_self (b - d), neg_abs_le (b - d)]
  · rw [max_eq_left hab, max_eq_left hcd]
    linarith [abs_nonneg (b - d)]

/-- Given normed spaces `X` and `Y`, a compact subset `K ⊆ X`, a map `T : X → Y` continuous on
`K`, and `ε > 0`, there exist an open neighborhood `U` of `K` and a globally continuous map
`ψ : X → Y` which is uniformly continuous on `U` and satisfies `‖T x - ψ x‖ < ε` for all `x ∈ K`. -/
theorem exists_uniformContinuousOn_nhds_approx_compact
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} {T : X → Y} {ε : ℝ}
    (hK : IsCompact K) (hT : ContinuousOn T K) (hε : 0 < ε) :
    ∃ (U : Set X) (ψ : X → Y),
      IsOpen U ∧ K ⊆ U ∧ Continuous ψ ∧ UniformContinuousOn ψ U ∧ ∀ x ∈ K, ‖T x - ψ x‖ < ε := by
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hT) ε hε
  obtain ⟨k, pts, hpts_mem, hcov, _⟩ := exists_separated_fin_ball_cover hK (half_pos hδ)
  let U : Set X := ⋃ i : Fin k, Metric.ball (pts i) (δ / 2)
  let w : Fin k → X → ℝ := fun i x ↦ max 0 (δ - ‖x - pts i‖)
  let S : X → ℝ := fun x ↦ ∑ i : Fin k, w i x
  let W : X → ℝ := fun x ↦ max (δ / 2) (S x)
  let F : X → Y := fun x ↦ ∑ i : Fin k, w i x • T (pts i)
  let ψ : X → Y := fun x ↦ (W x)⁻¹ • F x
  have hw_nonneg : ∀ i x, 0 ≤ w i x := fun _ _ ↦ le_max_left _ _
  have hw_le : ∀ i x, w i x ≤ δ := fun i x ↦
    max_le hδ.le (sub_le_self δ (norm_nonneg _))
  have hw_lip : ∀ i x y, |w i x - w i y| ≤ ‖x - y‖ := fun i x y ↦ by
    have h1 := abs_max_sub_max_le_add 0 (δ - ‖x - pts i‖) 0 (δ - ‖y - pts i‖)
    rw [sub_self, abs_zero, zero_add] at h1
    have h2 : |(δ - ‖x - pts i‖) - (δ - ‖y - pts i‖)| ≤ ‖x - y‖ := by
      rw [show (δ - ‖x - pts i‖) - (δ - ‖y - pts i‖) = ‖y - pts i‖ - ‖x - pts i‖ by ring,
        abs_sub_comm]
      exact (abs_norm_sub_norm_le (x - pts i) (y - pts i)).trans_eq (by abel_nf)
    exact h1.trans h2
  have hW_ge : ∀ x, δ / 2 ≤ W x := fun _ ↦ le_max_left _ _
  have hW_pos : ∀ x, 0 < W x := fun x ↦ (half_pos hδ).trans_le (hW_ge x)
  have hW_lip : ∀ x y, |W x - W y| ≤ (k : ℝ) * ‖x - y‖ := fun x y ↦ by
    have h1 := abs_max_sub_max_le_add (δ / 2) (S x) (δ / 2) (S y)
    rw [sub_self, abs_zero, zero_add] at h1
    have h2 : |S x - S y| ≤ (k : ℝ) * ‖x - y‖ := by
      dsimp [S]
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ i : Fin k, (w i x - w i y)| ≤ ∑ i : Fin k, |w i x - w i y| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ hw_lip i x y
        _ = (k : ℝ) * ‖x - y‖ := by simp
    exact h1.trans h2
  let M : ℝ := ∑ i : Fin k, ‖T (pts i)‖
  have hF_bound : ∀ y, ‖F y‖ ≤ δ * M := fun y ↦ by
    dsimp [F, M]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw_nonneg i y)]
    exact mul_le_mul_of_nonneg_right (hw_le i y) (norm_nonneg _)
  have hF_lip : ∀ x y, ‖F x - F y‖ ≤ M * ‖x - y‖ := fun x y ↦ by
    dsimp [F, M]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm ‖T (pts i)‖]
    exact mul_le_mul_of_nonneg_right (hw_lip i x y) (norm_nonneg (T (pts i)))
  let C : ℝ := (δ / 2)⁻¹ * M + ((k : ℝ) / (δ / 2) ^ 2) * (δ * M) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ (δ / 2)⁻¹ * M + ((k : ℝ) / (δ / 2) ^ 2) * (δ * M) := by positivity
    linarith
  have hψ_lip : ∀ x y, ‖ψ x - ψ y‖ ≤ C * ‖x - y‖ := fun x y ↦ by
    have hdecomp : ψ x - ψ y = (W x)⁻¹ • (F x - F y) + ((W x)⁻¹ - (W y)⁻¹) • F y := by
      dsimp [ψ]
      rw [smul_sub, sub_smul, sub_add_sub_cancel]
    have hinv_le : (W x)⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (half_pos hδ) (hW_ge x)
    have hinv_diff : |(W x)⁻¹ - (W y)⁻¹| ≤ ((k : ℝ) / (δ / 2) ^ 2) * ‖x - y‖ := by
      have hWx := hW_pos x
      have hWy := hW_pos y
      rw [inv_sub_inv hWx.ne' hWy.ne', abs_div, abs_of_pos (mul_pos hWx hWy), abs_sub_comm]
      have hden : (δ / 2) ^ 2 ≤ W x * W y := by
        rw [sq]
        exact mul_le_mul (hW_ge x) (hW_ge y) (half_pos hδ).le (hW_pos x).le
      calc
        |W x - W y| / (W x * W y) ≤ ((k : ℝ) * ‖x - y‖) / (W x * W y) :=
          div_le_div_of_nonneg_right (hW_lip x y) (mul_pos hWx hWy).le
        _ ≤ ((k : ℝ) * ‖x - y‖) / (δ / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = ((k : ℝ) / (δ / 2) ^ 2) * ‖x - y‖ := by ring
    rw [hdecomp]
    calc
      ‖(W x)⁻¹ • (F x - F y) + ((W x)⁻¹ - (W y)⁻¹) • F y‖
        ≤ ‖(W x)⁻¹ • (F x - F y)‖ + ‖((W x)⁻¹ - (W y)⁻¹) • F y‖ := norm_add_le _ _
      _ = (W x)⁻¹ * ‖F x - F y‖ + |(W x)⁻¹ - (W y)⁻¹| * ‖F y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hW_pos x).le),
            Real.norm_eq_abs]
      _ ≤ (δ / 2)⁻¹ * (M * ‖x - y‖) + (((k : ℝ) / (δ / 2) ^ 2) * ‖x - y‖) * (δ * M) :=
          add_le_add (mul_le_mul hinv_le (hF_lip x y) (norm_nonneg _) (by positivity))
            (mul_le_mul hinv_diff (hF_bound y) (norm_nonneg _) (by positivity))
      _ = ((δ / 2)⁻¹ * M + ((k : ℝ) / (δ / 2) ^ 2) * (δ * M)) * ‖x - y‖ := by ring
      _ ≤ C * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg (x - y))
  have hψ_uc : UniformContinuous ψ := by
    rw [Metric.uniformContinuous_iff]
    intro η hη
    refine ⟨η / C, div_pos hη hC_pos, fun {x y} hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    calc
      ‖ψ x - ψ y‖ ≤ C * ‖x - y‖ := hψ_lip x y
      _ < C * (η / C) := mul_lt_mul_of_pos_left hxy hC_pos
      _ = η := mul_div_cancel₀ η hC_pos.ne'
  refine ⟨U, ψ, isOpen_iUnion fun _ ↦ Metric.isOpen_ball, hcov, hψ_uc.continuous,
    hψ_uc.uniformContinuousOn, fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion.mp (hcov hx) with ⟨i₀, hi₀⟩
  have hwi₀ : δ / 2 < w i₀ x := by
    have hlt : ‖x - pts i₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hi₀
    exact lt_max_of_lt_right (by linarith)
  have hS_gt : δ / 2 < S x :=
    hwi₀.trans_le (Finset.single_le_sum (fun i _ ↦ hw_nonneg i x) (Finset.mem_univ i₀))
  have hS_pos : 0 < S x := (half_pos hδ).trans hS_gt
  have hW_eq : W x = S x := max_eq_right hS_gt.le
  have hdiff : T x - ψ x = (S x)⁻¹ • ∑ i : Fin k, w i x • (T x - T (pts i)) := by
    dsimp [ψ, F]
    rw [hW_eq]
    have hsum : (∑ i : Fin k, w i x • (T x - T (pts i))) =
        (S x) • T x - ∑ i : Fin k, w i x • T (pts i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, S]
    rw [hsum, smul_sub, inv_smul_smul₀ hS_pos.ne']
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
  have hsum_lt : ‖∑ i : Fin k, w i x • (T x - T (pts i))‖ < S x * ε := by
    calc
      ‖∑ i : Fin k, w i x • (T x - T (pts i))‖
        ≤ ∑ i : Fin k, ‖w i x • (T x - T (pts i))‖ := norm_sum_le _ _
      _ = ∑ i : Fin k, w i x * ‖T x - T (pts i)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_nonneg i x)]
      _ < S x * ε := by
          dsimp [S]
          rw [Finset.sum_mul]
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · rcases le_or_gt (δ - ‖x - pts i‖) 0 with hle | hgt
            · have hw0 : w i x = 0 := max_eq_left hle
              rw [hw0]
              simp
            · have hw_pos : 0 < w i x := lt_max_of_lt_right hgt
              have hdist : dist x (pts i) < δ := by rw [dist_eq_norm]; linarith
              have hT_lt : ‖T x - T (pts i)‖ < ε := by
                simpa [dist_eq_norm] using hmod x hx (pts i) (hpts_mem i) hdist
              exact mul_le_mul_of_nonneg_left hT_lt.le hw_pos.le
          · have hw_pos : 0 < w i₀ x := (half_pos hδ).trans hwi₀
            have hlt_half : ‖x - pts i₀‖ < δ / 2 := by
              simpa [Metric.mem_ball, dist_eq_norm] using hi₀
            have hdist : dist x (pts i₀) < δ := by rw [dist_eq_norm]; linarith
            have hT_lt : ‖T x - T (pts i₀)‖ < ε := by
              simpa [dist_eq_norm] using hmod x hx (pts i₀) (hpts_mem i₀) hdist
            exact mul_lt_mul_of_pos_left hT_lt hw_pos
  exact (mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hS_pos)).trans_eq
    (inv_mul_cancel_left₀ hS_pos.ne' ε)

end PartitionOfUnityApprox

/-! ### Projection-Pair Reduction and Leray–Schauder Universal Approximation Theorems -/

section UniversalApproximation

private lemma exists_pos_ball_subset_of_isCompact_isOpen {X : Type*} [NormedAddCommGroup X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > 0, ∀ x ∈ K, Metric.ball x δ ⊆ U := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩
  · have hrad : ∀ x ∈ K, ∃ r > 0, Metric.ball x r ⊆ U := fun x hx ↦
      Metric.isOpen_iff.mp hU x (hKU hx)
    let r : X → ℝ := fun x ↦ if hx : x ∈ K then Classical.choose (hrad x hx) else 1
    have hr_pos : ∀ x ∈ K, 0 < r x := fun x hx ↦ by
      simp only [r, hx, ↓reduceDIte]
      exact (Classical.choose_spec (hrad x hx)).1
    have hr_sub : ∀ x ∈ K, Metric.ball x (r x) ⊆ U := fun x hx ↦ by
      simp only [r, hx, ↓reduceDIte]
      exact (Classical.choose_spec (hrad x hx)).2
    obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (r x / 2))
      fun x hx ↦ Metric.ball_mem_nhds x (half_pos (hr_pos x hx))
    have ht_ne : t.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      rcases Set.mem_iUnion₂.mp (hcov hx₀) with ⟨y, hy, _⟩
      exact ⟨y, hy⟩
    let δ : ℝ := t.inf' ht_ne fun y ↦ r y / 2
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff ht_ne).mpr fun y hy ↦ half_pos (hr_pos y (htK y hy))
    refine ⟨δ, hδ_pos, fun x hx z hz ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨y, hy, hxy⟩
    have hδ_le : δ ≤ r y / 2 := Finset.inf'_le (fun y ↦ r y / 2) hy
    refine hr_sub y (htK y hy) (Metric.mem_ball.mpr ?_)
    calc
      dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ < δ + r y / 2 := add_lt_add (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hxy)
      _ ≤ r y / 2 + r y / 2 := add_le_add_left hδ_le _
      _ = r y := add_halves (r y)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma nonempty_cle_euclideanSpace_of_finrank_eq (V : Submodule ℝ X)
    [FiniteDimensional ℝ V] {k : ℕ} (hk : Module.finrank ℝ V = k) :
    Nonempty (V ≃L[ℝ] EuclideanSpace ℝ (Fin k)) := by
  have heq : Module.finrank ℝ V = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [hk, finrank_euclideanSpace_fin]
  exact ⟨(LinearEquiv.ofFinrankEq V (EuclideanSpace ℝ (Fin k)) heq).toContinuousLinearEquiv⟩

/-- **Projection-Pair Universal Approximation Bridge**: given a compact subset `K ⊆ X`, an operator
`T : X → Y`, finite-dimensional subspaces `E_n ≤ X` and `E_m ≤ Y` with coordinate equivalences
`φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)` and `φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)`, a
continuous domain projection `P_n : X → X` on `K` into `E_n` with `‖T x - T (P_n x)‖ < ε / 3`, and
a continuous codomain projection `P_m : Y → Y` on `T '' (P_n '' K)` into `E_m` with error `< ε / 3`,
there exists a single-hidden-layer `Real.sigmoid` network approximating `T` within `ε` on `K`. -/
theorem exists_singleHiddenLayerVec_approx_of_proj_pair
    {K : Set X} (hK : IsCompact K) {T : X → Y}
    {n m : ℕ} {E_n : Submodule ℝ X} {E_m : Submodule ℝ Y}
    {P_n : X → X} (hPn_cont : ContinuousOn P_n K) (hPn_mem : ∀ x ∈ K, P_n x ∈ E_n)
    (hT_cont : ContinuousOn T (P_n '' K)) {ε : ℝ} (hε : 0 < ε)
    (hTPn_near : ∀ x ∈ K, ‖T x - T (P_n x)‖ < ε / 3)
    {P_m : Y → Y} (hPm_cont : ContinuousOn P_m (T '' (P_n '' K)))
    (hPm_mem : ∀ y ∈ T '' (P_n '' K), P_m y ∈ E_m)
    (hPm_near : ∀ y ∈ T '' (P_n '' K), ‖y - P_m y‖ < ε / 3)
    (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ),
      ∀ x (hx : x ∈ K),
        ‖T x - (φ_m.symm
          (realizeEuclid (singleHiddenLayerVec W₁ b₁ W₂ b₂)
            Real.sigmoid (rfl : _ = n) (rfl : _ = m) (φ_n ⟨P_n x, hPn_mem x hx⟩)) : Y)‖ < ε := by
  classical
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let pK : K → E_n := fun x ↦ ⟨P_n x.1, hPn_mem x.1 x.2⟩
  have hpK_cont : Continuous pK :=
    (hPn_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk
      fun x ↦ hPn_mem x.1 x.2
  let K_n : Set (EuclideanSpace ℝ (Fin n)) := Set.range fun x : K ↦ φ_n (pK x)
  have hKn_compact : IsCompact K_n := isCompact_range (φ_n.continuous.comp hpK_cont)
  let L : Set Y := T '' (P_n '' K)
  let pmSub : Y → E_m := fun y ↦ if hy : P_m y ∈ E_m then ⟨P_m y, hy⟩ else 0
  have hpmSub_coe : ∀ y ∈ L, (pmSub y : Y) = P_m y := fun y hy ↦ by
    simp only [pmSub, hPm_mem y hy, ↓reduceDIte]
  have hpmSub_cont : ContinuousOn pmSub L :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (hPm_cont.congr fun y hy ↦ hpmSub_coe y hy)
  let F_nm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ φ_m (pmSub (T (φ_n.symm u : X)))
  have hsymm_maps : Set.MapsTo (fun u : EuclideanSpace ℝ (Fin n) ↦ (φ_n.symm u : X))
      K_n (P_n '' K) := by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨x.1, x.2, rfl⟩
  have hF_cont : ContinuousOn F_nm K_n := by
    refine φ_m.continuous.comp_continuousOn ?_
    refine hpmSub_cont.comp ?_ ?_
    · exact hT_cont.comp (continuous_subtype_val.comp φ_n.symm.continuous).continuousOn hsymm_maps
    · exact (Set.mapsTo_image T (P_n '' K)).comp hsymm_maps
  let M : ℝ := ‖(φ_m.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] E_m)‖
  have hM_nonneg : 0 ≤ M := norm_nonneg (φ_m.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] E_m)
  let η : ℝ := (ε / 3) / (M + 1)
  have hη_pos : 0 < η := div_pos (by positivity) (by linarith)
  obtain ⟨N, W₁, b₁, W₂, b₂, hNN⟩ :=
    exists_singleHiddenLayerVec_sigmoid_approx_compact hKn_compact hF_cont hη_pos
  refine ⟨N, W₁, b₁, W₂, b₂, fun x hx ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin n) := φ_n ⟨P_n x, hPn_mem x hx⟩
  have hu_mem : u ∈ K_n := ⟨⟨x, hx⟩, rfl⟩
  have hyL : T (P_n x) ∈ L := ⟨P_n x, ⟨x, hx, rfl⟩, rfl⟩
  have hF_eq : (φ_m.symm (F_nm u) : Y) = P_m (T (P_n x)) := by
    dsimp [F_nm, u]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact hpmSub_coe (T (P_n x)) hyL
  let netVal : EuclideanSpace ℝ (Fin m) :=
    realizeEuclid (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid (rfl : _ = n) (rfl : _ = m) u
  have h1 : ‖T x - T (P_n x)‖ < ε / 3 := hTPn_near x hx
  have h2 : ‖T (P_n x) - P_m (T (P_n x))‖ < ε / 3 := hPm_near (T (P_n x)) hyL
  have h3 : ‖P_m (T (P_n x)) - (φ_m.symm netVal : Y)‖ < ε / 3 := by
    rw [← hF_eq, ← Submodule.coe_sub, Submodule.norm_coe, ← map_sub]
    have hle : ‖φ_m.symm (F_nm u - netVal)‖ ≤ M * ‖F_nm u - netVal‖ :=
      (φ_m.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] E_m).le_opNorm (F_nm u - netVal)
    have hlt_η : ‖F_nm u - netVal‖ < η := by
      rw [norm_sub_rev]
      exact hNN u hu_mem
    have hM1 : (M + 1) * η = ε / 3 := mul_div_cancel₀ (ε / 3) (by linarith)
    calc
      ‖φ_m.symm (F_nm u - netVal)‖ ≤ M * ‖F_nm u - netVal‖ := hle
      _ ≤ M * η := mul_le_mul_of_nonneg_left hlt_η.le hM_nonneg
      _ < (M + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη_pos
      _ = ε / 3 := hM1
  calc
    ‖T x - (φ_m.symm netVal : Y)‖
      ≤ ‖T x - T (P_n x)‖ + ‖T (P_n x) - (φ_m.symm netVal : Y)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖T x - T (P_n x)‖ + (‖T (P_n x) - P_m (T (P_n x))‖ +
          ‖P_m (T (P_n x)) - (φ_m.symm netVal : Y)‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
    _ = ε := by ring

private lemma leraySchauderUniversal_of_uniformContinuousOn_singleHiddenLayer
    {T : X → Y} {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hT_cont : Continuous T) (hT_uc : UniformContinuousOn T U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y) (V : Set X) (P_n : X → E_n),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Nonempty (E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)) ∧
      IsOpen V ∧ K ⊆ V ∧ ContinuousOn P_n V ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ (f_nm : ANN) (hin : f_nm.inDim = n) (hout : f_nm.outDim = m),
          f_nm.hiddenLength = 1 ∧
          ∀ x ∈ K,
            ‖T x -
              (φ_m.symm (realizeEuclid f_nm Real.sigmoid hin hout (φ_n (P_n x))) : Y)‖ < ε := by
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hT_uc (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hball_U⟩ := exists_pos_ball_subset_of_isCompact_isOpen hK hU hKU
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨E_n, hEn_fin, O₁, P_n_raw, hO₁_open, hKO₁, hPn_cont_O₁, hPn_mem_all, hPn_lt⟩ :=
    Dynamics.exists_schauderProjection_of_isCompact hK hδ
  have hPn_cont : ContinuousOn P_n_raw K := hPn_cont_O₁.mono hKO₁
  let L : Set Y := T '' (P_n_raw '' K)
  have hL_compact : IsCompact L := (hK.image_of_continuousOn hPn_cont).image hT_cont
  obtain ⟨E_m, hEm_fin, O₂, P_m_raw, _, hLO₂, hPm_cont_O₂, hPm_mem_all, hPm_lt⟩ :=
    Dynamics.exists_schauderProjection_of_isCompact hL_compact (by positivity : 0 < ε / 3)
  let n : ℕ := Module.finrank ℝ E_n
  let m : ℕ := Module.finrank ℝ E_m
  let P_n : X → E_n := fun x ↦ ⟨P_n_raw x, hPn_mem_all x⟩
  have hPn_map_cont : ContinuousOn P_n O₁ :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hPn_cont_O₁
  refine ⟨n, m, E_n, E_m, O₁, P_n, hEn_fin, hEm_fin,
    nonempty_cle_euclideanSpace_of_finrank_eq E_n rfl,
    nonempty_cle_euclideanSpace_of_finrank_eq E_m rfl,
    hO₁_open, hKO₁, hPn_map_cont, fun φ_n φ_m ↦ ?_⟩
  have hTPn_near : ∀ x ∈ K, ‖T x - T (P_n_raw x)‖ < ε / 3 := fun x hx ↦ by
    have hdist : dist (P_n_raw x) x < δ := by
      rw [dist_eq_norm]
      exact hPn_lt x (hKO₁ hx)
    have hPn_U : P_n_raw x ∈ U :=
      hball_U x hx (Metric.mem_ball.mpr (hdist.trans_le (min_le_right _ _)))
    have hdist₁ : dist x (P_n_raw x) < δ₁ := by
      rw [dist_comm]
      exact hdist.trans_le (min_le_left _ _)
    simpa [dist_eq_norm] using huc x (hKU hx) (P_n_raw x) hPn_U hdist₁
  have hPm_near : ∀ y ∈ L, ‖y - P_m_raw y‖ < ε / 3 := fun y hy ↦ by
    rw [norm_sub_rev]
    exact hPm_lt y (hLO₂ hy)
  obtain ⟨N, W₁, b₁, W₂, b₂, happrox⟩ :=
    exists_singleHiddenLayerVec_approx_of_proj_pair hK hPn_cont
      (fun x _ ↦ hPn_mem_all x) hT_cont.continuousOn hε hTPn_near
      (hPm_cont_O₂.mono hLO₂) (fun y _ ↦ hPm_mem_all y) hPm_near φ_n φ_m
  refine ⟨singleHiddenLayerVec W₁ b₁ W₂ b₂, (rfl : _ = n), (rfl : _ = m),
    hiddenLength_singleHiddenLayerVec W₁ b₁ W₂ b₂, fun x hx ↦ happrox x hx⟩

/-- **Leray–Schauder Universal Approximation under Neighborhood Uniform Continuity**
(`Theorem 2.1`): if `T : X → Y` is continuous between real normed spaces and
uniformly continuous on an open neighborhood `U` of a compact subset `K ⊆ X`, then for every
`ε > 0` there exist dimensions `n, m : ℕ`, finite-dimensional subspaces `E_n ≤ X` and `E_m ≤ Y`
isomorphic to `ℝ^n` and `ℝ^m`, an open neighborhood `V` of `K`, and a nonlinear projection
`P_n : X → E_n` continuous on `V` such that for any continuous linear isomorphisms `φ_n` and `φ_m`,
some feedforward neural network `f_nm` approximates `T` within `ε` uniformly on `K` via
`φ_m⁻¹ ∘ f_nm ∘ φ_n ∘ P_n`. -/
theorem leraySchauderUniversal_of_uniformContinuousOn
    {T : X → Y} {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hT_cont : Continuous T) (hT_uc : UniformContinuousOn T U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y) (V : Set X) (P_n : X → E_n),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Nonempty (E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)) ∧
      IsOpen V ∧ K ⊆ V ∧ ContinuousOn P_n V ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ (f_nm : ANN) (hin : f_nm.inDim = n) (hout : f_nm.outDim = m),
          ∀ x ∈ K,
            ‖T x -
              (φ_m.symm (realizeEuclid f_nm Real.sigmoid hin hout (φ_n (P_n x))) : Y)‖ < ε := by
  obtain ⟨n, m, E_n, E_m, V, P_n, hEn, hEm, hcle_n, hcle_m, hV_open, hKV, hPn, hnet⟩ :=
    leraySchauderUniversal_of_uniformContinuousOn_singleHiddenLayer hK hU hKU hT_cont hT_uc hε
  refine ⟨n, m, E_n, E_m, V, P_n, hEn, hEm, hcle_n, hcle_m, hV_open, hKV, hPn, fun φ_n φ_m ↦ ?_⟩
  obtain ⟨f_nm, hin, hout, _, happrox⟩ := hnet φ_n φ_m
  exact ⟨f_nm, hin, hout, happrox⟩

/-- **Single-Hidden-Layer Leray–Schauder Universal Approximation Theorem (`Corollary 2.3`)**: for
any continuous (possibly nonlinear) operator `T : X → Y` between real normed spaces, any compact
subset `K ⊆ X`, and any `ε > 0`, there exist `n, m : ℕ`, finite-dimensional subspaces `E_n ≤ X`
and `E_m ≤ Y` isomorphic to `ℝ^n` and `ℝ^m`, an open neighborhood `V` of `K`, and a map
`P_n : X → E_n` continuous on `V` such that for any continuous linear isomorphisms `φ_n` and `φ_m`,
there exists a single-hidden-layer `Real.sigmoid` network `f_nm` (`f_nm.hiddenLength = 1`)
uniformly approximating `T` within `ε` on `K`. -/
theorem leraySchauderUniversal_singleHiddenLayer
    {T : X → Y} {K : Set X}
    (hK : IsCompact K) (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y) (V : Set X) (P_n : X → E_n),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Nonempty (E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)) ∧
      IsOpen V ∧ K ⊆ V ∧ ContinuousOn P_n V ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ (f_nm : ANN) (hin : f_nm.inDim = n) (hout : f_nm.outDim = m),
          f_nm.hiddenLength = 1 ∧
          ∀ x ∈ K,
            ‖T x -
              (φ_m.symm (realizeEuclid f_nm Real.sigmoid hin hout (φ_n (P_n x))) : Y)‖ < ε := by
  obtain ⟨U, ψ, hU, hKU, hψ_cont, hψ_uc, hTψ⟩ :=
    exists_uniformContinuousOn_nhds_approx_compact hK hT.continuousOn (half_pos hε)
  obtain ⟨n, m, E_n, E_m, V, P_n, hEn, hEm, hcle_n, hcle_m, hV_open, hKV, hPn, hnet⟩ :=
    leraySchauderUniversal_of_uniformContinuousOn_singleHiddenLayer hK hU hKU hψ_cont hψ_uc
      (half_pos hε)
  refine ⟨n, m, E_n, E_m, V, P_n, hEn, hEm, hcle_n, hcle_m, hV_open, hKV, hPn, fun φ_n φ_m ↦ ?_⟩
  obtain ⟨f_nm, hin, hout, hlen, hψ_approx⟩ := hnet φ_n φ_m
  refine ⟨f_nm, hin, hout, hlen, fun x hx ↦ ?_⟩
  calc
    ‖T x - (φ_m.symm (realizeEuclid f_nm Real.sigmoid hin hout (φ_n (P_n x))) : Y)‖
      ≤ ‖T x - ψ x‖ +
          ‖ψ x - (φ_m.symm (realizeEuclid f_nm Real.sigmoid hin hout (φ_n (P_n x))) : Y)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hTψ x hx) (hψ_approx x hx)
    _ = ε := add_halves ε

/-- **Leray–Schauder Universal Approximation Theorem (`Theorem 2.2`)**:
for any continuous (possibly nonlinear) operator `T : X → Y` between real normed spaces, any compact
subset `K ⊆ X`, and any `ε > 0`, there exist `n, m : ℕ`, finite-dimensional subspaces `E_n ≤ X`
and `E_m ≤ Y` isomorphic to `ℝ^n` and `ℝ^m`, an open neighborhood `V` of `K`, and a map
`P_n : X → E_n` continuous on `V` such that for any continuous linear isomorphisms `φ_n` and `φ_m`,
some feedforward neural network `f_nm` approximates `T` within `ε` on `K`. -/
theorem leraySchauderUniversal
    {T : X → Y} {K : Set X}
    (hK : IsCompact K) (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y) (V : Set X) (P_n : X → E_n),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Nonempty (E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)) ∧
      IsOpen V ∧ K ⊆ V ∧ ContinuousOn P_n V ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ (f_nm : ANN) (hin : f_nm.inDim = n) (hout : f_nm.outDim = m),
          ∀ x ∈ K,
            ‖T x -
              (φ_m.symm (realizeEuclid f_nm Real.sigmoid hin hout (φ_n (P_n x))) : Y)‖ < ε := by
  obtain ⟨n, m, E_n, E_m, V, P_n, hEn, hEm, hcle_n, hcle_m, hV_open, hKV, hPn, hnet⟩ :=
    leraySchauderUniversal_singleHiddenLayer hK hT hε
  refine ⟨n, m, E_n, E_m, V, P_n, hEn, hEm, hcle_n, hcle_m, hV_open, hKV, hPn, fun φ_n φ_m ↦ ?_⟩
  obtain ⟨f_nm, hin, hout, _, happrox⟩ := hnet φ_n φ_m
  exact ⟨f_nm, hin, hout, happrox⟩

end UniversalApproximation

end Papers.arxiv_2406_12264
