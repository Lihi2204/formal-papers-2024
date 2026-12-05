module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, Claudia Totzeck,
   "Localized KBO with genetic dynamics for multi-modal optimization", arXiv:2411.04840,
   https://arxiv.org/abs/2411.04840. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ConsensusBased.LaplacePrinciple
public import PaperLib.Optimization.GlobalOptimization.ParticleSwarm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Localized Two-Population GKBO Model, Voronoi Clusters, and Localized Laplace Principle

Lean 4 formalization of Sections 1--2.1 of Federica Ferrarese and Claudia Totzeck, *Localized KBO
with genetic dynamics for multi-modal optimization* (`arXiv:2411.04840v1`), inside
`namespace Papers.arxiv_2411_04840` on `EuclideanSpace ℝ (Fin d)`:
1. **Labels and unlocalized GKBO updates**: `labelVal` (`false ↦ 0`, `true ↦ 1`),
   `followerLeaderWeight_apply`, and `gkboBinaryUpdate`.
2. **Two-population densities**: `subpopMass`, `normalizedSubpopDensity`, `totalPopDensity`, mass
   normalizations, and convex decomposition $g = \rho_0 f_0 + \rho_1 f_1$.
3. **Leader Voronoi clusters**: `closedLeaderCluster`, tie-broken `leaderCluster`, measurability,
   convexity, unique partition membership, `leaderClusterIdx` via `ParticleSwarm.bestParticleIdx`,
   and $\mathcal{C}_0 = \mathbb{R}^d$ for $J_c = 1$.
4. **Localized consensus and Laplace principle**: `densityMeasure`, `clusterConsensus`,
   `localizedConsensus`, cell invariance, $J_c = 1$ reduction, cluster convergence ($\alpha \to
   \infty$), and the repaired logarithmic Laplace principle.

## Main declarations

- `Papers.arxiv_2411_04840.labelVal`, `followerLeaderWeight_apply`, `gkboBinaryUpdate`,
  `subpopMass`, `normalizedSubpopDensity`, `totalPopDensity`,
  `integral_normalizedSubpopDensity_eq_one`, `integral_totalPopDensity_eq_add_subpopMass`,
  `integral_totalPopDensity_eq_one`, `totalPopDensity_eq_convex_comb`.
- `Papers.arxiv_2411_04840.closedLeaderCluster`, `leaderCluster`, `mem_closedLeaderCluster_iff`,
  `mem_leaderCluster_iff`, `existsUnique_mem_leaderCluster`, `leaderClusterIdx`,
  `mem_leaderCluster_iff_leaderClusterIdx_eq`, `dist_leaderClusterIdx_le`,
  `leaderCluster_fin_one`.
- `Papers.arxiv_2411_04840.densityMeasure`, `clusterConsensus`,
  `clusterConsensus_eq_div_integral`,
  `localizedConsensus`, `localizedConsensus_eq_clusterConsensus`,
  `localizedConsensus_eq_clusterConsensus_idx`, `clusterConsensus_mem_leaderCluster`,
  `localizedConsensus_fin_one`, `localizedConsensus_fin_one_eq_div_integral`,
  `tendsto_clusterConsensus_atTop_of_unique_min`,
  `tendsto_neg_inv_mul_log_integral_gibbs_of_isMinOn`,
  `tendsto_neg_inv_mul_log_integral_gibbs`.

## Source correspondence

Anchored to `arxiv_FF_CT.tex`:
- Sections 1--2 (`\label{sec:intro}`, `\eqref{eq:GKBO_binary}`,
  `\eqref{eq:def_f}`, lines 112--149): `labelVal`, `followerLeaderWeight_apply`, `gkboBinaryUpdate`,
  `subpopMass`, `normalizedSubpopDensity`, `totalPopDensity`.
- Section 2.1 (`\eqref{eq:C_k}`, `\eqref{eq:x_tot_lead}`, `\eqref{eq:x_tot}`, `\eqref{eq:laplace}`,
  lines 156--178): `closedLeaderCluster`, `leaderCluster`, `leaderClusterIdx`, `densityMeasure`,
  `clusterConsensus`, `localizedConsensus`, `tendsto_clusterConsensus_atTop_of_unique_min`,
  `tendsto_neg_inv_mul_log_integral_gibbs`.

## Formalization Notes

- Display `\eqref{eq:laplace}` (Section 2.1, line 177) omits $\log$ before $\int_{\mathbb{R}^d}
  e^{-\alpha \mathcal{E}(x)} g(x, t)\,dx$. Restoring `Real.log` recovers the Laplace principle
  (`tendsto_neg_inv_mul_log_integral_gibbs`); see `DiffusionAndInteractions.lean` for compiling
  counterexamples on `uniformCubeDensity`.
-/

@[expose] public section

namespace Papers.arxiv_2411_04840

open Filter Function MeasureTheory Set WithLp PaperLib
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Binary Leadership Labels and Unlocalized GKBO Updates (`\eqref{eq:GKBO_binary}`) -/
section Labels
/-- Real indicator $\lambda \in \{0, 1\}$ for binary label `b : Bool` (`false ↦ 0`, `true ↦ 1`). -/
noncomputable def labelVal (b : Bool) : ℝ := if b then 1 else 0
lemma labelVal_def (b : Bool) : labelVal b = if b then 1 else 0 := rfl
@[simp, grind =] theorem labelVal_false : labelVal false = 0 := rfl
@[simp, grind =] theorem labelVal_true : labelVal true = 1 := rfl
/-- Every binary label value equals `0` or `1`. -/
theorem labelVal_mem_pair (b : Bool) : labelVal b = 0 ∨ labelVal b = 1 := by cases b <;> simp
/-- Binary label values are nonnegative. -/
theorem zero_le_labelVal (b : Bool) : 0 ≤ labelVal b := by cases b <;> simp
/-- Binary label values are bounded above by `1`. -/
theorem labelVal_le_one (b : Bool) : labelVal b ≤ 1 := by cases b <;> simp
@[simp, grind =] theorem labelVal_sq_eq (b : Bool) : labelVal b ^ 2 = labelVal b := by
  cases b <;> simp
@[simp, grind =] theorem one_sub_labelVal_sq_eq (b : Bool) :
    (1 - labelVal b) ^ 2 = 1 - labelVal b := by cases b <;> norm_num
/-- Asymmetric follower-leader weight $\lambda_* (1 - \lambda)$ equals `1` iff `!b && b_star`. -/
theorem followerLeaderWeight_apply (b b_star : Bool) :
    labelVal b_star * (1 - labelVal b) = if !b && b_star then 1 else 0 := by
  cases b <;> cases b_star <;> norm_num
end Labels

section GKBOUpdate
variable {d : ℕ} (ν_F ν_L σ_F : ℝ)
  (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (xHat x x_star ξ : EuclideanSpace ℝ (Fin d))
/-- Unlocalized two-population GKBO binary interaction map sending `(x, x_star)` with labels
`(b, b_star)` and noise realization `ξ` to `(x', x_star)`. -/
noncomputable def gkboBinaryUpdate (b b_star : Bool) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (x + (labelVal b_star * (1 - labelVal b)) • (ν_F • (x_star - x) + σ_F • D x ξ) +
    labelVal b • (ν_L • (xHat - x)), x_star)
lemma gkboBinaryUpdate_def (b b_star : Bool) :
    gkboBinaryUpdate ν_F ν_L σ_F D xHat x x_star ξ b b_star =
      (x + (labelVal b_star * (1 - labelVal b)) • (ν_F • (x_star - x) + σ_F • D x ξ) +
        labelVal b • (ν_L • (xHat - x)), x_star) := rfl
@[simp, grind =] theorem gkboBinaryUpdate_snd (b b_star : Bool) :
    (gkboBinaryUpdate ν_F ν_L σ_F D xHat x x_star ξ b b_star).2 = x_star := rfl
@[simp, grind =] theorem gkboBinaryUpdate_false_true :
    gkboBinaryUpdate ν_F ν_L σ_F D xHat x x_star ξ false true =
      (x + (ν_F • (x_star - x) + σ_F • D x ξ), x_star) := by simp [gkboBinaryUpdate_def]
@[simp, grind =] theorem gkboBinaryUpdate_false_false :
    gkboBinaryUpdate ν_F ν_L σ_F D xHat x x_star ξ false false = (x, x_star) := by
  simp [gkboBinaryUpdate_def]
@[simp, grind =] theorem gkboBinaryUpdate_true (b_star : Bool) :
    gkboBinaryUpdate ν_F ν_L σ_F D xHat x x_star ξ true b_star =
      (x + ν_L • (xHat - x), x_star) := by simp [gkboBinaryUpdate_def]
end GKBOUpdate

/-! ### 2. Two-Population Kinetic Densities (`\eqref{eq:def_f}`) -/
section PopulationDensities
variable {d : ℕ}
/-- Total mass $\rho_\lambda = \int f(x, \lambda)\,dx$ of subpopulation `b : Bool`. -/
noncomputable def subpopMass (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ) (b : Bool) : ℝ := ∫ x, f x b
lemma subpopMass_def (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ) (b : Bool) :
    subpopMass f b = ∫ x, f x b := rfl
/-- Nonnegativity of `subpopMass` when `f · b` is pointwise nonnegative. -/
theorem subpopMass_nonneg {f : EuclideanSpace ℝ (Fin d) → Bool → ℝ} {b : Bool}
    (hf : ∀ x, 0 ≤ f x b) : 0 ≤ subpopMass f b := integral_nonneg hf
/-- Mass-normalized subpopulation density $f_\lambda(x) = f(x, \lambda) / \rho_\lambda$. -/
noncomputable def normalizedSubpopDensity (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ) (b : Bool)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := f x b / subpopMass f b
lemma normalizedSubpopDensity_def (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ) (b : Bool)
    (x : EuclideanSpace ℝ (Fin d)) : normalizedSubpopDensity f b x = f x b / subpopMass f b := rfl
/-- Pointwise nonnegativity of `normalizedSubpopDensity` for a nonnegative subpopulation density. -/
theorem normalizedSubpopDensity_nonneg {f : EuclideanSpace ℝ (Fin d) → Bool → ℝ} {b : Bool}
    (hf : ∀ x, 0 ≤ f x b) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ normalizedSubpopDensity f b x :=
  div_nonneg (hf x) (subpopMass_nonneg hf)
/-- Whenever `subpopMass f b ≠ 0`, `normalizedSubpopDensity f b` integrates to `1`. -/
theorem integral_normalizedSubpopDensity_eq_one {f : EuclideanSpace ℝ (Fin d) → Bool → ℝ}
    {b : Bool} (hm : subpopMass f b ≠ 0) : ∫ x, normalizedSubpopDensity f b x = 1 := by
  simp_rw [normalizedSubpopDensity_def]; rw [integral_div, ← subpopMass_def, div_self hm]
/-- Total marginal spatial density $g(x) = f(x, 0) + f(x, 1)$. -/
noncomputable def totalPopDensity (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := f x false + f x true
lemma totalPopDensity_def (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : totalPopDensity f x = f x false + f x true := rfl
/-- Equivalence of `totalPopDensity` with the finite sum over `Bool`. -/
theorem totalPopDensity_eq_sum (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : totalPopDensity f x = ∑ b : Bool, f x b := by
  rw [Fintype.sum_bool, add_comm, totalPopDensity_def]
/-- Nonnegativity of `totalPopDensity` when `f` is nonnegative in both labels. -/
theorem totalPopDensity_nonneg {f : EuclideanSpace ℝ (Fin d) → Bool → ℝ}
    (hf : ∀ x b, 0 ≤ f x b) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ totalPopDensity f x :=
  add_nonneg (hf x false) (hf x true)
/-- The integral of `totalPopDensity f` equals `subpopMass f false + subpopMass f true`. -/
theorem integral_totalPopDensity_eq_add_subpopMass {f : EuclideanSpace ℝ (Fin d) → Bool → ℝ}
    (hf₀ : Integrable (fun x ↦ f x false)) (hf₁ : Integrable (fun x ↦ f x true)) :
    ∫ x, totalPopDensity f x = subpopMass f false + subpopMass f true := by
  simp_rw [totalPopDensity_def]; rw [integral_add hf₀ hf₁, ← subpopMass_def, ← subpopMass_def]
/-- When integrable marginals have masses summing to `1`, `totalPopDensity` integrates to `1`. -/
theorem integral_totalPopDensity_eq_one {f : EuclideanSpace ℝ (Fin d) → Bool → ℝ}
    (hf₀ : Integrable (fun x ↦ f x false)) (hf₁ : Integrable (fun x ↦ f x true))
    (hmass : subpopMass f false + subpopMass f true = 1) : ∫ x, totalPopDensity f x = 1 := by
  rw [integral_totalPopDensity_eq_add_subpopMass hf₀ hf₁, hmass]
/-- Decomposition of `totalPopDensity` as a mass-weighted sum of `normalizedSubpopDensity`. -/
theorem totalPopDensity_eq_convex_comb {f : EuclideanSpace ℝ (Fin d) → Bool → ℝ}
    (hm₀ : subpopMass f false ≠ 0) (hm₁ : subpopMass f true ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    totalPopDensity f x = subpopMass f false * normalizedSubpopDensity f false x +
      subpopMass f true * normalizedSubpopDensity f true x := by
  rw [totalPopDensity_def, normalizedSubpopDensity_def, normalizedSubpopDensity_def,
    mul_div_cancel₀ _ hm₀, mul_div_cancel₀ _ hm₁]
end PopulationDensities

/-! ### 3. Leader Voronoi Clusters and Lowest-Index Tie-Breaking (`\eqref{eq:C_k}`) -/
section LeaderClustersExplicit
variable {d J_c : ℕ} (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
/-- Closed Voronoi cluster associated with `leaders k`, via `Metric.powerCell leaders 0 k`. -/
noncomputable def closedLeaderCluster (k : Fin J_c) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.powerCell leaders 0 k
lemma closedLeaderCluster_def (k : Fin J_c) :
    closedLeaderCluster leaders k = Metric.powerCell leaders 0 k := rfl
/-- Lowest-index tie-broken Voronoi cluster $\mathcal{C}_k$ via `Metric.lexLaguerreCell`. -/
noncomputable def leaderCluster (k : Fin J_c) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.lexLaguerreCell leaders 0 k
lemma leaderCluster_def (k : Fin J_c) :
    leaderCluster leaders k = Metric.lexLaguerreCell leaders 0 k := rfl
/-- Every tie-broken leader cluster is Borel measurable. -/
theorem measurableSet_leaderCluster (k : Fin J_c) : MeasurableSet (leaderCluster leaders k) :=
  Metric.measurableSet_lexLaguerreCell leaders 0 k
/-- Distinct tie-broken leader clusters are pairwise disjoint. -/
theorem pairwise_disjoint_leaderCluster : Pairwise (Disjoint on leaderCluster leaders) :=
  Metric.pairwise_disjoint_lexLaguerreCell leaders 0
end LeaderClustersExplicit

section LeaderClustersPos
variable {d J_c : ℕ} [NeZero J_c] (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
/-- For `J_c ≥ 1`, the tie-broken leader clusters cover `EuclideanSpace ℝ (Fin d)`. -/
theorem iUnion_leaderCluster : ⋃ k : Fin J_c, leaderCluster leaders k = Set.univ :=
  Metric.iUnion_lexLaguerreCell leaders 0
/-- For `J_c ≥ 1`, every agent `x` belongs to a unique leader cluster `leaderCluster leaders k`. -/
theorem existsUnique_mem_leaderCluster (x : EuclideanSpace ℝ (Fin d)) :
    ∃! k : Fin J_c, x ∈ leaderCluster leaders k := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp ((iUnion_leaderCluster leaders).symm ▸ mem_univ x)
  exact ⟨k, hk, fun j hj ↦ by_contra fun hjk ↦
    Set.disjoint_left.mp (pairwise_disjoint_leaderCluster leaders hjk) hj hk⟩
/-- Canonical cluster index `k : Fin J_c` assigned to `x` via `ParticleSwarm.bestParticleIdx`. -/
noncomputable def leaderClusterIdx (x : EuclideanSpace ℝ (Fin d)) : Fin J_c :=
  ParticleSwarm.bestParticleIdx (dist x) leaders
lemma leaderClusterIdx_def (x : EuclideanSpace ℝ (Fin d)) :
    leaderClusterIdx leaders x = ParticleSwarm.bestParticleIdx (dist x) leaders := rfl
/-- The leader at `leaderClusterIdx leaders x` minimizes distance to `x` across `Fin J_c`. -/
theorem dist_leaderClusterIdx_le (x : EuclideanSpace ℝ (Fin d)) (j : Fin J_c) :
    dist x (leaders (leaderClusterIdx leaders x)) ≤ dist x (leaders j) :=
  ParticleSwarm.f_bestParticleIdx_le (dist x) leaders j
end LeaderClustersPos

section LeaderClustersIff
variable {d J_c : ℕ}
@[simp, grind =] theorem mem_closedLeaderCluster_iff
    {leaders : Fin J_c → EuclideanSpace ℝ (Fin d)} {k : Fin J_c} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedLeaderCluster leaders k ↔ ∀ j : Fin J_c, dist x (leaders k) ≤ dist x (leaders j) := by
  simp only [closedLeaderCluster_def, Metric.mem_powerCell_iff, Pi.zero_apply,
    Metric.laguerrePower_zero, sq_le_sq₀ dist_nonneg dist_nonneg]
/-- Exact distance and lowest-index tie-breaking characterization of `leaderCluster`. -/
@[simp, grind =] theorem mem_leaderCluster_iff {leaders : Fin J_c → EuclideanSpace ℝ (Fin d)}
    {k : Fin J_c} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ leaderCluster leaders k ↔ (∀ j : Fin J_c, dist x (leaders k) ≤ dist x (leaders j)) ∧
      (∀ j : Fin J_c, j < k → dist x (leaders k) < dist x (leaders j)) := by
  rw [leaderCluster_def, Metric.mem_lexLaguerreCell_iff]
  simp_rw [← closedLeaderCluster_def, mem_closedLeaderCluster_iff]
  exact ⟨fun ⟨hmin, hnot⟩ ↦ ⟨hmin, fun j hj ↦ (hmin j).lt_of_ne fun heq ↦
      hnot j hj fun ℓ ↦ heq.symm.le.trans (hmin ℓ)⟩,
    fun ⟨hmin, hlt⟩ ↦ ⟨hmin, fun j hj hmin_j ↦ (hlt j hj).not_ge (hmin_j k)⟩⟩
/-- Every tie-broken leader cluster is convex. -/
theorem convex_leaderCluster (leaders : Fin J_c → EuclideanSpace ℝ (Fin d)) (k : Fin J_c) :
    Convex ℝ (leaderCluster leaders k) := by
  have heq : leaderCluster leaders k = closedLeaderCluster leaders k ∩
      ⋂ (j : Fin J_c) (_ : j < k), Metric.openPowerHalfSpace (leaders k) 0 (leaders j) 0 := by
    ext x; simp only [mem_inter_iff, mem_leaderCluster_iff, mem_closedLeaderCluster_iff, mem_iInter,
      ← Metric.laguerrePower_lt_iff_mem_openPowerHalfSpace, Metric.laguerrePower_zero,
      sq_lt_sq₀ dist_nonneg dist_nonneg]
  exact heq ▸ (Metric.convex_powerCell leaders 0 k).inter
    (convex_iInter₂ fun j _ ↦ Metric.convex_openPowerHalfSpace (leaders k) 0 (leaders j) 0)
/-- Membership in `leaderCluster leaders k` is equivalent to `leaderClusterIdx leaders x = k`. -/
theorem mem_leaderCluster_iff_leaderClusterIdx_eq [NeZero J_c]
    {leaders : Fin J_c → EuclideanSpace ℝ (Fin d)} {k : Fin J_c} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ leaderCluster leaders k ↔ leaderClusterIdx leaders x = k := by
  rw [mem_leaderCluster_iff, leaderClusterIdx_def, ParticleSwarm.bestParticleIdx_eq_iff]
/-- Every agent `x` belongs to `leaderCluster leaders (leaderClusterIdx leaders x)`. -/
theorem mem_leaderCluster_leaderClusterIdx [NeZero J_c]
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ leaderCluster leaders (leaderClusterIdx leaders x) :=
  mem_leaderCluster_iff_leaderClusterIdx_eq.mpr rfl
@[simp, grind =] theorem leaderCluster_fin_one (leaders : Fin 1 → EuclideanSpace ℝ (Fin d))
    (k : Fin 1) : leaderCluster leaders k = Set.univ := by
  ext x; simp only [mem_leaderCluster_iff, mem_univ, iff_true]
  exact ⟨fun j ↦ by rw [Subsingleton.elim j k],
    fun j hj ↦ (lt_irrefl k (Subsingleton.elim j k ▸ hj)).elim⟩
end LeaderClustersIff

/-! ### 4. Localized Consensus Points and Laplace Principle (`\eqref{eq:x_tot_lead}`) -/
section DensityMeasureAndClusters
variable {d J_c : ℕ}
/-- Measure on `EuclideanSpace ℝ (Fin d)` weighted by a spatial density `g` wrt `volume`. -/
noncomputable def densityMeasure (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
lemma densityMeasure_def (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure g = volume.withDensity fun x ↦ ENNReal.ofReal (g x) := rfl

private lemma densityMeasure_restrict_eq_of_subset {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hBA : B ⊆ A) (hzero : ∀ x ∈ A, x ∉ B → g x = 0) :
    (densityMeasure g).restrict A = (densityMeasure g).restrict B := by
  ext T hT; have hTA := hT.inter hA; have hTB := hT.inter hB
  rw [Measure.restrict_apply hT, Measure.restrict_apply hT, densityMeasure_def,
    withDensity_apply _ hTA, withDensity_apply _ hTB]
  have hsub : T ∩ B ⊆ T ∩ A := inter_subset_inter_right T hBA
  have hnull : ∫⁻ x in (T ∩ A) \ (T ∩ B), ENNReal.ofReal (g x) = 0 :=
    (setLIntegral_congr_fun (hTA.diff hTB) fun x hx ↦ by
      rw [hzero x hx.1.2 fun hxB ↦ hx.2 ⟨hx.1.1, hxB⟩, ENNReal.ofReal_zero]).trans lintegral_zero
  have hle : ∫⁻ x in T ∩ A, ENNReal.ofReal (g x) ≤
      (∫⁻ x in T ∩ B, ENNReal.ofReal (g x)) + ∫⁻ x in (T ∩ A) \ (T ∩ B), ENNReal.ofReal (g x) := by
    conv_lhs => rw [(Set.union_sdiff_cancel hsub).symm]
    exact lintegral_union_le _ _ _
  rw [hnull, add_zero] at hle; exact le_antisymm hle (lintegral_mono_set hsub)

/-- Equivalence between the Lebesgue Gibbs integral and `Optimization.gibbsPartition`. -/
theorem integral_gibbs_eq_gibbsPartition_univ {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEMeasurable g volume) (hg_nonneg : ∀ x, 0 ≤ g x) (α : ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) : ∫ x, Real.exp (-α * E_obj x) * g x =
      Optimization.gibbsPartition (densityMeasure g) Set.univ α E_obj := by
  have huniv := Optimization.gibbsPartition_withDensity_eq (μ := volume) MeasurableSet.univ
    (by rwa [Measure.restrict_univ]) (fun x _ ↦ hg_nonneg x) α E_obj
  simp_rw [setIntegral_univ, Optimization.gibbsWeight_def] at huniv; exact huniv.symm

/-- If `g` is integrable on `S` wrt Lebesgue measure, then `densityMeasure g S ≠ ⊤`. -/
theorem densityMeasure_ne_top_of_integrableOn {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hg : IntegrableOn g S volume) :
    densityMeasure g S ≠ ⊤ := by
  rw [densityMeasure_def, withDensity_apply' _ S]
  exact ((lintegral_mono fun x ↦ Real.ofReal_le_eNorm (g x)).trans_lt hg.2).ne
end DensityMeasureAndClusters

section ClusterAndLocalizedDefs
variable {d J_c : ℕ} (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
  (g : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (E_obj : EuclideanSpace ℝ (Fin d) → ℝ)
/-- Localized cluster consensus centroid $\hat{c}_k$ over `leaderCluster leaders k`. -/
noncomputable def clusterConsensus (k : Fin J_c) : EuclideanSpace ℝ (Fin d) :=
  Optimization.consensusPoint (densityMeasure g) (leaderCluster leaders k) α E_obj
lemma clusterConsensus_def (k : Fin J_c) : clusterConsensus leaders g α E_obj k =
    Optimization.consensusPoint (densityMeasure g) (leaderCluster leaders k) α E_obj := rfl
/-- Piecewise-constant localized consensus field
$\hat{x}(x) = \sum_{k=1}^{J_c} \mathbf{1}_{\mathcal{C}_k}(x)\,\hat{c}_k$. -/
noncomputable def localizedConsensus (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin J_c,
    (leaderCluster leaders k).indicator (fun _ ↦ clusterConsensus leaders g α E_obj k) x
lemma localizedConsensus_def (x : EuclideanSpace ℝ (Fin d)) : localizedConsensus leaders g α E_obj x
    = ∑ k, (leaderCluster leaders k).indicator (fun _ ↦ clusterConsensus leaders g α E_obj k) x :=
  rfl
end ClusterAndLocalizedDefs

section LocalizedConsensusTheorems
variable {d J_c : ℕ}
/-- Explicit Lebesgue integral-ratio representation of `clusterConsensus`. -/
theorem clusterConsensus_eq_div_integral (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (α : ℝ) (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin J_c)
    (hg_meas : AEMeasurable g (volume.restrict (leaderCluster leaders k)))
    (hg_nonneg : ∀ x ∈ leaderCluster leaders k, 0 ≤ g x) : clusterConsensus leaders g α E_obj k =
      (∫ x in leaderCluster leaders k, Real.exp (-α * E_obj x) * g x)⁻¹ •
        ∫ x in leaderCluster leaders k, (Real.exp (-α * E_obj x) * g x) • x := by
  rw [clusterConsensus_def, densityMeasure_def, Optimization.consensusPoint_withDensity_eq
    (measurableSet_leaderCluster leaders k) hg_meas hg_nonneg]
  simp_rw [Optimization.gibbsWeight_def]
/-- On `leaderCluster leaders k`, `localizedConsensus` evaluates to `clusterConsensus ... k`. -/
theorem localizedConsensus_eq_clusterConsensus {leaders : Fin J_c → EuclideanSpace ℝ (Fin d)}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (E_obj : EuclideanSpace ℝ (Fin d) → ℝ)
    {k : Fin J_c} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ leaderCluster leaders k) :
    localizedConsensus leaders g α E_obj x = clusterConsensus leaders g α E_obj k := by
  rw [localizedConsensus_def, Finset.sum_eq_single k]
  · exact indicator_of_mem hx _
  · exact fun j _ hjk ↦ indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_leaderCluster leaders hjk.symm) hx) _
  · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
/-- For `J_c ≥ 1`, `localizedConsensus` at `x` equals `clusterConsensus` at `leaderClusterIdx`. -/
theorem localizedConsensus_eq_clusterConsensus_idx [NeZero J_c]
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localizedConsensus leaders g α E_obj x =
      clusterConsensus leaders g α E_obj (leaderClusterIdx leaders x) :=
  localizedConsensus_eq_clusterConsensus g α E_obj (mem_leaderCluster_leaderClusterIdx leaders x)
/-- Convex Voronoi-cell invariance of `clusterConsensus` under positive localized Gibbs partition
and moment integrability. -/
theorem clusterConsensus_mem_leaderCluster (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} {E_obj : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin J_c}
    (hZ : 0 < Optimization.gibbsPartition (densityMeasure g) (leaderCluster leaders k) α E_obj)
    (hw : IntegrableOn (Optimization.gibbsWeight α E_obj) (leaderCluster leaders k)
      (densityMeasure g))
    (hx : IntegrableOn (fun x ↦ Optimization.gibbsWeight α E_obj x • x) (leaderCluster leaders k)
      (densityMeasure g)) : clusterConsensus leaders g α E_obj k ∈ leaderCluster leaders k := by
  rw [clusterConsensus_def, leaderCluster_def]; rw [leaderCluster_def] at hZ hw hx
  exact Optimization.consensusPoint_mem_lexLaguerreCell leaders 0 k hZ hw hx
/-- Single-cluster reduction (`J_c = 1`): `localizedConsensus` equals global `consensusPoint`. -/
theorem localizedConsensus_fin_one (leaders : Fin 1 → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (E_obj : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : localizedConsensus leaders g α E_obj x =
      Optimization.consensusPoint (densityMeasure g) Set.univ α E_obj := by
  rw [localizedConsensus_def, Fin.sum_univ_one, clusterConsensus_def, leaderCluster_fin_one,
    indicator_univ]
/-- Explicit global Lebesgue integral-ratio formula in the single-cluster regime `J_c = 1`. -/
theorem localizedConsensus_fin_one_eq_div_integral (leaders : Fin 1 → EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (α : ℝ) (E_obj : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hg_meas : AEMeasurable g volume) (hg_nonneg : ∀ y, 0 ≤ g y) :
    localizedConsensus leaders g α E_obj x =
      (∫ y, Real.exp (-α * E_obj y) * g y)⁻¹ • ∫ y, (Real.exp (-α * E_obj y) * g y) • y := by
  rw [localizedConsensus_fin_one, densityMeasure_def, Optimization.consensusPoint_withDensity_eq
    MeasurableSet.univ (by rwa [Measure.restrict_univ]) (fun y _ ↦ hg_nonneg y)]
  simp_rw [setIntegral_univ, Optimization.gibbsWeight_def]

/-- **Localized cluster consensus convergence**: if `closure (leaderCluster leaders k ∩ support g)`
is compact, `densityMeasure g (leaderCluster leaders k) ≠ ⊤`, `E_obj` is continuous on
`closure (leaderCluster leaders k ∩ support g)` with unique minimizer `x_min ∈ leaderCluster ...`,
and every ball around `x_min` meets `leaderCluster leaders k` in positive `densityMeasure g`-mass,
then `clusterConsensus leaders g α E_obj k → x_min` as `α → ∞`. -/
theorem tendsto_clusterConsensus_atTop_of_unique_min
    {leaders : Fin J_c → EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {E_obj : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin J_c} {x_min : EuclideanSpace ℝ (Fin d)}
    (hK : IsCompact (closure (leaderCluster leaders k ∩ Function.support g)))
    (hμ : densityMeasure g (leaderCluster leaders k) ≠ ⊤)
    (hcont : ContinuousOn E_obj (closure (leaderCluster leaders k ∩ Function.support g)))
    (hxmin : x_min ∈ leaderCluster leaders k)
    (huniq : ∀ x ∈ closure (leaderCluster leaders k ∩ Function.support g),
      x ≠ x_min → E_obj x_min < E_obj x)
    (hball : ∀ δ > 0, 0 < densityMeasure g (Metric.ball x_min δ ∩ leaderCluster leaders k)) :
    Tendsto (fun α : ℝ ↦ clusterConsensus leaders g α E_obj k) atTop (nhds x_min) := by
  set K := closure (leaderCluster leaders k ∩ Function.support g)
  set S := leaderCluster leaders k ∩ K; have hC_meas := measurableSet_leaderCluster leaders k
  have hS_meas : MeasurableSet S := hC_meas.inter isClosed_closure.measurableSet
  have hcl_eq : closure S = K := le_antisymm
    (isClosed_closure.closure_subset_iff.mpr inter_subset_right)
    (closure_mono fun x hx ↦ ⟨hx.1, subset_closure hx⟩)
  have hrest : (densityMeasure g).restrict (leaderCluster leaders k) =
      (densityMeasure g).restrict S :=
    densityMeasure_restrict_eq_of_subset hC_meas hS_meas inter_subset_left fun x hxC hxS ↦
      by_contra fun hgx ↦ hxS ⟨hxC, subset_closure ⟨hxC, hgx⟩⟩
  have hxmin_K : x_min ∈ K := Metric.mem_closure_iff.mpr fun δ hδ ↦ by
    by_contra! hdisj
    have hBC : MeasurableSet (Metric.ball x_min δ ∩ leaderCluster leaders k) :=
      Metric.isOpen_ball.measurableSet.inter hC_meas
    refine (hball δ hδ).ne' ((withDensity_apply _ hBC).trans
      ((setLIntegral_congr_fun hBC fun y hy ↦ ?_).trans lintegral_zero))
    have hy_ns : y ∉ Function.support g := fun hys ↦
      (hdisj y ⟨hy.2, hys⟩).not_gt (dist_comm y x_min ▸ Metric.mem_ball.mp hy.1)
    rw [Function.notMem_support.mp hy_ns, ENNReal.ofReal_zero]
  simp_rw [clusterConsensus_def, Optimization.consensusPoint_def, Optimization.gibbsPartition_def,
    hrest, ← Optimization.gibbsPartition_def, ← Optimization.consensusPoint_def]
  refine Optimization.tendsto_consensusPoint_atTop_of_unique_min hS_meas (hcl_eq ▸ hK)
    ((measure_mono inter_subset_left).trans_lt hμ.lt_top).ne (hcl_eq ▸ hcont) ⟨hxmin, hxmin_K⟩
    (hcl_eq ▸ huniq) fun δ hδ ↦ ?_
  rw [← Measure.restrict_apply Metric.isOpen_ball.measurableSet, ← hrest,
    Measure.restrict_apply Metric.isOpen_ball.measurableSet]; exact hball δ hδ

/-- **Repaired logarithmic Laplace principle (`IsMinOn` formulation)** on `closure (support g)`. -/
theorem tendsto_neg_inv_mul_log_integral_gibbs_of_isMinOn
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {E_obj : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hg_meas : AEMeasurable g volume) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g (closure (Function.support g)) volume)
    (hcont : ContinuousOn E_obj (closure (Function.support g)))
    (hxStar : xStar ∈ closure (Function.support g))
    (hmin : IsMinOn E_obj (closure (Function.support g)) xStar)
    (hnhds : ∀ U ∈ nhds xStar, 0 < densityMeasure g (U ∩ closure (Function.support g))) :
    Tendsto (fun α : ℝ ↦ -(1 / α) * Real.log (∫ x, Real.exp (-α * E_obj x) * g x))
      atTop (nhds (E_obj xStar)) := by
  set K := closure (Function.support g)
  have hrest : (densityMeasure g).restrict Set.univ = (densityMeasure g).restrict K :=
    densityMeasure_restrict_eq_of_subset MeasurableSet.univ isClosed_closure.measurableSet
      (subset_univ K) fun x _ hxK ↦ Function.notMem_support.mp fun hxs ↦ hxK (subset_closure hxs)
  simp_rw [one_div, fun α ↦ integral_gibbs_eq_gibbsPartition_univ hg_meas hg_nonneg α E_obj,
    Optimization.gibbsPartition_def, hrest, ← Optimization.gibbsPartition_def]
  exact Optimization.tendsto_neg_inv_mul_log_gibbsPartition_of_isMinOn
    isClosed_closure.measurableSet (densityMeasure_ne_top_of_integrableOn hg_int) hcont hxStar
    hmin hnhds

/-- **Repaired logarithmic Laplace principle**: for continuous nonnegative compactly supported `g`
not identically zero and `E_obj` continuous on `closure (support g)`, `-(1 / α) * Real.log (∫ x,
Real.exp (-α * E_obj x) * g x)` converges to `sInf (E_obj '' closure (support g))` as `α → ∞`. -/
theorem tendsto_neg_inv_mul_log_integral_gibbs {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {E_obj : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_compact : IsCompact (closure (Function.support g))) (hg_ne : ∃ x, g x ≠ 0)
    (hE_cont : ContinuousOn E_obj (closure (Function.support g))) :
    Tendsto (fun α : ℝ ↦ -(1 / α) * Real.log (∫ x, Real.exp (-α * E_obj x) * g x))
      atTop (nhds (sInf (E_obj '' closure (Function.support g)))) := by
  set K := closure (Function.support g); obtain ⟨x₀, hx₀⟩ := hg_ne
  have hK_ne : K.Nonempty := ⟨x₀, subset_closure hx₀⟩
  obtain ⟨xStar, hxStar, hmin⟩ := hg_compact.exists_isMinOn hK_ne hE_cont
  have hsInf_eq : sInf (E_obj '' K) = E_obj xStar := by
    refine le_antisymm (csInf_le ⟨E_obj xStar, ?_⟩ ⟨xStar, hxStar, rfl⟩)
      (le_csInf ⟨E_obj xStar, xStar, hxStar, rfl⟩ ?_) <;>
    · rintro _ ⟨y, hy, rfl⟩; exact hmin hy
  rw [hsInf_eq]; obtain ⟨xM, _, hxM⟩ := hg_compact.exists_isMaxOn hK_ne hg_cont.continuousOn
  have hg_int : IntegrableOn g K volume :=
    Integrable.mono' (integrableOn_const (C := g xM) hg_compact.measure_lt_top.ne)
      hg_cont.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hxK ↦
        (Real.norm_of_nonneg (hg_nonneg x)).trans_le (hxM hxK))
  refine tendsto_neg_inv_mul_log_integral_gibbs_of_isMinOn hg_cont.aemeasurable hg_nonneg hg_int
    hE_cont hxStar hmin fun U hU ↦ ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y, hy_supp, hy_dist⟩ := Metric.mem_closure_iff.mp hxStar r hr_pos
  have hgy_pos : 0 < g y := (hg_nonneg y).lt_of_ne' hy_supp
  obtain ⟨δ₂, hδ₂_pos, hδ₂_cont⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt (g y / 2) (half_pos hgy_pos)
  set δ := min (r - dist xStar y) δ₂; have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hy_dist) hδ₂_pos
  have hgz_lb : ∀ z ∈ Metric.ball y δ, g y / 2 ≤ g z := fun z hz ↦ by
    have hd_g := hδ₂_cont ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd_g; linarith
  have hball_sub : Metric.ball y δ ⊆ U ∩ K := fun z hz ↦
    ⟨hr_sub (Metric.mem_ball.mpr (by
      calc dist z xStar ≤ dist z y + dist y xStar := dist_triangle z y xStar
        _ < (r - dist xStar y) + dist xStar y := add_lt_add_of_lt_of_le
            ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)) (dist_comm y xStar).le
        _ = r := sub_add_cancel r (dist xStar y))),
      subset_closure ((half_pos hgy_pos).trans_le (hgz_lb z hz)).ne'⟩
  refine ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hgy_pos)).ne'
    (Metric.measure_ball_pos volume y hδ_pos).ne').trans_le ?_).trans_le (measure_mono hball_sub)
  rw [densityMeasure_def, withDensity_apply _ Metric.isOpen_ball.measurableSet,
    ← setLIntegral_const]
  exact setLIntegral_mono hg_cont.measurable.ennreal_ofReal fun z hz ↦
    ENNReal.ofReal_le_ofReal (hgz_lb z hz)
end LocalizedConsensusTheorems

end Papers.arxiv_2411_04840
