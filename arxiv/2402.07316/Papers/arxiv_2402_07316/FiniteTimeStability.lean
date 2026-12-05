module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.SlowGrowth
public import Papers.arxiv_2402_07316.OneBigNegative

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Finset.Max

/-!
# Finite-Time Swarm Stability (Corollary 15) and Theorem 3 Overview

Formalization of Section 7 Corollary 15 (`\label{corr:fintime}`, L604–606), multi-cluster swarm
partition utilities, openness of the slow-growth mass regimes, and Section 1 Theorem 3
(`theorem3_overview`, L192–199) from `arXiv:2402.07316` (*Bounds on Growth and Impossibility of
Collapse for Point Vortex Systems*) under standard Lean axioms:

* **Swarm partition API**: `swarmIndexEquiv`, `swarmClusterFinset`, `swarmMass`,
  `isSubclusterPartition_swarm`, `subsetMass_swarm`, `orderEmbOfFin_swarmClusterFinset`,
  `subsetOrderMassCondition_swarm`, and `subsetOrderMassCondition_swarm_of_simple`.
* **Compact separation & Grönwall forcing**: `exists_min_dist_on_Icc`,
  `norm_vortexVelocity_sub_le_of_sep`, `norm_clusterCenter_deriv_sub_vortexVelocity_le`, and
  `gronwall_clusterCenter_on_Icc`.
* **Corollary 15**: `finiteTimeStability_of_partition` (for arbitrary
  cluster partitions), `corollary15_orderMass`, `corollary15_simpleMass` (for arbitrary `N`
  clusters with standing nonempty cluster sizes `0 < n i` and collision-free initial positions
  `y₀ ∈ vortexConfigSpace` per Section 1 L118/L126), `corollary15_three_vortices` (for `N = 3`),
  and a concrete mixed-sign 2-cluster non-vacuity witness (`exists_corollary15_witness`), proving
  global existence on `[0, T]`, uniform closeness `‖y t k - x t i‖ ≤ f δ`, and `f δ → 0` as
  `δ → 0⁺`.
* **Section 1 Theorem 3 (`theorem3_overview`)**: openness of `SimpleMassCondition` and
  `OrderMassCondition` (`isOpen_simpleMassCondition`, `isOpen_orderMassCondition`) and the
  four-part overview theorem bundling `movement_bound`, `exists_isolated_collision_cluster`,
  `exists_global_and_bounded_of_oneBigNegative`, and `thm_nocollisions_and_slow_growth`.

## Source correspondence

Compiled source `pointvorticesedited.tex` (`arXiv:2402.07316`):
* Section 1, Theorem 3 (L192–199): `isOpen_simpleMassCondition`, `isOpen_orderMassCondition`,
  `theorem3_overview`.
* Section 7, Corollary 15 (`\label{corr:fintime}`, L604–606): `finiteTimeStability_of_partition`,
  `corollary15_orderMass`, `corollary15_simpleMass`, `corollary15_three_vortices`,
  `exists_corollary15_witness`.

## Formalization Notes

* The statement of Corollary 15 (`pointvorticesedited.tex` L604–605) opens with an arbitrary
  point-vortex system $(m_i, x_i(t))$ on $[0, T]$ and then writes "for each of the three
  vortices" (echoing Corollary 16). The proof applies to any finite number `N` of vortices; we
  formalize both the arbitrary-`N` statements (`corollary15_orderMass`, `corollary15_simpleMass`,
  witnessed at `N = 2` by `exists_corollary15_witness`) and the `N = 3` specialization
  (`corollary15_three_vortices`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Real Set
open scoped Topology

/-! ### Multi-Cluster Swarm Indexing and Mass Conditions -/

section SwarmPartition

/-- Canonical equivalence `(Σ i : Fin N, Fin (n i)) ≃ Fin (∑ i : Fin N, n i)` indexing all
vortices across `N` clusters of sizes `n : Fin N → ℕ`. -/
def swarmIndexEquiv {N : ℕ} (n : Fin N → ℕ) :
    (Σ i : Fin N, Fin (n i)) ≃ Fin (∑ i : Fin N, n i) := finSigmaFinEquiv

/-- Definitional unfolding of `swarmIndexEquiv`. -/
theorem swarmIndexEquiv_def {N : ℕ} (n : Fin N → ℕ) :
    swarmIndexEquiv n = finSigmaFinEquiv := by rfl

/-- Evaluation formula for `swarmIndexEquiv`. -/
@[simp, grind =]
theorem swarmIndexEquiv_apply {N : ℕ} (n : Fin N → ℕ) (p : Σ i : Fin N, Fin (n i)) :
    swarmIndexEquiv n p = finSigmaFinEquiv p := by rfl

/-- Inverse evaluation formula for `swarmIndexEquiv`. -/
@[simp, grind =]
theorem swarmIndexEquiv_symm_apply {N : ℕ} (n : Fin N → ℕ) (k : Fin (∑ i : Fin N, n i)) :
    (swarmIndexEquiv n).symm k = finSigmaFinEquiv.symm k := by rfl

/-- Within each cluster `i`, `j ↦ swarmIndexEquiv n ⟨i, j⟩` is strictly monotone. -/
theorem swarmIndexEquiv_strictMono {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    StrictMono (fun j : Fin (n i) ↦ swarmIndexEquiv n ⟨i, j⟩) := fun _ _ hab ↦ by
  rw [← Fin.val_fin_lt]; simp only [swarmIndexEquiv_apply, finSigmaFinEquiv_apply]
  exact Nat.add_lt_add_left hab _

/-- The `Finset` of flattened indices in `Fin (∑ j, n j)` belonging to cluster `i`. -/
def swarmClusterFinset {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    Finset (Fin (∑ j : Fin N, n j)) :=
  Finset.univ.image fun j : Fin (n i) ↦ swarmIndexEquiv n ⟨i, j⟩

/-- Definitional unfolding of `swarmClusterFinset`. -/
theorem swarmClusterFinset_def {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    swarmClusterFinset n i =
      Finset.univ.image (fun j : Fin (n i) ↦ swarmIndexEquiv n ⟨i, j⟩) := by rfl

/-- Membership characterization for `swarmClusterFinset`. -/
@[simp, grind =]
theorem mem_swarmClusterFinset_iff {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    {k : Fin (∑ j : Fin N, n j)} :
    k ∈ swarmClusterFinset n i ↔ ((swarmIndexEquiv n).symm k).1 = i := by
  rw [swarmClusterFinset_def, Finset.mem_image]
  refine ⟨fun ⟨j, _, hj⟩ ↦ by subst hj; simp, fun hi ↦
    ⟨Fin.cast (congrArg n hi) ((swarmIndexEquiv n).symm k).2, Finset.mem_univ _, ?_⟩⟩
  have hsigma : (⟨i, Fin.cast (congrArg n hi) ((swarmIndexEquiv n).symm k).2⟩ :
      Σ r : Fin N, Fin (n r)) = (swarmIndexEquiv n).symm k := by
    generalize hp : (swarmIndexEquiv n).symm k = p at hi ⊢
    rcases p with ⟨i', j'⟩; subst hi; rfl
  rw [hsigma, Equiv.apply_symm_apply]

/-- Every index `swarmIndexEquiv n ⟨i, j⟩` lies in `swarmClusterFinset n i`. -/
theorem swarmIndexEquiv_mem_swarmClusterFinset {N : ℕ} (n : Fin N → ℕ) (i : Fin N)
    (j : Fin (n i)) : swarmIndexEquiv n ⟨i, j⟩ ∈ swarmClusterFinset n i := by simp

/-- Cardinality of `swarmClusterFinset n i` equals `n i`. -/
theorem card_swarmClusterFinset {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    (swarmClusterFinset n i).card = n i := by
  rw [swarmClusterFinset_def,
    Finset.card_image_of_injective _ (swarmIndexEquiv_strictMono n i).injective]; simp

/-- A swarm cluster `swarmClusterFinset n i` is nonempty whenever `0 < n i`. -/
theorem swarmClusterFinset_nonempty {N : ℕ} {n : Fin N → ℕ} {i : Fin N} (hn : 0 < n i) :
    (swarmClusterFinset n i).Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Distinct swarm clusters are disjoint. -/
theorem swarmClusterFinset_disjoint {N : ℕ} (n : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j) :
    Disjoint (swarmClusterFinset n i) (swarmClusterFinset n j) :=
  Finset.disjoint_left.mpr fun _ hi hj ↦
    hij ((mem_swarmClusterFinset_iff.mp hi).symm.trans (mem_swarmClusterFinset_iff.mp hj))

/-- Swarm clusters cover `Finset.univ : Finset (Fin (∑ j, n j))`. -/
theorem swarmClusterFinset_biUnion {N : ℕ} (n : Fin N → ℕ) :
    Finset.univ.biUnion (swarmClusterFinset n) = Finset.univ := by ext k; simp

/-- When `∀ i, 0 < n i`, `swarmClusterFinset n` forms a subcluster partition of `Finset.univ`. -/
theorem isSubclusterPartition_swarm {N : ℕ} {n : Fin N → ℕ} (hn : ∀ i : Fin N, 0 < n i) :
    IsSubclusterPartition Finset.univ (swarmClusterFinset n) :=
  isSubclusterPartition_iff.mpr ⟨fun i ↦ swarmClusterFinset_nonempty (hn i),
    fun _ _ hij ↦ swarmClusterFinset_disjoint n hij, swarmClusterFinset_biUnion n⟩

/-- Summing a function over `swarmClusterFinset n i` reduces to summing over `Fin (n i)`. -/
theorem sum_swarmClusterFinset {N : ℕ} {n : Fin N → ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin N) (g : Fin (∑ j : Fin N, n j) → M) :
    ∑ k ∈ swarmClusterFinset n i, g k = ∑ j : Fin (n i), g (swarmIndexEquiv n ⟨i, j⟩) := by
  rw [swarmClusterFinset_def]
  exact Finset.sum_image fun _ _ _ _ h ↦ (swarmIndexEquiv_strictMono n i).injective h

/-- Order-embedding identification for `swarmClusterFinset n i`. -/
theorem orderEmbOfFin_swarmClusterFinset {N : ℕ} (n : Fin N → ℕ) (i : Fin N)
    (r : Fin (swarmClusterFinset n i).card) :
    (swarmClusterFinset n i).orderEmbOfFin rfl r =
      swarmIndexEquiv n ⟨i, Fin.cast (card_swarmClusterFinset n i) r⟩ := by
  let f : Fin (swarmClusterFinset n i).card ↪o Fin (∑ j : Fin N, n j) :=
    OrderEmbedding.ofStrictMono
      (fun q ↦ swarmIndexEquiv n ⟨i, Fin.cast (card_swarmClusterFinset n i) q⟩)
      fun _ _ hab ↦ swarmIndexEquiv_strictMono n i (Fin.lt_def.mpr hab)
  have heq : (swarmClusterFinset n i).orderEmbOfFin rfl = f :=
    (Finset.orderEmbOfFin_unique' (s := swarmClusterFinset n i) rfl fun q ↦ by simp [f]).symm
  simpa [f] using congrArg (fun (g : Fin (swarmClusterFinset n i).card ↪o _) ↦ g r) heq

/-- Flattened mass vector on `Fin (∑ i, n i)` induced by per-cluster masses `m_sub`. -/
def swarmMass {N : ℕ} {n : Fin N → ℕ} (m_sub : ∀ i : Fin N, Fin (n i) → ℝ) :
    Fin (∑ i : Fin N, n i) → ℝ :=
  fun k ↦ m_sub ((swarmIndexEquiv n).symm k).1 ((swarmIndexEquiv n).symm k).2

/-- Definitional unfolding of `swarmMass`. -/
theorem swarmMass_def {N : ℕ} {n : Fin N → ℕ} (m_sub : ∀ i : Fin N, Fin (n i) → ℝ) :
    swarmMass m_sub =
      fun k ↦ m_sub ((swarmIndexEquiv n).symm k).1 ((swarmIndexEquiv n).symm k).2 := by rfl

/-- Evaluation formula for `swarmMass`. -/
@[simp, grind =]
theorem swarmMass_apply {N : ℕ} {n : Fin N → ℕ} (m_sub : ∀ i : Fin N, Fin (n i) → ℝ)
    (k : Fin (∑ i : Fin N, n i)) :
    swarmMass m_sub k =
      m_sub ((swarmIndexEquiv n).symm k).1 ((swarmIndexEquiv n).symm k).2 := by rfl

/-- Evaluation of `swarmMass` at `swarmIndexEquiv n ⟨i, j⟩`. -/
theorem swarmMass_swarmIndexEquiv {N : ℕ} {n : Fin N → ℕ}
    (m_sub : ∀ i : Fin N, Fin (n i) → ℝ) (i : Fin N) (j : Fin (n i)) :
    swarmMass m_sub (swarmIndexEquiv n ⟨i, j⟩) = m_sub i j := by
  rw [swarmMass_apply, Equiv.symm_apply_apply]

/-- Total mass of cluster `swarmClusterFinset n i` equals `∑ j, m_sub i j`. -/
theorem subsetMass_swarm {N : ℕ} {n : Fin N → ℕ}
    (m_sub : ∀ i : Fin N, Fin (n i) → ℝ) (i : Fin N) :
    subsetMass (swarmMass m_sub) (swarmClusterFinset n i) = ∑ j : Fin (n i), m_sub i j := by
  rw [subsetMass_apply, sum_swarmClusterFinset]
  exact Finset.sum_congr rfl fun j _ ↦ swarmMass_swarmIndexEquiv m_sub i j

/-- Transporting `OrderMassCondition` along a `Fin`-type equivalence. -/
theorem OrderMassCondition.comp_equiv {n₁ n₂ : ℕ} {κ : ℝ} {m : Fin n₂ → ℝ}
    (e : Fin n₁ ≃ Fin n₂) (hm : OrderMassCondition κ m) : OrderMassCondition κ (m ∘ e) := by
  have hcard : n₁ = n₂ := by simpa using Fintype.card_congr e
  obtain ⟨hne, σ, hmono, hgap⟩ := orderMassCondition_iff.mp hm
  let τ : Fin n₁ ≃ Fin n₁ := (finCongr hcard).trans (σ.trans e.symm)
  have hτ : ∀ r : Fin n₁, (m ∘ e) (τ r) = m (σ (finCongr hcard r)) := fun r ↦ by simp [τ]
  refine orderMassCondition_iff.mpr ⟨fun r ↦ hne (e r), τ, fun _ _ hab ↦ ?_, fun i hi hsign ↦ ?_⟩
  · simp only [hτ]; exact hmono hab
  · simp only [hτ] at hsign ⊢; exact hgap i (by omega) hsign

/-- `OrderMassCondition κ (m_sub i)` implies `SubsetOrderMassCondition` on
`swarmClusterFinset n i`. -/
theorem subsetOrderMassCondition_swarm {N : ℕ} {n : Fin N → ℕ} {κ : ℝ}
    {m_sub : ∀ i : Fin N, Fin (n i) → ℝ} {i : Fin N} (hm : OrderMassCondition κ (m_sub i)) :
    SubsetOrderMassCondition κ (swarmMass m_sub) (swarmClusterFinset n i) := by
  rw [subsetOrderMassCondition_iff]
  have heq : (fun r : Fin (swarmClusterFinset n i).card ↦
      swarmMass m_sub ((swarmClusterFinset n i).orderEmbOfFin rfl r)) =
      (m_sub i) ∘ (finCongr (card_swarmClusterFinset n i)) := by
    ext r; rw [orderEmbOfFin_swarmClusterFinset, swarmMass_swarmIndexEquiv]; rfl
  rw [heq]; exact hm.comp_equiv (finCongr (card_swarmClusterFinset n i))

/-- `SimpleMassCondition κ (h i) (m_sub i)` implies `SubsetOrderMassCondition` on
`swarmClusterFinset n i`. -/
theorem subsetOrderMassCondition_swarm_of_simple {N : ℕ} {n h : Fin N → ℕ} {κ : ℝ}
    {m_sub : ∀ i : Fin N, Fin (n i) → ℝ} {i : Fin N}
    (hm : SimpleMassCondition κ (h i) (m_sub i)) :
    SubsetOrderMassCondition κ (swarmMass m_sub) (swarmClusterFinset n i) :=
  subsetOrderMassCondition_swarm (simpleMassCondition_to_orderMassCondition hm)

end SwarmPartition

/-! ### Compact Separation, Velocity Estimates, and Grönwall Forcing -/

section SeparationAndGronwall

private lemma norm_sub_le_three {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
  have h1 := norm_add_le (a - b) (b - c); rw [sub_add_sub_cancel] at h1
  have h2 := norm_add_le (a - c) (c - d); rw [sub_add_sub_cancel] at h2
  linarith only [h1, h2]

private lemma norm_sub_le_five {E : Type*} [SeminormedAddCommGroup E] (a b c d e f : E) :
    ‖a - f‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ + ‖d - e‖ + ‖e - f‖ := by
  linarith only [norm_sub_le_three a b c d, norm_sub_le_three a d e f]

private lemma norm_sub_clusterCenter_le_of_diam {M N : ℕ} {m : Fin N → ℝ} {m_full : Fin M → ℝ}
    {S : Fin N → Finset (Fin M)} (hpart : IsSubclusterPartition Finset.univ S)
    (hmS : ∀ i : Fin N, subsetMass m_full (S i) = m i) (hm_ne : ∀ i : Fin N, m i ≠ 0)
    {y : Fin M → ℂ} {K_cc r : ℝ} (hK_cc : ∀ i : Fin N, (∑ k ∈ S i, |m_full k|) / |m i| ≤ K_cc)
    (hr : 0 ≤ r) (hdiam : ∀ j : Fin N, ∀ u ∈ S j, ∀ v ∈ S j, ‖y u - y v‖ ≤ r)
    {j : Fin N} {p : Fin M} (hp : p ∈ S j) :
    ‖y p - clusterCenter m_full y (S j)‖ ≤ K_cc * r := by
  have hcl : IsClusterAt y (S j) r := isClusterAt_iff.mpr ⟨hpart.nonempty j, hdiam j⟩
  have hle := norm_sub_clusterCenter_le hcl (hmS j ▸ hm_ne j) hp
  rw [hmS j] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (hK_cc j) hr)

private lemma exists_min_dist_subset {N : ℕ} {x : ℝ → Fin N → ℂ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hcont : ∀ i : Fin N, ContinuousOn (fun s ↦ x s i) (Icc t₁ t₂))
    (hne : ∀ t ∈ Icc t₁ t₂, Pairwise fun i j ↦ x t i ≠ x t j)
    (A : Finset (Fin N × Fin N)) (hA : ∀ p ∈ A, p.1 ≠ p.2) :
    ∃ d > (0 : ℝ), ∀ p ∈ A, ∀ t ∈ Icc t₁ t₂, d ≤ ‖x t p.1 - x t p.2‖ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ hp ↦ False.elim (Finset.notMem_empty _ hp)⟩
  | @insert p B hp ih =>
    obtain ⟨d₁, hd₁_pos, hd₁⟩ := ih fun q hq ↦ hA q (Finset.mem_insert_of_mem hq)
    have hp_ne : p.1 ≠ p.2 := hA p (Finset.mem_insert_self p B)
    have hcont_p : ContinuousOn (fun t ↦ ‖x t p.1 - x t p.2‖) (Icc t₁ t₂) :=
      ((hcont p.1).sub (hcont p.2)).norm
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₁₂) hcont_p
    have hd₂_pos : 0 < ‖x t₀ p.1 - x t₀ p.2‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hne t₀ ht₀ hp_ne))
    refine ⟨min d₁ ‖x t₀ p.1 - x t₀ p.2‖, lt_min hd₁_pos hd₂_pos, fun q hq t ht ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqB
    · exact (min_le_right _ _).trans (hmin ht)
    · exact (min_le_left _ _).trans (hd₁ q hqB t ht)

/-- Positive minimum pairwise separation on a compact interval `Icc t₁ t₂` for any continuous,
pairwise-distinct trajectory `x : ℝ → Fin N → ℂ`. -/
theorem exists_min_dist_on_Icc {N : ℕ} {t₁ t₂ : ℝ} {x : ℝ → Fin N → ℂ}
    (ht₁₂ : t₁ ≤ t₂) (hcont : ∀ i : Fin N, ContinuousOn (fun s ↦ x s i) (Icc t₁ t₂))
    (hne : ∀ t ∈ Icc t₁ t₂, Pairwise fun i j ↦ x t i ≠ x t j) :
    ∃ d_min > (0 : ℝ), ∀ t ∈ Icc t₁ t₂, ∀ i j : Fin N, i ≠ j → d_min ≤ ‖x t i - x t j‖ := by
  obtain ⟨d, hd_pos, hd⟩ := exists_min_dist_subset ht₁₂ hcont hne
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2) fun _ hp ↦ (Finset.mem_filter.mp hp).2
  exact ⟨d, hd_pos, fun t ht i j hij ↦
    hd (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩) t ht⟩

/-- Lipschitz bound for `vortexVelocity m` in a `d_min / 4`-ball around any `d_min`-separated
configuration `x : Fin N → ℂ`. -/
theorem norm_vortexVelocity_sub_le_of_sep {N : ℕ} (m : Fin N → ℝ) {x X : Fin N → ℂ}
    {d_min : ℝ} (hd : 0 < d_min) (hx_sep : ∀ i j : Fin N, i ≠ j → d_min ≤ ‖x i - x j‖)
    (hX_close : ∀ i : Fin N, ‖X i - x i‖ ≤ d_min / 4) :
    ‖vortexVelocity m X - vortexVelocity m x‖ ≤
      (4 * (∑ j : Fin N, |m j|) / d_min ^ 2) * ‖X - x‖ := by
  have hsum_nn : 0 ≤ ∑ j : Fin N, |m j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcoeff_nn : 0 ≤ 4 * (∑ j : Fin N, |m j|) / d_min ^ 2 := by positivity
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hcoeff_nn (norm_nonneg _))]
  intro i
  change ‖vortexVelocity m X i - vortexVelocity m x i‖ ≤ _
  rw [vortexVelocity_eq_sum_erase, vortexVelocity_eq_sum_erase, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖m j • vortexKernel (X i - X j) - m j • vortexKernel (x i - x j)‖ ≤
        |m j| * ((4 / d_min ^ 2) * ‖X - x‖) := fun j hj ↦ by
    have hxij : d_min ≤ ‖x i - x j‖ := hx_sep i j (Finset.mem_erase.mp hj).1.symm
    have htri := norm_sub_le_three (x i) (X i) (X j) (x j)
    rw [norm_sub_rev (x i) (X i)] at htri
    have hXij : d_min / 2 ≤ ‖X i - X j‖ := by linarith only [htri, hxij, hX_close i, hX_close j]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, norm_vortexKernel_sub
      (norm_pos_iff.mp ((half_pos hd).trans_le hXij)) (norm_pos_iff.mp (hd.trans_le hxij))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hnum : ‖(X i - X j) - (x i - x j)‖ ≤ 2 * ‖X - x‖ := by
      rw [show (X i - X j) - (x i - x j) = (X i - x i) - (X j - x j) by ring]
      exact (norm_sub_le _ _).trans (by
        have hi : ‖X i - x i‖ ≤ ‖X - x‖ := norm_le_pi_norm (X - x) i
        have hj' : ‖X j - x j‖ ≤ ‖X - x‖ := norm_le_pi_norm (X - x) j
        linarith only [hi, hj'])
    have hden : d_min ^ 2 / 2 ≤ ‖X i - X j‖ * ‖x i - x j‖ := by
      linarith [mul_le_mul hXij hxij hd.le (by positivity),
        show (d_min / 2) * d_min = d_min ^ 2 / 2 by ring]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)
  calc ‖∑ j ∈ Finset.univ.erase i,
        (m j • vortexKernel (X i - X j) - m j • vortexKernel (x i - x j))‖
      ≤ ∑ j ∈ Finset.univ.erase i, |m j| * ((4 / d_min ^ 2) * ‖X - x‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ (∑ j : Fin N, |m j|) * ((4 / d_min ^ 2) * ‖X - x‖) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
          (mul_nonneg (div_nonneg zero_le_four (sq_nonneg d_min)) (norm_nonneg _))
    _ = (4 * (∑ j : Fin N, |m j|) / d_min ^ 2) * ‖X - x‖ := by ring

/-- Bound on the cluster-center ODE forcing error `dX_i/dt - V_m(X)_i` when every cluster has
diameter `≤ a` and cluster centers stay within `d_min / 4` of a `d_min`-separated reference
configuration `x`. -/
theorem norm_clusterCenter_deriv_sub_vortexVelocity_le {M N : ℕ}
    {m : Fin N → ℝ} {m_full : Fin M → ℝ} {S : Fin N → Finset (Fin M)}
    (hpart : IsSubclusterPartition Finset.univ S)
    (hmS : ∀ i : Fin N, subsetMass m_full (S i) = m i) (hm_ne : ∀ i : Fin N, m i ≠ 0)
    {x : Fin N → ℂ} {y : Fin M → ℂ} {K_cc a d_min : ℝ}
    (hK_cc : ∀ i : Fin N, (∑ k ∈ S i, |m_full k|) / |m i| ≤ K_cc)
    (ha : 0 ≤ a) (hd : 0 < d_min) (hKa : K_cc * a ≤ d_min / 8)
    (hdiam : ∀ j : Fin N, ∀ k₁ ∈ S j, ∀ k₂ ∈ S j, ‖y k₁ - y k₂‖ ≤ a)
    (hX_close : ∀ j : Fin N, ‖clusterCenter m_full y (S j) - x j‖ ≤ d_min / 4)
    (hx_sep : ∀ i j : Fin N, i ≠ j → d_min ≤ ‖x i - x j‖) (i : Fin N) :
    ‖((m i)⁻¹ • ∑ p ∈ S i, m_full p • vortexVelocity m_full y p) -
        vortexVelocity m (fun j ↦ clusterCenter m_full y (S j)) i‖ ≤
      (16 * (∑ k : Fin M, |m_full k|) * K_cc ^ 2 / d_min ^ 2) * a := by
  let X : Fin N → ℂ := fun j ↦ clusterCenter m_full y (S j)
  have hmi : m i ≠ 0 := hm_ne i
  have hsum_abs_nn : 0 ≤ ∑ k : Fin M, |m_full k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK_nn : 0 ≤ K_cc :=
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)).trans (hK_cc i)
  have hcoeff_nn : 0 ≤ (16 * K_cc / d_min ^ 2) * a := by positivity
  have hdev : ∀ j : Fin N, ∀ p ∈ S j, ‖y p - X j‖ ≤ K_cc * a := fun j p hp ↦
    norm_sub_clusterCenter_le_of_diam hpart hmS hm_ne hK_cc ha hdiam hp
  have hsplit_vel : (∑ p ∈ S i, m_full p • vortexVelocity m_full y p) =
      ∑ p ∈ S i, m_full p • ∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j,
        m_full q • vortexKernel (y p - y q) := by
    have h1 : (∑ p ∈ S i, m_full p • vortexVelocity m_full y p) =
        (∑ p ∈ S i, m_full p • ∑ q ∈ S i, m_full q • vortexKernel (y p - y q)) +
          ∑ p ∈ S i, m_full p • ∑ q ∈ Finset.univ \ S i, m_full q • vortexKernel (y p - y q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← smul_add, vortexVelocity_apply, ← Finset.sum_sdiff (Finset.subset_univ (S i)),
        add_comm]
    rw [h1, sum_smul_sub_subset_vel_eq_zero m_full y (S i), zero_add]
    exact Finset.sum_congr rfl fun p _ ↦ by
      congr 1; exact hpart.sum_sdiff_eq i (fun q ↦ m_full q • vortexKernel (y p - y q))
  have hvel_X : vortexVelocity m X i =
      (m i)⁻¹ • ∑ p ∈ S i, m_full p • ∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j,
        m_full q • vortexKernel (X i - X j) := by
    rw [vortexVelocity_eq_sum_erase]
    have hinner : (∑ j ∈ Finset.univ.erase i, m j • vortexKernel (X i - X j)) =
        ∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j, m_full q • vortexKernel (X i - X j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← hmS j, subsetMass_apply, Finset.sum_smul]
    rw [hinner, ← Finset.sum_smul, ← subsetMass_apply, hmS i, smul_smul, inv_mul_cancel₀ hmi,
      one_smul]
  rw [hsplit_vel, hvel_X, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv,
    Real.norm_eq_abs]
  have hX_sep : ∀ j : Fin N, j ≠ i → d_min / 2 ≤ ‖X i - X j‖ := fun j hji ↦ by
    have htri := norm_sub_le_three (x i) (X i) (X j) (x j)
    rw [norm_sub_rev (x i) (X i)] at htri
    linarith only [htri, hx_sep i j hji.symm, hX_close i, hX_close j]
  have hterm_pair : ∀ p ∈ S i, ∀ j ∈ Finset.univ.erase i, ∀ q ∈ S j,
      ‖m_full q • (vortexKernel (y p - y q) - vortexKernel (X i - X j))‖ ≤
        |m_full q| * ((16 * K_cc / d_min ^ 2) * a) := fun p hp j hj q hq ↦ by
    have hXij : d_min / 2 ≤ ‖X i - X j‖ := hX_sep j (Finset.ne_of_mem_erase hj)
    have htri := norm_sub_le_three (X i) (y p) (y q) (X j)
    rw [norm_sub_rev (X i) (y p)] at htri
    have hypq : d_min / 4 ≤ ‖y p - y q‖ := by
      linarith only [htri, hXij, hdev i p hp, hdev j q hq, hKa]
    rw [norm_smul, Real.norm_eq_abs, norm_vortexKernel_sub
      (norm_pos_iff.mp ((by positivity : 0 < d_min / 4).trans_le hypq))
      (norm_pos_iff.mp ((half_pos hd).trans_le hXij))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hnum : ‖(y p - y q) - (X i - X j)‖ ≤ 2 * K_cc * a := by
      rw [show (y p - y q) - (X i - X j) = (y p - X i) - (y q - X j) by ring]
      exact (norm_sub_le _ _).trans (by linarith only [hdev i p hp, hdev j q hq])
    have hden : d_min ^ 2 / 8 ≤ ‖y p - y q‖ * ‖X i - X j‖ := by
      linarith [mul_le_mul hypq hXij (by positivity) (by positivity),
        show (d_min / 4) * (d_min / 2) = d_min ^ 2 / 8 by ring]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)
  have hsum_er_le :
      ∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j, |m_full q| ≤ ∑ k : Fin M, |m_full k| := by
    rw [← hpart.sum_sdiff_eq i (fun q ↦ |m_full q|)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  have houter : ‖∑ p ∈ S i,
      (m_full p • ∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j, m_full q • vortexKernel (y p - y q) -
        m_full p • ∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j, m_full q • vortexKernel (X i - X j))‖ ≤
      (∑ p ∈ S i, |m_full p|) *
        ((∑ k : Fin M, |m_full k|) * ((16 * K_cc / d_min ^ 2) * a)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.univ.erase i, _‖
        ≤ ∑ j ∈ Finset.univ.erase i,
            ∑ q ∈ S j, |m_full q| * ((16 * K_cc / d_min ^ 2) * a) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq ↦
              by simpa only [smul_sub] using hterm_pair p hp j hj q hq))
      _ = (∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j, |m_full q|) * ((16 * K_cc / d_min ^ 2) * a) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ (∑ k : Fin M, |m_full k|) * ((16 * K_cc / d_min ^ 2) * a) :=
          mul_le_mul_of_nonneg_right hsum_er_le hcoeff_nn
  calc |m i|⁻¹ * ‖∑ p ∈ S i, _‖
      ≤ ((∑ p ∈ S i, |m_full p|) / |m i|) *
          ((∑ k : Fin M, |m_full k|) * ((16 * K_cc / d_min ^ 2) * a)) := by
        simpa only [div_eq_inv_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr (abs_nonneg _))
    _ ≤ K_cc * ((∑ k : Fin M, |m_full k|) * ((16 * K_cc / d_min ^ 2) * a)) :=
        mul_le_mul_of_nonneg_right (hK_cc i) (mul_nonneg hsum_abs_nn hcoeff_nn)
    _ = (16 * (∑ k : Fin M, |m_full k|) * K_cc ^ 2 / d_min ^ 2) * a := by ring

private lemma hasDerivWithinAt_pi_fun {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ι → E} {f' : ι → E} {s : Set ℝ} {t : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun r ↦ f r i) (f' i) s t) : HasDerivWithinAt f f' s t := by
  convert (hasFDerivWithinAt_pi.mpr fun i ↦ (h i).hasFDerivWithinAt).hasDerivWithinAt
  ext i; simp

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {τ s : ℝ} (hs : s ∈ Ico 0 τ)
    (hd : HasDerivWithinAt f f' (Icc 0 τ) s) : HasDerivWithinAt f f' (Ici s) s :=
  (hd.mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2)) fun _ h ↦ ⟨h.1, h.2.le⟩)

private lemma gronwallBound_le_add_mul_exp {δ L ε T : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    gronwallBound δ L ε T ≤ (δ + ε * T) * Real.exp (L * T) := by
  by_cases hL0 : L = 0
  · subst hL0; simp [gronwallBound]
  · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hneg := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(L * T)))
      (Real.exp_pos (L * T)).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hneg
    have hdiv : (Real.exp (L * T) - 1) / L ≤ T * Real.exp (L * T) :=
      (div_le_iff₀ hL_pos).mpr (by linarith only [hneg])
    have hmul := mul_le_mul_of_nonneg_left hdiv hε
    dsimp only [gronwallBound]; split_ifs
    linarith only [hmul, show ε * (T * Real.exp (L * T)) = ε * T * Real.exp (L * T) by ring,
      show ε / L * (Real.exp (L * T) - 1) = ε * ((Real.exp (L * T) - 1) / L) by ring]

/-- Grönwall estimate for cluster centers of mass relative to the reference solution `x` on
`Icc 0 τ` (`τ ≤ T`). -/
theorem gronwall_clusterCenter_on_Icc {M N : ℕ}
    {m : Fin N → ℝ} {m_full : Fin M → ℝ} {S : Fin N → Finset (Fin M)}
    (hpart : IsSubclusterPartition Finset.univ S)
    (hmS : ∀ i : Fin N, subsetMass m_full (S i) = m i) (hm_ne : ∀ i : Fin N, m i ≠ 0)
    {T τ : ℝ} (hτT : τ ≤ T) {x : ℝ → Fin N → ℂ} (hx : IsPointVortexSolOn m (Icc 0 T) x)
    {y : ℝ → Fin M → ℂ} (hy : IsPointVortexSolOn m_full (Icc 0 τ) y)
    {K_cc a d_min δ_center : ℝ}
    (hK_cc : ∀ i : Fin N, (∑ k ∈ S i, |m_full k|) / |m i| ≤ K_cc)
    (ha : 0 ≤ a) (hd : 0 < d_min) (hKa : K_cc * a ≤ d_min / 8)
    (hx_sep : ∀ s ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j → d_min ≤ ‖x s i - x s j‖)
    (hX_close : ∀ s ∈ Icc 0 τ, ∀ j : Fin N,
      ‖clusterCenter m_full (y s) (S j) - x s j‖ ≤ d_min / 4)
    (hdiam : ∀ s ∈ Icc 0 τ, ∀ j : Fin N, ∀ k₁ ∈ S j, ∀ k₂ ∈ S j, ‖y s k₁ - y s k₂‖ ≤ a)
    (hinit : ∀ i : Fin N, ‖clusterCenter m_full (y 0) (S i) - x 0 i‖ ≤ δ_center) :
    ∀ s ∈ Icc 0 τ, ∀ i : Fin N,
      ‖clusterCenter m_full (y s) (S i) - x s i‖ ≤
        (δ_center + ((16 * (∑ k : Fin M, |m_full k|) * K_cc ^ 2 / d_min ^ 2) * a) * T) *
          Real.exp ((4 * (∑ j : Fin N, |m j|) / d_min ^ 2) * T) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro _ _ i; exact i.elim0
  let X : ℝ → Fin N → ℂ := fun s i ↦ clusterCenter m_full (y s) (S i)
  let X' : ℝ → Fin N → ℂ :=
    fun s i ↦ (m i)⁻¹ • ∑ p ∈ S i, m_full p • vortexVelocity m_full (y s) p
  let L : ℝ := 4 * (∑ j : Fin N, |m j|) / d_min ^ 2
  let ε_force : ℝ := (16 * (∑ k : Fin M, |m_full k|) * K_cc ^ 2 / d_min ^ 2) * a
  have hsum_m_nn : 0 ≤ ∑ j : Fin N, |m j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_mf_nn : 0 ≤ ∑ k : Fin M, |m_full k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hL_nn : 0 ≤ L := by positivity
  have hε_nn : 0 ≤ ε_force := by positivity
  have hX_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt X (X' s) (Icc 0 τ) s := fun s hs ↦
    hasDerivWithinAt_pi_fun fun i ↦ by
      simp only [X, X', clusterCenter_apply, hmS i]
      exact (HasDerivWithinAt.fun_sum fun p _ ↦
        (hy.hasDerivWithinAt hs p).const_smul (m_full p)).const_smul (m i)⁻¹
  have hdiff_cont : ContinuousOn (fun s ↦ X s - x s) (Icc 0 τ) :=
    ContinuousOn.sub (fun s hs ↦ (hX_deriv s hs).continuousWithinAt)
      (hx.continuousOn_pi.mono (Icc_subset_Icc_right hτT))
  have hdiff_deriv : ∀ s ∈ Ico 0 τ,
      HasDerivWithinAt (fun t ↦ X t - x t) (X' s - vortexVelocity m (x s)) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs ((hX_deriv s (Ico_subset_Icc_self hs)).sub
      (hasDerivWithinAt_pi_fun fun i ↦
        (hx.hasDerivWithinAt ⟨hs.1, hs.2.le.trans hτT⟩ i).mono (Icc_subset_Icc_right hτT)))
  have hδ_nn : 0 ≤ δ_center := (norm_nonneg _).trans (hinit ⟨0, hN⟩)
  have hbound : ∀ s ∈ Ico 0 τ, ‖X' s - vortexVelocity m (x s)‖ ≤ L * ‖X s - x s‖ + ε_force :=
    fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 τ := Ico_subset_Icc_self hs
      have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hτT⟩
      have herr : ‖X' s - vortexVelocity m (X s)‖ ≤ ε_force :=
        (pi_norm_le_iff_of_nonneg hε_nn).mpr fun i ↦
          norm_clusterCenter_deriv_sub_vortexVelocity_le hpart hmS hm_ne hK_cc ha hd hKa
            (hdiam s hs_Icc) (hX_close s hs_Icc) (hx_sep s hs_T) i
      have hlip := norm_vortexVelocity_sub_le_of_sep m hd (hx_sep s hs_T) (hX_close s hs_Icc)
      have htri := norm_add_le (X' s - vortexVelocity m (X s))
        (vortexVelocity m (X s) - vortexVelocity m (x s))
      rw [sub_add_sub_cancel] at htri
      linarith only [htri, herr, hlip]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hdiff_cont hdiff_deriv
    ((pi_norm_le_iff_of_nonneg hδ_nn).mpr hinit) hbound
  intro s hs i
  have hmono := gronwallBound_mono hδ_nn hε_nn hL_nn (show s - 0 ≤ T by linarith only [hs.2, hτT])
  exact (norm_le_pi_norm (X s - x s) i).trans
    ((hgron s hs).trans (hmono.trans (gronwallBound_le_add_mul_exp hε_nn hL_nn)))

end SeparationAndGronwall

/-! ### Corollary 15: Finite-Time Stability of Swarms -/

section CorollarySixteen

private lemma shiftedLogDist_pos_of_lt_half {M : ℕ} {Tv : ℝ} {m : Fin M → ℝ}
    (hm : ∀ k, m k ≠ 0) (hTv : 1 < Tv) {y : Fin M → ℂ} {a c : Fin M}
    (hne : y a ≠ y c) (hlt : ‖y a - y c‖ < Tv ^ (1 / 2 : ℝ)) :
    0 < shiftedLogDist Tv m y {a} {c} := by
  rw [shiftedLogDist_singleton hm, lt_sub_iff_add_lt, zero_add, div_lt_iff₀ (Real.log_pos hTv)]
  have hpos : 0 < ‖y a - y c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  simpa only [Real.log_rpow (zero_lt_one.trans hTv)] using Real.log_lt_log hpos hlt

private lemma rpow_lt_norm_of_shiftedLogDist_lt {M : ℕ} {Tv p : ℝ} {m : Fin M → ℝ}
    (hm : ∀ k, m k ≠ 0) (hTv : 1 < Tv) {y : Fin M → ℂ} {a c : Fin M}
    (hne : y a ≠ y c) (hlt : shiftedLogDist Tv m y {a} {c} < p) :
    Tv ^ (1 / 2 - p) < ‖y a - y c‖ := by
  rw [shiftedLogDist_singleton hm] at hlt
  have hTv_pos : 0 < Tv := zero_lt_one.trans hTv
  have hlog_gt : (1 / 2 - p) * Real.log Tv < Real.log ‖y a - y c‖ :=
    (lt_div_iff₀ (Real.log_pos hTv)).mp (by linarith only [hlt])
  have hexp := Real.exp_lt_exp.mpr hlog_gt
  rwa [Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
    mul_comm (1 / 2 - p) (Real.log Tv), ← Real.rpow_def_of_pos hTv_pos] at hexp

private lemma norm_lt_rpow_of_shiftedLogDist_gt {M : ℕ} {Tv p : ℝ} {m : Fin M → ℝ}
    (hm : ∀ k, m k ≠ 0) (hTv : 1 < Tv) {y : Fin M → ℂ} {a c : Fin M}
    (hne : y a ≠ y c) (hgt : p < shiftedLogDist Tv m y {a} {c}) :
    ‖y a - y c‖ < Tv ^ (1 / 2 - p) := by
  rw [shiftedLogDist_singleton hm] at hgt
  have hTv_pos : 0 < Tv := zero_lt_one.trans hTv
  have hlog_lt : Real.log ‖y a - y c‖ < (1 / 2 - p) * Real.log Tv :=
    (div_lt_iff₀ (Real.log_pos hTv)).mp (by linarith only [hgt])
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rwa [Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
    mul_comm (1 / 2 - p) (Real.log Tv), ← Real.rpow_def_of_pos hTv_pos] at hexp

private lemma isSubclusterPartition_orderEmb_singletons {M : ℕ} (A : Finset (Fin M)) :
    IsSubclusterPartition A
      (fun r : Fin A.card ↦ ({A.orderEmbOfFin rfl r} : Finset (Fin M))) := by
  refine isSubclusterPartition_iff.mpr
    ⟨fun _ ↦ Finset.singleton_nonempty _,
     fun _ _ hab ↦ Finset.disjoint_singleton.mpr ((A.orderEmbOfFin rfl).injective.ne hab), ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem A rfl r,
    fun hx ↦ ⟨(A.orderIsoOfFin rfl).symm ⟨x, hx⟩, by simp [← Finset.coe_orderIsoOfFin_apply]⟩⟩

private lemma lemma12_singleton_pair_on_cluster {M N : ℕ} {m : Fin N → ℝ} {m_full : Fin M → ℝ}
    {S : Fin N → Finset (Fin M)} (hpart : IsSubclusterPartition Finset.univ S)
    (hmS : ∀ i : Fin N, subsetMass m_full (S i) = m i) (hm_ne : ∀ i : Fin N, m i ≠ 0)
    {κ : Fin N → ℝ} (hκ : ∀ i : Fin N, slowGrowthKappa (S i).card ≤ κ i)
    (hm_sub : ∀ i : Fin N, SubsetOrderMassCondition (κ i) m_full (S i))
    {T τ_sub Tv R_diam d_min K_cc f_sub : ℝ}
    (hK_cc : ∀ i : Fin N, (∑ k ∈ S i, |m_full k|) / |m i| ≤ K_cc)
    (hTv_pos : 0 < Tv) (hTv_gt1 : 1 < Tv)
    (hTv_thresh : lemma12Threshold m_full (1 / 4) ≤ Tv)
    (hC0_le_sqrt : clusterScaleConst m_full ≤ Real.sqrt Tv)
    (hR_pos : 0 < R_diam) (hR_le1 : R_diam ≤ 1) (hK_diam : K_cc * R_diam ≤ d_min / 8)
    (hf_sub_pos : 0 < f_sub) (hf_sub_le1 : f_sub ≤ 1) (hf_sub_le_d : f_sub ≤ d_min / 4)
    (hR_le_f : R_diam ≤ f_sub ^ 2 / Real.sqrt Tv)
    (hτ0 : 0 ≤ τ_sub) (hτT : τ_sub ≤ T) (hT_le_Tv : T ≤ Tv)
    {x : ℝ → Fin N → ℂ} (hd_sep : ∀ s ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j → d_min ≤ ‖x s i - x s j‖)
    {y : ℝ → Fin M → ℂ} (hy : IsPointVortexSolOn m_full (Icc 0 τ_sub) y)
    (hX_close : ∀ s ∈ Icc 0 τ_sub, ∀ j : Fin N,
      ‖clusterCenter m_full (y s) (S j) - x s j‖ ≤ d_min / 4)
    (hdiam : ∀ s ∈ Icc 0 τ_sub, ∀ j : Fin N, ∀ u ∈ S j, ∀ v ∈ S j, ‖y s u - y s v‖ ≤ R_diam)
    {i : Fin N} {a c : Fin M} (ha : a ∈ S i) (hc : c ∈ S i) (hac : a ≠ c)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 τ_sub) (hs₂ : s₂ ∈ Icc 0 τ_sub) :
    shiftedLogDist Tv m_full (y s₁) {a} {c} / shiftedLogDist Tv m_full (y s₂) {a} {c} <
      slowGrowthAlpha (S i).card (S i).card := by
  have hSi_card : 2 ≤ (S i).card := Finset.one_lt_card.mpr ⟨a, ha, c, hc, hac⟩
  obtain ⟨d_y, hd_y_pos, hd_y⟩ := exists_min_dist_on_Icc hτ0
    (fun p ↦ hy.continuousOn p) (fun s hs ↦ hy.pairwise_ne hs)
  let b_y : ℝ := min 1 d_y
  have hb_y_pos : 0 < b_y := lt_min zero_lt_one hd_y_pos
  have hb_y_le1 : b_y ≤ 1 := min_le_left _ _
  have hscale_le : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      clusterScaleConst m_full * (w ^ 2 / Real.sqrt Tv) ≤ w := fun w hw0 hw1 ↦ by
    have h1 : clusterScaleConst m_full * w ≤ Real.sqrt Tv :=
      (mul_le_of_le_one_right (clusterScaleConst_pos m_full).le hw1).trans hC0_le_sqrt
    rw [show clusterScaleConst m_full * (w ^ 2 / Real.sqrt Tv) =
      (clusterScaleConst m_full * w / Real.sqrt Tv) * w by ring]
    exact mul_le_of_le_one_left hw0 ((div_le_one (Real.sqrt_pos.mpr hTv_pos)).mpr h1)
  have hsep_i : ∀ s ∈ Icc 0 τ_sub, IsScaleSeparatedAt m_full Tv
      (clusterScaleConst m_full) (y s) (S i)
      (fun r : Fin (S i).card ↦ ({(S i).orderEmbOfFin rfl r} : Finset (Fin M)))
      (fun _ ↦ b_y) f_sub := fun s hs ↦ by
    refine isScaleSeparatedAt_iff.mpr
      ⟨fun _ ↦ ⟨hb_y_pos, hscale_le b_y hb_y_pos.le hb_y_le1, ?_⟩,
       Or.inr ⟨hf_sub_pos, hscale_le f_sub hf_sub_pos.le hf_sub_le1, ?_⟩⟩
    · refine isIsolatedClusterAt_iff.mpr
        ⟨(isClusterAt_singleton (y s) _).mono (by positivity), fun p hp q hq ↦ ?_⟩
      rw [Finset.mem_singleton] at hp hq; subst hp
      exact (min_le_right 1 d_y).trans (hd_y s hs _ q (Ne.symm hq))
    · refine isIsolatedClusterAt_iff.mpr
        ⟨isClusterAt_iff.mpr ⟨hpart.nonempty i, fun p hp q hq ↦
          (hdiam s hs i p hp q hq).trans hR_le_f⟩, fun p hp q hq ↦ ?_⟩
      obtain ⟨j, hj⟩ := hpart.exists_mem (Finset.mem_univ q)
      have hij : i ≠ j := fun heq ↦ hq (heq ▸ hj)
      have hp_cl := (norm_sub_clusterCenter_le_of_diam hpart hmS hm_ne hK_cc hR_pos.le
        (hdiam s hs) hp).trans hK_diam
      have hq_cl := (norm_sub_clusterCenter_le_of_diam hpart hmS hm_ne hK_cc hR_pos.le
        (hdiam s hs) hj).trans hK_diam
      have htri := norm_sub_le_five (x s i) (clusterCenter m_full (y s) (S i)) (y s p)
        (y s q) (clusterCenter m_full (y s) (S j)) (x s j)
      rw [norm_sub_rev (x s i) (clusterCenter m_full (y s) (S i)),
        norm_sub_rev (clusterCenter m_full (y s) (S i)) (y s p)] at htri
      linarith only [htri, hd_sep s ⟨hs.1, hs.2.trans hτT⟩ i j hij, hp_cl, hq_cl,
        hX_close s hs i, hX_close s hs j, hf_sub_le_d]
  have hdist_i : ∀ s ∈ Icc 0 τ_sub, ∀ p ∈ S i, ∀ q ∈ S i,
      ‖y s p - y s q‖ < Tv ^ (1 / 2 - (1 / 4 : ℝ)) := fun s hs p hp q hq ↦
    ((hdiam s hs i p hp q hq).trans hR_le1).trans_lt (by
      rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num]
      exact Real.one_lt_rpow hTv_gt1 (by norm_num))
  let r_a : Fin (S i).card := (S i).orderIsoOfFin rfl |>.symm ⟨a, ha⟩
  let r_c : Fin (S i).card := (S i).orderIsoOfFin rfl |>.symm ⟨c, hc⟩
  have ha_emb : (S i).orderEmbOfFin rfl r_a = a := by simp [r_a, ← Finset.coe_orderIsoOfFin_apply]
  have hc_emb : (S i).orderEmbOfFin rfl r_c = c := by simp [r_c, ← Finset.coe_orderIsoOfFin_apply]
  have hlem := lemma12_subsetOrderMass_of_le (hκ i) (hm_sub i) (by norm_num : (0 : ℝ) < 1 / 4)
    hTv_thresh hSi_card (isSubclusterPartition_orderEmb_singletons (S i)) hτ0
    (by linarith only [hτT, hT_le_Tv]) hy hdist_i hsep_i hs₁ hs₂
    (fun h ↦ hac (ha_emb.symm.trans (hc_emb ▸ congrArg _ h)))
  rwa [ha_emb, hc_emb] at hlem

/-- General finite-time stability of an `N`-vortex trajectory `x` on `[0, T]` when each vortex `i`
is replaced by a cluster `S i` satisfying `SubsetOrderMassCondition (κ i) m_full (S i)` with
`slowGrowthKappa (S i).card ≤ κ i` and `subsetMass m_full (S i) = m i`. -/
theorem finiteTimeStability_of_partition {M N : ℕ} (m : Fin N → ℝ) {T : ℝ} (hT : 0 < T)
    {x : ℝ → Fin N → ℂ} (hx : IsPointVortexSolOn m (Icc 0 T) x)
    {m_full : Fin M → ℝ} {S : Fin N → Finset (Fin M)}
    (hpart : IsSubclusterPartition Finset.univ S)
    (hmS : ∀ i : Fin N, subsetMass m_full (S i) = m i)
    {κ : Fin N → ℝ} (hκ : ∀ i : Fin N, slowGrowthKappa (S i).card ≤ κ i)
    (hm_sub : ∀ i : Fin N, SubsetOrderMassCondition (κ i) m_full (S i)) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ y₀ : Fin M → ℂ, y₀ ∈ vortexConfigSpace (Fin M) →
          (∀ i : Fin N, ∀ k ∈ S i, ‖y₀ k - x 0 i‖ ≤ δ) →
          ∃ y : ℝ → Fin M → ℂ,
            y 0 = y₀ ∧
            IsPointVortexSolOn m_full (Icc 0 T) y ∧
            ∀ t ∈ Icc 0 T, ∀ i : Fin N, ∀ k ∈ S i, ‖y t k - x t i‖ ≤ f δ := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ ↦ 0, tendsto_const_nhds, 1, zero_lt_one, fun {δ} _ _ y₀ _ _ ↦ ?_⟩
    have hM0 : M = 0 := by
      by_contra hM
      exact (hpart.exists_mem (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hM⟩ : Fin M))).choose.elim0
    subst hM0
    refine ⟨fun _ ↦ y₀, rfl, isPointVortexSolOn_iff.mpr
      ⟨fun _ _ a _ _ ↦ a.elim0, fun _ _ a ↦ a.elim0⟩, fun _ _ i ↦ i.elim0⟩
  have hm_ne : ∀ i : Fin N, m i ≠ 0 := fun i ↦ by
    rw [← hmS i]
    exact (hm_sub i).subsetMass_ne_zero
      ((cast_lt_slowGrowthKappa (S i).card).trans_le (hκ i)) Subset.rfl (hpart.nonempty i)
  have hm_full_ne : ∀ k : Fin M, m_full k ≠ 0 := fun k ↦ by
    obtain ⟨i, hi⟩ := hpart.exists_mem (Finset.mem_univ k)
    simpa [subsetMass_apply] using (hm_sub i).subsetMass_ne_zero
      ((cast_lt_slowGrowthKappa (S i).card).trans_le (hκ i))
      (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty k)
  let i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨d_min, hd_pos, hd_sep⟩ := exists_min_dist_on_Icc hT.le
    (fun i ↦ hx.continuousOn i) (fun t ht ↦ hx.pairwise_ne ht)
  let μ_min : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ fun i : Fin N ↦ |m i|
  have hμ_pos : 0 < μ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hm_ne i)
  let M_abs : ℝ := ∑ k : Fin M, |m_full k|
  have hM_abs_pos : 0 < M_abs := (abs_pos.mpr (hm_ne i₀)).trans_le (by
    rw [← hmS i₀, subsetMass_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _))
  let K_cc : ℝ := M_abs / μ_min
  have hK_cc_pos : 0 < K_cc := div_pos hM_abs_pos hμ_pos
  have hK_cc_ge : ∀ i : Fin N, (∑ k ∈ S i, |m_full k|) / |m i| ≤ K_cc := fun i ↦
    div_le_div₀ hM_abs_pos.le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _)
      hμ_pos (Finset.inf'_le (fun j : Fin N ↦ |m j|) (Finset.mem_univ i))
  let α_max : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩
    fun i : Fin N ↦ slowGrowthAlpha (S i).card (S i).card
  have hα_le : ∀ i : Fin N, slowGrowthAlpha (S i).card (S i).card ≤ α_max := fun i ↦
    Finset.le_sup' (fun j : Fin N ↦ slowGrowthAlpha (S j).card (S j).card) (Finset.mem_univ i)
  have hα_ge2 : 2 ≤ α_max := (two_le_slowGrowthAlpha (S i₀).card (S i₀).card).trans (hα_le i₀)
  have hα_pos : 0 < α_max := by linarith
  let L : ℝ := 4 * (∑ j : Fin N, |m j|) / d_min ^ 2
  let C_force : ℝ := 16 * M_abs * K_cc ^ 2 / d_min ^ 2
  let f_sub : ℝ := min 1 (d_min / 4)
  have hf_sub_pos : 0 < f_sub := lt_min zero_lt_one (by positivity)
  let q_diam : ℝ := 3 / (4 * α_max)
  have hq_pos : 0 < q_diam := by positivity
  let T_virt : ℝ → ℝ := fun δ ↦ δ ^ (-(1 : ℝ) / (2 * α_max))
  let g : ℝ → ℝ := fun δ ↦ (K_cc * δ + C_force * δ ^ q_diam * T) * Real.exp (L * T)
  let f : ℝ → ℝ := fun δ ↦ g δ + K_cc * δ ^ q_diam
  have hpow_tend : Tendsto (fun δ : ℝ ↦ δ ^ q_diam) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa only [ContinuousAt, Real.zero_rpow hq_pos.ne'] using
        (Real.continuous_rpow_const hq_pos.le).continuousAt (x := (0 : ℝ)))
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun δ : ℝ ↦ K_cc * δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        simpa only [mul_zero, id_eq] using
          (continuousAt_id (x := (0 : ℝ))).tendsto.const_mul K_cc
    simpa only [add_zero, mul_zero, zero_mul] using
      (hlin.add ((hpow_tend.const_mul C_force).mul_const T)).mul_const (Real.exp (L * T))
  have hf_tend : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hg_tend.add (hpow_tend.const_mul K_cc)
  let M_thresh : ℝ := max (lemma12Threshold m_full (1 / 4))
    (max T (max (clusterScaleConst m_full ^ 2) (max (2 * f_sub⁻¹ ^ 2) 4)))
  have hM_thresh_ge4 : 4 ≤ M_thresh :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  let δ_thresh : ℝ := M_thresh ^ (-(2 * α_max))
  have hδ_thresh_pos : 0 < δ_thresh := Real.rpow_pos_of_pos (by linarith) _
  have hev_all : ∀ᶠ (δ : ℝ) in 𝓝[>] 0,
      δ ≤ δ_thresh ∧ K_cc * δ ≤ d_min / 8 ∧ g δ ≤ d_min / 8 ∧
      K_cc * δ ^ q_diam ≤ d_min / 8 ∧ δ ^ q_diam ≤ 1 := by
    have h1 : ∀ᶠ (δ : ℝ) in 𝓝[>] 0, δ ≤ δ_thresh :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT hδ_thresh_pos) fun _ h ↦ h.2
    have h2 : ∀ᶠ (δ : ℝ) in 𝓝[>] 0, K_cc * δ ≤ d_min / 8 :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT (by positivity : 0 < d_min / (8 * K_cc)))
        fun δ h ↦ (mul_le_mul_of_nonneg_left h.2 hK_cc_pos.le).trans_eq (by field_simp)
    have h3 : ∀ᶠ (δ : ℝ) in 𝓝[>] 0, g δ ≤ d_min / 8 :=
      hg_tend (Iic_mem_nhds (by positivity : 0 < d_min / 8))
    have hpowK : Tendsto (fun δ : ℝ ↦ K_cc * δ ^ q_diam) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hpow_tend.const_mul K_cc
    have h4 : ∀ᶠ (δ : ℝ) in 𝓝[>] 0, K_cc * δ ^ q_diam ≤ d_min / 8 :=
      hpowK (Iic_mem_nhds (by positivity : 0 < d_min / 8))
    have h5 : ∀ᶠ (δ : ℝ) in 𝓝[>] 0, δ ^ q_diam ≤ 1 :=
      hpow_tend (Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    exact h1.and (h2.and (h3.and (h4.and h5)))
  rw [eventually_iff, Metric.mem_nhdsWithin_iff] at hev_all
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev_all
  refine ⟨f, hf_tend, r₀ / 2, half_pos hr₀_pos, fun {δ} hδ_pos hδ_le y₀ hy₀ hy₀_close ↦ ?_⟩
  obtain ⟨hδ_thresh, hK_δ, hg_δ, hK_diam, hdiam_le1⟩ := hr₀
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        linarith only [hδ_le, hr₀_pos], hδ_pos⟩
  let Tv : ℝ := T_virt δ
  let R_diam : ℝ := Tv ^ (-(3 / 2 : ℝ))
  have hTv_pos : 0 < Tv := Real.rpow_pos_of_pos hδ_pos _
  have hR_diam_eq : R_diam = δ ^ q_diam := by
    dsimp only [R_diam, Tv, T_virt, q_diam]; rw [← Real.rpow_mul hδ_pos.le]; congr 1; ring
  have hR_diam_pos : 0 < R_diam := Real.rpow_pos_of_pos hTv_pos _
  have hR_le1 : R_diam ≤ 1 := hR_diam_eq ▸ hdiam_le1
  have hK_diam_R : K_cc * R_diam ≤ d_min / 8 := hR_diam_eq ▸ hK_diam
  have hTv_ge_M : M_thresh ≤ Tv := by
    have hexp_le : -(1 : ℝ) / (2 * α_max) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    have hpow := Real.rpow_le_rpow_of_nonpos hδ_pos hδ_thresh hexp_le
    have hα_ne : α_max ≠ 0 := hα_pos.ne'
    have hid : δ_thresh ^ (-(1 : ℝ) / (2 * α_max)) = M_thresh := by
      dsimp only [δ_thresh]; rw [← Real.rpow_mul (by linarith)]
      rw [show -(2 * α_max) * (-(1 : ℝ) / (2 * α_max)) = 1 by field_simp, Real.rpow_one]
    exact hid.symm.trans_le hpow
  have hTv_thresh : lemma12Threshold m_full (1 / 4) ≤ Tv := (le_max_left _ _).trans hTv_ge_M
  have hT_le_Tv : T ≤ Tv := ((le_max_left _ _).trans (le_max_right _ _)).trans hTv_ge_M
  have hC0_le_sqrt : clusterScaleConst m_full ≤ Real.sqrt Tv := Real.le_sqrt_of_sq_le
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hTv_ge_M)
  have hf2_le_Tv : 2 * f_sub⁻¹ ^ 2 ≤ Tv := ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hTv_ge_M
  have hTv_ge4 : 4 ≤ Tv := hM_thresh_ge4.trans hTv_ge_M
  have hTv_gt1 : 1 < Tv := by linarith
  have hlogTv_pos : 0 < Real.log Tv := Real.log_pos hTv_gt1
  have hδ_eq_Tv : δ = Tv ^ (-(2 * α_max)) := by
    have hα_ne : α_max ≠ 0 := hα_pos.ne'
    dsimp only [Tv, T_virt]; rw [← Real.rpow_mul hδ_pos.le]
    rw [show -(1 : ℝ) / (2 * α_max) * -(2 * α_max) = 1 by field_simp, Real.rpow_one]
  have hR_le_f : R_diam ≤ f_sub ^ 2 / Real.sqrt Tv := by
    have hf_ne : f_sub ≠ 0 := hf_sub_pos.ne'
    have h1 : Tv⁻¹ ≤ f_sub ^ 2 / 2 := by
      have hinv := inv_anti₀ (by positivity : 0 < 2 * f_sub⁻¹ ^ 2) hf2_le_Tv
      rwa [show (2 * f_sub⁻¹ ^ 2)⁻¹ = f_sub ^ 2 / 2 by field_simp] at hinv
    rw [show R_diam = Tv ^ (-(3 / 2 : ℝ)) from rfl,
      show -(3 / 2 : ℝ) = -1 - 1 / 2 by norm_num, Real.rpow_sub hTv_pos, Real.rpow_neg_one,
      Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_right (h1.trans (half_le_self (sq_nonneg f_sub)))
      (Real.rpow_nonneg hTv_pos.le _)
  have h2δ_lt_R : 2 * δ < R_diam := by
    have hpow_le := Real.rpow_le_rpow_of_exponent_le hTv_gt1.le
      (show -(2 * α_max) ≤ (-4 : ℝ) by linarith)
    have h4_eq : Tv ^ (-4 : ℝ) = Tv ^ (-(5 / 2 : ℝ)) * R_diam := by
      dsimp only [R_diam]; rw [← Real.rpow_add hTv_pos]; congr 1; norm_num
    have hle4 : Tv ^ (-(5 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [Real.rpow_neg hTv_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hTv_ge4 (by norm_num))
    have h4val : (4 : ℝ) ^ (-(5 / 2 : ℝ)) = 1 / 32 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc 2 * δ = 2 * Tv ^ (-(2 * α_max)) := by rw [hδ_eq_Tv]
      _ ≤ 2 * (Tv ^ (-(5 / 2 : ℝ)) * R_diam) := by linarith only [hpow_le, h4_eq]
      _ < 1 * R_diam := by
          rw [← mul_assoc]
          exact mul_lt_mul_of_pos_right (by linarith only [hle4, h4val]) hR_diam_pos
      _ = R_diam := one_mul R_diam
  have hlog2_le : Real.log 2 / Real.log Tv ≤ 1 / 2 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hTv_ge4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [div_le_iff₀ hlogTv_pos]; linarith only [h1, h2]
  have hy0_pair_le : ∀ {i : Fin N} {a c : Fin M}, a ∈ S i → c ∈ S i → ‖y₀ a - y₀ c‖ ≤ 2 * δ :=
    fun {i a c} ha hc ↦ by
      have h1 := norm_add_le (y₀ a - x 0 i) (x 0 i - y₀ c)
      rw [sub_add_sub_cancel, norm_sub_rev (x 0 i) (y₀ c)] at h1
      linarith only [h1, hy₀_close i a ha, hy₀_close i c hc]
  have boot_on_Icc : ∀ {τ : ℝ} {y : ℝ → Fin M → ℂ}, 0 ≤ τ → τ ≤ T →
      y 0 = y₀ → IsPointVortexSolOn m_full (Icc 0 τ) y →
      (∀ s ∈ Icc 0 τ,
        (∀ i : Fin N, ‖clusterCenter m_full (y s) (S i) - x s i‖ < d_min / 4) ∧
        (∀ i : Fin N, ∀ a ∈ S i, ∀ c ∈ S i, ‖y s a - y s c‖ < R_diam)) ∧
      (∀ s ∈ Icc 0 τ, ∀ i : Fin N, ‖clusterCenter m_full (y s) (S i) - x s i‖ ≤ g δ) ∧
      (∀ s ∈ Icc 0 τ, ∀ i : Fin N, ∀ k ∈ S i, ‖y s k - x s i‖ ≤ f δ) := by
    intro τ y hτ0 hτT hy0 hy
    let X : ℝ → Fin N → ℂ := fun s i ↦ clusterCenter m_full (y s) (S i)
    have hX_cont : ∀ i : Fin N, ContinuousOn (fun s ↦ X s i) (Icc 0 τ) := fun i s hs ↦ by
      simp only [X, clusterCenter_apply, hmS i]
      exact ((HasDerivWithinAt.fun_sum fun p _ ↦
        (hy.hasDerivWithinAt hs p).const_smul (m_full p)).const_smul (m i)⁻¹).continuousWithinAt
    have hX0_close : ∀ i : Fin N, ‖X 0 i - x 0 i‖ ≤ K_cc * δ := fun i ↦ by
      have hdiff : X 0 i - x 0 i = (m i)⁻¹ • ∑ k ∈ S i, m_full k • (y₀ k - x 0 i) := by
        simp only [X, clusterCenter_apply, hy0, smul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_smul, ← subsetMass_apply, hmS i, smul_smul, inv_mul_cancel₀ (hm_ne i),
          one_smul]
      rw [hdiff, norm_smul, norm_inv, Real.norm_eq_abs]
      calc |m i|⁻¹ * ‖∑ k ∈ S i, m_full k • (y₀ k - x 0 i)‖
          ≤ |m i|⁻¹ * ∑ k ∈ S i, |m_full k| * δ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hy₀_close i k hk) (abs_nonneg _))) (by positivity)
        _ = ((∑ k ∈ S i, |m_full k|) / |m i|) * δ := by rw [← Finset.sum_mul]; ring
        _ ≤ K_cc * δ := mul_le_mul_of_nonneg_right (hK_cc_ge i) hδ_pos.le
    have hboot_strict : ∀ s ∈ Icc 0 τ,
        (∀ i : Fin N, ‖X s i - x s i‖ < d_min / 4) ∧
        (∀ i : Fin N, ∀ a ∈ S i, ∀ c ∈ S i, ‖y s a - y s c‖ < R_diam) := by
      by_contra hbad
      push Not at hbad
      let Bad : Set ℝ :=
        {s ∈ Icc 0 τ | (∃ i : Fin N, d_min / 4 ≤ ‖X s i - x s i‖) ∨
          (∃ i : Fin N, ∃ a ∈ S i, ∃ c ∈ S i, R_diam ≤ ‖y s a - y s c‖)}
      let clusterPairs : Finset (Fin M × Fin M) :=
        Finset.univ.filter fun p : Fin M × Fin M ↦ ∃ i : Fin N, p.1 ∈ S i ∧ p.2 ∈ S i
      have hBad_eq : Bad =
          (⋃ i : Fin N, {s ∈ Icc 0 τ | d_min / 4 ≤ ‖X s i - x s i‖}) ∪
          (⋃ p ∈ clusterPairs, {s ∈ Icc 0 τ | R_diam ≤ ‖y s p.1 - y s p.2‖}) := by
        ext s
        simp only [Bad, clusterPairs, mem_union, mem_iUnion, mem_sep_iff, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨hs, h⟩ ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, hs, hi⟩)
            fun ⟨i, a, ha, c, hc, hac⟩ ↦ Or.inr ⟨(a, c), ⟨i, ha, hc⟩, hs, hac⟩,
          fun h ↦ h.elim (fun ⟨i, hs, hi⟩ ↦ ⟨hs, Or.inl ⟨i, hi⟩⟩)
            fun ⟨_, ⟨i, ha, hc⟩, hs, hac⟩ ↦ ⟨hs, Or.inr ⟨i, _, ha, _, hc, hac⟩⟩⟩
      have hBad_closed : IsClosed Bad := by
        rw [hBad_eq]
        exact IsClosed.union (isClosed_iUnion_of_finite fun i ↦
            ContinuousOn.preimage_isClosed_of_isClosed ((hX_cont i).sub
              ((hx.continuousOn i).mono (Icc_subset_Icc_right hτT))).norm
              isClosed_Icc isClosed_Ici)
          (clusterPairs.finite_toSet.isClosed_biUnion fun p _ ↦
            ContinuousOn.preimage_isClosed_of_isClosed
              ((hy.continuousOn p.1).sub (hy.continuousOn p.2)).norm isClosed_Icc isClosed_Ici)
      have hBad_ne : Bad.Nonempty := let ⟨s, hs, h⟩ := hbad; ⟨s, hs, by
        by_contra hno; push Not at hno
        obtain ⟨i, a, ha, c, hc, hac⟩ := h hno.1; exact (hno.2 i a ha c hc).not_ge hac⟩
      have hBad_bdd : BddBelow Bad := ⟨0, fun _ h ↦ h.1.1⟩
      let t_star : ℝ := sInf Bad
      have ht_mem : t_star ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
      have ht_Icc : t_star ∈ Icc 0 τ := ht_mem.1
      have ht_pos : 0 < t_star := lt_of_le_of_ne ht_Icc.1 fun h0 ↦ by
        rcases (h0 ▸ ht_mem).2 with ⟨i, hi⟩ | ⟨i, a, ha, c, hc, hac⟩
        · linarith only [hX0_close i, hK_δ, hi, hd_pos]
        · linarith only [hy0 ▸ hy0_pair_le ha hc, h2δ_lt_R, hac]
      have hbefore : ∀ s ∈ Ico 0 t_star,
          (∀ i : Fin N, ‖X s i - x s i‖ < d_min / 4) ∧
          (∀ i : Fin N, ∀ a ∈ S i, ∀ c ∈ S i, ‖y s a - y s c‖ < R_diam) := fun s hs ↦ by
        by_contra hnot
        exact (csInf_le hBad_bdd ⟨⟨hs.1, hs.2.le.trans ht_Icc.2⟩, by
          by_contra hno; push Not at hno; exact hnot ⟨hno.1, hno.2⟩⟩).not_gt hs.2
      have hne_bot : (𝓝[Ico 0 t_star] t_star).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht_pos.ne]; exact ⟨ht_pos.le, le_rfl⟩
      have hIco_sub : Ico 0 t_star ⊆ Icc 0 τ := fun s hs ↦ ⟨hs.1, hs.2.le.trans ht_Icc.2⟩
      have hstar_le : ∀ s ∈ Icc 0 t_star,
          (∀ i : Fin N, ‖X s i - x s i‖ ≤ d_min / 4) ∧
          (∀ i : Fin N, ∀ a ∈ S i, ∀ c ∈ S i, ‖y s a - y s c‖ ≤ R_diam) := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact ⟨fun i ↦ le_of_tendsto ((((hX_cont i).sub ((hx.continuousOn i).mono
                (Icc_subset_Icc_right hτT))).norm.continuousWithinAt ht_Icc).mono hIco_sub)
              (eventually_mem_nhdsWithin.mono fun u hu ↦ ((hbefore u hu).1 i).le),
            fun i a ha c hc ↦ le_of_tendsto ((((hy.continuousOn a).sub
                (hy.continuousOn c)).norm.continuousWithinAt ht_Icc).mono hIco_sub)
              (eventually_mem_nhdsWithin.mono fun u hu ↦ ((hbefore u hu).2 i a ha c hc).le)⟩
        · exact ⟨fun i ↦ ((hbefore s ⟨hs.1, hlt⟩).1 i).le,
            fun i a ha c hc ↦ ((hbefore s ⟨hs.1, hlt⟩).2 i a ha c hc).le⟩
      have hy_star : IsPointVortexSolOn m_full (Icc 0 t_star) y :=
        hy.mono fun s hs ↦ ⟨hs.1, hs.2.trans ht_Icc.2⟩
      have hX_gron := gronwall_clusterCenter_on_Icc hpart hmS hm_ne (ht_Icc.2.trans hτT) hx
        hy_star hK_cc_ge hR_diam_pos.le hd_pos hK_diam_R hd_sep
        (fun s hs ↦ (hstar_le s hs).1) (fun s hs ↦ (hstar_le s hs).2) hX0_close
      have hX_star_lt : ∀ i : Fin N, ‖X t_star i - x t_star i‖ < d_min / 4 := fun i ↦ by
        have hgr := hX_gron t_star ⟨ht_pos.le, le_rfl⟩ i; rw [hR_diam_eq] at hgr
        linarith only [hgr, hg_δ, hd_pos]
      have hY_star_lt : ∀ i : Fin N, ∀ a ∈ S i, ∀ c ∈ S i,
          ‖y t_star a - y t_star c‖ < R_diam := fun i a ha c hc ↦ by
        rcases eq_or_ne a c with rfl | hac
        · simpa using hR_diam_pos
        have hlem := lemma12_singleton_pair_on_cluster hpart hmS hm_ne hκ hm_sub hK_cc_ge
          hTv_pos hTv_gt1 hTv_thresh hC0_le_sqrt hR_diam_pos hR_le1 hK_diam_R hf_sub_pos
          (min_le_left _ _) (min_le_right _ _) hR_le_f ht_pos.le (ht_Icc.2.trans hτT) hT_le_Tv
          hd_sep hy_star (fun s hs ↦ (hstar_le s hs).1) (fun s hs ↦ (hstar_le s hs).2) ha hc
          hac (s₁ := 0) ⟨le_rfl, ht_pos.le⟩ (s₂ := t_star) ⟨ht_pos.le, le_rfl⟩
        have h0_norm_pos : 0 < ‖y 0 a - y 0 c‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hy_star.pairwise_ne ⟨le_rfl, ht_pos.le⟩ hac))
        have hp0_ge : 2 * α_max ≤ shiftedLogDist Tv m_full (y 0) {a} {c} := by
          rw [shiftedLogDist_singleton hm_full_ne]
          have hlog_le := Real.log_le_log h0_norm_pos (hy0 ▸ hy0_pair_le ha hc)
          rw [Real.log_mul two_ne_zero hδ_pos.ne', hδ_eq_Tv, Real.log_rpow hTv_pos] at hlog_le
          have hne := hlogTv_pos.ne'
          have hdiv_le := (div_le_div_of_nonneg_right hlog_le hlogTv_pos.le).trans_eq
            (show (Real.log 2 + -(2 * α_max) * Real.log Tv) / Real.log Tv =
              Real.log 2 / Real.log Tv - 2 * α_max by field_simp; ring)
          linarith only [hdiv_le, hlog2_le]
        have hpt_pos := shiftedLogDist_pos_of_lt_half hm_full_ne hTv_gt1
          (hy_star.pairwise_ne ⟨ht_pos.le, le_rfl⟩ hac)
          ((((hstar_le t_star ⟨ht_pos.le, le_rfl⟩).2 i a ha c hc).trans hR_le1).trans_lt
            (Real.one_lt_rpow hTv_gt1 (by norm_num)))
        have hpt_gt2 : 2 < shiftedLogDist Tv m_full (y t_star) {a} {c} := by
          have h1 := (div_lt_iff₀ hpt_pos).mp hlem
          have hα_i_pos := slowGrowthAlpha_pos (S i).card (S i).card
          by_contra hle; push Not at hle
          nlinarith only [h1, hp0_ge, hle, hα_i_pos, hα_le i]
        have hlt := norm_lt_rpow_of_shiftedLogDist_gt hm_full_ne hTv_gt1
          (hy_star.pairwise_ne ⟨ht_pos.le, le_rfl⟩ hac) hpt_gt2
        rwa [show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num] at hlt
      rcases ht_mem.2 with ⟨i, hi⟩ | ⟨i, a, ha, c, hc, hac⟩
      · exact (hX_star_lt i).not_ge hi
      · exact (hY_star_lt i a ha c hc).not_ge hac
    have hboot_le : ∀ s ∈ Icc 0 τ,
        (∀ i : Fin N, ‖X s i - x s i‖ ≤ d_min / 4) ∧
        (∀ i : Fin N, ∀ a ∈ S i, ∀ c ∈ S i, ‖y s a - y s c‖ ≤ R_diam) := fun s hs ↦
      ⟨fun i ↦ ((hboot_strict s hs).1 i).le,
       fun i a ha c hc ↦ ((hboot_strict s hs).2 i a ha c hc).le⟩
    have hX_gron := gronwall_clusterCenter_on_Icc hpart hmS hm_ne hτT hx hy hK_cc_ge
      hR_diam_pos.le hd_pos hK_diam_R hd_sep
      (fun s hs ↦ (hboot_le s hs).1) (fun s hs ↦ (hboot_le s hs).2) hX0_close
    refine ⟨hboot_strict, fun s hs i ↦ by simpa only [hR_diam_eq] using hX_gron s hs i,
      fun s hs i k hk ↦ ?_⟩
    have hdev_le : ‖y s k - X s i‖ ≤ K_cc * δ ^ q_diam :=
      hR_diam_eq ▸ norm_sub_clusterCenter_le_of_diam hpart hmS hm_ne hK_cc_ge hR_diam_pos.le
        (fun j ↦ (hboot_le s hs).2 j) hk
    have htri := norm_add_le (y s k - X s i) (X s i - x s i)
    rw [sub_add_sub_cancel] at htri
    have hgr := hX_gron s hs i; rw [hR_diam_eq] at hgr
    exact htri.trans (by dsimp only [f, g]; linarith only [hdev_le, hgr])
  rcases exists_global_or_maximal_collision m_full hy₀ with
    ⟨y, hy0, hy_global, _⟩ | ⟨T_max, hT_max, y, _, hy0, hy_ico, _, _, hcoll⟩
  · have hy_T : IsPointVortexSolOn m_full (Icc 0 T) y := hy_global.mono Icc_subset_Ici_self
    exact ⟨y, hy0, hy_T, (boot_on_Icc hT.le le_rfl hy0 hy_T).2.2⟩
  · have hT_le_or : T < T_max := by
      by_contra hle_not
      have hT_max_le : T_max ≤ T := le_of_not_gt hle_not
      by_cases hM2 : M < 2
      · obtain ⟨_, _, j, k, hjk, _⟩ := hcoll 1 zero_lt_one 0 hT_max
        exact hjk (Fin.ext (by omega))
      let pairs : Finset (Fin M × Fin M) :=
        Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≠ p.2
      have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
      let ε_intra : ℝ := pairs.inf' hpairs_ne fun p : Fin M × Fin M ↦
        Tv ^ (1 / 2 - α_max * shiftedLogDist Tv m_full y₀ {p.1} {p.2})
      let ε_floor : ℝ := min (d_min / 4) ε_intra
      have hε_floor_pos : 0 < ε_floor :=
        lt_min (by positivity)
          ((Finset.lt_inf'_iff _).mpr fun _ _ ↦ Real.rpow_pos_of_pos hTv_pos _)
      obtain ⟨τ, hτ_ico, a, c, hac, hlt_floor⟩ := hcoll ε_floor hε_floor_pos 0 hT_max
      have hτ_le_T : τ ≤ T := hτ_ico.2.le.trans hT_max_le
      have hy_τ : IsPointVortexSolOn m_full (Icc 0 τ) y :=
        hy_ico.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ_ico.2⟩
      obtain ⟨hboot_τ, _, _⟩ := boot_on_Icc hτ_ico.1 hτ_le_T hy0 hy_τ
      obtain ⟨i_a, ha⟩ := hpart.exists_mem (Finset.mem_univ a)
      obtain ⟨i_c, hc⟩ := hpart.exists_mem (Finset.mem_univ c)
      have hge_floor : ε_floor ≤ ‖y τ a - y τ c‖ := by
        by_cases hic : i_a = i_c
        · subst hic
          have hlem := lemma12_singleton_pair_on_cluster hpart hmS hm_ne hκ hm_sub hK_cc_ge
            hTv_pos hTv_gt1 hTv_thresh hC0_le_sqrt hR_diam_pos hR_le1 hK_diam_R hf_sub_pos
            (min_le_left _ _) (min_le_right _ _) hR_le_f hτ_ico.1 hτ_le_T hT_le_Tv hd_sep hy_τ
            (fun s hs i ↦ ((hboot_τ s hs).1 i).le)
            (fun s hs i u hu v hv ↦ ((hboot_τ s hs).2 i u hu v hv).le)
            ha hc hac (s₁ := τ) ⟨hτ_ico.1, le_rfl⟩ (s₂ := 0) ⟨le_rfl, hτ_ico.1⟩
          rw [hy0] at hlem
          have hp0_pos := shiftedLogDist_pos_of_lt_half hm_full_ne hTv_gt1
            (mem_vortexConfigSpace_iff.mp hy₀ hac)
            ((hy0_pair_le ha hc).trans_lt (h2δ_lt_R.trans_le (hR_le1.trans
              (Real.one_lt_rpow hTv_gt1 (by norm_num)).le)))
          have hpt_lt : shiftedLogDist Tv m_full (y τ) {a} {c} <
              α_max * shiftedLogDist Tv m_full y₀ {a} {c} := by
            linarith only [(div_lt_iff₀ hp0_pos).mp hlem,
              mul_le_mul_of_nonneg_right (hα_le i_a) hp0_pos.le]
          have hexp := rpow_lt_norm_of_shiftedLogDist_lt hm_full_ne hTv_gt1
            (hy_τ.pairwise_ne ⟨hτ_ico.1, le_rfl⟩ hac) hpt_lt
          exact ((min_le_right _ _).trans (Finset.inf'_le (fun p : Fin M × Fin M ↦
            Tv ^ (1 / 2 - α_max * shiftedLogDist Tv m_full y₀ {p.1} {p.2}))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, c), hac⟩))).trans hexp.le
        · have htri := norm_sub_le_five (x τ i_a) (clusterCenter m_full (y τ) (S i_a)) (y τ a)
            (y τ c) (clusterCenter m_full (y τ) (S i_c)) (x τ i_c)
          rw [norm_sub_rev (x τ i_a) (clusterCenter m_full (y τ) (S i_a)),
            norm_sub_rev (clusterCenter m_full (y τ) (S i_a)) (y τ a)] at htri
          refine (min_le_left (d_min / 4) ε_intra).trans ?_
          have hcl : ∀ (p : Fin M) (i : Fin N), p ∈ S i →
              ‖y τ p - clusterCenter m_full (y τ) (S i)‖ ≤ K_cc * R_diam :=
            fun p i hp ↦ norm_sub_clusterCenter_le_of_diam hpart hmS hm_ne hK_cc_ge hR_diam_pos.le
              (fun j u hu v hv ↦ ((hboot_τ τ ⟨hτ_ico.1, le_rfl⟩).2 j u hu v hv).le) hp
          linarith only [htri, hd_sep τ ⟨hτ_ico.1, hτ_le_T⟩ i_a i_c hic,
            (hcl a i_a ha).trans hK_diam_R, (hcl c i_c hc).trans hK_diam_R,
            ((hboot_τ τ ⟨hτ_ico.1, le_rfl⟩).1 i_a).le,
            ((hboot_τ τ ⟨hτ_ico.1, le_rfl⟩).1 i_c).le]
      exact not_lt_of_ge hge_floor hlt_floor
    have hy_T : IsPointVortexSolOn m_full (Icc 0 T) y :=
      hy_ico.mono (Icc_subset_Ico_right hT_le_or)
    exact ⟨y, hy0, hy_T, (boot_on_Icc hT.le le_rfl hy0 hy_T).2.2⟩

/-- **Corollary 15 (`\label{corr:fintime}`, general `OrderMassCondition` form)** for an arbitrary
finite number `N` of vortices: replacing each vortex `i` by a cluster of `n i > 0` vortices whose
masses sum to `m i` and satisfy `OrderMassCondition (κ i) (m_sub i)`
(`slowGrowthKappa (n i) ≤ κ i`) yields a solution on `[0, T]` staying within `f δ → 0` of
`x t i`. -/
theorem corollary15_orderMass {N : ℕ} (m : Fin N → ℝ) {T : ℝ} (hT : 0 < T)
    {x : ℝ → Fin N → ℂ} (hx : IsPointVortexSolOn m (Icc 0 T) x)
    {n : Fin N → ℕ} (hn : ∀ i : Fin N, 0 < n i)
    {κ : Fin N → ℝ} (hκ : ∀ i : Fin N, slowGrowthKappa (n i) ≤ κ i)
    {m_sub : ∀ i : Fin N, Fin (n i) → ℝ}
    (hm_sum : ∀ i : Fin N, ∑ k : Fin (n i), m_sub i k = m i)
    (hm_sub : ∀ i : Fin N, OrderMassCondition (κ i) (m_sub i)) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ y₀ : Fin (∑ i : Fin N, n i) → ℂ,
          y₀ ∈ vortexConfigSpace (Fin (∑ i : Fin N, n i)) →
          (∀ i : Fin N, ∀ k ∈ swarmClusterFinset n i, ‖y₀ k - x 0 i‖ ≤ δ) →
          ∃ y : ℝ → Fin (∑ i : Fin N, n i) → ℂ,
            y 0 = y₀ ∧
            IsPointVortexSolOn (swarmMass m_sub) (Icc 0 T) y ∧
            ∀ t ∈ Icc 0 T, ∀ i : Fin N, ∀ k ∈ swarmClusterFinset n i, ‖y t k - x t i‖ ≤ f δ :=
  finiteTimeStability_of_partition m hT hx (isSubclusterPartition_swarm hn)
    (fun i ↦ (subsetMass_swarm m_sub i).trans (hm_sum i))
    (fun i ↦ (card_swarmClusterFinset n i).symm ▸ hκ i)
    (fun i ↦ subsetOrderMassCondition_swarm (hm_sub i))

/-- **Corollary 15 (`\label{corr:fintime}`, Condition 10 / `SimpleMassCondition` form)** for an
arbitrary finite number `N` of vortices. -/
theorem corollary15_simpleMass {N : ℕ} (m : Fin N → ℝ) {T : ℝ} (hT : 0 < T)
    {x : ℝ → Fin N → ℂ} (hx : IsPointVortexSolOn m (Icc 0 T) x)
    {n h : Fin N → ℕ} (hn : ∀ i : Fin N, 0 < n i)
    {κ : Fin N → ℝ} (hκ : ∀ i : Fin N, slowGrowthKappa (n i) ≤ κ i)
    {m_sub : ∀ i : Fin N, Fin (n i) → ℝ}
    (hm_sum : ∀ i : Fin N, ∑ k : Fin (n i), m_sub i k = m i)
    (hm_sub : ∀ i : Fin N, SimpleMassCondition (κ i) (h i) (m_sub i)) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ y₀ : Fin (∑ i : Fin N, n i) → ℂ,
          y₀ ∈ vortexConfigSpace (Fin (∑ i : Fin N, n i)) →
          (∀ i : Fin N, ∀ k ∈ swarmClusterFinset n i, ‖y₀ k - x 0 i‖ ≤ δ) →
          ∃ y : ℝ → Fin (∑ i : Fin N, n i) → ℂ,
            y 0 = y₀ ∧
            IsPointVortexSolOn (swarmMass m_sub) (Icc 0 T) y ∧
            ∀ t ∈ Icc 0 T, ∀ i : Fin N, ∀ k ∈ swarmClusterFinset n i, ‖y t k - x t i‖ ≤ f δ :=
  corollary15_orderMass m hT hx hn hκ hm_sum
    fun i ↦ simpleMassCondition_to_orderMassCondition (hm_sub i)

/-- **Corollary 15 (`\label{corr:fintime}`, literal three-vortex statement)**: specialization of
`corollary15_simpleMass` to `N = 3` vortices. -/
theorem corollary15_three_vortices (m : Fin 3 → ℝ) {T : ℝ} (hT : 0 < T)
    {x : ℝ → Fin 3 → ℂ} (hx : IsPointVortexSolOn m (Icc 0 T) x)
    {n h : Fin 3 → ℕ} (hn : ∀ i : Fin 3, 0 < n i)
    {κ : Fin 3 → ℝ} (hκ : ∀ i : Fin 3, slowGrowthKappa (n i) ≤ κ i)
    {m_sub : ∀ i : Fin 3, Fin (n i) → ℝ}
    (hm_sum : ∀ i : Fin 3, ∑ k : Fin (n i), m_sub i k = m i)
    (hm_sub : ∀ i : Fin 3, SimpleMassCondition (κ i) (h i) (m_sub i)) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ y₀ : Fin (∑ i : Fin 3, n i) → ℂ,
          y₀ ∈ vortexConfigSpace (Fin (∑ i : Fin 3, n i)) →
          (∀ i : Fin 3, ∀ k ∈ swarmClusterFinset n i, ‖y₀ k - x 0 i‖ ≤ δ) →
          ∃ y : ℝ → Fin (∑ i : Fin 3, n i) → ℂ,
            y 0 = y₀ ∧
            IsPointVortexSolOn (swarmMass m_sub) (Icc 0 T) y ∧
            ∀ t ∈ Icc 0 T, ∀ i : Fin 3, ∀ k ∈ swarmClusterFinset n i, ‖y t k - x t i‖ ≤ f δ :=
  corollary15_simpleMass m hT hx hn hκ hm_sum hm_sub

/-- Concrete non-vacuity witness for `corollary15_simpleMass`: a co-rotating 2-vortex pair on
`[0, 1]` whose first vortex is replaced by a 4-vortex mixed-sign `SimpleMassCondition` cluster
and whose second vortex is replaced by a singleton cluster. -/
theorem exists_corollary15_witness :
    ∃ (m : Fin 2 → ℝ) (x : ℝ → Fin 2 → ℂ) (n h : Fin 2 → ℕ)
      (m_sub : ∀ i : Fin 2, Fin (n i) → ℝ),
      IsPointVortexSolOn m (Icc 0 1) x ∧
      (∀ i, 0 < n i) ∧
      (∀ i, ∑ k : Fin (n i), m_sub i k = m i) ∧
      (∀ i, SimpleMassCondition (slowGrowthKappa (n i)) (h i) (m_sub i)) ∧
      (∃ i : Fin 2, ∃ k₁ k₂ : Fin (n i), m_sub i k₁ < 0 ∧ 0 < m_sub i k₂) := by
  let κ₄ : ℝ := slowGrowthKappa 4
  let m₀ : Fin 4 → ℝ := ![-1, -1, κ₄ + 1, κ₄ + 1]
  let μ : ℝ := 2 * κ₄
  have hκ₄_pos : 0 < κ₄ := (Nat.cast_nonneg 4).trans_lt (cast_lt_slowGrowthKappa 4)
  have hμ_pos : 0 < μ := by positivity
  let ω : ℂ := ((μ / 2 : ℝ) : ℂ)
  let m : Fin 2 → ℝ := fun _ ↦ μ
  let n : Fin 2 → ℕ := ![4, 1]
  let h : Fin 2 → ℕ := ![2, 0]
  let m_sub : ∀ i : Fin 2, Fin (n i) → ℝ
    | ⟨0, _⟩ => m₀
    | ⟨1, _⟩ => fun _ ↦ μ
  let x : ℝ → Fin 2 → ℂ := fun t i ↦
    if i = 0 then Complex.exp (Complex.I * ω * (t : ℂ))
    else -Complex.exp (Complex.I * ω * (t : ℂ))
  have hx_sol : IsPointVortexSolOn m (Icc 0 1) x := by
    refine isPointVortexSolOn_iff.mpr ⟨fun t _ i j hij heq ↦ ?_, fun t _ i ↦ ?_⟩
    · have hexp_ne : Complex.exp (Complex.I * ω * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have hx0 : x t 0 = Complex.exp (Complex.I * ω * (t : ℂ)) :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hx1 : x t 1 = -Complex.exp (Complex.I * ω * (t : ℂ)) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · change x t 0 = x t 1 at heq; rw [hx0, hx1] at heq
        have h2 : 2 * Complex.exp (Complex.I * ω * (t : ℂ)) = 0 := by linear_combination heq
        exact hexp_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
      · change x t 1 = x t 0 at heq; rw [hx0, hx1] at heq
        have h2 : 2 * Complex.exp (Complex.I * ω * (t : ℂ)) = 0 := by linear_combination heq.symm
        exact hexp_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    · have hlin_d : HasDerivAt (fun s : ℝ ↦ Complex.I * ω * (s : ℂ)) (Complex.I * ω) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * ω)
      have hexp_d : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ω * (s : ℂ)))
          ((Complex.I * ω) * Complex.exp (Complex.I * ω * (t : ℂ))) t := by
        simpa only [mul_comm _ (Complex.exp _)] using hlin_d.cexp
      have hnorm : ‖Complex.exp (Complex.I * ω * (t : ℂ))‖ = 1 := by
        rw [show Complex.I * ω * (t : ℂ) = Complex.I * (((μ / 2 * t : ℝ) : ℂ)) by
          dsimp only [ω]; push_cast; ring]
        exact Complex.norm_exp_I_mul_ofReal _
      have hvel0 : vortexVelocity m (x t) 0 =
          (Complex.I * ω) * Complex.exp (Complex.I * ω * (t : ℂ)) := by
        rw [vortexVelocity_apply, Fin.sum_univ_two]
        simp only [x, Fin.isValue, ↓reduceIte, Fin.reduceEq, sub_self, vortexKernel_zero,
          smul_zero, zero_add, sub_neg_eq_add, ← two_mul, m]
        have he_ne : Complex.exp (Complex.I * ω * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        have hst : (starRingEnd ℂ) (Complex.exp (Complex.I * ω * (t : ℂ))) =
            (Complex.exp (Complex.I * ω * (t : ℂ)))⁻¹ :=
          eq_inv_of_mul_eq_one_right
            (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num)
        rw [vortexKernel_eq_I_div_conj, Complex.real_smul, Complex.star_def, map_mul,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal, hst]
        dsimp only [ω]; push_cast; field_simp
      fin_cases i
      · change HasDerivWithinAt (fun s : ℝ ↦ x s 0) (vortexVelocity m (x t) 0) (Icc 0 1) t
        rw [show (fun s : ℝ ↦ x s 0) = fun s : ℝ ↦ Complex.exp (Complex.I * ω * (s : ℂ)) by
          ext s; simp [x], hvel0]
        exact hexp_d.hasDerivWithinAt
      · change HasDerivWithinAt (fun s : ℝ ↦ x s 1) (vortexVelocity m (x t) 1) (Icc 0 1) t
        have hvel1 : vortexVelocity m (x t) 1 = -vortexVelocity m (x t) 0 := by
          simp only [vortexVelocity_apply, Fin.sum_univ_two, x, Fin.isValue, ↓reduceIte,
            Fin.reduceEq, sub_self, vortexKernel_zero, smul_zero, add_zero, zero_add, m]
          rw [vortexKernel_sub_comm (-Complex.exp _) (Complex.exp _), smul_neg]
        rw [show (fun s : ℝ ↦ x s 1) = fun s : ℝ ↦ -Complex.exp (Complex.I * ω * (s : ℂ)) by
          ext s; simp [x], hvel1, hvel0]
        exact hexp_d.neg.hasDerivWithinAt
  have hm0_simp : SimpleMassCondition κ₄ 2 m₀ := by
    refine simpleMassCondition_iff.mpr
      ⟨by omega, fun i hi ↦ ?_, fun j hj ↦ ?_, fun i j hi hj ↦ ?_⟩
    · fin_cases i <;> simp_all [m₀]
    · fin_cases j <;> simp_all [m₀] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp_all [m₀]
  have hm1_simp : SimpleMassCondition (slowGrowthKappa 1) 0 (m_sub 1) :=
    simpleMassCondition_iff.mpr ⟨by omega, fun _ hi ↦ by omega, fun _ _ ↦ hμ_pos,
      fun _ _ hi _ ↦ by omega⟩
  refine ⟨m, x, n, h, m_sub, hx_sol, fun i ↦ by fin_cases i <;> norm_num [n], fun i ↦ ?_,
    fun i ↦ ?_, ⟨0, ⟨0, by norm_num [n]⟩, ⟨2, by norm_num [n]⟩,
      by change m₀ 0 < 0; norm_num [m₀], by change 0 < m₀ 2; simp [m₀]; linarith⟩⟩
  · fin_cases i
    · change ∑ k : Fin 4, m₀ k = μ
      simp only [Fin.sum_univ_four, m₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    · change ∑ _ : Fin 1, μ = μ; simp
  · fin_cases i <;> [exact hm0_simp; exact hm1_simp]

end CorollarySixteen

/-! ### Open Slow-Growth Mass Sets and Section 1 Theorem 3 Overview -/

section TheoremThreeOverview

/-- Under `SimpleMassCondition κ h m`, `{m : Fin n → ℝ | SimpleMassCondition κ h m}` is open in
`Fin n → ℝ`. -/
theorem isOpen_simpleMassCondition (n h : ℕ) (κ : ℝ) :
    IsOpen {m : Fin n → ℝ | SimpleMassCondition κ h m} := by
  by_cases hn : h ≤ n
  · rw [show {m : Fin n → ℝ | SimpleMassCondition κ h m} =
        (⋂ i : Fin n, ⋂ (_ : i.val < h), {m : Fin n → ℝ | m i < 0}) ∩
        (⋂ j : Fin n, ⋂ (_ : h ≤ j.val), {m : Fin n → ℝ | 0 < m j}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i.val < h), ⋂ (_ : h ≤ j.val),
          {m : Fin n → ℝ | κ * |m i| < m j}) by
      ext m; simp only [mem_ofPred_eq, simpleMassCondition_iff, hn, true_and, mem_inter_iff,
        mem_iInter]; tauto]
    exact IsOpen.inter (IsOpen.inter (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite
        fun _ ↦ isOpen_lt (continuous_apply i) continuous_const)
      (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const (continuous_apply j)))
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite
        fun _ ↦ isOpen_iInter_of_finite fun _ ↦
          isOpen_lt (continuous_const.mul (continuous_apply i).abs) (continuous_apply j))
  · rw [show {m : Fin n → ℝ | SimpleMassCondition κ h m} = ∅ by
      ext m; simp only [mem_ofPred_eq, simpleMassCondition_iff, hn, false_and,
        mem_empty_iff_false]]
    exact isOpen_empty

private lemma opp_sign_strict_lt_of_orderMass {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : 1 ≤ κ) (hne : ∀ i : Fin n, m i ≠ 0) (σ : Fin n ≃ Fin n)
    (hmono : Monotone (fun i ↦ |m (σ i)|))
    (hgap : ∀ (i : ℕ) (hi : i + 1 < n),
      m (σ ⟨i, by omega⟩) * m (σ ⟨i + 1, hi⟩) < 0 →
      κ * |m (σ ⟨i, by omega⟩)| < |m (σ ⟨i + 1, hi⟩)|)
    {i j : Fin n} (hij : i < j) (hsign : m (σ i) * m (σ j) < 0) :
    κ * |m (σ i)| < |m (σ j)| := by
  have hex_flip : ∃ r : ℕ, ∃ hr : r + 1 < n,
      i.val ≤ r ∧ r + 1 ≤ j.val ∧ m (σ ⟨r, by omega⟩) * m (σ ⟨r + 1, hr⟩) < 0 := by
    by_contra hnone; push Not at hnone
    have hsame : ∀ t : ℕ, ∀ ht : t < n, i.val ≤ t → t ≤ j.val →
        0 < m (σ ⟨t, ht⟩) * m (σ i) := fun t ht hit htj ↦ by
      induction t with
      | zero =>
        rw [show (⟨0, ht⟩ : Fin n) = i from Fin.ext (Nat.eq_zero_of_le_zero hit).symm]
        exact mul_self_pos.mpr (hne (σ i))
      | succ t ih =>
        rcases eq_or_lt_of_le hit with heq | hlt
        · rw [show (⟨t + 1, ht⟩ : Fin n) = i from Fin.ext heq.symm]
          exact mul_self_pos.mpr (hne (σ i))
        · have ih_t := ih (by omega) (by omega) (by omega)
          have hstep := lt_of_le_of_ne (hnone t ht (by omega) htj)
            (mul_ne_zero (hne _) (hne _)).symm
          have hsq : 0 < m (σ ⟨t, by omega⟩) ^ 2 := sq_pos_of_ne_zero (hne _)
          nlinarith [mul_pos ih_t hstep]
    have hpos := hsame j.val j.isLt hij.le le_rfl
    rw [Fin.eta j j.isLt, mul_comm] at hpos; linarith
  rcases hex_flip with ⟨r, hr, hir, hrj, hflip⟩
  have h1 : |m (σ i)| ≤ |m (σ ⟨r, by omega⟩)| := hmono (Fin.mk_le_mk.mpr hir)
  have h2 : |m (σ ⟨r + 1, hr⟩)| ≤ |m (σ j)| := hmono (Fin.mk_le_mk.mpr hrj)
  nlinarith [hgap r hr hflip]

/-- For `1 ≤ κ`, `{m : Fin n → ℝ | OrderMassCondition κ m}` is open in `Fin n → ℝ`. -/
theorem isOpen_orderMassCondition {n : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) :
    IsOpen {m : Fin n → ℝ | OrderMassCondition κ m} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show {m : Fin 0 → ℝ | OrderMassCondition κ m} = univ by
      ext m; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact orderMassCondition_iff.mpr
        ⟨fun i ↦ i.elim0, Equiv.refl _, fun i ↦ i.elim0, fun _ hi ↦ by omega⟩]
    exact isOpen_univ
  rw [Metric.isOpen_iff]
  intro m₀ hm₀
  obtain ⟨hne, σ, hmono, hgap⟩ := orderMassCondition_iff.mp hm₀
  let i₀ : Fin n := ⟨0, hn⟩
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hopp_minmax : ∀ a b : Fin n, m₀ a * m₀ b < 0 →
      κ * min |m₀ a| |m₀ b| < max |m₀ a| |m₀ b| := fun a b hsign ↦ by
    have hab : σ.symm a ≠ σ.symm b := fun h ↦ by
      have heq := σ.symm.injective h; rw [heq] at hsign; linarith [mul_self_nonneg (m₀ b)]
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have hg := opp_sign_strict_lt_of_orderMass hκ hne σ hmono hgap hlt
        (by simpa only [Equiv.apply_symm_apply] using hsign)
      have hle : |m₀ a| ≤ |m₀ b| := by simpa only [Equiv.apply_symm_apply] using hmono hlt.le
      simp only [Equiv.apply_symm_apply] at hg; rwa [min_eq_left hle, max_eq_right hle]
    · have hg := opp_sign_strict_lt_of_orderMass hκ hne σ hmono hgap hlt
        (by simpa only [Equiv.apply_symm_apply, mul_comm] using hsign)
      have hle : |m₀ b| ≤ |m₀ a| := by simpa only [Equiv.apply_symm_apply] using hmono hlt.le
      simp only [Equiv.apply_symm_apply] at hg; rwa [min_eq_right hle, max_eq_left hle]
  let gap₁ : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ fun k : Fin n ↦ |m₀ k|
  have hgap₁_pos : 0 < gap₁ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ abs_pos.mpr (hne k)
  let oppPairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ m₀ p.1 * m₀ p.2 < 0
  let gap₂ : ℝ := if h : oppPairs.Nonempty then
    oppPairs.inf' h fun p : Fin n × Fin n ↦ |(|m₀ p.1| - |m₀ p.2|)| / 4 else 1
  have hgap₂_pos : 0 < gap₂ := by
    dsimp only [gap₂]; split_ifs with h
    · refine (Finset.lt_inf'_iff h).mpr fun p hp ↦ div_pos (abs_pos.mpr (sub_ne_zero.mpr ?_))
        (by norm_num)
      have hg := hopp_minmax p.1 p.2 (Finset.mem_filter.mp hp).2
      have hpos_min : 0 < min |m₀ p.1| |m₀ p.2| :=
        lt_min (abs_pos.mpr (hne p.1)) (abs_pos.mpr (hne p.2))
      have hlt : min |m₀ p.1| |m₀ p.2| < max |m₀ p.1| |m₀ p.2| := by
        nlinarith only [hg, hκ, hpos_min]
      exact fun heq ↦ by rw [heq, min_self, max_self] at hlt; exact lt_irrefl _ hlt
    · exact zero_lt_one
  let gap₃ : ℝ := if h : oppPairs.Nonempty then
    oppPairs.inf' h fun p : Fin n × Fin n ↦
      (max |m₀ p.1| |m₀ p.2| - κ * min |m₀ p.1| |m₀ p.2|) / (2 * (κ + 1)) else 1
  have hgap₃_pos : 0 < gap₃ := by
    dsimp only [gap₃]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun p hp ↦ div_pos
        (sub_pos.mpr (hopp_minmax p.1 p.2 (Finset.mem_filter.mp hp).2)) (by linarith only [hκ])
    · exact zero_lt_one
  let r : ℝ := min (gap₁ / 2) (min gap₂ gap₃)
  have hr_pos : 0 < r := lt_min (half_pos hgap₁_pos) (lt_min hgap₂_pos hgap₃_pos)
  refine ⟨r, hr_pos, fun {m} hm ↦ ?_⟩
  have hdist : ∀ k : Fin n, |m k - m₀ k| < r := fun k ↦ by
    simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm (m - m₀) k).trans_lt (by simpa [dist_eq_norm] using hm)
  have hr_gap₁ : r ≤ gap₁ / 2 := min_le_left _ _
  have hr_gap₂ : r ≤ gap₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_gap₃ : r ≤ gap₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hne_m : ∀ k : Fin n, m k ≠ 0 := fun k ↦ by
    have hk_le : gap₁ ≤ |m₀ k| := Finset.inf'_le (fun j : Fin n ↦ |m₀ j|) (Finset.mem_univ k)
    have hab := abs_sub_abs_le_abs_sub (m₀ k) (m k); rw [abs_sub_comm] at hab
    exact abs_pos.mp (by linarith only [hk_le, hab, hdist k, hr_gap₁, hgap₁_pos])
  have hsame_sign : ∀ k : Fin n, 0 < m k * m₀ k := fun k ↦ by
    have hk_le : gap₁ ≤ |m₀ k| := Finset.inf'_le (fun j : Fin n ↦ |m₀ j|) (Finset.mem_univ k)
    rcases lt_or_gt_of_ne (hne k) with hneg | hpos
    · have := abs_of_neg hneg
      exact mul_pos_of_neg_of_neg (by linarith only [(abs_lt.mp (hdist k)).2, this, hk_le,
        hr_gap₁, hgap₁_pos]) hneg
    · have := abs_of_pos hpos
      exact mul_pos (by linarith only [(abs_lt.mp (hdist k)).1, this, hk_le, hr_gap₁,
        hgap₁_pos]) hpos
  let rel : Fin n → Fin n → Prop := fun a b ↦ |m a| < |m b| ∨ (|m a| = |m b| ∧ a ≤ b)
  have hrel_trans : IsTrans (Fin n) rel := ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with h | ⟨e, l⟩ <;> rcases hbc with h' | ⟨e', l'⟩
    exacts [Or.inl (h.trans h'), Or.inl (e' ▸ h), Or.inl (e ▸ h'),
      Or.inr ⟨e.trans e', l.trans l'⟩]⟩
  have hrel_anti : Std.Antisymm rel := ⟨fun _ _ hab hba ↦ by
    rcases hab with h | ⟨e, l⟩ <;> rcases hba with h' | ⟨e', l'⟩
    exacts [absurd (h.trans h') (lt_irrefl _), absurd (e' ▸ h) (lt_irrefl _),
      absurd (e ▸ h') (lt_irrefl _), le_antisymm l l']⟩
  have hrel_tot : Std.Total rel := ⟨fun a b ↦
    (lt_trichotomy |m a| |m b|).elim (fun h ↦ Or.inl (Or.inl h)) fun h ↦ h.elim
      (fun e ↦ (le_total a b).elim (fun l ↦ Or.inl (Or.inr ⟨e, l⟩))
        (fun l ↦ Or.inr (Or.inr ⟨e.symm, l⟩))) (fun h' ↦ Or.inr (Or.inl h'))⟩
  let s : List (Fin n) := Finset.univ.sort rel
  have hs_nodup : s.Nodup := Finset.sort_nodup Finset.univ rel
  have hs_len : s.length = n := by simp [s]
  let f : Fin n → Fin n := fun i ↦ s[i.val]'(by rw [hs_len]; exact i.isLt)
  let τ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp
    fun i j hij ↦ Fin.ext <| hs_nodup.getElem_inj_iff.mp (by simpa [f] using hij))
  have hmono_τ : Monotone (fun i ↦ |m (τ i)|) := fun a b hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort Finset.univ rel)) a.val b.val
        (by rw [hs_len]; exact a.isLt) (by rw [hs_len]; exact b.isLt) hlt).elim
        le_of_lt fun h ↦ h.1.le
  refine orderMassCondition_iff.mpr ⟨hne_m, τ, hmono_τ, fun i hi hsign ↦ ?_⟩
  let a : Fin n := τ ⟨i, by omega⟩
  let b : Fin n := τ ⟨i + 1, hi⟩
  have hsign₀ : m₀ a * m₀ b < 0 := by
    have h1 := mul_pos (hsame_sign a) (hsame_sign b)
    have h2 : (m a * m b) * (m₀ a * m₀ b) = (m a * m₀ a) * (m b * m₀ b) := by ring
    nlinarith only [h1, h2, hsign]
  have hab_opp : (a, b) ∈ oppPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsign₀⟩
  have hne_opp : oppPairs.Nonempty := ⟨(a, b), hab_opp⟩
  have hgap2_le : gap₂ ≤ |(|m₀ a| - |m₀ b|)| / 4 := by
    dsimp only [gap₂]; split_ifs; exact Finset.inf'_le _ hab_opp
  have hgap3_le : gap₃ ≤ (max |m₀ a| |m₀ b| - κ * min |m₀ a| |m₀ b|) / (2 * (κ + 1)) := by
    dsimp only [gap₃]; split_ifs; exact Finset.inf'_le _ hab_opp
  have hda : |(|m a| - |m₀ a|)| < r :=
    (abs_abs_sub_abs_le_abs_sub (m a) (m₀ a)).trans_lt (hdist a)
  have hdb : |(|m b| - |m₀ b|)| < r :=
    (abs_abs_sub_abs_le_abs_sub (m b) (m₀ b)).trans_lt (hdist b)
  have hle_m : |m a| ≤ |m b| := hmono_τ (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hlt_m₀ : |m₀ a| < |m₀ b| := by
    by_contra hnot; push Not at hnot
    have h4r : 4 * r ≤ |m₀ a| - |m₀ b| := by
      have h1 : 4 * r ≤ |(|m₀ a| - |m₀ b|)| := by linarith only [hr_gap₂, hgap2_le]
      rwa [abs_of_nonneg (sub_nonneg.mpr hnot)] at h1
    linarith only [(abs_lt.mp hda).1, (abs_lt.mp hdb).2, hle_m, h4r, hr_pos]
  rw [min_eq_left hlt_m₀.le, max_eq_right hlt_m₀.le] at hgap3_le
  have hgap3_r : r * (2 * (κ + 1)) ≤ |m₀ b| - κ * |m₀ a| :=
    (le_div_iff₀ (by linarith only [hκ])).mp (hr_gap₃.trans hgap3_le)
  have hκ_ma : κ * |m a| < κ * (|m₀ a| + r) :=
    mul_lt_mul_of_pos_left (by linarith only [(abs_lt.mp hda).2]) hκ_pos
  have hmid : κ * (|m₀ a| + r) ≤ |m₀ b| - r := by nlinarith only [hgap3_r, hκ_pos, hr_pos]
  linarith only [hκ_ma, hmid, (abs_lt.mp hdb).1]

/-- **Section 1 Theorem 3 (`pointvorticesedited.tex` L192–199)** overview bundling all four parts
of the main theorem:
1. $O(\sqrt{T})$ movement bound under `NoTranslationCondition` (`movement_bound`).
2. Finite-time ODE breakdown only via isolated collision clusters under `NoTranslationCondition`
   (`exists_isolated_collision_cluster`).
3. Global existence and uniform boundedness under `OneBigNegativeMass`
   (`exists_global_and_bounded_of_oneBigNegative`).
4. Open slow-growth mass sets (`SimpleMassCondition`, `OrderMassCondition`) admitting global
   collision-free solutions with $O(t^{1/2 - \varepsilon(n)}) = o(\sqrt{t})$ growth
   (`thm_nocollisions_and_slow_growth`, `thm_nocollisions_and_slow_growth_orderMass`). -/
theorem theorem3_overview :
    (∀ {ι : Type*} [Fintype ι] {m : ι → ℝ}, NoTranslationCondition m →
      ∃ C > (0 : ℝ), ∀ {T : ℝ}, 0 < T → ∀ {t₁ : ℝ} {x : ℝ → ι → ℂ},
        IsPointVortexSolOn m (Ico t₁ (t₁ + T)) x →
        ∀ s ∈ Ico t₁ (t₁ + T), ∀ i : ι, ‖x s i - x t₁ i‖ < C * Real.sqrt T) ∧
    (∀ {ι : Type*} [Fintype ι] {m : ι → ℝ}, NoTranslationCondition m →
      ∀ {T : ℝ}, 0 < T → ∀ {x : ℝ → ι → ℂ}, IsPointVortexSolOn m (Ico 0 T) x →
        (∀ T' > T, ¬ ∃ y : ℝ → ι → ℂ, IsPointVortexSolOn m (Ico 0 T') y ∧ EqOn x y (Ico 0 T)) →
        ∃ (x_lim : ι → ℂ) (S : Finset ι) (R δ : ℝ),
          2 ≤ S.card ∧ 0 < R ∧ δ ∈ Ioo 0 T ∧
          (∀ i : ι, Tendsto (fun t ↦ x t i) (𝓝[<] T) (𝓝 (x_lim i))) ∧
          (∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∈ S, ‖x t a - x t b‖ ≤ R / 100) ∧
          (∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∉ S, R ≤ ‖x t a - x t b‖) ∧
          (∀ a ∈ S, ∀ b ∈ S, CollidesAt x T a b ∧ x_lim a = x_lim b)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i₀ : ι},
      OneBigNegativeMass m i₀ → ∀ {x₀ : ι → ℂ}, x₀ ∈ vortexConfigSpace ι →
        ∃ x : ℝ → ι → ℂ, IsPointVortexSolOn m univ x ∧ x 0 = x₀ ∧
          (∀ y : ℝ → ι → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x) ∧
          ∃ B : ℝ, ∀ t : ℝ, ∀ i : ι, ‖x t i‖ ≤ B) ∧
    ((∀ (n h : ℕ) (κ : ℝ), IsOpen {m : Fin n → ℝ | SimpleMassCondition κ h m}) ∧
      (∀ (n : ℕ) {κ : ℝ}, 1 ≤ κ → IsOpen {m : Fin n → ℝ | OrderMassCondition κ m}) ∧
      (∀ {n h : ℕ} {κ : ℝ} {m : Fin n → ℝ},
        slowGrowthKappa n ≤ κ → SimpleMassCondition κ h m →
        ∀ {x₀ : Fin n → ℂ}, x₀ ∈ vortexConfigSpace (Fin n) →
          ∃ x : ℝ → Fin n → ℂ,
            IsPointVortexSolOn m univ x ∧ x 0 = x₀ ∧
            (∀ y : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x) ∧
            (∀ t : ℝ, ∀ i j : Fin n, i ≠ j → 0 < ‖x t i - x t j‖) ∧
            (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ C_pos > (0 : ℝ), ∃ T₁ ≥ (1 : ℝ),
              (∀ t : ℝ, T₁ ≤ t → ∀ i j : Fin n, i ≠ j →
                c * t ^ (-slowGrowthAlpha n n / 2) ≤ ‖x t i - x t j‖ ∧
                  ‖x t i - x t j‖ ≤ C * t ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n))) ∧
              (∀ t : ℝ, ∀ i : Fin n,
                ‖x t i‖ ≤ C_pos * (1 + |t|) ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n))) ∧
              (∀ i : Fin n, Tendsto (fun t ↦ ‖x t i‖ / Real.sqrt t) atTop (𝓝 0)))) ∧
      (∀ {n : ℕ} {κ : ℝ} {m : Fin n → ℝ},
        slowGrowthKappa n ≤ κ → OrderMassCondition κ m →
        ∀ {x₀ : Fin n → ℂ}, x₀ ∈ vortexConfigSpace (Fin n) →
          ∃ x : ℝ → Fin n → ℂ,
            IsPointVortexSolOn m univ x ∧ x 0 = x₀ ∧
            (∀ y : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x) ∧
            (∀ t : ℝ, ∀ i j : Fin n, i ≠ j → 0 < ‖x t i - x t j‖) ∧
            (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ C_pos > (0 : ℝ), ∃ T₁ ≥ (1 : ℝ),
              (∀ t : ℝ, T₁ ≤ t → ∀ i j : Fin n, i ≠ j →
                c * t ^ (-slowGrowthAlpha n n / 2) ≤ ‖x t i - x t j‖ ∧
                  ‖x t i - x t j‖ ≤ C * t ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n))) ∧
              (∀ t : ℝ, ∀ i : Fin n,
                ‖x t i‖ ≤ C_pos * (1 + |t|) ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n))) ∧
              (∀ i : Fin n, Tendsto (fun t ↦ ‖x t i‖ / Real.sqrt t) atTop (𝓝 0))))) :=
  ⟨fun hm ↦ movement_bound hm,
   fun {_} _ {_} hm {_} hT {_} hx hmax ↦ exists_isolated_collision_cluster hm hT hx hmax,
   fun {_} _ _ {_ _} hm {_} hx₀ ↦ exists_global_and_bounded_of_oneBigNegative hm hx₀,
   ⟨fun n h κ ↦ isOpen_simpleMassCondition n h κ,
    fun n {_} hκ ↦ isOpen_orderMassCondition (n := n) hκ,
    fun {_ _ _ _} hκ hm {_} hx₀ ↦ thm_nocollisions_and_slow_growth hκ hm hx₀,
    fun {_ _ _} hκ hm {_} hx₀ ↦ thm_nocollisions_and_slow_growth_orderMass hκ hm hx₀⟩⟩

end TheoremThreeOverview

end Papers.arxiv_2402_07316

end
