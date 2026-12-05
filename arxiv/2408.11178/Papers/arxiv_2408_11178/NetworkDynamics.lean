module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import PaperLib.Order.Filter.LiminfLimsup

/-!
# Network Random Dynamical Systems, Locally Star-Like Graphs, and $\varepsilon$-Reduction

Foundational definitions and structural lemmas for mean-field dimensional reduction of network
random dynamical systems on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) and
`V → UnitAddCircle`.

## Main declarations

* **Locally star-like graphs**: `hubSet`, `lowDegSet`, `starLikeIndexAt`, `IsLocallyStarLike`,
  `degree_starGraph_zero`, `degree_starGraph_succ`, `maxDegree_starGraph_zero`,
  `hubSet_starGraph_zero`, `lowDegSet_starGraph_zero`, `isLocallyStarLike_starGraph_zero`,
  `exists_isLocallyStarLike`, `exists_not_isLocallyStarLike`.
* **Network RDS and mean-field reduced dynamics**: `networkStep`, `networkOrbit`, `effCoupling`,
  `hubFluctuation`, `starFluctuation`, `hubFluctuation_starGraph_zero_eq_starFluctuation`,
  `reducedHubStep`, `reducedHubOrbit`, `networkOrbit_succ_eq_reducedHubStep_add_hubFluctuation`,
  `networkOrbit_starGraph_succ_zero`.
* **Visit frequencies and $\varepsilon$-reduction**: `visitFreq`, `limsup_visitFreq_biUnion_le`,
  `AdmitsEpsReductionAt`, `AdmitsEpsReductionWithFreq`.

## Source correspondence

Formalizes Sections 1.1–1.2 and 2.1–2.2 of `reduction_CMP_f2.tex`:
* `eq:network_dynamics`, `eq:Gnetwork_dynamics`, `eq:Ghub_dynamics`: `networkStep`, `networkOrbit`.
* `eq:fluctuationXi`, `eq:f_alpha_omega`, `eq:reducedhub`: `starFluctuation`, `hubFluctuation`,
  `reducedHubStep`, `reducedHubOrbit`, `networkOrbit_succ_eq_reducedHubStep_add_hubFluctuation`,
  `networkOrbit_starGraph_succ_zero`.
* `def:reduction`: `visitFreq`, `AdmitsEpsReductionAt`, `AdmitsEpsReductionWithFreq`.
* `sec:reduction_loc_star_like` (locally star-like definition and star remark): `hubSet`,
  `lowDegSet`, `starLikeIndexAt`, `IsLocallyStarLike`, `isLocallyStarLike_starGraph_zero`.
-/

public section

open scoped Real NNReal Topology

namespace Papers.arxiv_2408_11178

open MeasureTheory Filter SimpleGraph

/-! ## Section 1: Graph and Locally Star-Like Infrastructure -/

section DegreeSets

variable {V : Type*} [Fintype V]

/-- The set of hub vertices of `G` at degree scale `Δ` (vertices with degree at least `Δ`). -/
def hubSet (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : Finset V :=
  Finset.univ.filter fun i ↦ Δ ≤ G.degree i

/-- The set of low-degree vertices of `G` at degree scale `δ` (degree at most `δ`). -/
def lowDegSet (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) : Finset V :=
  Finset.univ.filter fun i ↦ G.degree i ≤ δ

theorem hubSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    hubSet G Δ = Finset.univ.filter fun i ↦ Δ ≤ G.degree i := by rfl

@[simp, grind =]
theorem mem_hubSet {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {i : V} :
    i ∈ hubSet G Δ ↔ Δ ≤ G.degree i := by simp [hubSet]

theorem lowDegSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) :
    lowDegSet G δ = Finset.univ.filter fun i ↦ G.degree i ≤ δ := by rfl

@[simp, grind =]
theorem mem_lowDegSet {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} {i : V} :
    i ∈ lowDegSet G δ ↔ G.degree i ≤ δ := by simp [lowDegSet]

end DegreeSets

section LocallyStarLike

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fraction of neighbors of `i` in `G` with degree at most `δ` (`0` if `i` is isolated). -/
noncomputable def starLikeIndexAt (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (i : V) : ℝ :=
  ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) / (G.degree i : ℝ)

/-- A finite simple graph `G` is `(Δ, δ, ν)`-locally star-like if every hub vertex of degree at
least `Δ` has at least a fraction `ν` of its neighbors of degree at most `δ`. -/
def IsLocallyStarLike (G : SimpleGraph V) [DecidableRel G.Adj] (Δ δ : ℕ) (ν : ℝ) : Prop :=
  ∀ i ∈ hubSet G Δ, ν ≤ starLikeIndexAt G δ i

theorem starLikeIndexAt_def (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (i : V) :
    starLikeIndexAt G δ i =
      ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) / (G.degree i : ℝ) := by rfl

theorem isLocallyStarLike_def (G : SimpleGraph V) [DecidableRel G.Adj] (Δ δ : ℕ) (ν : ℝ) :
    IsLocallyStarLike G Δ δ ν ↔ ∀ i ∈ hubSet G Δ, ν ≤ starLikeIndexAt G δ i := Iff.rfl

@[simp, grind =]
theorem isLocallyStarLike_iff {G : SimpleGraph V} [DecidableRel G.Adj] {Δ δ : ℕ} {ν : ℝ} :
    IsLocallyStarLike G Δ δ ν ↔ ∀ i : V, Δ ≤ G.degree i → ν ≤ starLikeIndexAt G δ i := by
  simp [IsLocallyStarLike]

theorem starLikeIndexAt_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (i : V) :
    0 ≤ starLikeIndexAt G δ i := by rw [starLikeIndexAt_def]; positivity

theorem starLikeIndexAt_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (i : V) :
    starLikeIndexAt G δ i ≤ 1 := by
  rw [starLikeIndexAt_def]
  by_cases h : G.degree i = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq
      (G.card_neighborFinset_eq_degree i)

theorem starLikeIndexAt_mul_degree {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} {i : V}
    (hi : 0 < G.degree i) :
    starLikeIndexAt G δ i * (G.degree i : ℝ) =
      ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) := by
  rw [starLikeIndexAt_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hi.ne')]

theorem starLikeIndexAt_mono {G : SimpleGraph V} [DecidableRel G.Adj] {δ₁ δ₂ : ℕ} (hδ : δ₁ ≤ δ₂)
    (i : V) : starLikeIndexAt G δ₁ i ≤ starLikeIndexAt G δ₂ i := by
  rw [starLikeIndexAt_def, starLikeIndexAt_def]
  gcongr
  intro j hj
  exact mem_lowDegSet.mpr ((mem_lowDegSet.mp hj).trans hδ)

theorem IsLocallyStarLike.mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ₁ Δ₂ δ₁ δ₂ : ℕ} {ν₁ ν₂ : ℝ} (h : IsLocallyStarLike G Δ₁ δ₁ ν₁)
    (hΔ : Δ₁ ≤ Δ₂) (hδ : δ₁ ≤ δ₂) (hν : ν₂ ≤ ν₁) : IsLocallyStarLike G Δ₂ δ₂ ν₂ :=
  fun i hi ↦ hν.trans <|
    (h i (mem_hubSet.mpr (hΔ.trans (mem_hubSet.mp hi)))).trans (starLikeIndexAt_mono hδ i)

theorem starLikeIndexAt_congr {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} [DecidableRel G'.Adj]
    (e : G ≃g G') (δ : ℕ) (i : V) : starLikeIndexAt G' δ (e i) = starLikeIndexAt G δ i := by
  rw [starLikeIndexAt_def, starLikeIndexAt_def, e.degree_eq]
  congr 2
  refine Finset.card_bij (fun j _ ↦ e.symm j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun j hj ↦ ⟨e j, ?_, e.symm_apply_apply j⟩)
  · simp only [Finset.mem_inter, mem_neighborFinset, mem_lowDegSet] at hj ⊢
    refine ⟨?_, by simpa [e.symm.degree_eq] using hj.2⟩
    have hadj : G'.Adj (e i) (e (e.symm j)) := by simpa [e.apply_symm_apply] using hj.1
    exact e.map_rel_iff.mp hadj
  · simp only [Finset.mem_inter, mem_neighborFinset, mem_lowDegSet] at hj ⊢
    exact ⟨e.map_rel_iff.mpr hj.1, by simpa [e.degree_eq] using hj.2⟩

theorem isLocallyStarLike_congr {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} [DecidableRel G'.Adj]
    (e : G ≃g G') {Δ δ : ℕ} {ν : ℝ} :
    IsLocallyStarLike G Δ δ ν ↔ IsLocallyStarLike G' Δ δ ν := by
  simp only [isLocallyStarLike_iff]
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← e.apply_symm_apply w, starLikeIndexAt_congr]
    exact h (e.symm w) (by simpa [e.symm.degree_eq] using hw)
  · rw [← starLikeIndexAt_congr e δ v]
    exact h (e v) (by simpa [e.degree_eq] using hv)

end LocallyStarLike

section StarGraph

/-- The hub `0` of `starGraph (0 : Fin (L + 1))` has degree `L`. -/
@[simp]
theorem degree_starGraph_zero (L : ℕ) : (starGraph (0 : Fin (L + 1))).degree 0 = L := by
  simp [degree_starGraph_center]

/-- Every leaf `j.succ` of `starGraph (0 : Fin (L + 1))` has degree `1`. -/
@[simp, grind =]
theorem degree_starGraph_succ {L : ℕ} (j : Fin L) :
    (starGraph (0 : Fin (L + 1))).degree j.succ = 1 :=
  degree_starGraph_of_ne_center (Fin.succ_ne_zero j)

/-- The neighbor finset of hub `0` in `starGraph (0 : Fin (L + 1))` is `Finset.univ.erase 0`. -/
theorem neighborFinset_starGraph_zero (L : ℕ) :
    (starGraph (0 : Fin (L + 1))).neighborFinset 0 = Finset.univ.erase 0 := by
  ext v; simp [starGraph_adj, ne_comm]

/-- The neighbor finset of hub `0` in `starGraph (0 : Fin (L + 1))` is the image of `Fin.succ`. -/
theorem neighborFinset_starGraph_zero_eq_image (L : ℕ) :
    (starGraph (0 : Fin (L + 1))).neighborFinset 0 = Finset.univ.image Fin.succ := by
  rw [neighborFinset_starGraph_zero]
  ext v
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
  exact ⟨fun hv ↦ ⟨v.pred hv, Fin.succ_pred v hv⟩, fun ⟨j, hj⟩ ↦ hj ▸ Fin.succ_ne_zero j⟩

/-- The maximum degree of `starGraph (0 : Fin (L + 1))` is `L` for `1 ≤ L`. -/
theorem maxDegree_starGraph_zero {L : ℕ} (hL : 1 ≤ L) :
    (starGraph (0 : Fin (L + 1))).maxDegree = L := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ L fun v ↦ ?_
    cases v using Fin.cases with
    | zero => simp
    | succ j => simpa [degree_starGraph_succ] using hL
  · simpa [degree_starGraph_zero] using (starGraph (0 : Fin (L + 1))).degree_le_maxDegree 0

/-- For `2 ≤ L`, the unique hub of `starGraph (0 : Fin (L + 1))` at degree scale `L` is `0`. -/
theorem hubSet_starGraph_zero {L : ℕ} (hL : 2 ≤ L) :
    hubSet (starGraph (0 : Fin (L + 1))) L = {0} := by
  ext v
  simp only [mem_hubSet, Finset.mem_singleton]
  cases v using Fin.cases with
  | zero => simp
  | succ j => simp only [degree_starGraph_succ, Fin.succ_ne_zero, iff_false, not_le]; omega

/-- For `2 ≤ L`, the low-degree vertices of `starGraph (0 : Fin (L + 1))` at degree scale `1` are
precisely the leaves `Finset.univ.erase 0`. -/
theorem lowDegSet_starGraph_zero {L : ℕ} (hL : 2 ≤ L) :
    lowDegSet (starGraph (0 : Fin (L + 1))) 1 = Finset.univ.erase 0 := by
  ext v
  simp only [mem_lowDegSet, Finset.mem_erase, Finset.mem_univ, and_true]
  cases v using Fin.cases with
  | zero => simp only [degree_starGraph_zero]; omega
  | succ j => simp [Fin.succ_ne_zero]

/-- For `1 ≤ L`, the star graph on `Fin (L + 1)` is `(L, 1, 1)`-locally star-like. -/
theorem isLocallyStarLike_starGraph_zero {L : ℕ} (hL : 1 ≤ L) :
    IsLocallyStarLike (starGraph (0 : Fin (L + 1))) L 1 1 := by
  rw [isLocallyStarLike_iff]
  intro i hi
  rw [starLikeIndexAt_def]
  have hdeg : (starGraph (0 : Fin (L + 1))).degree i ≠ 0 := by omega
  have hsub : (starGraph (0 : Fin (L + 1))).neighborFinset i ⊆
      lowDegSet (starGraph (0 : Fin (L + 1))) 1 := by
    intro j hj
    rw [mem_lowDegSet]; rw [mem_neighborFinset, starGraph_adj] at hj
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => exact (hj.1 rfl).elim
      | succ k =>
        have hk : L ≤ 1 := by simpa [degree_starGraph_succ] using hi
        have hL1 : L = 1 := by omega
        simp [hL1]
    | succ k => simp
  rw [Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
    div_self (Nat.cast_ne_zero.mpr hdeg)]

/-- Positive nontrivial witness: `starGraph (0 : Fin 3)` is `(2, 1, 1)`-locally star-like with
nonempty hub set. -/
theorem exists_isLocallyStarLike :
    ∃ G : SimpleGraph (Fin 3), ∃ _ : DecidableRel G.Adj,
      (hubSet G 2).Nonempty ∧ IsLocallyStarLike G 2 1 1 :=
  ⟨starGraph (0 : Fin 3), inferInstance,
    ⟨0, by simp [hubSet_starGraph_zero (L := 2) le_rfl]⟩,
    isLocallyStarLike_starGraph_zero (L := 2) (by omega)⟩

/-- Negative nontrivial witness: the complete graph on `Fin 3` has nonempty hub set at scale `2`
and fails to be `(2, 1, 1)`-locally star-like. -/
theorem exists_not_isLocallyStarLike :
    ∃ G : SimpleGraph (Fin 3), ∃ _ : DecidableRel G.Adj,
      (hubSet G 2).Nonempty ∧ ¬ IsLocallyStarLike G 2 1 1 := by
  refine ⟨⊤, inferInstance, ⟨0, by decide⟩, ?_⟩
  rw [isLocallyStarLike_iff]; push Not
  refine ⟨0, by decide, ?_⟩
  have hlow : lowDegSet (⊤ : SimpleGraph (Fin 3)) 1 = ∅ := by decide
  simp [starLikeIndexAt_def, hlow]

end StarGraph

/-! ## Section 2: Network RDS, Mean-Field Fluctuations, Reduced Dynamics & ε-Reduction -/

section NetworkOrbit

variable {V Ω : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (θ : Ω → Ω) (φ₁ : Ω → V → UnitAddCircle → UnitAddCircle)
  (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α : ℝ)

/-- One step of the network RDS on `V → UnitAddCircle` (`eq:Ghub_dynamics`). -/
noncomputable def networkStep (ω : Ω) (x : V → UnitAddCircle) (i : V) : UnitAddCircle :=
  φ₁ ω i (x i) +
    (((α / (G.maxDegree : ℝ)) * ∑ j ∈ G.neighborFinset i, h ω (x i) (x j) : ℝ) : UnitAddCircle)

theorem networkStep_def (ω : Ω) (x : V → UnitAddCircle) (i : V) :
    networkStep G φ₁ h α ω x i = φ₁ ω i (x i) +
      (((α / (G.maxDegree : ℝ)) * ∑ j ∈ G.neighborFinset i, h ω (x i) (x j) : ℝ) :
        UnitAddCircle) := by rfl

/-- Orbit of the network RDS driven by `θ : Ω → Ω` (`eq:Gnetwork_dynamics`). -/
noncomputable def networkOrbit : ℕ → Ω → (V → UnitAddCircle) → (V → UnitAddCircle)
  | 0, _, x => x
  | t + 1, ω, x => networkStep G φ₁ h α (θ^[t] ω) (networkOrbit t ω x)

@[simp, grind =]
theorem networkOrbit_zero (ω : Ω) (x : V → UnitAddCircle) :
    networkOrbit G θ φ₁ h α 0 ω x = x := by rfl

@[simp, grind =]
theorem networkOrbit_succ (t : ℕ) (ω : Ω) (x : V → UnitAddCircle) :
    networkOrbit G θ φ₁ h α (t + 1) ω x =
      networkStep G φ₁ h α (θ^[t] ω) (networkOrbit G θ φ₁ h α t ω x) := by rfl

/-- Cocycle property of `networkOrbit` over `θ`. -/
theorem networkOrbit_add (s t : ℕ) (ω : Ω) (x : V → UnitAddCircle) :
    networkOrbit G θ φ₁ h α (s + t) ω x =
      networkOrbit G θ φ₁ h α s (θ^[t] ω) (networkOrbit G θ φ₁ h α t ω x) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_add, networkOrbit_succ, networkOrbit_succ, ih, Function.iterate_add_apply]

end NetworkOrbit

section Fluctuations

variable {V Ω : Type*}

/-- Effective coupling strength `α * (#(N_i ∩ L_δ) / Δ_0)` seen by node `i`. -/
noncomputable def effCoupling [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (α : ℝ) (i : V) : ℝ :=
  α * (((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ))

theorem effCoupling_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (α : ℝ) (i : V) : effCoupling G δ α i =
      α * (((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ)) := by
  rfl

theorem effCoupling_eq_mul_starLikeIndexAt [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (α : ℝ) {i : V} (hi : 0 < G.degree i) :
    effCoupling G δ α i =
      α * (starLikeIndexAt G δ i * (G.degree i : ℝ) / (G.maxDegree : ℝ)) := by
  rw [effCoupling_def, starLikeIndexAt_mul_degree hi]

/-- On `starGraph (0 : Fin (L + 1))` with `1 ≤ L`, `effCoupling` at hub `0` is `α`. -/
theorem effCoupling_starGraph_zero {L : ℕ} (hL : 1 ≤ L) (α : ℝ) :
    effCoupling (starGraph (0 : Fin (L + 1))) 1 α 0 = α := by
  rw [effCoupling_def, maxDegree_starGraph_zero hL]
  have hsub : (starGraph (0 : Fin (L + 1))).neighborFinset 0 ⊆
      lowDegSet (starGraph (0 : Fin (L + 1))) 1 := by
    intro j hj
    rw [mem_lowDegSet]
    rw [mem_neighborFinset, starGraph_adj] at hj
    cases j using Fin.cases with
    | zero => exact (hj.1 rfl).elim
    | succ k => simp
  rw [Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
    degree_starGraph_zero, div_self (Nat.cast_ne_zero.mpr (by omega)), mul_one]

/-- Mean-field fluctuation at node `i` relative to measure `m` and low-degree scale `δ`. -/
noncomputable def hubFluctuation [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℕ) (m : Measure UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α : ℝ) (ω : Ω) (x : V → UnitAddCircle) (i : V) :
    ℝ :=
  (α / (G.maxDegree : ℝ)) * ∑ j ∈ G.neighborFinset i, h ω (x i) (x j) -
    effCoupling G δ α i * ∫ y : UnitAddCircle, h ω (x i) y ∂m

theorem hubFluctuation_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (m : Measure UnitAddCircle) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ)
    (α : ℝ) (ω : Ω) (x : V → UnitAddCircle) (i : V) :
    hubFluctuation G δ m h α ω x i =
      (α / (G.maxDegree : ℝ)) * ∑ j ∈ G.neighborFinset i, h ω (x i) (x j) -
        effCoupling G δ α i * ∫ y : UnitAddCircle, h ω (x i) y ∂m := by rfl

/-- Mean-field fluctuation at hub `0` of a star network with `L` leaves (`eq:fluctuationXi`). -/
noncomputable def starFluctuation (L : ℕ) (m : Measure UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α : ℝ) (ω : Ω)
    (x : Fin (L + 1) → UnitAddCircle) : ℝ :=
  α * ((L : ℝ)⁻¹ * ∑ j : Fin L, h ω (x 0) (x j.succ) - ∫ y : UnitAddCircle, h ω (x 0) y ∂m)

theorem starFluctuation_def (L : ℕ) (m : Measure UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α : ℝ) (ω : Ω)
    (x : Fin (L + 1) → UnitAddCircle) :
    starFluctuation L m h α ω x =
      α * ((L : ℝ)⁻¹ * ∑ j : Fin L, h ω (x 0) (x j.succ) -
        ∫ y : UnitAddCircle, h ω (x 0) y ∂m) := by rfl

/-- On `starGraph (0 : Fin (L + 1))` with `1 ≤ L`, `hubFluctuation` at hub `0` coincides with
`starFluctuation`. -/
theorem hubFluctuation_starGraph_zero_eq_starFluctuation {L : ℕ} (hL : 1 ≤ L)
    (m : Measure UnitAddCircle) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ)
    (α : ℝ) (ω : Ω) (x : Fin (L + 1) → UnitAddCircle) :
    hubFluctuation (starGraph (0 : Fin (L + 1))) 1 m h α ω x 0 =
      starFluctuation L m h α ω x := by
  rw [hubFluctuation_def, starFluctuation_def, maxDegree_starGraph_zero hL,
    effCoupling_starGraph_zero hL, neighborFinset_starGraph_zero_eq_image,
    Finset.sum_image (fun _ _ _ _ h' ↦ Fin.succ_injective _ h')]
  ring

end Fluctuations

section ReducedHub

variable {Ω : Type*} (θ : Ω → Ω) (φ₁ : Ω → UnitAddCircle → UnitAddCircle)
  (m : Measure UnitAddCircle) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α_eff : ℝ)

/-- One step of the one-dimensional mean-field reduced hub dynamics on `UnitAddCircle`. -/
noncomputable def reducedHubStep (ω : Ω) (z : UnitAddCircle) : UnitAddCircle :=
  φ₁ ω z + ((α_eff * ∫ y : UnitAddCircle, h ω z y ∂m : ℝ) : UnitAddCircle)

theorem reducedHubStep_def (ω : Ω) (z : UnitAddCircle) :
    reducedHubStep φ₁ m h α_eff ω z =
      φ₁ ω z + ((α_eff * ∫ y : UnitAddCircle, h ω z y ∂m : ℝ) : UnitAddCircle) := by rfl

/-- Orbit of the one-dimensional reduced hub dynamics driven by `θ : Ω → Ω` (`eq:reducedhub`). -/
noncomputable def reducedHubOrbit : ℕ → Ω → UnitAddCircle → UnitAddCircle
  | 0, _, z => z
  | t + 1, ω, z => reducedHubStep φ₁ m h α_eff (θ^[t] ω) (reducedHubOrbit t ω z)

@[simp, grind =]
theorem reducedHubOrbit_zero (ω : Ω) (z : UnitAddCircle) :
    reducedHubOrbit θ φ₁ m h α_eff 0 ω z = z := by rfl

@[simp, grind =]
theorem reducedHubOrbit_succ (t : ℕ) (ω : Ω) (z : UnitAddCircle) :
    reducedHubOrbit θ φ₁ m h α_eff (t + 1) ω z =
      reducedHubStep φ₁ m h α_eff (θ^[t] ω) (reducedHubOrbit θ φ₁ m h α_eff t ω z) := by rfl

/-- Cocycle property of `reducedHubOrbit` over `θ`. -/
theorem reducedHubOrbit_add (s t : ℕ) (ω : Ω) (z : UnitAddCircle) :
    reducedHubOrbit θ φ₁ m h α_eff (s + t) ω z =
      reducedHubOrbit θ φ₁ m h α_eff s (θ^[t] ω) (reducedHubOrbit θ φ₁ m h α_eff t ω z) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_add, reducedHubOrbit_succ, reducedHubOrbit_succ, ih, Function.iterate_add_apply]

end ReducedHub

/-- Exact one-step decomposition of `networkOrbit` at node `i` into `reducedHubStep` plus
`hubFluctuation` modulo `1`. -/
theorem networkOrbit_succ_eq_reducedHubStep_add_hubFluctuation {V Ω : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (m : Measure UnitAddCircle)
    (θ : Ω → Ω) (φ₁ : Ω → V → UnitAddCircle → UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α : ℝ) (t : ℕ) (ω : Ω)
    (x : V → UnitAddCircle) (i : V) :
    networkOrbit G θ φ₁ h α (t + 1) ω x i =
      reducedHubStep (fun ω' ↦ φ₁ ω' i) m h (effCoupling G δ α i) (θ^[t] ω)
        (networkOrbit G θ φ₁ h α t ω x i) +
        ((hubFluctuation G δ m h α (θ^[t] ω) (networkOrbit G θ φ₁ h α t ω x) i : ℝ) :
          UnitAddCircle) := by
  rw [networkOrbit_succ, networkStep_def, reducedHubStep_def, hubFluctuation_def, add_assoc]
  congr 1
  rw [← QuotientAddGroup.mk_add, add_sub_cancel]

/-- Exact one-step decomposition at hub `0` of the star network on `Fin (L + 1)` (`1 ≤ L`). -/
theorem networkOrbit_starGraph_succ_zero {Ω : Type*} {L : ℕ} (hL : 1 ≤ L)
    (m : Measure UnitAddCircle) (θ : Ω → Ω) (φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α : ℝ) (t : ℕ) (ω : Ω)
    (x : Fin (L + 1) → UnitAddCircle) :
    networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α (t + 1) ω x 0 =
      reducedHubStep (fun ω' ↦ φ₁ ω' 0) m h α (θ^[t] ω)
        (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t ω x 0) +
        ((starFluctuation L m h α (θ^[t] ω)
          (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t ω x) : ℝ) :
          UnitAddCircle) := by
  have h1 := networkOrbit_succ_eq_reducedHubStep_add_hubFluctuation
    (starGraph (0 : Fin (L + 1))) 1 m θ φ₁ h α t ω x 0
  rwa [effCoupling_starGraph_zero hL α, hubFluctuation_starGraph_zero_eq_starFluctuation hL] at h1

section VisitFreq

variable {α : Type*}

/-- Empirical visit frequency of `u : ℕ → α` to `B` over times `0, ..., T - 1` (`0` at `T = 0`). -/
noncomputable def visitFreq (B : Set α) (u : ℕ → α) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.indicator (fun _ ↦ (1 : ℝ)) (u t)

theorem visitFreq_def (B : Set α) (u : ℕ → α) (T : ℕ) :
    visitFreq B u T = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.indicator (fun _ ↦ (1 : ℝ)) (u t) := by
  rfl

theorem visitFreq_eq_card_filter (B : Set α) [DecidablePred (· ∈ B)] (u : ℕ → α) (T : ℕ) :
    visitFreq B u T = (T : ℝ)⁻¹ * ((Finset.range T).filter fun t ↦ u t ∈ B).card := by
  rw [visitFreq_def]; congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : u t ∈ B <;> simp [h]

@[simp, grind =]
theorem visitFreq_zero (B : Set α) (u : ℕ → α) : visitFreq B u 0 = 0 := by simp [visitFreq_def]

@[simp, grind =]
theorem visitFreq_empty (u : ℕ → α) (T : ℕ) : visitFreq (∅ : Set α) u T = 0 := by
  simp [visitFreq_def]

theorem visitFreq_nonneg (B : Set α) (u : ℕ → α) (T : ℕ) : 0 ≤ visitFreq B u T := by
  rw [visitFreq_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

theorem visitFreq_le_one (B : Set α) (u : ℕ → α) (T : ℕ) : visitFreq B u T ≤ 1 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [visitFreq_def]
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.indicator (fun _ ↦ (1 : ℝ)) (u t)
        ≤ (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, (1 : ℝ) := by
          gcongr with t; exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (u t)
      _ = (T : ℝ)⁻¹ * (T : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hT.ne')

theorem visitFreq_mono {B₁ B₂ : Set α} (hB : B₁ ⊆ B₂) (u : ℕ → α) (T : ℕ) :
    visitFreq B₁ u T ≤ visitFreq B₂ u T := by rw [visitFreq_def, visitFreq_def]; gcongr

theorem visitFreq_union_le (B₁ B₂ : Set α) (u : ℕ → α) (T : ℕ) :
    visitFreq (B₁ ∪ B₂) u T ≤ visitFreq B₁ u T + visitFreq B₂ u T := by
  rw [visitFreq_def, visitFreq_def, visitFreq_def, ← mul_add, ← Finset.sum_add_distrib]
  gcongr with t
  by_cases h₁ : u t ∈ B₁ <;> by_cases h₂ : u t ∈ B₂ <;> simp [h₁, h₂]

theorem visitFreq_biUnion_le {ι : Type*} (s : Finset ι) (B : ι → Set α) (u : ℕ → α) (T : ℕ) :
    visitFreq (⋃ k ∈ s, B k) u T ≤ ∑ k ∈ s, visitFreq (B k) u T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hks]
    exact (visitFreq_union_le _ _ u T).trans (by gcongr)

private lemma isBoundedUnder_le_sum_visitFreq {ι : Type*} (s : Finset ι) (B : ι → Set α)
    (u : ℕ → α) : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ ∑ k ∈ s, visitFreq (B k) u T) :=
  isBoundedUnder_of ⟨(s.card : ℝ), fun T ↦
    (Finset.sum_le_sum fun k _ ↦ visitFreq_le_one (B k) u T).trans_eq (by simp)⟩

private lemma isCoboundedUnder_le_sum_visitFreq {ι : Type*} (s : Finset ι) (B : ι → Set α)
    (u : ℕ → α) : IsCoboundedUnder (· ≤ ·) atTop (fun T ↦ ∑ k ∈ s, visitFreq (B k) u T) :=
  isCoboundedUnder_le_of_le atTop fun T ↦
    Finset.sum_nonneg fun k _ ↦ visitFreq_nonneg (B k) u T

/-- Finite-union subadditivity for the asymptotic upper visit frequency. -/
theorem limsup_visitFreq_biUnion_le {ι : Type*} (s : Finset ι) (B : ι → Set α) (u : ℕ → α) :
    limsup (fun T ↦ visitFreq (⋃ k ∈ s, B k) u T) atTop ≤
      ∑ k ∈ s, limsup (fun T ↦ visitFreq (B k) u T) atTop := by
  refine (limsup_le_limsup (Eventually.of_forall (visitFreq_biUnion_le s B u))
    (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ u))
    (isBoundedUnder_le_sum_visitFreq s B u)).trans ?_
  exact Filter.limsup_sum_le_sum_limsup_of_eventually_mem_Icc (a := fun _ ↦ 0) (b := fun _ ↦ 1) s
    fun k _ ↦ Eventually.of_forall fun T ↦ ⟨visitFreq_nonneg (B k) u T, visitFreq_le_one (B k) u T⟩

/-- Complement identity relating `visitFreq` of small fluctuations `{t | |ξ t| ≤ ε}` to `visitFreq`
of large fluctuations `{t | ε < |ξ t|}` at any positive horizon `1 ≤ T`. -/
theorem visitFreq_small_eq_one_sub_visitFreq_large (ξ : ℕ → ℝ) (ε : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    visitFreq {t : ℕ | |ξ t| ≤ ε} id T = 1 - visitFreq {t : ℕ | ε < |ξ t|} id T := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [visitFreq_def, visitFreq_def]
  simp only [id_eq]
  have hsum : ∑ t ∈ Finset.range T, ({t : ℕ | |ξ t| ≤ ε}.indicator (fun _ ↦ (1 : ℝ)) t +
      {t : ℕ | ε < |ξ t|}.indicator (fun _ ↦ (1 : ℝ)) t) = (T : ℝ) := by
    have hpt : ∀ t : ℕ, {t : ℕ | |ξ t| ≤ ε}.indicator (fun _ ↦ (1 : ℝ)) t +
        {t : ℕ | ε < |ξ t|}.indicator (fun _ ↦ (1 : ℝ)) t = 1 := fun t ↦ by
      by_cases h : |ξ t| ≤ ε
      · have hnot : ¬ ε < |ξ t| := not_lt.mpr h
        simp [h, hnot]
      · have hlt : ε < |ξ t| := lt_of_not_ge h
        simp [h, hlt]
    simp [hpt]
  rw [Finset.sum_add_distrib] at hsum
  have hmul := congrArg ((T : ℝ)⁻¹ * ·) hsum
  rw [mul_add, inv_mul_cancel₀ hT0] at hmul
  linarith

/-- A fluctuation sequence `ξ : ℕ → ℝ` admits `ε`-reduction at time `t` if `|ξ t| ≤ ε`. -/
def AdmitsEpsReductionAt (ξ : ℕ → ℝ) (ε : ℝ) (t : ℕ) : Prop := |ξ t| ≤ ε

/-- A fluctuation sequence `ξ : ℕ → ℝ` admits `ε`-reduction with exceptional asymptotic frequency
at most `ρ` (`def:reduction`). -/
def AdmitsEpsReductionWithFreq (ξ : ℕ → ℝ) (ε ρ : ℝ) : Prop :=
  limsup (fun T ↦ visitFreq {t : ℕ | ε < |ξ t|} id T) atTop ≤ ρ

theorem admitsEpsReductionAt_def (ξ : ℕ → ℝ) (ε : ℝ) (t : ℕ) :
    AdmitsEpsReductionAt ξ ε t ↔ |ξ t| ≤ ε := Iff.rfl

@[simp, grind =]
theorem admitsEpsReductionAt_iff {ξ : ℕ → ℝ} {ε : ℝ} {t : ℕ} :
    AdmitsEpsReductionAt ξ ε t ↔ |ξ t| ≤ ε := Iff.rfl

theorem admitsEpsReductionWithFreq_def (ξ : ℕ → ℝ) (ε ρ : ℝ) :
    AdmitsEpsReductionWithFreq ξ ε ρ ↔
      limsup (fun T ↦ visitFreq {t : ℕ | ε < |ξ t|} id T) atTop ≤ ρ := Iff.rfl

@[simp, grind =]
theorem admitsEpsReductionWithFreq_iff {ξ : ℕ → ℝ} {ε ρ : ℝ} :
    AdmitsEpsReductionWithFreq ξ ε ρ ↔
      limsup (fun T ↦ visitFreq {t : ℕ | ε < |ξ t|} id T) atTop ≤ ρ := Iff.rfl

/-- Lower-limit reformulation of `AdmitsEpsReductionWithFreq` matching Theorem A(i) and
Theorem C(i): `AdmitsEpsReductionWithFreq ξ ε ρ` implies
`1 - ρ ≤ liminf (fun T ↦ visitFreq {t | |ξ t| ≤ ε} id T) atTop`. -/
theorem AdmitsEpsReductionWithFreq.one_sub_le_liminf {ξ : ℕ → ℝ} {ε ρ : ℝ}
    (h : AdmitsEpsReductionWithFreq ξ ε ρ) :
    1 - ρ ≤ liminf (fun T ↦ visitFreq {t : ℕ | |ξ t| ≤ ε} id T) atTop := by
  have hsum : liminf (fun T ↦ visitFreq {t : ℕ | |ξ t| ≤ ε} id T) atTop +
      limsup (fun T ↦ visitFreq {t : ℕ | ε < |ξ t|} id T) atTop = 1 :=
    Filter.liminf_add_limsup_eq_of_eventually_mem_Icc (a := 0) (b := 1)
      (Eventually.of_forall fun T ↦ ⟨visitFreq_nonneg _ id T, visitFreq_le_one _ id T⟩)
      ((eventually_ge_atTop 1).mono fun T hT ↦ by
        linarith [visitFreq_small_eq_one_sub_visitFreq_large ξ ε hT])
  linarith [admitsEpsReductionWithFreq_iff.mp h]

theorem AdmitsEpsReductionWithFreq.mono {ξ : ℕ → ℝ} {ε₁ ε₂ ρ₁ ρ₂ : ℝ}
    (h : AdmitsEpsReductionWithFreq ξ ε₁ ρ₁) (hε : ε₁ ≤ ε₂) (hρ : ρ₁ ≤ ρ₂) :
    AdmitsEpsReductionWithFreq ξ ε₂ ρ₂ := by
  rw [admitsEpsReductionWithFreq_iff] at h ⊢
  have hsub : {t : ℕ | ε₂ < |ξ t|} ⊆ {t : ℕ | ε₁ < |ξ t|} := fun _ ht ↦ lt_of_le_of_lt hε ht
  exact (limsup_le_limsup (Eventually.of_forall (visitFreq_mono hsub id))
    (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ id))
    (isBoundedUnder_of ⟨1, visitFreq_le_one _ id⟩)).trans (h.trans hρ)

/-- Positive witness for `AdmitsEpsReductionWithFreq`. -/
theorem exists_admitsEpsReductionWithFreq :
    ∃ ξ : ℕ → ℝ, AdmitsEpsReductionWithFreq ξ 1 (1 / 2) := by
  refine ⟨fun _ ↦ 0, ?_⟩
  have hempty : {t : ℕ | (1 : ℝ) < |(0 : ℝ)|} = ∅ := by ext t; norm_num
  rw [admitsEpsReductionWithFreq_iff, hempty]; simp only [visitFreq_empty, limsup_const]; norm_num

/-- Negative witness for `AdmitsEpsReductionWithFreq`. -/
theorem exists_not_admitsEpsReductionWithFreq :
    ∃ ξ : ℕ → ℝ, ¬ AdmitsEpsReductionWithFreq ξ 1 (1 / 2) := by
  refine ⟨fun _ ↦ 2, ?_⟩
  have huniv : {t : ℕ | (1 : ℝ) < |(2 : ℝ)|} = Set.univ := by ext t; norm_num
  rw [admitsEpsReductionWithFreq_iff, huniv]
  have hev : ∀ᶠ T : ℕ in atTop, visitFreq (Set.univ : Set ℕ) id T = 1 := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [visitFreq_def]; simp [inv_mul_cancel₀ hT0]
  rw [limsup_congr hev, limsup_const]; norm_num

end VisitFreq

end Papers.arxiv_2408_11178
