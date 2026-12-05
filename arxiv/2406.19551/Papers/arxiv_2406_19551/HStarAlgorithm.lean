module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Taveras, Santiago Segarra, and César A. Uribe, "Efficient Path Planning with Soft
Homology Constraints", arXiv:2406.19551 (v1), https://arxiv.org/abs/2406.19551. Original paper
copyright (c) 2024 Carlos A. Taveras, Santiago Segarra, and César A. Uribe, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_19551.SoftHomologyOptimization

/-!
# The `H*` Search Algorithm and Fortified Rollout (`RH*`, `PRH*`)

Formalization of Section IV (`Methods`: Subsections IV-A `The H* Algorithm` and IV-B `Fortified
Rollout`) and the algorithmic guarantees discussed in Section V of Carlos A. Taveras, Santiago
Segarra, and César A. Uribe, *Efficient Path Planning with Soft Homology Constraints*
(`arXiv:2406.19551v1`).

## Main declarations

- **The `H*` best-first search algorithm (Subsection IV-A)**:
  `Papers.arxiv_2406_19551.HStarLabel`,
  `Papers.arxiv_2406_19551.HStarState`,
  `Papers.arxiv_2406_19551.hStarInit`,
  `Papers.arxiv_2406_19551.hStarStep`,
  `Papers.arxiv_2406_19551.hStarRun`,
  `Papers.arxiv_2406_19551.hStar`,
  `Papers.arxiv_2406_19551.hStarWalk`,
  `Papers.arxiv_2406_19551.hStarRun_visited_card_le`,
  `Papers.arxiv_2406_19551.hStar_visited_card_le`,
  `Papers.arxiv_2406_19551.hStar_isSome_of_reachable`,
  `Papers.arxiv_2406_19551.hStar_eq_some_hStarWalk`.
- **Fortified Rollout `RH*` and Pruned Fortified Rollout `PRH*` (Subsection IV-B)**:
  `Papers.arxiv_2406_19551.rolloutRefWalk`,
  `Papers.arxiv_2406_19551.harmonicProj_rolloutRefWalk`,
  `Papers.arxiv_2406_19551.areHomologous_append_of_areHomologous_rolloutRefWalk`,
  `Papers.arxiv_2406_19551.prunedNeighbors`,
  `Papers.arxiv_2406_19551.RolloutState`,
  `Papers.arxiv_2406_19551.fortifiedRolloutStepWith`,
  `Papers.arxiv_2406_19551.fortifiedRollout`,
  `Papers.arxiv_2406_19551.prunedFortifiedRollout`,
  `Papers.arxiv_2406_19551.softHomologyCost_fortifiedRollout_le_hStar`,
  `Papers.arxiv_2406_19551.softHomologyCost_prunedFortifiedRollout_le_hStar`,
  `Papers.arxiv_2406_19551.walkWeight_fortifiedRollout_le_hStar_of_areHomologous`,
  `Papers.arxiv_2406_19551.IsSequentiallyConsistent`,
  `Papers.arxiv_2406_19551.unfortifiedRollout_cost_le_of_sequentiallyConsistent`.

## Source correspondence

Formalized against `arXiv:2406.19551v1`:

- `section4.tex`, Subsection IV-A:
  - Stage-`k` per-vertex labels (`W_k(v)`, `γ_k(v)`, `C^α_k(v)`, `prev(v)`):
    `HStarLabel`, `HStarLabel.weight`, `HStarLabel.proj`, `HStarLabel.cost`,
    `HStarState`, `HStarState.unvisited`.
  - Stage-`0` initialization: `hStarInit`, `hStarInit_weight_self`, `hStarInit_weight_of_ne`,
    `hStarInit_proj`, `hStarInit_prev`.
  - Stage-`k` selection and relaxation: `hStarMinCostVertex`, `hStarRelax`, `hStarStep`.
  - Termination, bounded node visits (`section5.tex`, line 74), and reachability completeness:
    `hStarRun`, `hStar`, `hStarWalk`, `hStarRun_visited_card_le`, `hStar_visited_card_le`,
    `hStar_isSome_of_reachable`, `hStar_eq_some_hStarWalk`.
- `section4.tex`, Subsection IV-B:
  - Residual reference path (prose following `Eq. (12)`): `rolloutRefWalk`,
    `harmonicProj_rolloutRefWalk`, `areHomologous_append_of_areHomologous_rolloutRefWalk`.
  - Pruned neighborhood (`Eq. (15)`): `prunedNeighbors`, `prunedNeighbors_mono`.
  - Fortified rollout (`RH*`) and pruned fortified rollout (`PRH*`) (`Eqs. (12)–(14)`):
    `RolloutState`, `fortifiedRolloutStepWith`, `fortifiedRollout`, `prunedFortifiedRollout`.
  - Non-degradation (`section4.tex` lines 71-73) and shorter length when homologous
    (`section5.tex` line 55): `softHomologyCost_fortifiedRollout_le_hStar`,
    `softHomologyCost_prunedFortifiedRollout_le_hStar`,
    `walkWeight_fortifiedRollout_le_hStar_of_areHomologous`, `IsSequentiallyConsistent`,
    `unfortifiedRollout_cost_le_of_sequentiallyConsistent`.
-/

@[expose] public section

namespace Papers.arxiv_2406_19551

open AbstractSimplicialComplex

/-! ### 1. The `H*` best-first search algorithm (Subsection IV-A) -/

section HStarLabels

variable {ι : Type*}

/-- Per-node search label maintained by `H*` at vertex `v` from source `vᵢ`: stores the
currently best discovered walk `walk : Option (K.oneSkeleton.Walk vᵢ v)` and predecessor
`prev : Option ι`, from which `W_k(v)`, `γ_k(v)`, and `C^α_k(v)` are computed. -/
structure HStarLabel (K : AbstractSimplicialComplex ι) (vᵢ v : ι) where
  /-- Current best walk from `vᵢ` to `v`, or `none` if `v` has not yet been reached. -/
  walk : Option (K.oneSkeleton.Walk vᵢ v)
  /-- Predecessor vertex preceding `v` along `walk`, or `none` at `vᵢ` or unreached vertices. -/
  prev : Option ι

/-- Path weight `W_k(v) ∈ ℝ ∪ {∞}` of a node label (`⊤` when unreached). -/
noncomputable def HStarLabel.weight {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {vᵢ v : ι} (lbl : HStarLabel K vᵢ v) : WithTop ℝ :=
  match lbl.walk with
  | none => ⊤
  | some τ => ↑(walkWeight K w τ)

/-- Harmonic projection `γ_k(v) ∈ ℝ^D` of a node label (`0` when unreached). -/
noncomputable def HStarLabel.proj [LinearOrder ι] {K : AbstractSimplicialComplex ι} {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {vᵢ v : ι}
    (lbl : HStarLabel K vᵢ v) : EuclideanSpace ℝ (Fin D) :=
  match lbl.walk with
  | none => 0
  | some τ => harmonicProj K H τ

/-- Total soft-constrained label cost `C^α_k(v) = W_k(v) + α Δγ_k(v) ∈ ℝ ∪ {∞}`. -/
noncomputable def HStarLabel.cost [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f v : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (lbl : HStarLabel K vᵢ v) : WithTop ℝ :=
  match lbl.walk with
  | none => ⊤
  | some τ => ↑(softHomologyCost K w H α τ τBar)

@[simp, grind =]
theorem HStarLabel.weight_none {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {vᵢ v : ι} (p : Option ι) :
    (⟨none, p⟩ : HStarLabel K vᵢ v).weight w = ⊤ := rfl

@[simp, grind =]
theorem HStarLabel.weight_some {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {vᵢ v : ι} (τ : K.oneSkeleton.Walk vᵢ v) (p : Option ι) :
    (⟨some τ, p⟩ : HStarLabel K vᵢ v).weight w = ↑(walkWeight K w τ) := rfl

@[simp, grind =]
theorem HStarLabel.proj_none [LinearOrder ι] {K : AbstractSimplicialComplex ι} {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {vᵢ v : ι} (p : Option ι) :
    (⟨none, p⟩ : HStarLabel K vᵢ v).proj H = 0 := rfl

@[simp, grind =]
theorem HStarLabel.proj_some [LinearOrder ι] {K : AbstractSimplicialComplex ι} {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) {vᵢ v : ι}
    (τ : K.oneSkeleton.Walk vᵢ v) (p : Option ι) :
    (⟨some τ, p⟩ : HStarLabel K vᵢ v).proj H = harmonicProj K H τ := rfl

@[simp, grind =]
theorem HStarLabel.cost_none [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f v : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (p : Option ι) :
    (⟨none, p⟩ : HStarLabel K vᵢ v).cost w H α τBar = ⊤ := rfl

@[simp, grind =]
theorem HStarLabel.cost_some [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f v : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (τ : K.oneSkeleton.Walk vᵢ v) (p : Option ι) :
    (⟨some τ, p⟩ : HStarLabel K vᵢ v).cost w H α τBar =
      ↑(softHomologyCost K w H α τ τBar) := rfl

/-- Stage-`k` search state of `H*` from source `vᵢ`: the visited vertex set `A_k` and the per-node
labels across `𝒱`. -/
structure HStarState (K : AbstractSimplicialComplex ι) (vᵢ : ι) where
  /-- Visited vertex set `A_k ⊆ 𝒱`. -/
  visited : Finset ι
  /-- Per-vertex label table at stage `k`. -/
  label : ∀ v : ι, HStarLabel K vᵢ v

/-- Stage-`0` initialization of `H*`: `A_0 = ∅`, `W_0(vᵢ) = 0`, `W_0(v) = ∞` for `v ≠ vᵢ`,
`γ_0(v) = 0`, and `prev_0(v) = none`. -/
def hStarInit [DecidableEq ι] (K : AbstractSimplicialComplex ι) (vᵢ : ι) : HStarState K vᵢ where
  visited := ∅
  label v :=
    if h : v = vᵢ then
      ⟨some (h ▸ (.nil : K.oneSkeleton.Walk vᵢ vᵢ)), none⟩
    else
      ⟨none, none⟩

@[simp]
theorem hStarInit_visited [DecidableEq ι] (K : AbstractSimplicialComplex ι) (vᵢ : ι) :
    (hStarInit K vᵢ).visited = ∅ := rfl

@[simp]
theorem hStarInit_weight_self [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) (vᵢ : ι) :
    ((hStarInit K vᵢ).label vᵢ).weight w = (0 : ℝ) := by
  simp [hStarInit]

@[simp]
theorem hStarInit_weight_of_ne [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {vᵢ v : ι} (hv : v ≠ vᵢ) :
    ((hStarInit K vᵢ).label v).weight w = ⊤ := by
  simp [hStarInit, hv]

@[simp]
theorem hStarInit_proj [DecidableEq ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1) (vᵢ v : ι) :
    ((hStarInit K vᵢ).label v).proj H = 0 := by
  by_cases h : v = vᵢ
  · subst h; simp [hStarInit]
  · simp [hStarInit, h]

@[simp]
theorem hStarInit_prev [DecidableEq ι] (K : AbstractSimplicialComplex ι) (vᵢ v : ι) :
    ((hStarInit K vᵢ).label v).prev = none := by
  by_cases h : v = vᵢ <;> simp [hStarInit, h]

end HStarLabels

section HStarSearch

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- Unvisited vertex set `A_k^c = 𝒱 \ A_k` at stage `k`. -/
def HStarState.unvisited {K : AbstractSimplicialComplex ι} {vᵢ : ι}
    (st : HStarState K vᵢ) : Finset ι :=
  Finset.univ \ st.visited

/-- Frontier of unvisited vertices currently possessing a finite-cost path in `st`. -/
def HStarState.frontier {K : AbstractSimplicialComplex ι} {vᵢ : ι}
    (st : HStarState K vᵢ) : Finset ι :=
  st.unvisited.filter fun v ↦ (st.label v).walk.isSome

/-- Least-cost vertex `v_k^* = \argmin_{v ∈ A_{k-1}^c} C^α_{k-1}(v)` in the active frontier. -/
noncomputable def hStarMinCostVertex {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (st : HStarState K vᵢ) (hne : st.frontier.Nonempty) : ι :=
  Classical.choose (Finset.exists_min_image st.frontier
    (fun v ↦ ((st.label v).cost w H α τBar).untopD 0) hne)

private lemma hStarMinCostVertex_mem {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (st : HStarState K vᵢ) (hne : st.frontier.Nonempty) :
    hStarMinCostVertex w H α τBar st hne ∈ st.frontier :=
  (Classical.choose_spec (Finset.exists_min_image st.frontier
    (fun v ↦ ((st.label v).cost w H α τBar).untopD 0) hne)).1

/-- Neighbor relaxation rule of `H*`: expanding `vStar` with walk `τStar` updates any unvisited
neighbor `v ∉ visited'` adjacent to `vStar` whenever `C^α(τStar + (v), τBar) < C^α_{k-1}(v)`. -/
noncomputable def hStarRelax {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (visited' : Finset ι) (vStar : ι) (τStar : K.oneSkeleton.Walk vᵢ vStar)
    (lbl : ∀ v : ι, HStarLabel K vᵢ v) (v : ι) : HStarLabel K vᵢ v := by
  classical
  exact if hv : v ∉ visited' ∧ K.oneSkeleton.Adj vStar v then
    let τ' := τStar.concat hv.2
    let c' := softHomologyCost K w H α τ' τBar
    if (↑c' : WithTop ℝ) < (lbl v).cost w H α τBar then
      ⟨some τ', some vStar⟩
    else
      lbl v
  else
    lbl v

/-- One stage of the `H*` best-first search algorithm: if `v_f` is already visited or the
unvisited reachable frontier is empty, the state is unchanged; otherwise the minimum-cost frontier
vertex `v_k^*` is added to `visited` and its unvisited neighbors are relaxed. -/
noncomputable def hStarStep {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (st : HStarState K vᵢ) : HStarState K vᵢ :=
  if _ : v_f ∈ st.visited then
    st
  else if hne : st.frontier.Nonempty then
    let vStar := hStarMinCostVertex w H α τBar st hne
    let visited' := insert vStar st.visited
    match (st.label vStar).walk with
    | none => { visited := visited', label := st.label }
    | some τStar =>
      { visited := visited'
        label := hStarRelax w H α τBar visited' vStar τStar st.label }
  else
    st

/-- Running `H*` for `n` stages from `hStarInit K vᵢ`. -/
noncomputable def hStarRun (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) :
    ℕ → HStarState K vᵢ
  | 0 => hStarInit K vᵢ
  | n + 1 => hStarStep w H α τBar (hStarRun K w H α τBar n)

/-- Final `H*` search state after `Fintype.card ι` expansion stages. -/
noncomputable def hStarFinalState (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) : HStarState K vᵢ :=
  hStarRun K w H α τBar (Fintype.card ι)

/-- Output walk `H*(vᵢ, v_f, τBar)` produced by the `H*` algorithm (`none` iff `v_f` is
disconnected from `vᵢ`). -/
noncomputable def hStar (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) :
    Option (K.oneSkeleton.Walk vᵢ v_f) :=
  ((hStarFinalState K w H α τBar).label v_f).walk

/-- Each step of `H*` preserves the visited set as a subset of the new visited set. -/
theorem hStarStep_visited_subset {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (st : HStarState K vᵢ) :
    st.visited ⊆ (hStarStep w H α τBar st).visited := by
  unfold hStarStep
  split_ifs with h1 h2
  · exact Finset.Subset.rfl
  · dsimp only
    cases (st.label (hStarMinCostVertex w H α τBar st h2)).walk <;>
      exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

omit [Fintype ι] in
private lemma hStarRelax_walk_isSome {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (visited' : Finset ι) (vStar : ι) (τStar : K.oneSkeleton.Walk vᵢ vStar)
    (lbl : ∀ v : ι, HStarLabel K vᵢ v) {v : ι} (hv : (lbl v).walk.isSome) :
    (hStarRelax w H α τBar visited' vStar τStar lbl v).walk.isSome := by
  unfold hStarRelax
  dsimp only
  split_ifs <;> simp [hv]

/-- Each step of `H*` preserves reachability (`walk.isSome`) of every previously labeled vertex. -/
theorem hStarStep_walk_isSome {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (st : HStarState K vᵢ) {v : ι} (hv : (st.label v).walk.isSome) :
    ((hStarStep w H α τBar st).label v).walk.isSome := by
  unfold hStarStep
  split_ifs with h1 h2
  · exact hv
  · dsimp only
    cases (st.label (hStarMinCostVertex w H α τBar st h2)).walk
    · exact hv
    · exact hStarRelax_walk_isSome w H α τBar _ _ _ st.label hv
  · exact hv

/-- Each node is visited at most once by `H*`, so the visited count after `n` steps is bounded
by `min n (Fintype.card ι)` (independent of the number of holes). -/
theorem hStarRun_visited_card_le (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (n : ℕ) :
    (hStarRun K w H α τBar n).visited.card ≤ min n (Fintype.card ι) := by
  induction n with
  | zero => simp [hStarRun, hStarInit]
  | succ n ih =>
    have hcard_univ : (hStarRun K w H α τBar (n + 1)).visited.card ≤ Fintype.card ι :=
      Finset.card_le_univ _
    refine le_min ?_ hcard_univ
    rw [hStarRun, hStarStep]
    split_ifs with h1 h2
    · exact le_trans ih (le_trans (min_le_left _ _) (Nat.le_succ n))
    · dsimp only
      have hnotmem : hStarMinCostVertex w H α τBar (hStarRun K w H α τBar n) h2 ∉
          (hStarRun K w H α τBar n).visited := by
        have hmem := hStarMinCostVertex_mem w H α τBar (hStarRun K w H α τBar n) h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2
      cases ((hStarRun K w H α τBar n).label
        (hStarMinCostVertex w H α τBar (hStarRun K w H α τBar n) h2)).walk <;>
        simp [Finset.card_insert_of_notMem hnotmem] <;> omega
    · exact le_trans ih (le_trans (min_le_left _ _) (Nat.le_succ n))

/-- The total number of nodes visited by `H*` is at most `Fintype.card ι`, independent of the
Betti number / number of holes `D`. -/
theorem hStar_visited_card_le (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) :
    (hStarFinalState K w H α τBar).visited.card ≤ Fintype.card ι :=
  Finset.card_le_univ _

private lemma hStarRun_walk_isSome_self (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (n : ℕ) :
    ((hStarRun K w H α τBar n).label vᵢ).walk.isSome := by
  induction n with
  | zero => simp [hStarRun, hStarInit]
  | succ n ih => exact hStarStep_walk_isSome w H α τBar _ ih

private lemma hStarRun_visited_card_eq_or_done (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (n : ℕ) :
    (hStarRun K w H α τBar n).visited.card = n ∨
      v_f ∈ (hStarRun K w H α τBar n).visited ∨
      ¬ (hStarRun K w H α τBar n).frontier.Nonempty := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with hcard | hvf | hfront
    · by_cases h1 : v_f ∈ (hStarRun K w H α τBar n).visited
      · right; left
        exact hStarStep_visited_subset w H α τBar _ h1
      · by_cases h2 : (hStarRun K w H α τBar n).frontier.Nonempty
        · left
          have hnotmem : hStarMinCostVertex w H α τBar (hStarRun K w H α τBar n) h2 ∉
              (hStarRun K w H α τBar n).visited := by
            have hmem := hStarMinCostVertex_mem w H α τBar (hStarRun K w H α τBar n) h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2
          rw [hStarRun, hStarStep, dite_eq_right h1, dite_eq_left h2]
          dsimp only
          cases ((hStarRun K w H α τBar n).label
            (hStarMinCostVertex w H α τBar (hStarRun K w H α τBar n) h2)).walk <;>
            simp [Finset.card_insert_of_notMem hnotmem, hcard]
        · right; right
          rw [hStarRun, hStarStep, dite_eq_right h1, dite_eq_right h2]
          exact h2
    · right; left
      exact hStarStep_visited_subset w H α τBar _ hvf
    · right; right
      by_cases h1 : v_f ∈ (hStarRun K w H α τBar n).visited
      · rw [hStarRun, hStarStep, dite_eq_left h1]
        exact hfront
      · rw [hStarRun, hStarStep, dite_eq_right h1, dite_eq_right hfront]
        exact hfront

private lemma hStarStep_neighbor_walk_isSome_of_visited {K : AbstractSimplicialComplex ι}
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (st : HStarState K vᵢ)
    (hinv : ∀ u ∈ st.visited, ((st.label u).walk.isSome) ∧
      ∀ z, K.oneSkeleton.Adj u z → ((st.label z).walk.isSome))
    {u : ι} (hu : u ∈ (hStarStep w H α τBar st).visited) :
    (((hStarStep w H α τBar st).label u).walk.isSome) ∧
      ∀ z, K.oneSkeleton.Adj u z → (((hStarStep w H α τBar st).label z).walk.isSome) := by
  by_cases h1 : v_f ∈ st.visited
  · rw [hStarStep, dite_eq_left h1] at hu ⊢
    exact hinv u hu
  · by_cases h2 : st.frontier.Nonempty
    · let vStar := hStarMinCostVertex w H α τBar st h2
      have hvStar_mem : vStar ∈ st.frontier := hStarMinCostVertex_mem w H α τBar st h2
      have hvStar_isSome : (st.label vStar).walk.isSome := (Finset.mem_filter.mp hvStar_mem).2
      rcases Option.isSome_iff_exists.mp hvStar_isSome with ⟨τStar, hwalk⟩
      have hstep_eq : hStarStep w H α τBar st =
          { visited := insert vStar st.visited,
            label := hStarRelax w H α τBar (insert vStar st.visited) vStar τStar st.label } := by
        rw [hStarStep, dite_eq_right h1, dite_eq_left h2]
        dsimp only [vStar] at hwalk ⊢
        rw [hwalk]
      rw [hstep_eq] at hu ⊢
      rcases Finset.mem_insert.mp hu with rfl | hu_old
      · refine ⟨hStarRelax_walk_isSome w H α τBar _ _ _ st.label hvStar_isSome, fun z hadj ↦ ?_⟩
        by_cases hz_vis : z ∈ insert vStar st.visited
        · rcases Finset.mem_insert.mp hz_vis with rfl | hz_old
          · exact hStarRelax_walk_isSome w H α τBar _ _ _ st.label hvStar_isSome
          · exact hStarRelax_walk_isSome w H α τBar _ _ _ st.label (hinv z hz_old).1
        · unfold hStarRelax
          dsimp only
          rw [dite_eq_left ⟨hz_vis, hadj⟩]
          split_ifs with hlt
          · rfl
          · cases hzw : (st.label z).walk with
            | none =>
              have htop : (st.label z).cost w H α τBar = ⊤ := by
                cases hlbl : st.label z; simp_all
              rw [htop] at hlt
              exact absurd (WithTop.coe_lt_top _) hlt
            | some _ => rfl
      · refine ⟨hStarRelax_walk_isSome w H α τBar _ _ _ st.label (hinv u hu_old).1, fun z hadj ↦ ?_⟩
        exact hStarRelax_walk_isSome w H α τBar _ _ _ st.label ((hinv u hu_old).2 z hadj)
    · rw [hStarStep, dite_eq_right h1, dite_eq_right h2] at hu ⊢
      exact hinv u hu

private lemma hStarRun_visited_invariant (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (n : ℕ) :
    ∀ u ∈ (hStarRun K w H α τBar n).visited,
      (((hStarRun K w H α τBar n).label u).walk.isSome) ∧
      ∀ z, K.oneSkeleton.Adj u z → (((hStarRun K w H α τBar n).label z).walk.isSome) := by
  induction n with
  | zero => simp [hStarRun, hStarInit]
  | succ n ih => exact fun u hu ↦ hStarStep_neighbor_walk_isSome_of_visited w H α τBar _ ih hu

/-- **Completeness of `H*`**: whenever destination `v_f` is reachable from source `vᵢ` in the
`1`-skeleton of `K`, `hStar K w H α τBar` produces a valid walk from `vᵢ` to `v_f`. -/
theorem hStar_isSome_of_reachable (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (hreach : K.oneSkeleton.Reachable vᵢ v_f) :
    (hStar K w H α τBar).isSome := by
  let st := hStarFinalState K w H α τBar
  have hinv := hStarRun_visited_invariant K w H α τBar (Fintype.card ι)
  rcases hStarRun_visited_card_eq_or_done K w H α τBar (Fintype.card ι) with hcard | hvf | hfront
  · have huniv : st.visited = Finset.univ := Finset.eq_univ_of_card st.visited hcard
    exact (hinv v_f (huniv ▸ Finset.mem_univ v_f)).1
  · exact (hinv v_f hvf).1
  · obtain ⟨p⟩ := hreach
    have hp : ∀ {a b : ι} (q : K.oneSkeleton.Walk a b),
        (st.label a).walk.isSome → (st.label b).walk.isSome := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons x y z hadj q ih =>
        apply ih
        by_cases hx : x ∈ st.visited
        · exact (hinv x hx).2 y hadj
        · exfalso
          exact hfront ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩, ha⟩⟩
    exact hp p (hStarRun_walk_isSome_self K w H α τBar (Fintype.card ι))

/-- Totalized walk extraction `hStarWalk`: returns `hStar K w H α τBar` when `v_f` is reachable
from `vᵢ` (in particular whenever `τBar : K.oneSkeleton.Walk vᵢ v_f` exists), and defaults to
`τBar` otherwise. -/
noncomputable def hStarWalk (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) :
    K.oneSkeleton.Walk vᵢ v_f :=
  (hStar K w H α τBar).getD τBar

/-- Since `τBar : K.oneSkeleton.Walk vᵢ v_f` witnesses reachability from `vᵢ` to `v_f`,
`hStar K w H α τBar` always equals `some (hStarWalk K w H α τBar)`. -/
theorem hStar_eq_some_hStarWalk (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) :
    hStar K w H α τBar = some (hStarWalk K w H α τBar) := by
  have hsome := hStar_isSome_of_reachable K w H α τBar ⟨τBar⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨τ, hτ⟩
  simp [hStarWalk, hτ]

end HStarSearch

/-! ### 2. Fortified Rollout (`RH*`) and Pruned Fortified Rollout (`PRH*`) (Subsection IV-B) -/

section RolloutReference

variable {ι : Type*} [LinearOrder ι]

/-- Residual reference path `τ̄_k(v) = (v) - τ_k + τ̄` from neighbor `v` to destination `v_f`,
obtained by traversing `(v, u)`, reversing prefix `τ_k : Walk vᵢ u`, and following `τ̄`. -/
def rolloutRefWalk (K : AbstractSimplicialComplex ι) {vᵢ v_f u v : ι}
    (τk : K.oneSkeleton.Walk vᵢ u) (hadj : K.oneSkeleton.Adj u v)
    (τBar : K.oneSkeleton.Walk vᵢ v_f) : K.oneSkeleton.Walk v v_f :=
  ((.cons hadj.symm .nil : K.oneSkeleton.Walk v u)).append (τk.reverse.append τBar)

/-- Concatenating `τ_k + (v)` with the residual reference path `τ̄_k(v)` has the exact same
harmonic projection as the original reference path `τ̄`. -/
theorem harmonicProj_rolloutRefWalk (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {vᵢ v_f u v : ι} (τk : K.oneSkeleton.Walk vᵢ u) (hadj : K.oneSkeleton.Adj u v)
    (τBar : K.oneSkeleton.Walk vᵢ v_f) :
    harmonicProj K H ((τk.concat hadj).append (rolloutRefWalk K τk hadj τBar)) =
      harmonicProj K H τBar := by
  simp only [rolloutRefWalk, harmonicProj_append, harmonicProj_concat, harmonicProj_cons,
    harmonicProj_nil, harmonicProj_reverse, add_zero, edgeHarmonicProj_symm K H hadj]
  abel

/-- Any tail walk `σ` from `v` to `v_f` homologous to `τ̄_k(v)` completes `τ_k + (v)` to a walk
homologous to `τ̄`. -/
theorem areHomologous_append_of_areHomologous_rolloutRefWalk (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {vᵢ v_f u v : ι} (τk : K.oneSkeleton.Walk vᵢ u) (hadj : K.oneSkeleton.Adj u v)
    (τBar : K.oneSkeleton.Walk vᵢ v_f) {σ : K.oneSkeleton.Walk v v_f}
    (hσ : AreHomologous K σ (rolloutRefWalk K τk hadj τBar)) :
    AreHomologous K ((τk.concat hadj).append σ) τBar := by
  rw [areHomologous_iff_harmonicProj_eq K hH] at hσ ⊢
  rw [harmonicProj_append, hσ, ← harmonicProj_append, harmonicProj_rolloutRefWalk]

/-- Sequential consistency property for a tail-walk base heuristic `base : ∀ {u}, Walk u v_f → ...`
(Bertsekas, Definition 2.2): extending a prefix `τ_k : Walk vᵢ u` by its best single step `v`
and continuing with the base heuristic yields soft-constrained cost no larger than applying the
base heuristic directly from `u`. -/
def IsSequentiallyConsistent (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (base : ∀ {u : ι}, K.oneSkeleton.Walk u v_f → K.oneSkeleton.Walk u v_f) : Prop :=
  ∀ {u : ι} (τk : K.oneSkeleton.Walk vᵢ u) (ref_u : K.oneSkeleton.Walk u v_f),
    u ≠ v_f →
    ∃ (v : ι) (hadj : K.oneSkeleton.Adj u v),
      softHomologyCost K w H α
          ((τk.concat hadj).append (base (rolloutRefWalk K τk hadj τBar))) τBar ≤
        softHomologyCost K w H α (τk.append (base ref_u)) τBar

/-- Under sequential consistency, one-step unfortified rollout from any prefix `τ_k` produces a
candidate walk `τ'_{k+1}` with soft-constrained cost no worse than `τ_k + base(ref_u)`
(Bertsekas, Proposition 3.2). -/
theorem unfortifiedRollout_cost_le_of_sequentiallyConsistent (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (base : ∀ {u : ι}, K.oneSkeleton.Walk u v_f → K.oneSkeleton.Walk u v_f)
    (hsc : IsSequentiallyConsistent K w H α τBar base)
    {u : ι} (τk : K.oneSkeleton.Walk vᵢ u) (ref_u : K.oneSkeleton.Walk u v_f)
    (hu : u ≠ v_f) :
    ∃ (v : ι) (hadj : K.oneSkeleton.Adj u v),
      softHomologyCost K w H α
          ((τk.concat hadj).append (base (rolloutRefWalk K τk hadj τBar))) τBar ≤
        softHomologyCost K w H α (τk.append (base ref_u)) τBar :=
  hsc τk ref_u hu

end RolloutReference

section PrunedNeighborhood

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Pruned neighbor set `𝒩(u, ε) = {v ∈ 𝒩(u) | Δγ(τ_k + (v), τ̄) < Δγ(τ_k, τ̄) + ε}` at partial
walk `τ_k : Walk vᵢ u`. -/
noncomputable def prunedNeighbors (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {vᵢ v_f u : ι} (τk : K.oneSkeleton.Walk vᵢ u)
    (τBar : K.oneSkeleton.Walk vᵢ v_f) (ε : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun v ↦
    if hadj : K.oneSkeleton.Adj u v then
      projDiff K H (τk.concat hadj) τBar < projDiff K H τk τBar + ε
    else False

/-- Monotonicity of pruned neighborhoods in the threshold `ε`: for `ε₁ ≤ ε₂`,
`𝒩(u, ε₁) ⊆ 𝒩(u, ε₂)`. -/
theorem prunedNeighbors_mono (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {vᵢ v_f u : ι} (τk : K.oneSkeleton.Walk vᵢ u)
    (τBar : K.oneSkeleton.Walk vᵢ v_f) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    prunedNeighbors K H τk τBar ε₁ ⊆ prunedNeighbors K H τk τBar ε₂ := by
  classical
  intro v hv
  simp only [prunedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  split_ifs at hv ⊢ with hadj
  linarith

end PrunedNeighborhood

section FortifiedRolloutAlgorithm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- Stage-`k` state of fortified rollout: current endpoint `curVertex = τ^{(k)}`, committed
prefix walk `τ_k : Walk vᵢ curVertex`, and best incumbent full walk `τ̃_k : Walk vᵢ v_f`. -/
structure RolloutState (K : AbstractSimplicialComplex ι) (vᵢ v_f : ι) where
  /-- Current endpoint `τ^{(k)}` of the committed prefix walk. -/
  curVertex : ι
  /-- Committed prefix walk `τ_k` from `vᵢ` to `curVertex`. -/
  prefixWalk : K.oneSkeleton.Walk vᵢ curVertex
  /-- Incumbent full walk `τ̃_k` from `vᵢ` to `v_f`. -/
  incumbent : K.oneSkeleton.Walk vᵢ v_f

/-- Stage-`0` initialization of fortified rollout: `τ_0 = (vᵢ)` and `τ̃_0 = H*(vᵢ, v_f, τ̄)`. -/
noncomputable def fortifiedRolloutInit (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) : RolloutState K vᵢ v_f where
  curVertex := vᵢ
  prefixWalk := .nil
  incumbent := hStarWalk K w H α τBar

/-- One step of fortified rollout with candidate neighbor set `cand : Finset ι`: selects the
neighbor `v_{k+1} ∈ cand` minimizing `C^α(τ_k + (v) + H*(v, v_f, τ̄_k(v)), τ̄)` and updates the
incumbent `τ̃_{k+1} = argmin {C^α(τ̃_k, τ̄), C^α(τ'_{k+1}, τ̄)}`. -/
noncomputable def fortifiedRolloutStepWith (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (cand : ∀ {u : ι}, K.oneSkeleton.Walk vᵢ u → Finset ι)
    (st : RolloutState K vᵢ v_f) : RolloutState K vᵢ v_f := by
  classical
  exact if _ : st.curVertex = v_f then
    st
  else
    let validNeighbors : Finset ι :=
      (cand st.prefixWalk).filter fun v ↦ K.oneSkeleton.Adj st.curVertex v
    if hne : validNeighbors.Nonempty then
      let candWalk : ι → K.oneSkeleton.Walk vᵢ v_f := fun v ↦
        if hadj : K.oneSkeleton.Adj st.curVertex v then
          let τ' := st.prefixWalk.concat hadj
          τ'.append (hStarWalk K w H α (rolloutRefWalk K st.prefixWalk hadj τBar))
        else
          st.incumbent
      let vNext : ι :=
        Classical.choose (Finset.exists_min_image validNeighbors
          (fun v ↦ softHomologyCost K w H α (candWalk v) τBar) hne)
      if hadj : K.oneSkeleton.Adj st.curVertex vNext then
        let τNext := st.prefixWalk.concat hadj
        let τCand := τNext.append (hStarWalk K w H α (rolloutRefWalk K st.prefixWalk hadj τBar))
        let incNext :=
          if softHomologyCost K w H α τCand τBar < softHomologyCost K w H α st.incumbent τBar then
            τCand
          else
            st.incumbent
        { curVertex := vNext, prefixWalk := τNext, incumbent := incNext }
      else
        st
    else
      st

/-- Running fortified rollout with candidate neighborhood generator `cand` for `horizon` steps. -/
noncomputable def fortifiedRolloutRunWith (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (cand : ∀ {u : ι}, K.oneSkeleton.Walk vᵢ u → Finset ι) :
    ℕ → RolloutState K vᵢ v_f
  | 0 => fortifiedRolloutInit K w H α τBar
  | n + 1 => fortifiedRolloutStepWith K w H α τBar cand
      (fortifiedRolloutRunWith K w H α τBar cand n)

/-- Output walk `RH*(vᵢ, v_f, τ̄)` produced by unpruned fortified rollout over `horizon` steps. -/
noncomputable def fortifiedRollout (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (horizon : ℕ) :
    K.oneSkeleton.Walk vᵢ v_f :=
  (fortifiedRolloutRunWith K w H α τBar (fun _ ↦ Finset.univ) horizon).incumbent

/-- Output walk `PRH*(vᵢ, v_f, τ̄, ε)` produced by pruned fortified rollout with pruning threshold
`ε` over `horizon` steps. -/
noncomputable def prunedFortifiedRollout (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (ε : ℝ) (horizon : ℕ) :
    K.oneSkeleton.Walk vᵢ v_f :=
  (fortifiedRolloutRunWith K w H α τBar
    (fun τk ↦ prunedNeighbors K H τk τBar ε) horizon).incumbent

/-- Monotone incumbent cost improvement at every step of fortified rollout. -/
theorem softHomologyCost_fortifiedRolloutStepWith_le (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f)
    (cand : ∀ {u : ι}, K.oneSkeleton.Walk vᵢ u → Finset ι)
    (st : RolloutState K vᵢ v_f) :
    softHomologyCost K w H α
        (fortifiedRolloutStepWith K w H α τBar cand st).incumbent τBar ≤
      softHomologyCost K w H α st.incumbent τBar := by
  unfold fortifiedRolloutStepWith
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · exact h4.le
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-- **Fortified Rollout Non-Degradation (`RH*`)**: for every horizon `N`, the walk returned by
`fortifiedRollout` (`RH*`) achieves soft-constrained cost `C^α` no worse than `H*`. -/
theorem softHomologyCost_fortifiedRollout_le_hStar (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (horizon : ℕ) :
    softHomologyCost K w H α (fortifiedRollout K w H α τBar horizon) τBar ≤
      softHomologyCost K w H α (hStarWalk K w H α τBar) τBar := by
  unfold fortifiedRollout
  induction horizon with
  | zero => rfl
  | succ n ih =>
    exact le_trans (softHomologyCost_fortifiedRolloutStepWith_le K w H α τBar _ _) ih

/-- **Pruned Fortified Rollout Non-Degradation (`PRH*`)**: for every threshold `ε` and horizon `N`,
the walk returned by `prunedFortifiedRollout` (`PRH*`) achieves soft-constrained cost `C^α` no
worse than `H*`. -/
theorem softHomologyCost_prunedFortifiedRollout_le_hStar (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (ε : ℝ) (horizon : ℕ) :
    softHomologyCost K w H α (prunedFortifiedRollout K w H α τBar ε horizon) τBar ≤
      softHomologyCost K w H α (hStarWalk K w H α τBar) τBar := by
  unfold prunedFortifiedRollout
  induction horizon with
  | zero => rfl
  | succ n ih =>
    exact le_trans (softHomologyCost_fortifiedRolloutStepWith_le K w H α τBar _ _) ih

/-- Whenever both `RH*` (`fortifiedRollout`) and `H*` (`hStarWalk`) produce walks homologous to
the reference path `τBar`, `RH*` produces a walk of weighted length no greater than `H*`. -/
theorem walkWeight_fortifiedRollout_le_hStar_of_areHomologous (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    (α : ℝ) {vᵢ v_f : ι} (τBar : K.oneSkeleton.Walk vᵢ v_f) (horizon : ℕ)
    (hRH : AreHomologous K (fortifiedRollout K w H α τBar horizon) τBar)
    (hHstar : AreHomologous K (hStarWalk K w H α τBar) τBar) :
    walkWeight K w (fortifiedRollout K w H α τBar horizon) ≤
      walkWeight K w (hStarWalk K w H α τBar) := by
  have hcost := softHomologyCost_fortifiedRollout_le_hStar K w H α τBar horizon
  rwa [softHomologyCost_of_areHomologous K w hH α hRH,
    softHomologyCost_of_areHomologous K w hH α hHstar] at hcost

end FortifiedRolloutAlgorithm

/-! ### 3. Concrete execution witness on the hollow triangle `S¹₃` -/

section AlgorithmWitnesses

/-- Concrete intended-domain execution of `H*`, `RH*`, and `PRH*` on the hollow triangle
`S¹₃ = standardSuccSimplexBoundary 1`: for any `α` and `ε`, all three algorithms return valid
walks from `0` to `2`, and `RH*` and `PRH*` achieve soft-constrained cost no worse than `H*`. -/
theorem exists_hStar_and_fortifiedRollout_fin_three (α ε : ℝ) :
    let K : AbstractSimplicialComplex (Fin 3) := standardSuccSimplexBoundary 1
    let w : K.RealizationCell 1 → ℝ := fun _ ↦ 1
    let H := canonicalHarmonicOp K
    ∃ (τBar : K.oneSkeleton.Walk 0 2),
      (hStar K w H α τBar).isSome ∧
      softHomologyCost K w H α (fortifiedRollout K w H α τBar 3) τBar ≤
        softHomologyCost K w H α (hStarWalk K w H α τBar) τBar ∧
      softHomologyCost K w H α (prunedFortifiedRollout K w H α τBar ε 3) τBar ≤
        softHomologyCost K w H α (hStarWalk K w H α τBar) τBar := by
  intro K w H
  have h01 : K.oneSkeleton.Adj 0 1 := by
    rw [oneSkeleton_adj]
    exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp, by decide⟩⟩
  have h12 : K.oneSkeleton.Adj 1 2 := by
    rw [oneSkeleton_adj]
    exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp, by decide⟩⟩
  let τBar : K.oneSkeleton.Walk 0 2 := .cons h01 (.cons h12 .nil)
  exact ⟨τBar,
    hStar_isSome_of_reachable K w H α τBar ⟨τBar⟩,
    softHomologyCost_fortifiedRollout_le_hStar K w H α τBar 3,
    softHomologyCost_prunedFortifiedRollout_le_hStar K w H α τBar ε 3⟩

end AlgorithmWitnesses

end Papers.arxiv_2406_19551
