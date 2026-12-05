module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "Global Phase Helps in
   Quantum Search: Yet Another Look at the Welded Tree Problem", arXiv:2404.19476,
   https://arxiv.org/abs/2404.19476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Papers.arxiv_2404_19476.Transducers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Electric Quantum Walks and Unique-Marked Search

This module formalizes Section 2.2 ("Electric quantum walks", `sec:electric`, `main.tex:346-481`)
and Section 3 ("Simple Search Using Electric Quantum Walks", `sec:walk`, `main.tex:579-670`) of
Aleksandrs Belovs, *Global Phase Helps in Quantum Search: Yet Another Look at the Welded Tree
Problem* (`arXiv:2404.19476`).

## Main definitions

- `Papers.arxiv_2404_19476.DanglingEdge`: the two dangling edges `ss'` (`source`) and `t't`
  (`target`) forming `E'` (`main.tex:363-370`).
- `Papers.arxiv_2404_19476.WeightedBipartiteGraph`: an extended weighted bipartite graph `G'`
  with parts `A`, `B`, edges `E`, non-negative edge weights `w_e`, initial vertex `s ∈ A`, unique
  marked vertex `t ∈ B`, and dangling weights `w_S, w_T ≥ 0`.
- `Papers.arxiv_2404_19476.WalkSpace`, `Papers.arxiv_2404_19476.starA`,
  `Papers.arxiv_2404_19476.starB`, `Papers.arxiv_2404_19476.reflectA`,
  `Papers.arxiv_2404_19476.reflectB`, `Papers.arxiv_2404_19476.walkStep`: the edge Hilbert
  space `ℂ^{E'} ⊕ ℂ^E`, star states `ψ_u` (`eqn:psi_u`), reflections `R_A`, `R_B`, and one step
  `U = R_B R_A` of the electric quantum walk (Definition, `main.tex:433-436`).
- `Papers.arxiv_2404_19476.totalWeight`, `Papers.arxiv_2404_19476.IsUnitFlow`,
  `Papers.arxiv_2404_19476.flowEnergy`, `Papers.arxiv_2404_19476.effectiveResistance`:
  total graph weight `W = ∑ w_e`, unit `s`-`t` flows `p`, electrical energy `∑ p_e^2 / w_e`
  (`eqn:resistance`), and effective resistance `R_{s,t}`.

## Main results

- `Papers.arxiv_2404_19476.exists_min_unitFlow`: the electrical flow attaining `R_{s,t}` exists
  whenever `s` and `t` admit a unit flow.
- `Papers.arxiv_2404_19476.electricWalk_transduces`: Theorem 5 (`thm:walkTechnical`,
  `main.tex:598-601`), showing `U = R_B R_A` transduces `|s⟩` into `|t⟩` with transduction
  complexity at most `(W + R_{s,t}) / 2`.
- `Papers.arxiv_2404_19476.electricWalk_reweighted_transduction`: re-weighting corollary
  (`main.tex:603-607`), yielding transduction complexity `≤ √(W * R)` and `O(√(W * R))` controlled
  calls via Theorem 3.
-/

public section

namespace Papers.arxiv_2404_19476

open scoped InnerProductSpace

/-- The two dangling edges `ss'` and `t't` added in the extended graph `G'` (`main.tex:363-370`). -/
inductive DanglingEdge : Type
  | source
  | target
  deriving DecidableEq

instance : Fintype DanglingEdge where
  elems := {.source, .target}
  complete x := by cases x <;> simp

/-- The two-dimensional public Hilbert space `ℂ^{E'}` spanned by `|s⟩ = |ss'⟩` and `|t⟩ = |t't⟩`. -/
public abbrev PublicSpace := EuclideanSpace ℂ DanglingEdge

/-- The Hilbert space `ℂ^{E'} ⊕ ℂ^E` of the electric quantum walk on an extended graph `G'`. -/
public abbrev WalkSpace (E : Type*) := WithLp 2 (PublicSpace × EuclideanSpace ℂ E)

/-- The initial dangling-edge basis state `|s⟩ = |ss'⟩ ∈ ℂ^{E'}` (`main.tex:418`). -/
noncomputable def ketS : PublicSpace :=
  Cslib.Quantum.ket DanglingEdge.source

/-- The marked dangling-edge basis state `|t⟩ = |t't⟩ ∈ ℂ^{E'}` (`main.tex:418`). -/
noncomputable def ketT : PublicSpace :=
  Cslib.Quantum.ket DanglingEdge.target

/-- The basis state `|e⟩ ∈ ℂ^E` for an original edge `e ∈ E`. -/
noncomputable def ketEdge {E : Type*} [DecidableEq E] (e : E) : EuclideanSpace ℂ E :=
  Cslib.Quantum.ket e

theorem ketS_apply (d : DanglingEdge) :
    (WithLp.ofLp ketS) d = if d = .source then 1 else 0 := by
  exact Cslib.Quantum.ket_apply DanglingEdge.source d

theorem ketT_apply (d : DanglingEdge) :
    (WithLp.ofLp ketT) d = if d = .target then 1 else 0 := by
  exact Cslib.Quantum.ket_apply DanglingEdge.target d

theorem norm_ketS : ‖ketS‖ = 1 :=
  Cslib.Quantum.norm_ket DanglingEdge.source

theorem norm_ketT : ‖ketT‖ = 1 :=
  Cslib.Quantum.norm_ket DanglingEdge.target

theorem inner_ketS_ketT : ⟪ketS, ketT⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  change ∑ d ∈ ({.source, .target} : Finset DanglingEdge),
    ⟪(WithLp.ofLp ketS) d, (WithLp.ofLp ketT) d⟫_ℂ = 0
  rw [Finset.sum_pair (by decide)]
  simp [ketS_apply, ketT_apply]

theorem inner_ketS_right (p : PublicSpace) : ⟪ketS, p⟫_ℂ = (WithLp.ofLp p) .source := by
  rw [PiLp.inner_apply]
  have hsum : ∑ d : DanglingEdge, ⟪(WithLp.ofLp ketS) d, (WithLp.ofLp p) d⟫_ℂ =
      ⟪(WithLp.ofLp ketS) .source, (WithLp.ofLp p) .source⟫_ℂ +
      ⟪(WithLp.ofLp ketS) .target, (WithLp.ofLp p) .target⟫_ℂ := by
    change ∑ d ∈ ({.source, .target} : Finset DanglingEdge), _ = _
    rw [Finset.sum_pair (by decide)]
  rw [hsum]
  simp [ketS_apply]

theorem inner_ketT_right (p : PublicSpace) : ⟪ketT, p⟫_ℂ = (WithLp.ofLp p) .target := by
  rw [PiLp.inner_apply]
  have hsum : ∑ d : DanglingEdge, ⟪(WithLp.ofLp ketT) d, (WithLp.ofLp p) d⟫_ℂ =
      ⟪(WithLp.ofLp ketT) .source, (WithLp.ofLp p) .source⟫_ℂ +
      ⟪(WithLp.ofLp ketT) .target, (WithLp.ofLp p) .target⟫_ℂ := by
    change ∑ d ∈ ({.source, .target} : Finset DanglingEdge), _ = _
    rw [Finset.sum_pair (by decide)]
  rw [hsum]
  simp [ketT_apply]

/-- Measuring a state `ψ ∈ PublicSpace` close to a unit-phase multiple `c • ketT` (`‖c‖ = 1`)
detects the target dangling edge `.target` with probability at least `(1 - ‖ψ - c • ketT‖)^2`
(whenever `‖ψ - c • ketT‖ ≤ 1`). -/
theorem measureProb_target_ge_of_dist_le (ψ : PublicSpace) {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ}
    (hε : ‖ψ - c • ketT‖ ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) ^ 2 ≤ Cslib.Quantum.measureProb ψ {.target} := by
  have hcoord : ‖(WithLp.ofLp ψ) .target - c‖ ≤ ε := by
    have h1 : ‖(WithLp.ofLp (ψ - c • ketT)) .target‖ ≤ ‖ψ - c • ketT‖ :=
      PiLp.norm_apply_le (ψ - c • ketT) .target
    have h2 : (WithLp.ofLp (ψ - c • ketT)) .target = (WithLp.ofLp ψ) .target - c := by
      simp [ketT_apply]
    rw [h2] at h1
    exact h1.trans hε
  have hnorm_ge : 1 - ε ≤ ‖(WithLp.ofLp ψ) .target‖ := by
    have hrev : ‖c‖ - ‖(WithLp.ofLp ψ) .target‖ ≤ ‖c - (WithLp.ofLp ψ) .target‖ :=
      norm_sub_norm_le _ _
    rw [hc, norm_sub_rev] at hrev
    linarith
  have hmp : Cslib.Quantum.measureProb ψ {.target} = ‖(WithLp.ofLp ψ) .target‖ ^ 2 := by
    simp [Cslib.Quantum.measureProb]
  rw [hmp]
  nlinarith

/-- An extended weighted bipartite graph `G'` (`main.tex:355-371, 848-852`): bipartite parts `A`
and `B`, edges `E` oriented from `A` to `B` with non-negative weights `weight e`, initial vertex
`source ∈ A`, unique marked vertex `target ∈ B`, and dangling edge weights `weightSource`,
`weightTarget` (both equal to `1` in Section 2.2–4, and arbitrary positive `W_0, W_{n+1}` in
Section 5). -/
@[ext]
structure WeightedBipartiteGraph (A B E : Type*) where
  /-- Endpoint in `A` of each edge (all edges oriented away from `A`). -/
  src : E → A
  /-- Endpoint in `B` of each edge (all edges oriented towards `B`). -/
  dst : E → B
  /-- Non-negative weight `w_e` of each edge `e ∈ E`. -/
  weight : E → ℝ
  /-- Non-negativity of edge weights. -/
  weight_nonneg : ∀ e, 0 ≤ weight e
  /-- Initial vertex `s ∈ A`. -/
  source : A
  /-- Unique marked vertex `t ∈ B`. -/
  target : B
  /-- Weight `W_0` of the dangling edge `ss'`. -/
  weightSource : ℝ
  /-- Non-negativity of `weightSource`. -/
  weightSource_nonneg : 0 ≤ weightSource
  /-- Weight `W_{n+1}` of the dangling edge `t't`. -/
  weightTarget : ℝ
  /-- Non-negativity of `weightTarget`. -/
  weightTarget_nonneg : 0 ≤ weightTarget

namespace WeightedBipartiteGraph

variable {A B E : Type*}

/-- Construct an extended weighted bipartite graph with unit dangling weights `w_S = w_T = 1`,
as in Sections 2.2, 3, and 4 (`main.tex:370`). -/
def ofUnitDangling (src : E → A) (dst : E → B) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (source : A) (target : B) : WeightedBipartiteGraph A B E where
  src := src
  dst := dst
  weight := weight
  weight_nonneg := hw
  source := source
  target := target
  weightSource := 1
  weightSource_nonneg := zero_le_one
  weightTarget := 1
  weightTarget_nonneg := zero_le_one

@[simp]
theorem ofUnitDangling_src (src : E → A) (dst : E → B) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (source : A) (target : B) :
    (ofUnitDangling src dst weight hw source target).src = src := by rfl

@[simp]
theorem ofUnitDangling_dst (src : E → A) (dst : E → B) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (source : A) (target : B) :
    (ofUnitDangling src dst weight hw source target).dst = dst := by rfl

@[simp]
theorem ofUnitDangling_weight (src : E → A) (dst : E → B) (weight : E → ℝ)
    (hw : ∀ e, 0 ≤ weight e) (source : A) (target : B) :
    (ofUnitDangling src dst weight hw source target).weight = weight := by rfl

@[simp]
theorem ofUnitDangling_source (src : E → A) (dst : E → B) (weight : E → ℝ)
    (hw : ∀ e, 0 ≤ weight e) (source : A) (target : B) :
    (ofUnitDangling src dst weight hw source target).source = source := by rfl

@[simp]
theorem ofUnitDangling_target (src : E → A) (dst : E → B) (weight : E → ℝ)
    (hw : ∀ e, 0 ≤ weight e) (source : A) (target : B) :
    (ofUnitDangling src dst weight hw source target).target = target := by rfl

@[simp]
theorem ofUnitDangling_weightSource (src : E → A) (dst : E → B) (weight : E → ℝ)
    (hw : ∀ e, 0 ≤ weight e) (source : A) (target : B) :
    (ofUnitDangling src dst weight hw source target).weightSource = 1 := by rfl

@[simp]
theorem ofUnitDangling_weightTarget (src : E → A) (dst : E → B) (weight : E → ℝ)
    (hw : ∀ e, 0 ≤ weight e) (source : A) (target : B) :
    (ofUnitDangling src dst weight hw source target).weightTarget = 1 := by rfl

/-- Re-weight the original edges `E` by a non-negative scalar `α`, keeping the dangling weights
unchanged (`main.tex:605`). -/
def scaleEdges (G : WeightedBipartiteGraph A B E) (α : ℝ) (hα : 0 ≤ α) :
    WeightedBipartiteGraph A B E where
  src := G.src
  dst := G.dst
  weight := fun e ↦ α * G.weight e
  weight_nonneg := fun e ↦ mul_nonneg hα (G.weight_nonneg e)
  source := G.source
  target := G.target
  weightSource := G.weightSource
  weightSource_nonneg := G.weightSource_nonneg
  weightTarget := G.weightTarget
  weightTarget_nonneg := G.weightTarget_nonneg

/-- Star state `ψ_u` for a vertex `u ∈ A` (`eqn:psi_u`, `main.tex:424-429`). -/
noncomputable def starA (G : WeightedBipartiteGraph A B E) (u : A) : WalkSpace E := by
  classical
  exact WithLp.toLp 2
    (if u = G.source then ((Real.sqrt G.weightSource : ℝ) : ℂ) • ketS else 0,
     WithLp.toLp 2 fun e ↦ if G.src e = u then ((Real.sqrt (G.weight e) : ℝ) : ℂ) else 0)

/-- Star state `ψ_v` for a vertex `v ∈ B` (`eqn:psi_u`, `main.tex:424-429`). -/
noncomputable def starB (G : WeightedBipartiteGraph A B E) (v : B) : WalkSpace E := by
  classical
  exact WithLp.toLp 2
    (if v = G.target then ((Real.sqrt G.weightTarget : ℝ) : ℂ) • ketT else 0,
     WithLp.toLp 2 fun e ↦ if G.dst e = v then ((Real.sqrt (G.weight e) : ℝ) : ℂ) else 0)

theorem starA_fst (G : WeightedBipartiteGraph A B E) [DecidableEq A] (u : A) :
    WithLp.fst (G.starA u) =
      if u = G.source then ((Real.sqrt G.weightSource : ℝ) : ℂ) • ketS else 0 := by
  classical
  unfold starA
  by_cases h : u = G.source <;> simp [h]

theorem starA_snd_apply (G : WeightedBipartiteGraph A B E) [DecidableEq A] (u : A) (e : E) :
    (WithLp.ofLp (WithLp.snd (G.starA u))) e =
      if G.src e = u then ((Real.sqrt (G.weight e) : ℝ) : ℂ) else 0 := by
  classical
  unfold starA
  by_cases h : G.src e = u <;> simp [h]

theorem starB_fst (G : WeightedBipartiteGraph A B E) [DecidableEq B] (v : B) :
    WithLp.fst (G.starB v) =
      if v = G.target then ((Real.sqrt G.weightTarget : ℝ) : ℂ) • ketT else 0 := by
  classical
  unfold starB
  by_cases h : v = G.target <;> simp [h]

theorem starB_snd_apply (G : WeightedBipartiteGraph A B E) [DecidableEq B] (v : B) (e : E) :
    (WithLp.ofLp (WithLp.snd (G.starB v))) e =
      if G.dst e = v then ((Real.sqrt (G.weight e) : ℝ) : ℂ) else 0 := by
  classical
  unfold starB
  by_cases h : G.dst e = v <;> simp [h]

/-- Exact sum form of `starA` matching Equation `eqn:psi_u` (`main.tex:426-427`). -/
theorem starA_eq_sum [Fintype E] [DecidableEq A] [DecidableEq E]
    (G : WeightedBipartiteGraph A B E) (u : A) :
    G.starA u = WithLp.toLp 2
      (if u = G.source then ((Real.sqrt G.weightSource : ℝ) : ℂ) • ketS else 0,
       ∑ e : E, if G.src e = u then ((Real.sqrt (G.weight e) : ℝ) : ℂ) • ketEdge e else 0) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (G.starA_fst u) ?_
  apply WithLp.ofLp_injective 2
  ext e
  change (WithLp.ofLp (WithLp.snd (G.starA u))) e = (WithLp.ofLp (∑ e' : E,
    if G.src e' = u then ((Real.sqrt (G.weight e') : ℝ) : ℂ) • ketEdge e' else 0)) e
  rw [G.starA_snd_apply u e, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ e' : E,
      (WithLp.ofLp (if G.src e' = u then
          ((Real.sqrt (G.weight e') : ℝ) : ℂ) • ketEdge e' else 0)) e =
      if e' = e then (if G.src e = u then ((Real.sqrt (G.weight e) : ℝ) : ℂ) else 0) else 0 := by
    intro e'
    by_cases h1 : G.src e' = u <;> by_cases h2 : e' = e
    · subst h2; simp [h1, ketEdge, Cslib.Quantum.ket_apply]
    · simp [h1, h2, ketEdge, Cslib.Quantum.ket_apply, Ne.symm h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  simp_rw [hterm]
  simp

/-- Exact sum form of `starB` matching Equation `eqn:psi_u` (`main.tex:426-427`). -/
theorem starB_eq_sum [Fintype E] [DecidableEq B] [DecidableEq E]
    (G : WeightedBipartiteGraph A B E) (v : B) :
    G.starB v = WithLp.toLp 2
      (if v = G.target then ((Real.sqrt G.weightTarget : ℝ) : ℂ) • ketT else 0,
       ∑ e : E, if G.dst e = v then ((Real.sqrt (G.weight e) : ℝ) : ℂ) • ketEdge e else 0) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (G.starB_fst v) ?_
  apply WithLp.ofLp_injective 2
  ext e
  change (WithLp.ofLp (WithLp.snd (G.starB v))) e = (WithLp.ofLp (∑ e' : E,
    if G.dst e' = v then ((Real.sqrt (G.weight e') : ℝ) : ℂ) • ketEdge e' else 0)) e
  rw [G.starB_snd_apply v e, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ e' : E,
      (WithLp.ofLp (if G.dst e' = v then
          ((Real.sqrt (G.weight e') : ℝ) : ℂ) • ketEdge e' else 0)) e =
      if e' = e then (if G.dst e = v then ((Real.sqrt (G.weight e) : ℝ) : ℂ) else 0) else 0 := by
    intro e'
    by_cases h1 : G.dst e' = v <;> by_cases h2 : e' = e
    · subst h2; simp [h1, ketEdge, Cslib.Quantum.ket_apply]
    · simp [h1, h2, ketEdge, Cslib.Quantum.ket_apply, Ne.symm h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  simp_rw [hterm]
  simp

/-- The subspace spanned by `{ψ_u}_{u ∈ A}` (`main.tex:435`). -/
noncomputable def spanA (G : WeightedBipartiteGraph A B E) : Submodule ℂ (WalkSpace E) :=
  Submodule.span ℂ (Set.range G.starA)

/-- The subspace spanned by `{ψ_v}_{v ∈ B}` (`main.tex:435`). -/
noncomputable def spanB (G : WeightedBipartiteGraph A B E) : Submodule ℂ (WalkSpace E) :=
  Submodule.span ℂ (Set.range G.starB)

theorem starA_mem_spanA (G : WeightedBipartiteGraph A B E) (u : A) : G.starA u ∈ G.spanA :=
  Submodule.subset_span ⟨u, rfl⟩

theorem starB_mem_spanB (G : WeightedBipartiteGraph A B E) (v : B) : G.starB v ∈ G.spanB :=
  Submodule.subset_span ⟨v, rfl⟩

theorem spanA_le_iff (G : WeightedBipartiteGraph A B E) (M : Submodule ℂ (WalkSpace E)) :
    G.spanA ≤ M ↔ ∀ u : A, G.starA u ∈ M := by
  rw [spanA, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem spanB_le_iff (G : WeightedBipartiteGraph A B E) (M : Submodule ℂ (WalkSpace E)) :
    G.spanB ≤ M ↔ ∀ v : B, G.starB v ∈ M := by
  rw [spanB, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem walkSpace_fst_sum {ι : Type*} (s : Finset ι) (f : ι → WalkSpace E) :
    WithLp.fst (∑ i ∈ s, f i) = ∑ i ∈ s, WithLp.fst (f i) :=
  map_sum ((LinearMap.fst ℂ PublicSpace (EuclideanSpace ℂ E)).comp
    (WithLp.linearEquiv 2 ℂ (PublicSpace × EuclideanSpace ℂ E)).toLinearMap) f s

theorem walkSpace_snd_sum {ι : Type*} (s : Finset ι) (f : ι → WalkSpace E) :
    WithLp.snd (∑ i ∈ s, f i) = ∑ i ∈ s, WithLp.snd (f i) :=
  map_sum ((LinearMap.snd ℂ PublicSpace (EuclideanSpace ℂ E)).comp
    (WithLp.linearEquiv 2 ℂ (PublicSpace × EuclideanSpace ℂ E)).toLinearMap) f s

section WalkOperators

variable [Fintype E]

/-- Inner product formula with `starA G u`. -/
theorem inner_starA [DecidableEq A] (G : WeightedBipartiteGraph A B E) (u : A) (z : WalkSpace E) :
    ⟪G.starA u, z⟫_ℂ =
      (if u = G.source then
        ((Real.sqrt G.weightSource : ℝ) : ℂ) * (WithLp.ofLp (WithLp.fst z)) .source
      else 0) +
      ∑ e : E, if G.src e = u then
        ((Real.sqrt (G.weight e) : ℝ) : ℂ) * (WithLp.ofLp (WithLp.snd z)) e else 0 := by
  rw [WithLp.prod_inner_apply]
  congr 1
  · change ⟪WithLp.fst (G.starA u), WithLp.fst z⟫_ℂ = _
    rw [G.starA_fst u]
    split_ifs with h
    · rw [inner_smul_left, Complex.conj_ofReal, inner_ketS_right]
    · simp
  · change ⟪WithLp.snd (G.starA u), WithLp.snd z⟫_ℂ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [G.starA_snd_apply u e]
    split_ifs with h
    · simp [mul_comm]
    · simp

/-- Inner product formula with `starB G v`. -/
theorem inner_starB [DecidableEq B] (G : WeightedBipartiteGraph A B E) (v : B) (z : WalkSpace E) :
    ⟪G.starB v, z⟫_ℂ =
      (if v = G.target then
        ((Real.sqrt G.weightTarget : ℝ) : ℂ) * (WithLp.ofLp (WithLp.fst z)) .target
      else 0) +
      ∑ e : E, if G.dst e = v then
        ((Real.sqrt (G.weight e) : ℝ) : ℂ) * (WithLp.ofLp (WithLp.snd z)) e else 0 := by
  rw [WithLp.prod_inner_apply]
  congr 1
  · change ⟪WithLp.fst (G.starB v), WithLp.fst z⟫_ℂ = _
    rw [G.starB_fst v]
    split_ifs with h
    · rw [inner_smul_left, Complex.conj_ofReal, inner_ketT_right]
    · simp
  · change ⟪WithLp.snd (G.starB v), WithLp.snd z⟫_ℂ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [G.starB_snd_apply v e]
    split_ifs with h
    · simp [mul_comm]
    · simp

theorem mem_spanA_orthogonal_iff (G : WeightedBipartiteGraph A B E) (z : WalkSpace E) :
    z ∈ G.spanAᗮ ↔ ∀ u : A, ⟪G.starA u, z⟫_ℂ = 0 := by
  rw [spanA, Submodule.mem_orthogonal]
  constructor
  · intro h u
    exact h (G.starA u) (Submodule.subset_span ⟨u, rfl⟩)
  · intro h x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, rfl⟩
      exact h u
    · simp
    · intro x y _ _ hx' hy'
      rw [inner_add_left, hx', hy', add_zero]
    · intro c x _ hx'
      rw [inner_smul_left, hx', mul_zero]

theorem mem_spanB_orthogonal_iff (G : WeightedBipartiteGraph A B E) (z : WalkSpace E) :
    z ∈ G.spanBᗮ ↔ ∀ v : B, ⟪G.starB v, z⟫_ℂ = 0 := by
  rw [spanB, Submodule.mem_orthogonal]
  constructor
  · intro h v
    exact h (G.starB v) (Submodule.subset_span ⟨v, rfl⟩)
  · intro h x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      exact h v
    · simp
    · intro x y _ _ hx' hy'
      rw [inner_add_left, hx', hy', add_zero]
    · intro c x _ hx'
      rw [inner_smul_left, hx', mul_zero]

/-- Reflection `R_A(G')`: negation on `spanA` and identity on `spanAᗮ`
(Definition, `main.tex:433-436`). -/
noncomputable def reflectA (G : WeightedBipartiteGraph A B E) :
    Transducer PublicSpace (EuclideanSpace ℂ E) :=
  G.spanAᗮ.reflection

/-- Reflection `R_B(G')`: negation on `spanB` and identity on `spanBᗮ`
(Definition, `main.tex:433-436`). -/
noncomputable def reflectB (G : WeightedBipartiteGraph A B E) :
    Transducer PublicSpace (EuclideanSpace ℂ E) :=
  G.spanBᗮ.reflection

/-- One step `U = R_B(G') R_A(G')` of the electric quantum walk on `G'`
(Definition, `main.tex:433-436`). -/
noncomputable def walkStep (G : WeightedBipartiteGraph A B E) :
    Transducer PublicSpace (EuclideanSpace ℂ E) :=
  G.reflectA.trans G.reflectB

/-- Global-phase-negated quantum walk step `-U = -(R_B R_A)` used in Theorems 6 and 8
(`main.tex:750, 868`). -/
noncomputable def negWalkStep (G : WeightedBipartiteGraph A B E) :
    Transducer PublicSpace (EuclideanSpace ℂ E) :=
  G.walkStep.trans (LinearIsometryEquiv.neg ℂ)

theorem reflectA_of_mem_spanA (G : WeightedBipartiteGraph A B E) {z : WalkSpace E}
    (hz : z ∈ G.spanA) : G.reflectA z = -z :=
  Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hz

theorem reflectA_of_mem_orthogonal (G : WeightedBipartiteGraph A B E) {z : WalkSpace E}
    (hz : z ∈ G.spanAᗮ) : G.reflectA z = z :=
  Submodule.reflection_mem_subspace_eq_self hz

theorem reflectB_of_mem_spanB (G : WeightedBipartiteGraph A B E) {z : WalkSpace E}
    (hz : z ∈ G.spanB) : G.reflectB z = -z :=
  Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hz

theorem reflectB_of_mem_orthogonal (G : WeightedBipartiteGraph A B E) {z : WalkSpace E}
    (hz : z ∈ G.spanBᗮ) : G.reflectB z = z :=
  Submodule.reflection_mem_subspace_eq_self hz

theorem walkStep_apply (G : WeightedBipartiteGraph A B E) (z : WalkSpace E) :
    G.walkStep z = G.reflectB (G.reflectA z) := by
  rfl

theorem negWalkStep_apply (G : WeightedBipartiteGraph A B E) (z : WalkSpace E) :
    G.negWalkStep z = -(G.walkStep z) := by
  rfl

/-- `(ketT, 0)` is always orthogonal to `spanA`. -/
theorem ketT_mem_spanA_orthogonal (G : WeightedBipartiteGraph A B E) :
    WithLp.toLp 2 (ketT, (0 : EuclideanSpace ℂ E)) ∈ G.spanAᗮ := by
  classical
  rw [G.mem_spanA_orthogonal_iff]
  intro u
  rw [G.inner_starA]
  simp [ketT_apply]

/-- `(ketS, 0)` is always orthogonal to `spanB`. -/
theorem ketS_mem_spanB_orthogonal (G : WeightedBipartiteGraph A B E) :
    WithLp.toLp 2 (ketS, (0 : EuclideanSpace ℂ E)) ∈ G.spanBᗮ := by
  classical
  rw [G.mem_spanB_orthogonal_iff]
  intro v
  rw [G.inner_starB]
  simp [ketS_apply]

/-- Auxiliary combination lemma for the global-phase-negated walk `-U`: if `v₂` behaves as a
star sum on `A` and a flow on `B` (for phase `σ`), while `v₃` behaves as a flow on `A` and a
star sum on `B`, then `-U` transduces `|s⟩` into `σ |t⟩` with catalyst `(v₂ + v₃) / 2`. -/
theorem isTransduction_negWalkStep_of_pair (G : WeightedBipartiteGraph A B E)
    {σ : ℂ} {v₂ v₃ : EuclideanSpace ℂ E}
    (h2A : WithLp.toLp 2 (ketS, v₂) ∈ G.spanA)
    (h2B : WithLp.toLp 2 (σ • ketT, v₂) ∈ G.spanBᗮ)
    (h3A : WithLp.toLp 2 (ketS, v₃) ∈ G.spanAᗮ)
    (h3B : WithLp.toLp 2 (σ • ketT, v₃) ∈ G.spanB) :
    IsTransduction G.negWalkStep ketS (σ • ketT) ((2⁻¹ : ℂ) • (v₂ + v₃)) := by
  have htA : WithLp.toLp 2 (σ • ketT, (0 : EuclideanSpace ℂ E)) ∈ G.spanAᗮ := by
    have h := Submodule.smul_mem G.spanAᗮ σ G.ketT_mem_spanA_orthogonal
    have heq : σ • WithLp.toLp 2 (ketT, (0 : EuclideanSpace ℂ E)) =
        WithLp.toLp 2 (σ • ketT, (0 : EuclideanSpace ℂ E)) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by simp)
    rwa [heq] at h
  have hsB : WithLp.toLp 2 (ketS, (0 : EuclideanSpace ℂ E)) ∈ G.spanBᗮ :=
    G.ketS_mem_spanB_orthogonal
  have h1 : G.negWalkStep (WithLp.toLp 2 (ketS - σ • ketT, v₂)) =
      WithLp.toLp 2 (ketS + σ • ketT, v₂) := by
    have hsplitA : WithLp.toLp 2 (ketS - σ • ketT, v₂) =
        WithLp.toLp 2 (ketS, v₂) - WithLp.toLp 2 (σ • ketT, (0 : EuclideanSpace ℂ E)) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by simp)
    have hRA : G.reflectA (WithLp.toLp 2 (ketS - σ • ketT, v₂)) =
        -(WithLp.toLp 2 (ketS, (0 : EuclideanSpace ℂ E)) + WithLp.toLp 2 (σ • ketT, v₂)) := by
      rw [hsplitA, map_sub, G.reflectA_of_mem_spanA h2A, G.reflectA_of_mem_orthogonal htA]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change -ketS - σ • ketT = -(ketS + σ • ketT)
        abel
      · change -v₂ - 0 = -(0 + v₂)
        abel
    have hBmem : -(WithLp.toLp 2 (ketS, (0 : EuclideanSpace ℂ E)) +
        WithLp.toLp 2 (σ • ketT, v₂)) ∈ G.spanBᗮ :=
      Submodule.neg_mem _ (Submodule.add_mem _ hsB h2B)
    rw [negWalkStep_apply, walkStep_apply, hRA, G.reflectB_of_mem_orthogonal hBmem, neg_neg]
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (by simp)
  have h2 : G.negWalkStep (WithLp.toLp 2 (ketS + σ • ketT, v₃)) =
      WithLp.toLp 2 (-ketS + σ • ketT, v₃) := by
    have hsplitA : WithLp.toLp 2 (ketS + σ • ketT, v₃) =
        WithLp.toLp 2 (ketS, v₃) + WithLp.toLp 2 (σ • ketT, (0 : EuclideanSpace ℂ E)) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by simp)
    have hAmem : WithLp.toLp 2 (ketS + σ • ketT, v₃) ∈ G.spanAᗮ := by
      rw [hsplitA]
      exact Submodule.add_mem _ h3A htA
    have hsplitB : WithLp.toLp 2 (ketS + σ • ketT, v₃) =
        WithLp.toLp 2 (ketS, (0 : EuclideanSpace ℂ E)) + WithLp.toLp 2 (σ • ketT, v₃) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by simp)
    rw [negWalkStep_apply, walkStep_apply, G.reflectA_of_mem_orthogonal hAmem, hsplitB, map_add,
      G.reflectB_of_mem_orthogonal hsB, G.reflectB_of_mem_spanB h3B]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change -(ketS + -(σ • ketT)) = -ketS + σ • ketT
      abel
    · change -((0 : EuclideanSpace ℂ E) + -v₃) = v₃
      abel
  rw [isTransduction_iff]
  have hL : WithLp.toLp 2 (ketS, (2⁻¹ : ℂ) • (v₂ + v₃)) =
      (2⁻¹ : ℂ) • (WithLp.toLp 2 (ketS - σ • ketT, v₂) +
        WithLp.toLp 2 (ketS + σ • ketT, v₃)) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change ketS = (2⁻¹ : ℂ) • ((ketS - σ • ketT) + (ketS + σ • ketT))
      have hsum : (ketS - σ • ketT) + (ketS + σ • ketT) = (2 : ℂ) • ketS := by
        rw [two_smul]
        abel
      rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · rfl
  have hR : (2⁻¹ : ℂ) • (WithLp.toLp 2 (ketS + σ • ketT, v₂) +
        WithLp.toLp 2 (-ketS + σ • ketT, v₃)) =
      WithLp.toLp 2 (σ • ketT, (2⁻¹ : ℂ) • (v₂ + v₃)) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change (2⁻¹ : ℂ) • ((ketS + σ • ketT) + (-ketS + σ • ketT)) = σ • ketT
      have hsum : (ketS + σ • ketT) + (-ketS + σ • ketT) = (2 : ℂ) • (σ • ketT) := by
        rw [two_smul]
        abel
      rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · rfl
  rw [hL, map_smul, map_add, h1, h2, hR]

end WalkOperators

/-! ### Section 3: Total Weight, Unit Flows, Effective Resistance & Theorem 5 -/

section ResistanceAndSearch

variable [Fintype E]

/-- Total weight `W = ∑_{e ∈ E} w_e` of the graph `G` (`main.tex:588`). -/
def totalWeight (G : WeightedBipartiteGraph A B E) : ℝ :=
  ∑ e : E, G.weight e

theorem totalWeight_eq_sum (G : WeightedBipartiteGraph A B E) :
    G.totalWeight = ∑ e : E, G.weight e := by rfl

theorem totalWeight_nonneg (G : WeightedBipartiteGraph A B E) : 0 ≤ G.totalWeight :=
  Finset.sum_nonneg fun e _ ↦ G.weight_nonneg e

theorem totalWeight_scaleEdges (G : WeightedBipartiteGraph A B E) (α : ℝ) (hα : 0 ≤ α) :
    (G.scaleEdges α hα).totalWeight = α * G.totalWeight := by
  simp [totalWeight, scaleEdges, Finset.mul_sum]

/-- A unit flow `p = (p_e)_{e ∈ E}` from `s ∈ A` to `t ∈ B` (`main.tex:595`), supported on
positive-weight edges (`weight e = 0 → p e = 0`) so that `p_e^2 / w_e` is faithful without
division-by-zero artifacts. -/
def IsUnitFlow (G : WeightedBipartiteGraph A B E) (p : E → ℝ) : Prop := by
  classical
  exact (∀ e : E, G.weight e = 0 → p e = 0) ∧
    (∀ u : A, (∑ e : E, if G.src e = u then p e else 0) = if u = G.source then 1 else 0) ∧
    (∀ v : B, (∑ e : E, if G.dst e = v then p e else 0) = if v = G.target then 1 else 0)

theorem isUnitFlow_iff [DecidableEq A] [DecidableEq B] (G : WeightedBipartiteGraph A B E)
    (p : E → ℝ) :
    G.IsUnitFlow p ↔
      (∀ e : E, G.weight e = 0 → p e = 0) ∧
      (∀ u : A, (∑ e : E, if G.src e = u then p e else 0) = if u = G.source then 1 else 0) ∧
      (∀ v : B, (∑ e : E, if G.dst e = v then p e else 0) = if v = G.target then 1 else 0) := by
  unfold IsUnitFlow
  congr!

/-- Energy `∑_{e ∈ E} p_e^2 / w_e` of a flow `p` (`eqn:resistance`, `main.tex:593`). -/
noncomputable def flowEnergy (G : WeightedBipartiteGraph A B E) (p : E → ℝ) : ℝ :=
  ∑ e : E, p e ^ 2 / G.weight e

theorem flowEnergy_eq_sum (G : WeightedBipartiteGraph A B E) (p : E → ℝ) :
    G.flowEnergy p = ∑ e : E, p e ^ 2 / G.weight e := by rfl

theorem flowEnergy_nonneg (G : WeightedBipartiteGraph A B E) (p : E → ℝ) :
    0 ≤ G.flowEnergy p :=
  Finset.sum_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (G.weight_nonneg e)

/-- Effective resistance `R_{s,t}` between `s` and `t`, defined as the infimum of `∑ p_e^2 / w_e`
over all unit flows `p` from `s` to `t` (`eqn:resistance`, `main.tex:590-596`). -/
noncomputable def effectiveResistance (G : WeightedBipartiteGraph A B E) : ℝ :=
  sInf (G.flowEnergy '' { p : E → ℝ | G.IsUnitFlow p })

theorem effectiveResistance_le_flowEnergy (G : WeightedBipartiteGraph A B E) {p : E → ℝ}
    (hp : G.IsUnitFlow p) : G.effectiveResistance ≤ G.flowEnergy p := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨q, _, rfl⟩
    exact G.flowEnergy_nonneg q
  · exact ⟨p, hp, rfl⟩

/-- A circulation on `G`: flow with zero net divergence at every vertex and supported on
positive-weight edges. -/
private def IsCirculation (G : WeightedBipartiteGraph A B E) (c : E → ℝ) : Prop := by
  classical
  exact (∀ e : E, G.weight e = 0 → c e = 0) ∧
    (∀ u : A, (∑ e : E, if G.src e = u then c e else 0) = 0) ∧
    (∀ v : B, (∑ e : E, if G.dst e = v then c e else 0) = 0)

private theorem isCirculation_iff [DecidableEq A] [DecidableEq B] (G : WeightedBipartiteGraph A B E)
    (c : E → ℝ) :
    G.IsCirculation c ↔
      (∀ e : E, G.weight e = 0 → c e = 0) ∧
      (∀ u : A, (∑ e : E, if G.src e = u then c e else 0) = 0) ∧
      (∀ v : B, (∑ e : E, if G.dst e = v then c e else 0) = 0) := by
  unfold IsCirculation
  congr!

/-- Weighted embedding `p ↦ (p_e / √w_e)_e ∈ ℝ^E`. -/
private noncomputable def flowToL2 (G : WeightedBipartiteGraph A B E) :
    (E → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun p := WithLp.toLp 2 fun e ↦ p e / Real.sqrt (G.weight e)
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    ext e
    simp [add_div]
  map_smul' a p := by
    apply WithLp.ofLp_injective 2
    ext e
    simp [mul_div_assoc]

private theorem norm_sq_flowToL2 (G : WeightedBipartiteGraph A B E) (p : E → ℝ) :
    ‖G.flowToL2 p‖ ^ 2 = G.flowEnergy p := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change ‖p e / Real.sqrt (G.weight e)‖ ^ 2 = p e ^ 2 / G.weight e
  rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (G.weight_nonneg e)]

/-- Attainment of effective resistance (`main.tex:596`): whenever there exists a unit flow from
`s` to `t`, there exists a minimizing electrical unit flow `p*` with `flowEnergy G p* = R_{s,t}`. -/
theorem exists_min_unitFlow (G : WeightedBipartiteGraph A B E)
    (hflow : ∃ p : E → ℝ, G.IsUnitFlow p) :
    ∃ p : E → ℝ, G.IsUnitFlow p ∧ G.flowEnergy p = G.effectiveResistance := by
  classical
  rcases hflow with ⟨p₀, hp₀⟩
  have hp₀' := (G.isUnitFlow_iff p₀).mp hp₀
  let circMod : Submodule ℝ (E → ℝ) :=
    { carrier := { c : E → ℝ | G.IsCirculation c }
      add_mem' := fun {c₁ c₂} h₁ h₂ ↦ by
        have h₁' := (G.isCirculation_iff c₁).mp h₁
        have h₂' := (G.isCirculation_iff c₂).mp h₂
        rw [Set.mem_ofPred_eq, G.isCirculation_iff]
        refine ⟨fun e he ↦ by simp [h₁'.1 e he, h₂'.1 e he], fun u ↦ ?_, fun v ↦ ?_⟩
        · have hterm : ∀ e : E, (if G.src e = u then (c₁ + c₂) e else 0) =
              (if G.src e = u then c₁ e else 0) + (if G.src e = u then c₂ e else 0) := by
            intro e; split_ifs <;> simp
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, h₁'.2.1 u, h₂'.2.1 u, add_zero]
        · have hterm : ∀ e : E, (if G.dst e = v then (c₁ + c₂) e else 0) =
              (if G.dst e = v then c₁ e else 0) + (if G.dst e = v then c₂ e else 0) := by
            intro e; split_ifs <;> simp
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, h₁'.2.2 v, h₂'.2.2 v, add_zero]
      zero_mem' := by
        rw [Set.mem_ofPred_eq, G.isCirculation_iff]
        exact ⟨fun _ _ ↦ rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩
      smul_mem' := fun a {c} hc ↦ by
        have hc' := (G.isCirculation_iff c).mp hc
        rw [Set.mem_ofPred_eq, G.isCirculation_iff]
        refine ⟨fun e he ↦ by simp [hc'.1 e he], fun u ↦ ?_, fun v ↦ ?_⟩
        · have hterm : ∀ e : E, (if G.src e = u then (a • c) e else 0) =
              a * (if G.src e = u then c e else 0) := by
            intro e; split_ifs <;> simp
          simp_rw [hterm]
          rw [← Finset.mul_sum, hc'.2.1 u, mul_zero]
        · have hterm : ∀ e : E, (if G.dst e = v then (a • c) e else 0) =
              a * (if G.dst e = v then c e else 0) := by
            intro e; split_ifs <;> simp
          simp_rw [hterm]
          rw [← Finset.mul_sum, hc'.2.2 v, mul_zero] }
  let K : Submodule ℝ (EuclideanSpace ℝ E) := Submodule.map G.flowToL2 circMod
  let y : EuclideanSpace ℝ E := K.starProjection (G.flowToL2 p₀)
  have hy : y ∈ K := Submodule.starProjection_apply_mem K (G.flowToL2 p₀)
  rcases Submodule.mem_map.mp hy with ⟨c, hc, hcy⟩
  have hc' := (G.isCirculation_iff c).mp hc
  let pStar : E → ℝ := p₀ - c
  have hpStar_flow : G.IsUnitFlow pStar := by
    rw [G.isUnitFlow_iff]
    refine ⟨fun e he ↦ by simp [pStar, hp₀'.1 e he, hc'.1 e he], fun u ↦ ?_, fun v ↦ ?_⟩
    · have hterm : ∀ e : E, (if G.src e = u then pStar e else 0) =
          (if G.src e = u then p₀ e else 0) - (if G.src e = u then c e else 0) := by
        intro e; split_ifs <;> simp [pStar]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hp₀'.2.1 u, hc'.2.1 u, sub_zero]
    · have hterm : ∀ e : E, (if G.dst e = v then pStar e else 0) =
          (if G.dst e = v then p₀ e else 0) - (if G.dst e = v then c e else 0) := by
        intro e; split_ifs <;> simp [pStar]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hp₀'.2.2 v, hc'.2.2 v, sub_zero]
  have hpStar_flow' := (G.isUnitFlow_iff pStar).mp hpStar_flow
  have hpStar_orth : G.flowToL2 pStar ∈ Kᗮ := by
    have heq : G.flowToL2 pStar = G.flowToL2 p₀ - y := by
      simp [pStar, map_sub, hcy]
    rw [heq]
    exact Submodule.sub_starProjection_mem_orthogonal (G.flowToL2 p₀)
  refine ⟨pStar, hpStar_flow, ?_⟩
  apply le_antisymm
  · have hne : (G.flowEnergy '' { p : E → ℝ | G.IsUnitFlow p }).Nonempty :=
      ⟨G.flowEnergy pStar, pStar, hpStar_flow, rfl⟩
    apply le_csInf hne
    rintro r ⟨p, hp, rfl⟩
    have hp' := (G.isUnitFlow_iff p).mp hp
    have hdiff_circ : p - pStar ∈ circMod := by
      change G.IsCirculation (p - pStar)
      rw [G.isCirculation_iff]
      refine ⟨fun e he ↦ by simp [hp'.1 e he, hpStar_flow'.1 e he], fun u ↦ ?_, fun v ↦ ?_⟩
      · have hterm : ∀ e : E, (if G.src e = u then (p - pStar) e else 0) =
            (if G.src e = u then p e else 0) - (if G.src e = u then pStar e else 0) := by
          intro e; split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, hp'.2.1 u, hpStar_flow'.2.1 u, sub_self]
      · have hterm : ∀ e : E, (if G.dst e = v then (p - pStar) e else 0) =
            (if G.dst e = v then p e else 0) - (if G.dst e = v then pStar e else 0) := by
          intro e; split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, hp'.2.2 v, hpStar_flow'.2.2 v, sub_self]
    have hmemK : G.flowToL2 (p - pStar) ∈ K := Submodule.mem_map_of_mem hdiff_circ
    have horth : ⟪G.flowToL2 pStar, G.flowToL2 (p - pStar)⟫_ℝ = 0 := by
      rw [Submodule.mem_orthogonal] at hpStar_orth
      exact (inner_eq_zero_symm).mp (hpStar_orth _ hmemK)
    have hsum : G.flowToL2 p = G.flowToL2 pStar + G.flowToL2 (p - pStar) := by
      rw [← map_add, add_sub_cancel]
    have hpyth : ‖G.flowToL2 p‖ ^ 2 = ‖G.flowToL2 pStar‖ ^ 2 + ‖G.flowToL2 (p - pStar)‖ ^ 2 := by
      rw [hsum]
      simpa only [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [← G.norm_sq_flowToL2 pStar, ← G.norm_sq_flowToL2 p]
    nlinarith [sq_nonneg ‖G.flowToL2 (p - pStar)‖]
  · exact G.effectiveResistance_le_flowEnergy hpStar_flow

theorem effectiveResistance_nonneg (G : WeightedBipartiteGraph A B E)
    (hflow : ∃ p : E → ℝ, G.IsUnitFlow p) : 0 ≤ G.effectiveResistance := by
  rcases G.exists_min_unitFlow hflow with ⟨p, _, hp⟩
  rw [← hp]
  exact G.flowEnergy_nonneg p

theorem isUnitFlow_scaleEdges_iff (G : WeightedBipartiteGraph A B E) {α : ℝ} (hα : 0 < α)
    (p : E → ℝ) : (G.scaleEdges α hα.le).IsUnitFlow p ↔ G.IsUnitFlow p := by
  classical
  rw [isUnitFlow_iff, isUnitFlow_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e he ↦ h1 e (by simp [scaleEdges, he]), h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e he ↦ h1 e ?_, h2, h3⟩
    rcases mul_eq_zero.mp he with hα0 | hw0
    · exact absurd hα0 hα.ne'
    · exact hw0

theorem effectiveResistance_scaleEdges (G : WeightedBipartiteGraph A B E) {α : ℝ} (hα : 0 < α)
    (hflow : ∃ p : E → ℝ, G.IsUnitFlow p) :
    (G.scaleEdges α hα.le).effectiveResistance = α⁻¹ * G.effectiveResistance := by
  have hflow' : ∃ p : E → ℝ, (G.scaleEdges α hα.le).IsUnitFlow p := by
    rcases hflow with ⟨p, hp⟩
    exact ⟨p, (G.isUnitFlow_scaleEdges_iff hα p).mpr hp⟩
  have hE : ∀ p : E → ℝ, (G.scaleEdges α hα.le).flowEnergy p = α⁻¹ * G.flowEnergy p := by
    intro p
    unfold flowEnergy scaleEdges
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rcases G.exists_min_unitFlow hflow with ⟨p, hp, hpeq⟩
  rcases (G.scaleEdges α hα.le).exists_min_unitFlow hflow' with ⟨q, hq, hqeq⟩
  apply le_antisymm
  · calc
      (G.scaleEdges α hα.le).effectiveResistance
          ≤ (G.scaleEdges α hα.le).flowEnergy p :=
            (G.scaleEdges α hα.le).effectiveResistance_le_flowEnergy
              ((G.isUnitFlow_scaleEdges_iff hα p).mpr hp)
      _ = α⁻¹ * G.flowEnergy p := hE p
      _ = α⁻¹ * G.effectiveResistance := by rw [hpeq]
  · rw [← hqeq, hE q]
    have hq' : G.IsUnitFlow q := (G.isUnitFlow_scaleEdges_iff hα q).mp hq
    exact mul_le_mul_of_nonneg_left (G.effectiveResistance_le_flowEnergy hq')
      (inv_nonneg.mpr hα.le)

/-- For any unit flow `p` from `s` to `t`, one step `U = R_B R_A` of the electric quantum walk
(with unit dangling weights) transduces `|s⟩` into `|t⟩` with catalyst `(v₀ - v₁) / 2` of squared
norm at most `(totalWeight G + flowEnergy G p) / 2`. -/
theorem electricWalk_isTransduction_of_unitFlow
    (G : WeightedBipartiteGraph A B E)
    (hwS : G.weightSource = 1) (hwT : G.weightTarget = 1)
    {p : E → ℝ} (hp : G.IsUnitFlow p) :
    ∃ v : EuclideanSpace ℂ E,
      IsTransduction G.walkStep ketS ketT v ∧
      ‖v‖ ^ 2 ≤ (G.totalWeight + G.flowEnergy p) / 2 := by
  classical
  have hp' := (G.isUnitFlow_iff p).mp hp
  let v₀ : EuclideanSpace ℂ E := WithLp.toLp 2 fun e ↦ ((Real.sqrt (G.weight e) : ℝ) : ℂ)
  let v₁ : EuclideanSpace ℂ E := WithLp.toLp 2 fun e ↦ ((p e / Real.sqrt (G.weight e) : ℝ) : ℂ)
  let suppA : Finset A := insert G.source (Finset.univ.image G.src)
  let suppB : Finset B := insert G.target (Finset.univ.image G.dst)
  have hv₀_sumA : WithLp.toLp 2 (ketS, v₀) = ∑ u ∈ suppA, G.starA u := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change ketS = WithLp.fst (∑ u ∈ suppA, G.starA u)
      have hfst : WithLp.fst (∑ u ∈ suppA, G.starA u) = ∑ u ∈ suppA, WithLp.fst (G.starA u) :=
        map_sum (WithLp.fstL 2 ℂ PublicSpace (EuclideanSpace ℂ E)) G.starA suppA
      rw [hfst]
      have hmemS : G.source ∈ suppA := Finset.mem_insert_self _ _
      simp [G.starA_fst, hwS, hmemS]
    · apply WithLp.ofLp_injective 2
      ext e
      have hsnd : WithLp.snd (∑ u ∈ suppA, G.starA u) = ∑ u ∈ suppA, WithLp.snd (G.starA u) :=
        map_sum (WithLp.sndL 2 ℂ PublicSpace (EuclideanSpace ℂ E)) G.starA suppA
      change ((Real.sqrt (G.weight e) : ℝ) : ℂ) =
        (WithLp.ofLp (WithLp.snd (∑ u ∈ suppA, G.starA u))) e
      rw [hsnd, WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ u : A, (WithLp.ofLp (WithLp.snd (G.starA u))) e =
          if u = G.src e then ((Real.sqrt (G.weight e) : ℝ) : ℂ) else 0 := by
        intro u
        rw [G.starA_snd_apply]
        by_cases h : G.src e = u
        · subst h; simp
        · simp [h, Ne.symm h]
      have hmemE : G.src e ∈ suppA :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem G.src (Finset.mem_univ e))
      simp [hterm, hmemE]
  have hv₀_sumB : WithLp.toLp 2 (ketT, v₀) = ∑ v ∈ suppB, G.starB v := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change ketT = WithLp.fst (∑ v ∈ suppB, G.starB v)
      have hfst : WithLp.fst (∑ v ∈ suppB, G.starB v) = ∑ v ∈ suppB, WithLp.fst (G.starB v) :=
        map_sum (WithLp.fstL 2 ℂ PublicSpace (EuclideanSpace ℂ E)) G.starB suppB
      rw [hfst]
      have hmemT : G.target ∈ suppB := Finset.mem_insert_self _ _
      simp [G.starB_fst, hwT, hmemT]
    · apply WithLp.ofLp_injective 2
      ext e
      have hsnd : WithLp.snd (∑ v ∈ suppB, G.starB v) = ∑ v ∈ suppB, WithLp.snd (G.starB v) :=
        map_sum (WithLp.sndL 2 ℂ PublicSpace (EuclideanSpace ℂ E)) G.starB suppB
      change ((Real.sqrt (G.weight e) : ℝ) : ℂ) =
        (WithLp.ofLp (WithLp.snd (∑ v ∈ suppB, G.starB v))) e
      rw [hsnd, WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ v : B, (WithLp.ofLp (WithLp.snd (G.starB v))) e =
          if v = G.dst e then ((Real.sqrt (G.weight e) : ℝ) : ℂ) else 0 := by
        intro v
        rw [G.starB_snd_apply]
        by_cases h : G.dst e = v
        · subst h; simp
        · simp [h, Ne.symm h]
      have hmemE : G.dst e ∈ suppB :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem G.dst (Finset.mem_univ e))
      simp [hterm, hmemE]
  have hv₀_spanA : WithLp.toLp 2 (ketS, v₀) ∈ G.spanA := by
    rw [hv₀_sumA]
    exact Submodule.sum_mem _ fun u _ ↦ G.starA_mem_spanA u
  have hv₀_spanB : WithLp.toLp 2 (ketT, v₀) ∈ G.spanB := by
    rw [hv₀_sumB]
    exact Submodule.sum_mem _ fun v _ ↦ G.starB_mem_spanB v
  have hmul_cancel : ∀ e : E, Real.sqrt (G.weight e) * (p e / Real.sqrt (G.weight e)) = p e := by
    intro e
    by_cases hw : G.weight e = 0
    · simp [hw, hp'.1 e hw]
    · have hpos : 0 < Real.sqrt (G.weight e) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (G.weight_nonneg e) (Ne.symm hw))
      exact mul_div_cancel₀ (p e) hpos.ne'
  have hv₁_orthA : WithLp.toLp 2 (-ketS - ketT, v₁) ∈ G.spanAᗮ := by
    rw [G.mem_spanA_orthogonal_iff]
    intro u
    rw [G.inner_starA]
    have hfst :
        (WithLp.ofLp (WithLp.fst (WithLp.toLp 2 (-ketS - ketT, v₁)))) .source = (-1 : ℂ) := by
      change (WithLp.ofLp (-ketS - ketT)) .source = -1
      simp [ketS_apply, ketT_apply]
    have hsum : ∑ e : E, (if G.src e = u then
          ((Real.sqrt (G.weight e) : ℝ) : ℂ) *
            (WithLp.ofLp (WithLp.snd (WithLp.toLp 2 (-ketS - ketT, v₁)))) e
        else 0) = ((if u = G.source then (1 : ℝ) else 0) : ℂ) := by
      have hterm : ∀ e : E, (if G.src e = u then
            ((Real.sqrt (G.weight e) : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd (WithLp.toLp 2 (-ketS - ketT, v₁)))) e
          else 0) = ((if G.src e = u then p e else 0 : ℝ) : ℂ) := by
        intro e
        by_cases h : G.src e = u
        · simp only [h, ↓reduceIte]
          change ((Real.sqrt (G.weight e) : ℝ) : ℂ) * ((p e / Real.sqrt (G.weight e) : ℝ) : ℂ) =
            (p e : ℂ)
          exact_mod_cast hmul_cancel e
        · simp [h]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, hp'.2.1 u]
      split_ifs <;> simp
    rw [hfst, hsum, hwS, Real.sqrt_one]
    by_cases h : u = G.source <;> simp [h]
  have hv₁_orthB : WithLp.toLp 2 (-ketS - ketT, v₁) ∈ G.spanBᗮ := by
    rw [G.mem_spanB_orthogonal_iff]
    intro v
    rw [G.inner_starB]
    have hfst :
        (WithLp.ofLp (WithLp.fst (WithLp.toLp 2 (-ketS - ketT, v₁)))) .target = (-1 : ℂ) := by
      change (WithLp.ofLp (-ketS - ketT)) .target = -1
      simp [ketS_apply, ketT_apply]
    have hsum : ∑ e : E, (if G.dst e = v then
          ((Real.sqrt (G.weight e) : ℝ) : ℂ) *
            (WithLp.ofLp (WithLp.snd (WithLp.toLp 2 (-ketS - ketT, v₁)))) e
        else 0) = ((if v = G.target then (1 : ℝ) else 0) : ℂ) := by
      have hterm : ∀ e : E, (if G.dst e = v then
            ((Real.sqrt (G.weight e) : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd (WithLp.toLp 2 (-ketS - ketT, v₁)))) e
          else 0) = ((if G.dst e = v then p e else 0 : ℝ) : ℂ) := by
        intro e
        by_cases h : G.dst e = v
        · simp only [h, ↓reduceIte]
          change ((Real.sqrt (G.weight e) : ℝ) : ℂ) * ((p e / Real.sqrt (G.weight e) : ℝ) : ℂ) =
            (p e : ℂ)
          exact_mod_cast hmul_cancel e
        · simp [h]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, hp'.2.2 v]
      split_ifs <;> simp
    rw [hfst, hsum, hwT, Real.sqrt_one]
    by_cases h : v = G.target <;> simp [h]
  -- Step 1: Equation (eqn:walkTech1): U(|s⟩ + |v₀⟩ - |t⟩) = -|s⟩ + |v₀⟩ + |t⟩
  have heq1 : G.walkStep (WithLp.toLp 2 (ketS - ketT, v₀)) =
      WithLp.toLp 2 (-ketS + ketT, v₀) := by
    have hsplitA : WithLp.toLp 2 (ketS - ketT, v₀) =
        WithLp.toLp 2 (ketS, v₀) - WithLp.toLp 2 (ketT, (0 : EuclideanSpace ℂ E)) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by simp)
    have hRA : G.reflectA (WithLp.toLp 2 (ketS - ketT, v₀)) =
        -(WithLp.toLp 2 (ketS, (0 : EuclideanSpace ℂ E))) - WithLp.toLp 2 (ketT, v₀) := by
      rw [hsplitA, map_sub, G.reflectA_of_mem_spanA hv₀_spanA,
        G.reflectA_of_mem_orthogonal G.ketT_mem_spanA_orthogonal]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change -ketS - ketT = -ketS - ketT; rfl
      · change -v₀ - 0 = -0 - v₀; abel
    rw [walkStep_apply, hRA, map_sub, map_neg,
      G.reflectB_of_mem_orthogonal G.ketS_mem_spanB_orthogonal,
      G.reflectB_of_mem_spanB hv₀_spanB]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change -ketS - -ketT = -ketS + ketT; abel
    · change -(0 : EuclideanSpace ℂ E) - -v₀ = v₀; abel
  -- Step 2: Equation (eqn:walkTech2): U(-|s⟩ + |v₁⟩ - |t⟩) = -|s⟩ + |v₁⟩ - |t⟩
  have heq2 : G.walkStep (WithLp.toLp 2 (-ketS - ketT, v₁)) =
      WithLp.toLp 2 (-ketS - ketT, v₁) := by
    rw [walkStep_apply, G.reflectA_of_mem_orthogonal hv₁_orthA,
      G.reflectB_of_mem_orthogonal hv₁_orthB]
  -- Step 3: Subtract (eqn:walkTech2) from (eqn:walkTech1) and divide by 2
  refine ⟨(2⁻¹ : ℂ) • (v₀ - v₁), ?_, ?_⟩
  · rw [isTransduction_iff]
    have hL : WithLp.toLp 2 (ketS, (2⁻¹ : ℂ) • (v₀ - v₁)) =
        (2⁻¹ : ℂ) • (WithLp.toLp 2 (ketS - ketT, v₀) - WithLp.toLp 2 (-ketS - ketT, v₁)) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ rfl
      change ketS = (2⁻¹ : ℂ) • ((ketS - ketT) - (-ketS - ketT))
      have hdiff : (ketS - ketT) - (-ketS - ketT) = (2 : ℂ) • ketS := by
        rw [two_smul]
        abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hR : (2⁻¹ : ℂ) • (WithLp.toLp 2 (-ketS + ketT, v₀) - WithLp.toLp 2 (-ketS - ketT, v₁)) =
        WithLp.toLp 2 (ketT, (2⁻¹ : ℂ) • (v₀ - v₁)) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ rfl
      change (2⁻¹ : ℂ) • ((-ketS + ketT) - (-ketS - ketT)) = ketT
      have hdiff : (-ketS + ketT) - (-ketS - ketT) = (2 : ℂ) • ketT := by
        rw [two_smul]
        abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [hL, map_smul, map_sub, heq1, heq2, hR]
  · have hv₀_sq : ‖v₀‖ ^ 2 = G.totalWeight := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change ‖((Real.sqrt (G.weight e) : ℝ) : ℂ)‖ ^ 2 = G.weight e
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (G.weight_nonneg e)]
    have hv₁_sq : ‖v₁‖ ^ 2 = G.flowEnergy p := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change ‖((p e / Real.sqrt (G.weight e) : ℝ) : ℂ)‖ ^ 2 = p e ^ 2 / G.weight e
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (G.weight_nonneg e)]
    have hpara : ‖v₀ - v₁‖ ^ 2 ≤ 2 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) := by
      have h := parallelogram_law_with_norm (𝕜 := ℂ) v₀ v₁
      have hsq : ‖v₀ + v₁‖ ^ 2 + ‖v₀ - v₁‖ ^ 2 = 2 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) := by
        nlinarith [h]
      nlinarith [sq_nonneg ‖v₀ + v₁‖]
    have hhalf : ‖(2⁻¹ : ℂ) • (v₀ - v₁)‖ ^ 2 = ‖v₀ - v₁‖ ^ 2 / 4 := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      ring
    rw [hhalf, ← hv₀_sq, ← hv₁_sq]
    linarith

/-- **Theorem 5** (`thm:walkTechnical`, `main.tex:598-601`):
One step `U = R_B R_A` of the electric quantum walk (with unit dangling weights and a unit flow
from `s` to `t`) transduces `|s⟩` into `|t⟩` with transduction complexity at most
`(W + R_{s,t}) / 2`. -/
theorem electricWalk_transduces
    (G : WeightedBipartiteGraph A B E)
    (hwS : G.weightSource = 1) (hwT : G.weightTarget = 1)
    (hflow : ∃ p : E → ℝ, G.IsUnitFlow p) :
    Transduces G.walkStep ketS ketT ∧
      transductionComplexity G.walkStep ketS ≤ (G.totalWeight + G.effectiveResistance) / 2 := by
  rcases G.exists_min_unitFlow hflow with ⟨p, hp, hpeq⟩
  rcases G.electricWalk_isTransduction_of_unitFlow hwS hwT hp with ⟨v, hv_trans, hv_norm⟩
  refine ⟨(transduces_iff_exists _ _ _).mpr ⟨v, hv_trans⟩, ?_⟩
  calc
    transductionComplexity G.walkStep ketS ≤ ‖v‖ ^ 2 :=
      transductionComplexity_le_of_isTransduction hv_trans
    _ ≤ (G.totalWeight + G.flowEnergy p) / 2 := hv_norm
    _ = (G.totalWeight + G.effectiveResistance) / 2 := by rw [hpeq]

/-- Re-weighting corollary (`main.tex:603-607`): given upper bounds `W > 0` on total weight and
`R > 0` on effective resistance, scaling original edge weights by `α = √(R / W)` gives a quantum
walk step `U_α` transducing `|s⟩` into `|t⟩` with transduction complexity at most `√(R * W)`. -/
theorem electricWalk_reweighted_transduction
    (G : WeightedBipartiteGraph A B E)
    (hwS : G.weightSource = 1) (hwT : G.weightTarget = 1)
    (hflow : ∃ p : E → ℝ, G.IsUnitFlow p)
    {W R : ℝ} (hWpos : 0 < W) (hRpos : 0 < R)
    (hW : G.totalWeight ≤ W) (hR : G.effectiveResistance ≤ R) :
    let α : ℝ := Real.sqrt (R / W)
    let G' := G.scaleEdges α (Real.sqrt_nonneg _)
    Transduces G'.walkStep ketS ketT ∧
      transductionComplexity G'.walkStep ketS ≤ Real.sqrt (R * W) := by
  intro α G'
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hRpos hWpos)
  have hflow' : ∃ p : E → ℝ, G'.IsUnitFlow p := by
    rcases hflow with ⟨p, hp⟩
    exact ⟨p, (G.isUnitFlow_scaleEdges_iff hα p).mpr hp⟩
  rcases G'.electricWalk_transduces hwS hwT hflow' with ⟨htrans, hcomp⟩
  refine ⟨htrans, hcomp.trans ?_⟩
  rw [G.totalWeight_scaleEdges α hα.le, G.effectiveResistance_scaleEdges hα hflow]
  have h1 : α * G.totalWeight ≤ α * W := mul_le_mul_of_nonneg_left hW hα.le
  have h2 : α⁻¹ * G.effectiveResistance ≤ α⁻¹ * R :=
    mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hα.le)
  have hαW : α * W = Real.sqrt (R * W) := by
    rw [show α = Real.sqrt R / Real.sqrt W from Real.sqrt_div hRpos.le W, Real.sqrt_mul hRpos.le]
    field_simp [(Real.sqrt_pos.mpr hWpos).ne']
    exact (Real.sq_sqrt hWpos.le).symm
  have hαR : α⁻¹ * R = Real.sqrt (R * W) := by
    rw [show α = Real.sqrt R / Real.sqrt W from Real.sqrt_div hRpos.le W, inv_div,
      Real.sqrt_mul hRpos.le]
    field_simp [(Real.sqrt_pos.mpr hRpos).ne']
    exact (Real.sq_sqrt hRpos.le).symm
  linarith

end ResistanceAndSearch

end WeightedBipartiteGraph

end Papers.arxiv_2404_19476

end
