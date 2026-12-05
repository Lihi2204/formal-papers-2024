module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2401_10847.Antichain
public import Papers.arxiv_2401_10847.Intervals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Upper Bounds, Level-Set Intervals, and Eventually Constant Families

This module formalizes the isolated-vertex padding construction $H_k$, the isomorphism-class
representatives $\mathcal{G}_m$ of $m$-edge graphs without isolated vertices, the upper-bound
sequence $a_m = 2 \sum_{\ell=0}^m |\mathcal{G}_\ell|$, the interval-union bound for saturation
level sets $\{n \in \mathbb{N} \mid \mathrm{sat}(n, \mathcal{F}) = m\}$, the deduction that any
sequence with finite-interval-union level sets either tends to infinity or is eventually constant,
and the finite-family construction realizing every eventually constant saturation value $m \ge 0$,
all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_10847.padGraph`: isolated-vertex padding of a graph on `Fin k` to `Fin n`
  for `k ≤ n`.
- `Papers.arxiv_2401_10847.isoClassReps`: finite set of pairwise non-isomorphic representatives
  of `m`-edge simple graphs with no isolated vertices.
- `Papers.arxiv_2401_10847.upperIntervalBound`: the upper-bound sequence
  $a_m = 2 \sum_{\ell=0}^m |\mathcal{G}_\ell|$, with `one_le_upperIntervalBound`,
  `upperIntervalBound_le_exp`, and `exists_isBigO_upperIntervalBound_le_exp`.
- `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_two_padGraph_saturated`: for any graph `H`
  and family `ℱ`, the set of `k : ℕ` for which `padGraph H (h + k) _` is `ℱ`-saturated is a union
  of at most `2` intervals.
- `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_familySat_eq`: for every family `ℱ` of
  nonempty graphs and every `m : ℕ`, `{n : ℕ | familySat n ℱ = m}` is a union of at most
  `upperIntervalBound m` intervals.
- `Papers.arxiv_2401_10847.tendsto_atTop_or_eventually_const_of_levelSet_intervals`: any
  sequence `u : ℕ → ℕ` whose level sets are finite unions of intervals either tends to infinity or
  is eventually constant.
- `Papers.arxiv_2401_10847.familySat_tendsto_atTop_or_eventually_const`: for every family `ℱ` of
  nonempty graphs, `familySat n ℱ` either tends to infinity or is eventually constant.
- `Papers.arxiv_2401_10847.exists_finite_family_eventually_const_familySat`: for every `m : ℕ`,
  there exists a finite nonempty family `ℱ` of nonempty graphs with `familySat n ℱ = m` for all
  sufficiently large `n`.

## Source correspondence

- `main.tex`, lines 106–115, 123–125, 133–135, 362–403, and
  496–543 (`\label{arbfam}`, Parts 1 and 3, and Remark on lines 133–135, `arXiv:2401.10847`):
  `Papers.arxiv_2401_10847.padGraph`, `Papers.arxiv_2401_10847.isoClassReps`,
  `Papers.arxiv_2401_10847.upperIntervalBound`,
  `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_two_padGraph_saturated`,
  `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_familySat_eq`,
  `Papers.arxiv_2401_10847.tendsto_atTop_or_eventually_const_of_levelSet_intervals`,
  `Papers.arxiv_2401_10847.familySat_tendsto_atTop_or_eventually_const`, and
  `Papers.arxiv_2401_10847.exists_finite_family_eventually_const_familySat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10847

open SimpleGraph Filter Asymptotics
open scoped Finset

/-! ### Graph operations, isolated-vertex padding, and embedding helpers -/

section GraphHelpers

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = #G.edgeFinset := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_le_of_isContained {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G ⊑ H) :
    G.edgeSet.ncard ≤ H.edgeSet.ncard := by
  rcases SimpleGraph.isContained_iff_exists_le_comap.mp h with ⟨f, hf⟩
  rw [← SimpleGraph.map_le_iff_le_comap] at hf
  calc
    G.edgeSet.ncard = (G.map f).edgeSet.ncard := by
      rw [G.edgeSet_map f, Set.ncard_image_of_injective _ f.sym2Map.injective]
    _ ≤ H.edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr hf) H.edgeSet.toFinite

private lemma ncard_edgeSet_sup_edge {V : Type*} [Finite V] (G : SimpleGraph V)
    {u v : V} (hne : u ≠ v) (hadj : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.edge u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  classical
  have hmem : s(u, v) ∉ G.edgeSet := fun h ↦ hadj ((SimpleGraph.mem_edgeSet (G := G)).mp h)
  have hEq : (G ⊔ SimpleGraph.edge u v).edgeSet = insert s(u, v) G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.mem_edgeSet,
        SimpleGraph.edge_adj, Set.mem_insert_iff, Sym2.eq_iff]
      refine ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl h'.1), fun h ↦ h.elim (fun hp ↦ Or.inr
        ⟨hp, by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]⟩) Or.inl⟩
  rw [hEq, Set.ncard_insert_of_notMem hmem G.edgeSet.toFinite]

private lemma ncard_edgeSet_pos_iff_ne_bot {V : Type*} [Finite V] {G : SimpleGraph V} :
    0 < G.edgeSet.ncard ↔ G ≠ ⊥ := by
  rw [Set.ncard_pos G.edgeSet.toFinite, Set.nonempty_iff_ne_empty, ne_eq,
    SimpleGraph.edgeSet_eq_empty]

private lemma degree_pos_iff_exists_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    0 < G.degree v ↔ ∃ w : V, G.Adj v w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
  simp [Finset.Nonempty]

private lemma card_le_two_mul_ncard_edgeSet_of_no_isolated {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hno : ∀ v : V, ∃ w : V, G.Adj v w) :
    Fintype.card V ≤ 2 * G.edgeSet.ncard := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, G.degree v :=
      Finset.sum_le_sum fun v _ ↦ (degree_pos_iff_exists_adj G v).mpr (hno v)

/-- Padding a simple graph `H` on `Fin k` with `n - k` isolated vertices on `Fin n` (when `k ≤ n`).
Vertices with index `< k` induce `H` and vertices with index `≥ k` are isolated. -/
def padGraph {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) (hkn : k ≤ n) :
    SimpleGraph (Fin n) :=
  H.map (Fin.castLEEmb hkn)

/-- Definitional unfolding of `padGraph`. -/
theorem padGraph_def {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) (hkn : k ≤ n) :
    padGraph H n hkn = H.map (Fin.castLEEmb hkn) := by
  rfl

/-- Adjacency characterization for `padGraph`. -/
@[simp, grind =]
theorem padGraph_adj {k n : ℕ} {H : SimpleGraph (Fin k)} {hkn : k ≤ n} {x y : Fin n} :
    (padGraph H n hkn).Adj x y ↔
      ∃ (hx : x.1 < k) (hy : y.1 < k), H.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  simp only [padGraph, SimpleGraph.map_adj, Fin.castLEEmb_apply]
  exact ⟨fun ⟨a, b, hab, h1, h2⟩ ↦ ⟨h1 ▸ a.isLt, h2 ▸ b.isLt, by simpa [← h1, ← h2] using hab⟩,
    fun ⟨hx, hy, hab⟩ ↦ ⟨⟨x.1, hx⟩, ⟨y.1, hy⟩, hab, rfl, rfl⟩⟩

/-- Adjacency on the embedded base vertices `Fin.castLE hkn u` and `Fin.castLE hkn v`. -/
theorem padGraph_adj_castLE {k n : ℕ} {H : SimpleGraph (Fin k)} {hkn : k ≤ n} {u v : Fin k} :
    (padGraph H n hkn).Adj (Fin.castLE hkn u) (Fin.castLE hkn v) ↔ H.Adj u v := by
  simp [padGraph_adj]

/-- Padding with isolated vertices preserves the number of edges. -/
@[simp]
theorem ncard_edgeSet_padGraph {k n : ℕ} (H : SimpleGraph (Fin k)) (hkn : k ≤ n) :
    (padGraph H n hkn).edgeSet.ncard = H.edgeSet.ncard := by
  rw [padGraph, SimpleGraph.edgeSet_map,
    Set.ncard_image_of_injective _ (Fin.castLEEmb hkn).sym2Map.injective]

/-- Every graph `H` on `Fin k` is contained in `padGraph H n hkn`. -/
theorem isContained_padGraph {k n : ℕ} (H : SimpleGraph (Fin k)) (hkn : k ≤ n) :
    H ⊑ padGraph H n hkn :=
  SimpleGraph.isContained_iff_exists_le_comap.mpr
    ⟨Fin.castLEEmb hkn, fun _ _ hab ↦ padGraph_adj_castLE.mpr hab⟩

/-- Monotonicity of `padGraph` under subgraph containment when increasing the vertex count. -/
theorem padGraph_isContained_padGraph {k n₁ n₂ : ℕ} (H : SimpleGraph (Fin k))
    (h1 : k ≤ n₁) (h2 : k ≤ n₂) (hle : n₁ ≤ n₂) :
    padGraph H n₁ h1 ⊑ padGraph H n₂ h2 :=
  SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨Fin.castLEEmb hle, fun _ _ hxy ↦
    let ⟨hx, hy, hab⟩ := padGraph_adj.mp hxy; padGraph_adj.mpr ⟨hx, hy, hab⟩⟩

/-- Padding preserves isomorphism of the base graphs. -/
private def padGraphIso {k₁ k₂ n : ℕ} {H₁ : SimpleGraph (Fin k₁)} {H₂ : SimpleGraph (Fin k₂)}
    (e : H₁ ≃g H₂) (h1 : k₁ ≤ n) (h2 : k₂ ≤ n) :
    padGraph H₁ n h1 ≃g padGraph H₂ n h2 := by
  have hk : k₁ = k₂ := by simpa using Fintype.card_congr e.toEquiv
  subst hk
  let φ : Fin n ≃ Fin n :=
    { toFun := fun x ↦ if hx : x.1 < k₁ then Fin.castLE h2 (e ⟨x.1, hx⟩) else x
      invFun := fun y ↦ if hy : y.1 < k₁ then Fin.castLE h1 (e.symm ⟨y.1, hy⟩) else y
      left_inv := fun x ↦ by by_cases hx : x.1 < k₁ <;> simp [hx]
      right_inv := fun y ↦ by by_cases hy : y.1 < k₁ <;> simp [hy] }
  refine ⟨φ, fun {u v} ↦ ?_⟩
  by_cases hu : u.1 < k₁ <;> by_cases hv : v.1 < k₁
  · simp only [φ, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, padGraph_adj_castLE, e.map_rel_iff]
    exact ⟨fun huv ↦ padGraph_adj.mpr ⟨hu, hv, huv⟩, fun huv ↦ (padGraph_adj.mp huv).2.2⟩
  · simp [φ, hu, hv, padGraph_adj]
  · simp [φ, hu, hv, padGraph_adj]
  · simp [φ, hu, hv, padGraph_adj]

/-- If `F` has no isolated vertices and `F ⊑ padGraph H n hkn`, then `F ⊑ H`. -/
theorem isContained_of_isContained_padGraph {j k n : ℕ}
    {F : SimpleGraph (Fin j)} {H : SimpleGraph (Fin k)} {hkn : k ≤ n}
    (hno : ∀ v : Fin j, ∃ w : Fin j, F.Adj v w) (hcont : F ⊑ padGraph H n hkn) :
    F ⊑ H := by
  rcases SimpleGraph.isContained_iff_exists_le_comap.mp hcont with ⟨f, hf⟩
  have hlt : ∀ v : Fin j, (f v).1 < k := fun v ↦ by
    obtain ⟨w, hvw⟩ := hno v
    exact (padGraph_adj.mp (hf hvw)).1
  let g : Fin j ↪ Fin k :=
    ⟨fun v ↦ ⟨(f v).1, hlt v⟩, fun _ _ h ↦ by
      have hval := congrArg Fin.val h
      exact f.injective (Fin.ext hval)⟩
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨g, fun _ _ huv ↦ ?_⟩
  exact (padGraph_adj.mp (hf huv)).2.2

/-- Extending an embedding `f : Fin m ↪ Fin n` (`m ≤ a ≤ n`) to an embedding `g : Fin a ↪ Fin n`
that agrees with `f` on `< m`. -/
private lemma exists_extend_emb {m a n : ℕ} (hma : m ≤ a) (han : a ≤ n) (f : Fin m ↪ Fin n) :
    ∃ g : Fin a ↪ Fin n, ∀ (x : Fin a) (hx : x.1 < m), g x = f ⟨x.1, hx⟩ := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  have hSc : #(Sᶜ : Finset (Fin n)) = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ f.injective,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨eSc⟩ : Nonempty (Fin (a - m) ↪ ↥(Sᶜ : Finset (Fin n))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe, hSc]; omega)
  let gFun : Fin a → Fin n := fun x ↦
    if hx : x.1 < m then f ⟨x.1, hx⟩ else (eSc ⟨x.1 - m, by omega⟩).1
  have hg_inj : Function.Injective gFun := fun x y hxy ↦ by
    dsimp only [gFun] at hxy
    split_ifs at hxy with hx hy hy
    · have hval := congrArg Fin.val (f.injective hxy)
      exact Fin.ext hval
    · exfalso
      have hmemS : f ⟨x.1, hx⟩ ∈ S := Finset.mem_image.mpr ⟨⟨x.1, hx⟩, Finset.mem_univ _, rfl⟩
      rw [hxy] at hmemS
      exact Finset.mem_compl.mp (eSc ⟨y.1 - m, by omega⟩).2 hmemS
    · exfalso
      have hmemS : f ⟨y.1, hy⟩ ∈ S := Finset.mem_image.mpr ⟨⟨y.1, hy⟩, Finset.mem_univ _, rfl⟩
      rw [← hxy] at hmemS
      exact Finset.mem_compl.mp (eSc ⟨x.1 - m, by omega⟩).2 hmemS
    · have hval : x.1 - m = y.1 - m := congrArg Fin.val (eSc.injective (Subtype.ext hxy))
      exact Fin.ext (by omega)
  exact ⟨⟨gFun, hg_inj⟩, fun x hx ↦ by simp [gFun, hx]⟩

/-- Any copy of `H` in a host graph `G` on `Fin n` extends to a copy of `padGraph H a hka`
whenever `a ≤ n`. -/
theorem padGraph_isContained_of_emb {k a n : ℕ} {H : SimpleGraph (Fin k)}
    {G : SimpleGraph (Fin n)} (hka : k ≤ a) (han : a ≤ n) {f : Fin k ↪ Fin n}
    (hf : ∀ u v : Fin k, H.Adj u v → G.Adj (f u) (f v)) :
    padGraph H a hka ⊑ G := by
  obtain ⟨g, hg⟩ := exists_extend_emb hka han f
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨g, fun x y hxy ↦ ?_⟩
  rcases padGraph_adj.mp hxy with ⟨hx, hy, hab⟩
  change G.Adj (g x) (g y)
  rw [hg x hx, hg y hy]
  exact hf _ _ hab

/-- Embedding `padGraph H a hka` plus an internal edge between two vertices of `H` when `G` has an
edge between `f u₀` and `f v₀`. -/
theorem padGraph_sup_edge_isContained_of_emb_in {k a n : ℕ} {H : SimpleGraph (Fin k)}
    {G : SimpleGraph (Fin n)} (hka : k ≤ a) (han : a ≤ n) {f : Fin k ↪ Fin n}
    (hf : ∀ u v : Fin k, H.Adj u v → G.Adj (f u) (f v))
    {u₀ v₀ : Fin k} (hadj : G.Adj (f u₀) (f v₀)) :
    padGraph H a hka ⊔
      SimpleGraph.edge (Fin.castLE hka u₀) (Fin.castLE hka v₀) ⊑ G := by
  obtain ⟨g, hg⟩ := exists_extend_emb hka han f
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨g, fun x y hxy ↦ ?_⟩
  rcases hxy with hG | hE
  · rcases padGraph_adj.mp hG with ⟨hx, hy, hab⟩
    change G.Adj (g x) (g y)
    rw [hg x hx, hg y hy]
    exact hf _ _ hab
  · rw [SimpleGraph.edge_adj] at hE
    change G.Adj (g x) (g y)
    rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg _ u₀.isLt, hg _ v₀.isLt]; exact hadj
    · rw [hg _ v₀.isLt, hg _ u₀.isLt]; exact hadj.symm

/-- Embedding `padGraph H a _` plus a cross edge from `u₀` in `H` to an external vertex when `G`
has an edge from `f u₀` to `y` outside the range of `f`. -/
theorem padGraph_sup_edge_isContained_of_emb_cross {k a n : ℕ} {H : SimpleGraph (Fin k)}
    {G : SimpleGraph (Fin n)} (hka : k + 1 ≤ a) (han : a ≤ n) {f : Fin k ↪ Fin n}
    (hf : ∀ u v : Fin k, H.Adj u v → G.Adj (f u) (f v))
    {u₀ : Fin k} {y : Fin n} (hy : ∀ w : Fin k, f w ≠ y) (hadj : G.Adj (f u₀) y) :
    padGraph H a (by omega) ⊔
      SimpleGraph.edge (Fin.castLE (by omega) u₀) ⟨k, by omega⟩ ⊑ G := by
  let f₁Fun : Fin (k + 1) → Fin n := fun x ↦ if hx : x.1 < k then f ⟨x.1, hx⟩ else y
  have hf₁_inj : Function.Injective f₁Fun := fun x z hxz ↦ by
    dsimp only [f₁Fun] at hxz
    split_ifs at hxz with hx hz hz
    · have hval := congrArg Fin.val (f.injective hxz)
      exact Fin.ext hval
    · exact (hy _ hxz).elim
    · exact (hy _ hxz.symm).elim
    · exact Fin.ext (by omega)
  obtain ⟨g, hg⟩ := exists_extend_emb hka han ⟨f₁Fun, hf₁_inj⟩
  have hg_lt : ∀ (x : Fin a) (hx : x.1 < k), g x = f ⟨x.1, hx⟩ := fun x hx ↦ by
    rw [hg x (by omega)]; simp [f₁Fun, hx]
  have hg_k : g ⟨k, by omega⟩ = y := by
    rw [hg ⟨k, by omega⟩ (show (⟨k, by omega⟩ : Fin a).1 < k + 1 by simp)]
    simp [f₁Fun]
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨g, fun x z hxz ↦ ?_⟩
  rcases hxz with hG | hE
  · rcases padGraph_adj.mp hG with ⟨hx, hz, hab⟩
    change G.Adj (g x) (g z)
    rw [hg_lt x hx, hg_lt z hz]
    exact hf _ _ hab
  · rw [SimpleGraph.edge_adj] at hE
    change G.Adj (g x) (g z)
    rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg_lt _ u₀.isLt, hg_k]; exact hadj
    · rw [hg_k, hg_lt _ u₀.isLt]; exact hadj.symm

/-- Embedding `padGraph H a _` plus an isolated edge outside `H` when `G` has an edge between two
vertices `x₀, y₀` outside the range of `f`. -/
theorem padGraph_sup_edge_isContained_of_emb_out {k a n : ℕ} {H : SimpleGraph (Fin k)}
    {G : SimpleGraph (Fin n)} (hka : k + 2 ≤ a) (han : a ≤ n) {f : Fin k ↪ Fin n}
    (hf : ∀ u v : Fin k, H.Adj u v → G.Adj (f u) (f v))
    {x₀ y₀ : Fin n} (hx₀ : ∀ w : Fin k, f w ≠ x₀) (hy₀ : ∀ w : Fin k, f w ≠ y₀)
    (hadj : G.Adj x₀ y₀) :
    padGraph H a (by omega) ⊔
      SimpleGraph.edge ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⊑ G := by
  have hne : x₀ ≠ y₀ := hadj.ne
  let f₂Fun : Fin (k + 2) → Fin n := fun z ↦
    if hz : z.1 < k then f ⟨z.1, hz⟩ else if z.1 = k then x₀ else y₀
  have hf₂_inj : Function.Injective f₂Fun := fun z₁ z₂ hzz ↦ by
    dsimp only [f₂Fun] at hzz
    split_ifs at hzz with h1 h2 h2a h1a h2b h2c
    · have hval := congrArg Fin.val (f.injective hzz)
      exact Fin.ext hval
    · exact (hx₀ _ hzz).elim
    · exact (hy₀ _ hzz).elim
    · exact (hx₀ _ hzz.symm).elim
    · exact Fin.ext (by omega)
    · exact (hne hzz).elim
    · exact (hy₀ _ hzz.symm).elim
    · exact (hne hzz.symm).elim
    · exact Fin.ext (by omega)
  obtain ⟨g, hg⟩ := exists_extend_emb hka han ⟨f₂Fun, hf₂_inj⟩
  have hg_lt : ∀ (z : Fin a) (hz : z.1 < k), g z = f ⟨z.1, hz⟩ := fun z hz ↦ by
    rw [hg z (by omega)]; simp [f₂Fun, hz]
  have hg_k : g ⟨k, by omega⟩ = x₀ := by
    rw [hg ⟨k, by omega⟩ (show (⟨k, by omega⟩ : Fin a).1 < k + 2 by simp)]
    simp [f₂Fun]
  have hg_k1 : g ⟨k + 1, by omega⟩ = y₀ := by
    rw [hg ⟨k + 1, by omega⟩ (show (⟨k + 1, by omega⟩ : Fin a).1 < k + 2 by simp)]
    simp [f₂Fun]
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨g, fun z₁ z₂ hzz ↦ ?_⟩
  rcases hzz with hG | hE
  · rcases padGraph_adj.mp hG with ⟨hz₁, hz₂, hab⟩
    change G.Adj (g z₁) (g z₂)
    rw [hg_lt z₁ hz₁, hg_lt z₂ hz₂]
    exact hf _ _ hab
  · rw [SimpleGraph.edge_adj] at hE
    change G.Adj (g z₁) (g z₂)
    rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg_k, hg_k1]; exact hadj
    · rw [hg_k1, hg_k]; exact hadj.symm

/-- Every graph `G` on `Fin n` is isomorphic to `padGraph H n hkn` for a graph `H` on `Fin k`
(`k ≤ n`) with `H.edgeSet.ncard = G.edgeSet.ncard` and no isolated vertices. -/
private lemma exists_no_isolated_padGraph_iso {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (k : ℕ) (hkn : k ≤ n) (H : SimpleGraph (Fin k)),
      (∀ v : Fin k, ∃ w : Fin k, H.Adj v w) ∧
      H.edgeSet.ncard = G.edgeSet.ncard ∧
      Nonempty (G ≃g padGraph H n hkn) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ 0 < G.degree v
  let k : ℕ := #S
  have hkn : k ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let eS : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eSc : Fin (n - k) ≃ ↥(Sᶜ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])).symm
  let eFin : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    (finCongr (Nat.add_sub_of_le hkn).symm).trans finSumFinEquiv.symm
  let ePart : Fin n ≃ ↥S ⊕ ↥(Sᶜ : Finset (Fin n)) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      (Equiv.sumCongr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
        (Equiv.subtypeEquivRight fun _ ↦ by simp))
  let φ : Fin n ≃ Fin n := ePart.trans ((Equiv.sumCongr eS.symm eSc.symm).trans eFin.symm)
  let H : SimpleGraph (Fin k) :=
    G.comap (Function.Embedding.trans eS.toEmbedding (Function.Embedding.subtype _))
  have hφ_mem : ∀ v : Fin n, (φ v).1 < k ↔ v ∈ S := fun v ↦ by
    dsimp only [φ, Equiv.trans_apply, ePart, eFin]
    by_cases hv : v ∈ S <;> simp [hv, Equiv.sumCompl_symm_apply_of_pos,
      Equiv.sumCompl_symm_apply_of_neg, finSumFinEquiv]
  have hφ_inS : ∀ u : Fin k, φ (eS u).1 = Fin.castLE hkn u := fun u ↦ by
    ext; dsimp only [φ, Equiv.trans_apply, ePart, eFin]
    simp only [Equiv.symm_trans, Equiv.symm_symm, finCongr_symm, SetLike.coe_mem,
      Equiv.sumCompl_symm_apply_of_pos, Subtype.coe_eta, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd, Fin.val_castLE]
    change (eS.symm ⟨(eS u).1, (eS u).2⟩).1 = u.1
    simp
  have hφ_of_mem : ∀ {v : Fin n} (hv : v ∈ S), φ v = Fin.castLE hkn (eS.symm ⟨v, hv⟩) := by
    intro v hv
    simpa using hφ_inS (eS.symm ⟨v, hv⟩)
  have hiso : G ≃g padGraph H n hkn := by
    refine ⟨φ, fun {u v} ↦ ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩⟩
    · rcases padGraph_adj.mp huv with ⟨hu, hv, hadj⟩
      have huS : u ∈ S := (hφ_mem u).mp hu
      have hvS : v ∈ S := (hφ_mem v).mp hv
      have hu_fin : (⟨(φ u).1, hu⟩ : Fin k) = eS.symm ⟨u, huS⟩ := by ext; simp [hφ_of_mem huS]
      have hv_fin : (⟨(φ v).1, hv⟩ : Fin k) = eS.symm ⟨v, hvS⟩ := by ext; simp [hφ_of_mem hvS]
      rw [hu_fin, hv_fin] at hadj
      simpa [H] using hadj
    · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (degree_pos_iff_exists_adj G u).mpr ⟨v, huv⟩⟩
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (degree_pos_iff_exists_adj G v).mpr ⟨u, huv.symm⟩⟩
      rw [hφ_of_mem huS, hφ_of_mem hvS, padGraph_adj_castLE]
      simpa [H] using huv
  have hno : ∀ u : Fin k, ∃ w : Fin k, H.Adj u w := fun u ↦ by
    obtain ⟨y, hadj⟩ := (degree_pos_iff_exists_adj G (eS u).1).mp (Finset.mem_filter.mp (eS u).2).2
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (degree_pos_iff_exists_adj G y).mpr ⟨(eS u).1, hadj.symm⟩⟩
    exact ⟨eS.symm ⟨y, hyS⟩, by simpa [H] using hadj⟩
  have hedges : H.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← ncard_edgeSet_padGraph H hkn]
    exact (Set.ncard_congr' hiso.mapEdgeSet).symm
  exact ⟨k, hkn, H, hno, hedges, ⟨hiso⟩⟩

/-- An isomorphism between two padded graphs whose base graphs have no isolated vertices restricts
to an isomorphism of the base graphs. -/
private lemma iso_of_padGraph_iso {k₁ k₂ n : ℕ}
    {H₁ : SimpleGraph (Fin k₁)} {H₂ : SimpleGraph (Fin k₂)}
    {h1 : k₁ ≤ n} {h2 : k₂ ≤ n}
    (hno₁ : ∀ v : Fin k₁, ∃ w : Fin k₁, H₁.Adj v w)
    (hno₂ : ∀ v : Fin k₂, ∃ w : Fin k₂, H₂.Adj v w)
    (e : padGraph H₁ n h1 ≃g padGraph H₂ n h2) :
    Nonempty (H₁ ≃g H₂) := by
  have hfwd : ∀ u : Fin k₁, (e (Fin.castLE h1 u)).1 < k₂ := fun u ↦ by
    obtain ⟨w, huw⟩ := hno₁ u
    exact (padGraph_adj.mp (e.map_rel_iff.mpr (padGraph_adj_castLE.mpr huw))).1
  have hbwd : ∀ v : Fin k₂, (e.symm (Fin.castLE h2 v)).1 < k₁ := fun v ↦ by
    obtain ⟨w, hvw⟩ := hno₂ v
    exact (padGraph_adj.mp (e.symm.map_rel_iff.mpr (padGraph_adj_castLE.mpr hvw))).1
  refine ⟨⟨⟨fun u ↦ ⟨(e (Fin.castLE h1 u)).1, hfwd u⟩,
    fun v ↦ ⟨(e.symm (Fin.castLE h2 v)).1, hbwd v⟩, ?_, ?_⟩, ?_⟩⟩
  · intro u; ext
    have h1eq : Fin.castLE h2 ⟨(e (Fin.castLE h1 u)).1, hfwd u⟩ = e (Fin.castLE h1 u) :=
      Fin.ext rfl
    simp [h1eq]
  · intro v; ext
    have h2eq : Fin.castLE h1 ⟨(e.symm (Fin.castLE h2 v)).1, hbwd v⟩ = e.symm (Fin.castLE h2 v) :=
      Fin.ext rfl
    simp [h2eq]
  · intro u v
    change H₂.Adj ⟨(e (Fin.castLE h1 u)).1, hfwd u⟩ ⟨(e (Fin.castLE h1 v)).1, hfwd v⟩ ↔ H₁.Adj u v
    have hu : Fin.castLE h2 ⟨(e (Fin.castLE h1 u)).1, hfwd u⟩ = e (Fin.castLE h1 u) := Fin.ext rfl
    have hv : Fin.castLE h2 ⟨(e (Fin.castLE h1 v)).1, hfwd v⟩ = e (Fin.castLE h1 v) := Fin.ext rfl
    rw [← padGraph_adj_castLE (hkn := h2), hu, hv, e.map_rel_iff, padGraph_adj_castLE]

end GraphHelpers

/-! ### Isomorphism classes, sequence `a_m`, and interval bounds for saturation level sets -/

section PartOne

private noncomputable def noIsolatedLabeled (m : ℕ) :
    Finset (Σ k : ℕ, SimpleGraph (Fin k)) := by
  classical
  exact (Finset.range (2 * m + 1)).sigma fun k ↦
    (Finset.univ : Finset (SimpleGraph (Fin k))).filter
      fun H ↦ H.edgeSet.ncard = m ∧ ∀ v : Fin k, ∃ w : Fin k, H.Adj v w

private lemma mem_noIsolatedLabeled_iff {m : ℕ} {G : Σ k : ℕ, SimpleGraph (Fin k)} :
    G ∈ noIsolatedLabeled m ↔
      G.1 ≤ 2 * m ∧ G.2.edgeSet.ncard = m ∧ ∀ v : Fin G.1, ∃ w : Fin G.1, G.2.Adj v w := by
  classical
  simp only [noIsolatedLabeled, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and, Nat.lt_succ_iff]

private def graphIsoSetoid : Setoid (Σ k : ℕ, SimpleGraph (Fin k)) where
  r G H := Nonempty (G.2 ≃g H.2)
  iseqv :=
    ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Finite family `𝒢_m` of pairwise non-isomorphic representatives of all `m`-edge simple graphs
with no isolated vertices. -/
noncomputable def isoClassReps (m : ℕ) : Finset (Σ k : ℕ, SimpleGraph (Fin k)) := by
  classical
  let Q : Finset (Quotient graphIsoSetoid) :=
    (noIsolatedLabeled m).image (Quotient.mk graphIsoSetoid)
  exact Q.attach.image fun q ↦ Classical.choose (Finset.mem_image.mp q.2)

/-- Specification of `isoClassReps m`: every representative has `≤ 2 * m` vertices, `m` edges, and
no isolated vertices; distinct representatives are non-isomorphic; and every `m`-edge graph with no
isolated vertices is isomorphic to some representative. -/
theorem isoClassReps_spec (m : ℕ) :
    (∀ H ∈ isoClassReps m, H.1 ≤ 2 * m ∧ H.2.edgeSet.ncard = m ∧
      ∀ v : Fin H.1, ∃ w : Fin H.1, H.2.Adj v w) ∧
    (∀ H₁ ∈ isoClassReps m, ∀ H₂ ∈ isoClassReps m, H₁ ≠ H₂ → IsEmpty (H₁.2 ≃g H₂.2)) ∧
    (∀ (k : ℕ) (G : SimpleGraph (Fin k)), G.edgeSet.ncard = m →
      (∀ v : Fin k, ∃ w : Fin k, G.Adj v w) → ∃ H ∈ isoClassReps m, Nonempty (G ≃g H.2)) := by
  classical
  let Q : Finset (Quotient graphIsoSetoid) :=
    (noIsolatedLabeled m).image (Quotient.mk graphIsoSetoid)
  have hrep_spec : ∀ q : ↥Q,
      Classical.choose (Finset.mem_image.mp q.2) ∈ noIsolatedLabeled m ∧
      Quotient.mk graphIsoSetoid (Classical.choose (Finset.mem_image.mp q.2)) = q.1 :=
    fun q ↦ Classical.choose_spec (Finset.mem_image.mp q.2)
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨q, _, rfl⟩
    exact mem_noIsolatedLabeled_iff.mp (hrep_spec q).1
  · intro H₁ h₁ H₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨q₂, _, rfl⟩
    refine ⟨fun e ↦ hne ?_⟩
    have hq_eq : q₁.1 = q₂.1 := by
      rw [← (hrep_spec q₁).2, ← (hrep_spec q₂).2]; exact Quotient.sound ⟨e⟩
    rw [Subtype.ext hq_eq]
  · intro k G hedges hno
    have hk : k ≤ 2 * m := by
      simpa [hedges] using card_le_two_mul_ncard_edgeSet_of_no_isolated G hno
    have hmem : (⟨k, G⟩ : Σ j : ℕ, SimpleGraph (Fin j)) ∈ noIsolatedLabeled m :=
      mem_noIsolatedLabeled_iff.mpr ⟨hk, hedges, hno⟩
    let q : ↥Q := ⟨Quotient.mk graphIsoSetoid ⟨k, G⟩, Finset.mem_image.mpr ⟨⟨k, G⟩, hmem, rfl⟩⟩
    refine ⟨Classical.choose (Finset.mem_image.mp q.2),
      Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩, Quotient.exact (hrep_spec q).2.symm⟩

/-- Upper bound `|𝒢_m| ≤ ((2m).choose 2).choose m` obtained by padding each representative in
`isoClassReps m` to `Fin (2 * m)`. -/
theorem card_isoClassReps_le_choose (m : ℕ) :
    #(isoClassReps m) ≤ ((2 * m).choose 2).choose m := by
  classical
  let E2m : Finset (Sym2 (Fin (2 * m))) := (⊤ : SimpleGraph (Fin (2 * m))).edgeFinset
  let φ : ↥(isoClassReps m) → Finset (Sym2 (Fin (2 * m))) := fun H ↦
    (padGraph H.1.2 (2 * m) ((isoClassReps_spec m).1 H.1 H.2).1).edgeFinset
  have hφ_mem : ∀ H : ↥(isoClassReps m), φ H ∈ E2m.powersetCard m := fun H ↦ by
    have hspec := (isoClassReps_spec m).1 H.1 H.2
    refine Finset.mem_powersetCard.mpr ⟨SimpleGraph.edgeFinset_mono le_top, ?_⟩
    dsimp only [φ]
    rw [← ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_padGraph, hspec.2.1]
  have hφ_inj : Function.Injective φ := fun H₁ H₂ hEq ↦ by
    have hspec₁ := (isoClassReps_spec m).1 H₁.1 H₁.2
    have hspec₂ := (isoClassReps_spec m).1 H₂.1 H₂.2
    have hGeq : padGraph H₁.1.2 (2 * m) hspec₁.1 = padGraph H₂.1.2 (2 * m) hspec₂.1 := by
      have h1 := SimpleGraph.coe_edgeFinset (padGraph H₁.1.2 (2 * m) hspec₁.1)
      have h2 := SimpleGraph.coe_edgeFinset (padGraph H₂.1.2 (2 * m) hspec₂.1)
      exact SimpleGraph.edgeSet_inj.mp (h1.symm.trans ((Finset.coe_inj.mpr hEq).trans h2))
    have hiso_pad : padGraph H₁.1.2 (2 * m) hspec₁.1 ≃g padGraph H₂.1.2 (2 * m) hspec₂.1 :=
      ⟨Equiv.refl _, fun {x y} ↦ by rw [hGeq]; rfl⟩
    have hiso := iso_of_padGraph_iso hspec₁.2.2 hspec₂.2.2 hiso_pad
    by_contra hne
    exact ((isoClassReps_spec m).2.1 H₁.1 H₁.2 H₂.1 H₂.2 (fun h ↦ hne (Subtype.ext h))).false
      (Classical.choice hiso)
  have hcard_le : #(isoClassReps m) ≤ #(E2m.powersetCard m) := by
    calc
      #(isoClassReps m) = Fintype.card ↥(isoClassReps m) := (Fintype.card_coe _).symm
      _ = #(Finset.univ.image φ) := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
      _ ≤ #(E2m.powersetCard m) := Finset.card_le_card fun _ hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨H, _, rfl⟩; exact hφ_mem H
  rw [Finset.card_powersetCard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin] at hcard_le
  exact hcard_le

/-- The `0`-edge slice `isoClassReps 0` is nonempty (witnessed by the empty graph on `Fin 0`). -/
theorem isoClassReps_zero_nonempty : (isoClassReps 0).Nonempty := by
  obtain ⟨H, hH, _⟩ :=
    (isoClassReps_spec 0).2.2 0 (⊥ : SimpleGraph (Fin 0)) (by simp) (fun v ↦ v.elim0)
  exact ⟨H, hH⟩

/-- The upper-bound sequence `a_m = 2 ∑_{ℓ=0}^m |𝒢_ℓ|` bounding the number of intervals in
`{n : ℕ | familySat n ℱ = m}`. -/
noncomputable def upperIntervalBound (m : ℕ) : ℕ :=
  2 * ∑ ℓ ∈ Finset.range (m + 1), #(isoClassReps ℓ)

/-- Definitional unfolding of `upperIntervalBound`. -/
theorem upperIntervalBound_def (m : ℕ) :
    upperIntervalBound m = 2 * ∑ ℓ ∈ Finset.range (m + 1), #(isoClassReps ℓ) := by
  rfl

/-- Every term `upperIntervalBound m` is at least `1` (in fact at least `2`, since `𝒢_0` contains
the empty graph on `0` vertices). -/
theorem one_le_upperIntervalBound (m : ℕ) : 1 ≤ upperIntervalBound m := by
  have h0 : 1 ≤ #(isoClassReps 0) := Finset.card_pos.mpr isoClassReps_zero_nonempty
  have hle : #(isoClassReps 0) ≤ ∑ ℓ ∈ Finset.range (m + 1), #(isoClassReps ℓ) :=
    Finset.single_le_sum (f := fun ℓ ↦ #(isoClassReps ℓ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  rw [upperIntervalBound_def]
  omega

/-- For every `m : ℕ`, `#(isoClassReps m) ≤ upperIntervalBound m`. -/
theorem card_isoClassReps_le_upperIntervalBound (m : ℕ) :
    #(isoClassReps m) ≤ upperIntervalBound m := by
  have hsingle : #(isoClassReps m) ≤ ∑ ℓ ∈ Finset.range (m + 1), #(isoClassReps ℓ) :=
    Finset.single_le_sum (f := fun ℓ ↦ #(isoClassReps ℓ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  rw [upperIntervalBound_def]
  omega

/-- Explicit-constant upper bound `upperIntervalBound m ≤ exp(m log m + C₁ m)` for large `m`. -/
theorem upperIntervalBound_le_exp :
    ∃ C₁ : ℝ, ∀ᶠ m : ℕ in atTop,
      (upperIntervalBound m : ℝ) ≤ Real.exp ((m : ℝ) * Real.log m + C₁ * (m : ℝ)) := by
  refine ⟨Real.log (2 * Real.exp 1) + 4, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with m hm2
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hlog2e_nonneg : 0 ≤ Real.log (2 * Real.exp 1) :=
    Real.log_nonneg (by linarith only [Real.exp_one_gt_two])
  have hterm : ∀ ℓ ∈ Finset.range (m + 1),
      (#(isoClassReps ℓ) : ℝ) ≤
        Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * (m : ℝ)) := by
    intro ℓ hℓ
    have hℓm : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    rcases eq_zero_or_pos ℓ with rfl | hℓ_pos
    · have h0 : #(isoClassReps 0) ≤ 1 := by simpa using card_isoClassReps_le_choose 0
      have harg_nonneg : 0 ≤ (m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * (m : ℝ) :=
        add_nonneg (mul_nonneg hm_pos.le (Real.log_natCast_nonneg m))
          (mul_nonneg hlog2e_nonneg hm_pos.le)
      exact le_trans (by exact_mod_cast h0) (Real.one_le_exp harg_nonneg)
    · calc
        (#(isoClassReps ℓ) : ℝ)
          ≤ (((2 * ℓ).choose 2).choose ℓ : ℝ) := by exact_mod_cast card_isoClassReps_le_choose ℓ
        _ ≤ Real.exp ((ℓ : ℝ) * Real.log ℓ + Real.log (2 * Real.exp 1) * (ℓ : ℝ)) :=
            choose_choose_two_mul_le_exp hℓ_pos
        _ ≤ Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * (m : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hℓR : (ℓ : ℝ) ≤ m := by exact_mod_cast hℓm
            have hlogℓ : Real.log ℓ ≤ Real.log m := Real.log_le_log (by positivity) hℓR
            have hmul1 : (ℓ : ℝ) * Real.log ℓ ≤ (m : ℝ) * Real.log m :=
              mul_le_mul hℓR hlogℓ (Real.log_natCast_nonneg ℓ) hm_pos.le
            have hmul2 : Real.log (2 * Real.exp 1) * (ℓ : ℝ) ≤
                Real.log (2 * Real.exp 1) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hℓR hlog2e_nonneg
            linarith only [hmul1, hmul2]
  have hsum : (upperIntervalBound m : ℝ) ≤
      (2 * ((m : ℝ) + 1)) *
        Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * (m : ℝ)) := by
    have hcast : (upperIntervalBound m : ℝ) =
        2 * ∑ ℓ ∈ Finset.range (m + 1), (#(isoClassReps ℓ) : ℝ) := by
      simp [upperIntervalBound]
    rw [hcast]
    calc
      2 * ∑ ℓ ∈ Finset.range (m + 1), (#(isoClassReps ℓ) : ℝ)
        ≤ 2 * ∑ _ℓ ∈ Finset.range (m + 1),
            Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * (m : ℝ)) := by
          gcongr with ℓ hℓ; exact hterm ℓ hℓ
      _ = (2 * ((m : ℝ) + 1)) *
            Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * (m : ℝ)) := by
          simp [mul_assoc]
  have h2m1 : 2 * ((m : ℝ) + 1) ≤ Real.exp (4 * (m : ℝ)) := by
    linarith only [Real.add_one_le_exp (4 * (m : ℝ)), hm_ge1]
  calc
    (upperIntervalBound m : ℝ)
      ≤ (2 * ((m : ℝ) + 1)) *
          Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * (m : ℝ)) := hsum
    _ ≤ Real.exp (4 * (m : ℝ)) *
          Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right h2m1 (by positivity)
    _ = Real.exp ((m : ℝ) * Real.log m + (Real.log (2 * Real.exp 1) + 4) * (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Global `=O[Filter.atTop]` upper bound `upperIntervalBound m ≤ exp(m log m + f m)` holding for
every `m : ℕ` with `f =O[atTop] m`. -/
theorem exists_isBigO_upperIntervalBound_le_exp :
    ∃ f : ℕ → ℝ,
      f =O[atTop] (fun m : ℕ ↦ (m : ℝ)) ∧
      ∀ m : ℕ, (upperIntervalBound m : ℝ) ≤ Real.exp ((m : ℝ) * Real.log m + f m) := by
  obtain ⟨C₁, hC₁⟩ := upperIntervalBound_le_exp
  let f : ℕ → ℝ := fun m ↦ max 0 (Real.log (upperIntervalBound m : ℝ) - (m : ℝ) * Real.log m)
  refine ⟨f, ?_, fun m ↦ ?_⟩
  · refine IsBigO.of_bound (max C₁ 0) ?_
    filter_upwards [hC₁, eventually_ge_atTop 1] with m hm_ub hm1
    have ha_pos : (0 : ℝ) < (upperIntervalBound m : ℝ) := by
      exact_mod_cast one_le_upperIntervalBound m
    have hlog_le : Real.log (upperIntervalBound m : ℝ) ≤ (m : ℝ) * Real.log m + C₁ * (m : ℝ) :=
      (Real.log_le_iff_le_exp ha_pos).mpr hm_ub
    have hf_nonneg : 0 ≤ f m := le_max_left _ _
    have hf_le : f m ≤ max C₁ 0 * (m : ℝ) := by
      refine max_le (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg m)) ?_
      have hsub : Real.log (upperIntervalBound m : ℝ) - (m : ℝ) * Real.log m ≤ C₁ * (m : ℝ) := by
        linarith only [hlog_le]
      exact hsub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg m))
    rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg m)]
    exact hf_le
  · have ha_pos : (0 : ℝ) < (upperIntervalBound m : ℝ) := by
      exact_mod_cast one_le_upperIntervalBound m
    have hlog : Real.log (upperIntervalBound m : ℝ) ≤ (m : ℝ) * Real.log m + f m := by
      have hle : Real.log (upperIntervalBound m : ℝ) - (m : ℝ) * Real.log m ≤ f m :=
        le_max_right _ _
      linarith only [hle]
    exact (Real.exp_log ha_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)

/-- For any graph `H` on `Fin h` and any forbidden family `ℱ`, the set of `k ≥ 2` for which `H`
padded with `k` isolated vertices is `ℱ`-saturated is order-connected. -/
private lemma ordConnected_padGraph_saturated_ge_two
    (ℱ : Set (Σ j : ℕ, SimpleGraph (Fin j))) {h : ℕ} (H : SimpleGraph (Fin h)) :
    ({k : ℕ | 2 ≤ k ∧
      IsFamilySaturated ℱ (padGraph H (h + k) (Nat.le_add_right h k))}).OrdConnected := by
  rw [Set.ordConnected_iff]
  intro k₁ hk₁ k₂ hk₂ _ l hl
  refine ⟨le_trans hk₁.1 hl.1,
    (padGraph_isContained_padGraph H (Nat.le_add_right h l) (Nat.le_add_right h k₂)
      (Nat.add_le_add_left hl.2 h)).familyFree_of_familyFree hk₂.2.1, fun u v hne hadj hfree ↦ ?_⟩
  let G₁ := padGraph H (h + l) (Nat.le_add_right h l) ⊔ SimpleGraph.edge u v
  have hfH : ∀ a b : Fin h, H.Adj a b →
      G₁.Adj (Fin.castLEEmb (Nat.le_add_right h l) a) (Fin.castLEEmb (Nat.le_add_right h l) b) :=
    fun _ _ hab ↦ Or.inl (padGraph_adj_castLE.mpr hab)
  have hG₁_uv : G₁.Adj u v :=
    Or.inr ((SimpleGraph.edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  by_cases hu : u.1 < h <;> by_cases hv : v.1 < h
  · let u' : Fin (h + k₁) := ⟨u.1, by omega⟩
    let v' : Fin (h + k₁) := ⟨v.1, by omega⟩
    exact hk₁.2.2 (fun eq ↦ hne (Fin.ext (by have := congrArg Fin.val eq; exact this)))
      (fun h1 ↦ hadj (padGraph_adj.mpr ⟨hu, hv, (padGraph_adj.mp h1).2.2⟩))
      ((padGraph_sup_edge_isContained_of_emb_in (Nat.le_add_right h k₁)
        (Nat.add_le_add_left hl.1 h) hfH (u₀ := ⟨u.1, hu⟩) (v₀ := ⟨v.1, hv⟩)
        hG₁_uv).familyFree_of_familyFree hfree)
  · let u' : Fin (h + k₁) := ⟨u.1, by omega⟩
    let w' : Fin (h + k₁) := ⟨h, by have := hk₁.1; omega⟩
    exact hk₁.2.2 (fun eq ↦ by have := congrArg Fin.val eq; dsimp [u', w'] at this; omega)
      (fun h1 ↦ by have := (padGraph_adj.mp h1).2.1; dsimp [w'] at this; omega)
      ((padGraph_sup_edge_isContained_of_emb_cross (by have := hk₁.1; omega)
        (Nat.add_le_add_left hl.1 h) hfH (u₀ := ⟨u.1, hu⟩) (y := v)
        (fun w eq ↦ hv (eq ▸ w.isLt)) hG₁_uv).familyFree_of_familyFree hfree)
  · let v' : Fin (h + k₁) := ⟨v.1, by omega⟩
    let w' : Fin (h + k₁) := ⟨h, by have := hk₁.1; omega⟩
    exact hk₁.2.2 (fun eq ↦ by have := congrArg Fin.val eq; dsimp [v', w'] at this; omega)
      (fun h1 ↦ by have := (padGraph_adj.mp h1).2.1; dsimp [w'] at this; omega)
      ((padGraph_sup_edge_isContained_of_emb_cross (by have := hk₁.1; omega)
        (Nat.add_le_add_left hl.1 h) hfH (u₀ := ⟨v.1, hv⟩) (y := u)
        (fun w eq ↦ hu (eq ▸ w.isLt)) hG₁_uv.symm).familyFree_of_familyFree hfree)
  · let u' : Fin (h + k₁) := ⟨h, by have := hk₁.1; omega⟩
    let v' : Fin (h + k₁) := ⟨h + 1, by have := hk₁.1; omega⟩
    exact hk₁.2.2 (fun eq ↦ by have := congrArg Fin.val eq; dsimp [u', v'] at this; omega)
      (fun h1 ↦ by have := (padGraph_adj.mp h1).1; dsimp [u'] at this; omega)
      ((padGraph_sup_edge_isContained_of_emb_out (by have := hk₁.1; omega)
        (Nat.add_le_add_left hl.1 h) hfH (x₀ := u) (y₀ := v)
        (fun w eq ↦ hu (eq ▸ w.isLt)) (fun w eq ↦ hv (eq ▸ w.isLt))
        hG₁_uv).familyFree_of_familyFree hfree)

/-- For any graph `H` on `Fin h` and any forbidden family `ℱ`, the set of isolated-vertex counts
`k : ℕ` for which `padGraph H (h + k) _` is `ℱ`-saturated is a union of at most `2` intervals. -/
theorem isUnionOfAtMostIntervals_two_padGraph_saturated
    (ℱ : Set (Σ j : ℕ, SimpleGraph (Fin j))) {h : ℕ} (H : SimpleGraph (Fin h)) :
    IsUnionOfAtMostIntervals 2
      {k : ℕ | IsFamilySaturated ℱ (padGraph H (h + k) (Nat.le_add_right h k))} := by
  let S₀ : Set ℕ :=
    {k : ℕ | k ≤ 1 ∧ IsFamilySaturated ℱ (padGraph H (h + k) (Nat.le_add_right h k))}
  let S₂ : Set ℕ :=
    {k : ℕ | 2 ≤ k ∧ IsFamilySaturated ℱ (padGraph H (h + k) (Nat.le_add_right h k))}
  have hS₀ : S₀.OrdConnected := ordConnected_nat_of_subset_pair (fun k hk ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; have := hk.1; omega)
  have hS₂ : S₂.OrdConnected := ordConnected_padGraph_saturated_ge_two ℱ H
  have hEq : {k : ℕ | IsFamilySaturated ℱ (padGraph H (h + k) (Nat.le_add_right h k))} =
      S₀ ∪ S₂ := by
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, S₀, S₂]
    constructor
    · intro hk
      rcases le_or_gt k 1 with h1 | h2
      · exact Or.inl ⟨h1, hk⟩
      · exact Or.inr ⟨by omega, hk⟩
    · rintro (⟨_, hk⟩ | ⟨_, hk⟩) <;> exact hk
  rw [hEq]
  exact (isUnionOfAtMostIntervals_of_ordConnected hS₀).union
    (isUnionOfAtMostIntervals_of_ordConnected hS₂)

/-- For every family `ℱ` of graphs with at least one edge each and every `m : ℕ`, the level set
`{n : ℕ | familySat n ℱ = m}` is a union of at most `upperIntervalBound m` intervals. -/
theorem isUnionOfAtMostIntervals_familySat_eq (ℱ : Set (Σ j : ℕ, SimpleGraph (Fin j)))
    (hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥) (m : ℕ) :
    IsUnionOfAtMostIntervals (upperIntervalBound m) {n : ℕ | familySat n ℱ = m} := by
  let S : ℕ → Set ℕ := fun ℓ ↦
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsFamilySaturated ℱ G ∧ G.edgeSet.ncard = ℓ}
  have hS_bound : ∀ ℓ : ℕ, IsUnionOfAtMostIntervals (2 * #(isoClassReps ℓ)) (S ℓ) := fun ℓ ↦ by
    have hEq : S ℓ = ⋃ H ∈ isoClassReps ℓ,
        (H.1 + ·) ''
          {k : ℕ | IsFamilySaturated ℱ (padGraph H.2 (H.1 + k) (Nat.le_add_right H.1 k))} := by
      ext n
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨G, hsat, hedges⟩
        obtain ⟨k, hkn, H₀, hno, hH₀edges, ⟨e₁⟩⟩ := exists_no_isolated_padGraph_iso G
        obtain ⟨H, hHmem, ⟨e₂⟩⟩ := (isoClassReps_spec ℓ).2.2 k H₀ (hH₀edges.trans hedges) hno
        have hH1 : H.1 = k := by simpa using (Fintype.card_congr e₂.toEquiv).symm
        have hHn : H.1 ≤ n := hH1 ▸ hkn
        refine ⟨H, hHmem, n - H.1, ?_, Nat.add_sub_of_le hHn⟩
        have e₃ : padGraph H₀ n hkn ≃g padGraph H.2 n hHn := padGraphIso e₂ hkn hHn
        have e₄ : padGraph H.2 n hHn ≃g
            padGraph H.2 (H.1 + (n - H.1)) (Nat.le_add_right H.1 (n - H.1)) := by
          refine ⟨(finCongr (Nat.add_sub_of_le hHn)).symm, fun {u v} ↦ ?_⟩
          simp only [padGraph_adj, finCongr_symm, finCongr_apply, Fin.val_cast]
        have e_all : G ≃g padGraph H.2 (H.1 + (n - H.1)) (Nat.le_add_right H.1 (n - H.1)) :=
          e₁.trans (e₃.trans e₄)
        exact e_all.isFamilySaturated_iff.mp hsat
      · rintro ⟨H, hHmem, k, hsat, rfl⟩
        exact ⟨padGraph H.2 (H.1 + k) (Nat.le_add_right H.1 k), hsat,
          (ncard_edgeSet_padGraph H.2 _).trans ((isoClassReps_spec ℓ).1 H hHmem).2.1⟩
    rw [hEq]
    have hU := isUnionOfAtMostIntervals_biUnion_finset (isoClassReps ℓ) (fun _ ↦ 2)
      (fun H ↦ (H.1 + ·) ''
        {k : ℕ | IsFamilySaturated ℱ (padGraph H.2 (H.1 + k) (Nat.le_add_right H.1 k))})
      (fun H _ ↦ (isUnionOfAtMostIntervals_two_padGraph_saturated ℱ H.2).image_add_left_nat H.1)
    simpa [mul_comm] using hU
  have hEq : {n : ℕ | familySat n ℱ = m} = S m \ ⋃ ℓ ∈ Finset.range m, S ℓ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, S, not_exists,
      not_and]
    constructor
    · intro hsat_eq
      obtain ⟨G, hGsat, hGcard⟩ :=
        exists_isFamilySaturated_ncard_edgeSet_eq (familySatSet_nonempty_of_forall_ne_bot n hpos)
      refine ⟨⟨G, hGsat, hGcard.trans hsat_eq⟩, fun ℓ hℓm G' hG'sat hG'card ↦ ?_⟩
      have hle : familySat n ℱ ≤ G'.edgeSet.ncard :=
        familySat_le_of_isFamilySaturated (Fintype.card_fin n) hG'sat
      omega
    · rintro ⟨⟨G, hGsat, hGcard⟩, hno_smaller⟩
      have hle : familySat n ℱ ≤ m :=
        hGcard ▸ familySat_le_of_isFamilySaturated (Fintype.card_fin n) hGsat
      have hge : m ≤ familySat n ℱ := by
        refine le_familySat_of_forall_isFamilySaturated
          (familySatSet_nonempty_of_forall_ne_bot n hpos) fun G' hG'sat ↦ ?_
        by_contra hlt
        exact hno_smaller G'.edgeSet.ncard (by omega) G' hG'sat rfl
      omega
  rw [hEq]
  have hprev := isUnionOfAtMostIntervals_biUnion_finset (Finset.range m)
    (fun ℓ ↦ 2 * #(isoClassReps ℓ)) S (fun ℓ _ ↦ hS_bound ℓ)
  have hdiff := isUnionOfAtMostIntervals_sdiff (hS_bound m) hprev
  have hsum_eq :
      2 * #(isoClassReps m) + ∑ ℓ ∈ Finset.range m, 2 * #(isoClassReps ℓ) =
        upperIntervalBound m := by
    rw [upperIntervalBound, Finset.mul_sum, Finset.sum_range_succ, add_comm]
  rwa [hsum_eq] at hdiff

/-- Any sequence `u : ℕ → ℕ` whose level sets `{n : ℕ | u n = m}` are finite unions of intervals
either tends to infinity or is eventually constant. -/
theorem tendsto_atTop_or_eventually_const_of_levelSet_intervals {u : ℕ → ℕ}
    (h : ∀ m : ℕ, ∃ k : ℕ, IsUnionOfAtMostIntervals k {n : ℕ | u n = m}) :
    Tendsto u atTop atTop ∨ ∃ (c N : ℕ), ∀ n ≥ N, u n = c := by
  by_cases hall : ∀ m : ℕ, ({n : ℕ | u n = m} : Set ℕ).Finite
  · refine Or.inl (tendsto_atTop_atTop.mpr fun B ↦ ?_)
    have hfin : (⋃ m ∈ Finset.range B, ({n : ℕ | u n = m} : Set ℕ)).Finite :=
      (Finset.finite_toSet (Finset.range B)).biUnion fun m _ ↦ hall m
    rcases hfin.bddAbove with ⟨N, hN⟩
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hlt
    have hmem : n ∈ ⋃ m ∈ Finset.range B, ({k : ℕ | u k = m} : Set ℕ) :=
      Set.mem_biUnion (Finset.mem_range.mpr (by omega)) rfl
    have := hN hmem
    omega
  · push Not at hall
    obtain ⟨c, hc⟩ := hall
    obtain ⟨k, hk⟩ := h c
    rcases isUnionOfAtMostIntervals_nat_finite_or_eventually hk with hfin | ⟨N, hN⟩
    · exact (hc hfin).elim
    · exact Or.inr ⟨c, N, hN⟩

/-- For every family `ℱ` of graphs with at least one edge each, `familySat n ℱ` either tends to
infinity or is eventually constant. -/
theorem familySat_tendsto_atTop_or_eventually_const (ℱ : Set (Σ j : ℕ, SimpleGraph (Fin j)))
    (hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ familySat n ℱ) atTop atTop ∨
      ∃ (c N : ℕ), ∀ n ≥ N, familySat n ℱ = c :=
  tendsto_atTop_or_eventually_const_of_levelSet_intervals fun m ↦
    ⟨upperIntervalBound m, isUnionOfAtMostIntervals_familySat_eq ℱ hpos m⟩

end PartOne

/-! ### Realizing eventually constant saturation numbers with finite families -/

section PartThree

/-- The finite family obtained from a graph `H` on `Fin k` by adding one new edge inside `H`, one
new vertex joined to one vertex of `H`, or one isolated edge. -/
private def constSatFamily {k : ℕ} (H : SimpleGraph (Fin k)) :
    Set (Σ j : ℕ, SimpleGraph (Fin j)) :=
  {G | (∃ (u v : Fin k), u ≠ v ∧ ¬ H.Adj u v ∧ G = ⟨k, H ⊔ SimpleGraph.edge u v⟩) ∨
       (∃ (u : Fin k),
          G = ⟨k + 1, padGraph H (k + 1) (Nat.le_succ k) ⊔
            SimpleGraph.edge (Fin.castLE (Nat.le_succ k) u) ⟨k, by omega⟩⟩) ∨
       G = ⟨k + 2, padGraph H (k + 2) (Nat.le_add_right k 2) ⊔
         SimpleGraph.edge ⟨k, by omega⟩ ⟨k + 1, by omega⟩⟩}

private lemma constSatFamily_finite {k : ℕ} (H : SimpleGraph (Fin k)) :
    (constSatFamily H).Finite := by
  let f₁ : Fin k × Fin k → Σ j : ℕ, SimpleGraph (Fin j) :=
    fun p ↦ ⟨k, H ⊔ SimpleGraph.edge p.1 p.2⟩
  let f₂ : Fin k → Σ j : ℕ, SimpleGraph (Fin j) := fun u ↦
    ⟨k + 1, padGraph H (k + 1) (Nat.le_succ k) ⊔
      SimpleGraph.edge (Fin.castLE (Nat.le_succ k) u) ⟨k, by omega⟩⟩
  let g₃ : Σ j : ℕ, SimpleGraph (Fin j) :=
    ⟨k + 2, padGraph H (k + 2) (Nat.le_add_right k 2) ⊔
      SimpleGraph.edge ⟨k, by omega⟩ ⟨k + 1, by omega⟩⟩
  refine (((Set.finite_univ.image f₁).union (Set.finite_univ.image f₂)).union
    (Set.finite_singleton g₃)).subset ?_
  rintro G (⟨u, v, _, _, rfl⟩ | ⟨u, rfl⟩ | rfl)
  · exact Or.inl (Or.inl ⟨(u, v), Set.mem_univ _, rfl⟩)
  · exact Or.inl (Or.inr ⟨u, Set.mem_univ _, rfl⟩)
  · exact Or.inr rfl

private lemma constSatFamily_nonempty {k : ℕ} (H : SimpleGraph (Fin k)) :
    (constSatFamily H).Nonempty :=
  ⟨⟨k + 2, padGraph H (k + 2) (Nat.le_add_right k 2) ⊔
    SimpleGraph.edge ⟨k, by omega⟩ ⟨k + 1, by omega⟩⟩, Or.inr (Or.inr rfl)⟩

private lemma constSatFamily_ncard_edgeSet {k : ℕ} (H : SimpleGraph (Fin k))
    {F : Σ j : ℕ, SimpleGraph (Fin j)} (hF : F ∈ constSatFamily H) :
    F.2.edgeSet.ncard = H.edgeSet.ncard + 1 := by
  rcases hF with ⟨u, v, hne, hadj, rfl⟩ | ⟨u, rfl⟩ | rfl
  · exact ncard_edgeSet_sup_edge H hne hadj
  · have hne : Fin.castLE (Nat.le_succ k) u ≠ (⟨k, by omega⟩ : Fin (k + 1)) := fun eq ↦ by
      have := congrArg Fin.val eq; simp at this; omega
    have hadj : ¬ (padGraph H (k + 1) (Nat.le_succ k)).Adj
        (Fin.castLE (Nat.le_succ k) u) ⟨k, by omega⟩ := fun h ↦ by
      have hlt := (padGraph_adj.mp h).2.1
      exact lt_irrefl k hlt
    rw [ncard_edgeSet_sup_edge _ hne hadj, ncard_edgeSet_padGraph]
  · have hne : (⟨k, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ := fun eq ↦ by
      have := congrArg Fin.val eq; simp at this
    have hadj : ¬ (padGraph H (k + 2) (Nat.le_add_right k 2)).Adj
        ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := fun h ↦ by
      have hlt := (padGraph_adj.mp h).1
      exact lt_irrefl k hlt
    rw [ncard_edgeSet_sup_edge _ hne hadj, ncard_edgeSet_padGraph]

private lemma isFamilySaturated_constSatFamily_padGraph {k n : ℕ}
    (H : SimpleGraph (Fin k)) (hkn : k + 2 ≤ n) :
    IsFamilySaturated (constSatFamily H) (padGraph H n (by omega)) := by
  refine ⟨fun F hF hcont ↦ ?_, fun u v hne hadj hfree ↦ ?_⟩
  · have hle := ncard_edgeSet_le_of_isContained hcont
    rw [constSatFamily_ncard_edgeSet H hF, ncard_edgeSet_padGraph] at hle
    omega
  · let G₁ := padGraph H n (by omega) ⊔ SimpleGraph.edge u v
    have hfH : ∀ a b : Fin k, H.Adj a b →
        G₁.Adj (Fin.castLEEmb (by omega) a) (Fin.castLEEmb (by omega) b) :=
      fun _ _ hab ↦ Or.inl (padGraph_adj_castLE.mpr hab)
    have hG₁_uv : G₁.Adj u v :=
      Or.inr ((SimpleGraph.edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    by_cases hu : u.1 < k <;> by_cases hv : v.1 < k
    · let u' : Fin k := ⟨u.1, hu⟩
      let v' : Fin k := ⟨v.1, hv⟩
      have hne' : u' ≠ v' := fun eq ↦ hne (Fin.ext (by have := congrArg Fin.val eq; exact this))
      have hadj' : ¬ H.Adj u' v' := fun h ↦ hadj (padGraph_adj.mpr ⟨hu, hv, h⟩)
      have hpad_eq : padGraph H k le_rfl = H := by
        ext x y; simp only [padGraph_adj]; exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨x.isLt, y.isLt, h⟩⟩
      have hcont := padGraph_sup_edge_isContained_of_emb_in (le_refl k) (by omega) hfH hG₁_uv
        (u₀ := u') (v₀ := v')
      rw [hpad_eq] at hcont
      exact hfree ⟨k, H ⊔ SimpleGraph.edge u' v'⟩ (Or.inl ⟨u', v', hne', hadj', rfl⟩)
        (by simpa using hcont)
    · exact hfree _ (Or.inr (Or.inl ⟨⟨u.1, hu⟩, rfl⟩))
        (padGraph_sup_edge_isContained_of_emb_cross le_rfl (by omega) hfH
          (u₀ := ⟨u.1, hu⟩) (y := v) (fun w eq ↦ hv (eq ▸ w.isLt)) hG₁_uv)
    · exact hfree _ (Or.inr (Or.inl ⟨⟨v.1, hv⟩, rfl⟩))
        (padGraph_sup_edge_isContained_of_emb_cross le_rfl (by omega) hfH
          (u₀ := ⟨v.1, hv⟩) (y := u) (fun w eq ↦ hu (eq ▸ w.isLt)) hG₁_uv.symm)
    · exact hfree _ (Or.inr (Or.inr rfl))
        (padGraph_sup_edge_isContained_of_emb_out le_rfl hkn hfH
          (x₀ := u) (y₀ := v) (fun w eq ↦ hu (eq ▸ w.isLt)) (fun w eq ↦ hv (eq ▸ w.isLt)) hG₁_uv)

/-- For every `m : ℕ`, there exists a finite nonempty family `ℱ` of finite simple graphs with at
least one edge each such that `familySat n ℱ = m` for all sufficiently large `n`. -/
theorem exists_finite_family_eventually_const_familySat (m : ℕ) :
    ∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
      ℱ.Finite ∧ ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        ∀ᶠ n : ℕ in Filter.atTop, familySat n ℱ = m := by
  let H : SimpleGraph (Fin (m + 1)) := SimpleGraph.starGraph (0 : Fin (m + 1))
  have hH_edges : H.edgeSet.ncard = m := by
    have htree : H.edgeSet.ncard + 1 = Nat.card (Fin (m + 1)) :=
      (SimpleGraph.isTree_starGraph (0 : Fin (m + 1))).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at htree
    omega
  let ℱ := constSatFamily H
  have hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥ := fun F hF ↦
    ncard_edgeSet_pos_iff_ne_bot.mp (by rw [constSatFamily_ncard_edgeSet H hF, hH_edges]; omega)
  refine ⟨ℱ, constSatFamily_finite H, constSatFamily_nonempty H, hpos, ?_⟩
  filter_upwards [eventually_ge_atTop (m + 3)] with n hn
  have hupper : familySat n ℱ ≤ m := by
    have hle := familySat_le_of_isFamilySaturated (Fintype.card_fin n)
      (isFamilySaturated_constSatFamily_padGraph H (n := n) (by omega))
    rwa [ncard_edgeSet_padGraph, hH_edges] at hle
  have hlower : m ≤ familySat n ℱ := by
    refine le_familySat_of_forall_isFamilySaturated
      (familySatSet_nonempty_of_forall_ne_bot n hpos) fun G hsat ↦ ?_
    have hnot_top : G ≠ ⊤ := fun htop ↦ by
      let F₃ : Σ j : ℕ, SimpleGraph (Fin j) :=
        ⟨m + 3, padGraph H (m + 3) (Nat.le_add_right (m + 1) 2) ⊔
          SimpleGraph.edge ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩⟩
      refine hsat.1 F₃ (Or.inr (Or.inr rfl)) (htop ▸ SimpleGraph.isContained_iff_exists_le_comap.mpr
        ⟨Fin.castLEEmb hn, fun u v huv ↦ ?_⟩)
      change (⊤ : SimpleGraph (Fin n)).Adj (Fin.castLE hn u) (Fin.castLE hn v)
      rw [SimpleGraph.top_adj]
      exact fun eq ↦ huv.ne (Fin.ext (by simpa using congrArg Fin.val eq))
    have hmiss : ∃ u v : Fin n, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra hall; push Not at hall
      exact hnot_top (by ext u v; simp only [SimpleGraph.top_adj]; exact ⟨fun h ↦ h.ne, hall u v⟩)
    obtain ⟨u, v, hne, hadj⟩ := hmiss
    have hnotfree := hsat.2 hne hadj
    rw [familyFree_iff] at hnotfree; push Not at hnotfree
    obtain ⟨F, hF, hcont⟩ := hnotfree
    have hle := ncard_edgeSet_le_of_isContained hcont
    rw [constSatFamily_ncard_edgeSet H hF, hH_edges, ncard_edgeSet_sup_edge G hne hadj] at hle
    omega
  omega

end PartThree

end Papers.arxiv_2401_10847
