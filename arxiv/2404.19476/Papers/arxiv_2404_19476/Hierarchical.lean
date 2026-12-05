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

public import Papers.arxiv_2404_19476.LineGraph

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hierarchical 1-Dimensional Graphs and Quantum Walk Flattening

This module formalizes Section 5 ("Hierarchical 1-Dimensional Graphs", `sec:hierarchical`,
`main.tex:828-1062`) of Aleksandrs Belovs, *Global Phase Helps in Quantum Search: Yet Another Look
at the Welded Tree Problem* (`arXiv:2404.19476`).

## Main definitions

- `Papers.arxiv_2404_19476.HierarchicalGraph`: a 1-dimensional hierarchical graph `G` with
  vertex layers `S_0 ⊔ ⋯ ⊔ S_n` (`|S_0| = |S_n| = 1`) and biregular edge layers `L_1 ⊔ ⋯ ⊔ L_n`
  (Definition, `main.tex:833-840`).
- `Papers.arxiv_2404_19476.HierarchicalGraph.toExtendedBipartite`: the extended bipartite graph
  `G'` for odd `n` with original edge weights `1` and dangling weights `W_0, W_{n+1}`
  (`main.tex:846-852`).
- `Papers.arxiv_2404_19476.HierarchicalGraph.flattenedGraph`: the flattened weighted line graph
  `\bar G'` with edge weights `W_i = |L_i|` (`main.tex:951-960`).
- `Papers.arxiv_2404_19476.HierarchicalGraph.flattenEmbed`: the isometric embedding sending
  each flattened edge `|L_i⟩` to the uniform layer state `|L_i|^{-1/2} ∑_{e ∈ L_i} |e⟩`
  (`main.tex:947-950`).

## Main results

- `Papers.arxiv_2404_19476.HierarchicalGraph.reflectA_flattenEmbed`,
  `Papers.arxiv_2404_19476.HierarchicalGraph.reflectB_flattenEmbed`: Proposition 9 (`prp:flat`,
  `main.tex:963-996`), proving that `R_A(G')` and `R_B(G')` restricted to
  `span {|L_0⟩, …, |L_{n+1}⟩}` coincide with `R_{\bar A}(\bar G')` and `R_{\bar B}(\bar G')`.
- `Papers.arxiv_2404_19476.HierarchicalGraph.hierarchical_negWalkStep_transduces`: Theorem 8
  (`thm:hierarchical`, `main.tex:864-872`), proving that `-U` transduces `|s⟩` into
  `(-1)^{(n+1)/2} |t⟩` with transduction complexity at most `(1/2) ∑_{k=1}^n (C_k + 1 / C_k)`.
-/

public section

namespace Papers.arxiv_2404_19476

open scoped InnerProductSpace

/-- A 1-dimensional hierarchical graph `G` of length `n` (Definition, `main.tex:833-840`):
vertex set `S_0 ⊔ S_1 ⊔ ⋯ ⊔ S_n` with `|S_0| = |S_n| = 1`, edge set `L_1 ⊔ ⋯ ⊔ L_n`, where
each `L_i` is a biregular bipartite graph between `S_{i-1}` (degree `d_{i-1}^+`) and `S_i`
(degree `d_i^-`). Nonemptiness of each edge layer ensures `W_i = |L_i| > 0`. -/
@[ext]
structure HierarchicalGraph {n : ℕ} (S : Fin (n + 1) → Type*) (L : Fin n → Type*)
    [∀ i, Fintype (S i)] [∀ k, Fintype (L k)] where
  /-- Each edge layer `L_k` is nonempty (`|L_k| > 0`). -/
  edge_nonempty : ∀ k : Fin n, Nonempty (L k)
  /-- `|S_0| = 1` (`main.tex:834`). -/
  card_zero : Fintype.card (S 0) = 1
  /-- `|S_n| = 1` (`main.tex:834`). -/
  card_last : Fintype.card (S (Fin.last n)) = 1
  /-- Left endpoint in `S_k` of each edge in `L_{k+1}`. -/
  leftEnd : ∀ k : Fin n, L k → S k.castSucc
  /-- Right endpoint in `S_{k+1}` of each edge in `L_{k+1}`. -/
  rightEnd : ∀ k : Fin n, L k → S k.succ
  /-- Out-degree `d_k^+` of each vertex in `S_k` into `L_{k+1}`. -/
  degPlus : Fin n → ℕ
  /-- In-degree `d_{k+1}^-` of each vertex in `S_{k+1}` into `L_{k+1}`. -/
  degMinus : Fin n → ℕ
  /-- Every vertex in `S_k` has exactly `d_k^+` incident edges in `L_{k+1}`. -/
  card_leftEnd : ∀ (k : Fin n) (u : S k.castSucc),
    Nat.card { e : L k // leftEnd k e = u } = degPlus k
  /-- Every vertex in `S_{k+1}` has exactly `d_{k+1}^-` incident edges in `L_{k+1}`. -/
  card_rightEnd : ∀ (k : Fin n) (v : S k.succ),
    Nat.card { e : L k // rightEnd k e = v } = degMinus k

namespace HierarchicalGraph

variable {n : ℕ} {S : Fin (n + 1) → Type*} {L : Fin n → Type*}
  [∀ i, Fintype (S i)] [∀ k, Fintype (L k)]

/-- The unique vertex `s ∈ S_0`. -/
noncomputable def sourceVertex (G : HierarchicalGraph S L) : S 0 :=
  (Fintype.card_eq_one_iff.mp G.card_zero).choose

theorem eq_sourceVertex (G : HierarchicalGraph S L) (u : S 0) : u = G.sourceVertex :=
  (Fintype.card_eq_one_iff.mp G.card_zero).choose_spec u

/-- The unique vertex `t ∈ S_n`. -/
noncomputable def targetVertex (G : HierarchicalGraph S L) : S (Fin.last n) :=
  (Fintype.card_eq_one_iff.mp G.card_last).choose

theorem eq_targetVertex (G : HierarchicalGraph S L) (v : S (Fin.last n)) : v = G.targetVertex :=
  (Fintype.card_eq_one_iff.mp G.card_last).choose_spec v

/-- Double-counting identity `|S_k| · d_k^+ = |L_{k+1}|` (`main.tex:842`). -/
theorem card_vertex_mul_degPlus (G : HierarchicalGraph S L) (k : Fin n) :
    Fintype.card (S k.castSucc) * G.degPlus k = Fintype.card (L k) := by
  classical
  have hsum : ∑ u : S k.castSucc, (Finset.univ.filter fun e : L k ↦ G.leftEnd k e = u).card =
      Fintype.card (L k) := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := G.leftEnd k) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hconst : ∀ u : S k.castSucc,
      (Finset.univ.filter fun e : L k ↦ G.leftEnd k e = u).card = G.degPlus k := by
    intro u
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact G.card_leftEnd k u
  simp_rw [hconst] at hsum
  simpa using hsum

/-- Double-counting identity `|S_{k+1}| · d_{k+1}^- = |L_{k+1}|` (`main.tex:842`). -/
theorem card_vertex_mul_degMinus (G : HierarchicalGraph S L) (k : Fin n) :
    Fintype.card (S k.succ) * G.degMinus k = Fintype.card (L k) := by
  classical
  have hsum : ∑ v : S k.succ, (Finset.univ.filter fun e : L k ↦ G.rightEnd k e = v).card =
      Fintype.card (L k) := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := G.rightEnd k) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hconst : ∀ v : S k.succ,
      (Finset.univ.filter fun e : L k ↦ G.rightEnd k e = v).card = G.degMinus k := by
    intro v
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact G.card_rightEnd k v
  simp_rw [hconst] at hsum
  simpa using hsum

/-- Vertices in part `A = ⋃_{i even} S_i` (`main.tex:846`). -/
public abbrev PartA (S : Fin (n + 1) → Type*) := Σ i : EvenLayer n, S i.1

/-- Vertices in part `B = ⋃_{i odd} S_i` (`main.tex:846`). -/
public abbrev PartB (S : Fin (n + 1) → Type*) := Σ i : OddLayer n, S i.1

/-- Total edge set `E = L_1 ⊔ ⋯ ⊔ L_n` (`main.tex:835`). -/
public abbrev TotalEdge (L : Fin n → Type*) := Σ k : Fin n, L k

/-- Layer weights `W_0 = w0`, `W_i = |L_i|` (`1 ≤ i ≤ n`), `W_{n+1} = wLast`
(`main.tex:850-852`). -/
def layerWeight (_G : HierarchicalGraph S L) (w0 wLast : ℝ) (i : ℕ) : ℝ :=
  if hi0 : i = 0 then w0
  else if h : i ≤ n then (Fintype.card (L ⟨i - 1, by omega⟩) : ℝ)
  else if i = n + 1 then wLast
  else 1

theorem layerWeight_zero (G : HierarchicalGraph S L) (w0 wLast : ℝ) :
    G.layerWeight w0 wLast 0 = w0 := by
  simp [layerWeight]

theorem layerWeight_layer (G : HierarchicalGraph S L) (w0 wLast : ℝ) (k : Fin n) :
    G.layerWeight w0 wLast (k.val + 1) = (Fintype.card (L k) : ℝ) := by
  unfold layerWeight
  have h2 : k.val + 1 ≤ n := by omega
  simp [h2]

theorem layerWeight_last (G : HierarchicalGraph S L) (w0 wLast : ℝ) :
    G.layerWeight w0 wLast (n + 1) = wLast := by
  unfold layerWeight
  have h2 : ¬ n + 1 ≤ n := by omega
  simp [h2]

theorem layerWeight_of_gt (G : HierarchicalGraph S L) (w0 wLast : ℝ) {i : ℕ} (hi : n + 1 < i) :
    G.layerWeight w0 wLast i = 1 := by
  unfold layerWeight
  have h0 : i ≠ 0 := by omega
  have hle : ¬ i ≤ n := by omega
  have hne : i ≠ n + 1 := by omega
  simp [h0, hle, hne]

theorem layerWeight_pos (G : HierarchicalGraph S L) {w0 wLast : ℝ} (hw0 : 0 < w0)
    (hwLast : 0 < wLast) (i : ℕ) : 0 < G.layerWeight w0 wLast i := by
  unfold layerWeight
  split_ifs with h0 hn hlast
  · exact hw0
  · exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (G.edge_nonempty _))
  · exact hwLast
  · exact zero_lt_one

/-- The extended bipartite graph `G'` associated to `G` for odd `n`, with unit weights on all
original edges `L_1 ⊔ ⋯ ⊔ L_n` and dangling weights `w0, wLast` (`main.tex:846-852`). -/
noncomputable def toExtendedBipartite (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) :
    WeightedBipartiteGraph (PartA S) (PartB S) (TotalEdge L) where
  src := fun ⟨k, e⟩ ↦
    if hk : Even k.val then
      ⟨⟨k.castSucc, hk⟩, G.leftEnd k e⟩
    else
      ⟨⟨k.succ, by
        rcases Nat.not_even_iff_odd.mp hk with ⟨j, hj⟩
        exact ⟨j + 1, by simp [hj]; omega⟩⟩, G.rightEnd k e⟩
  dst := fun ⟨k, e⟩ ↦
    if hk : Even k.val then
      ⟨⟨k.succ, by
        rcases hk with ⟨j, hj⟩
        exact ⟨j, by simp [hj]; omega⟩⟩, G.rightEnd k e⟩
    else
      ⟨⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩, G.leftEnd k e⟩
  weight _ := 1
  weight_nonneg _ := zero_le_one
  source := ⟨⟨0, Even.zero⟩, G.sourceVertex⟩
  target := ⟨⟨Fin.last n, hn⟩, G.targetVertex⟩
  weightSource := w0
  weightSource_nonneg := hw0
  weightTarget := wLast
  weightTarget_nonneg := hwLast

@[simp]
theorem toExtendedBipartite_weight (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) (e : TotalEdge L) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).weight e = 1 := by rfl

@[simp]
theorem toExtendedBipartite_source (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).source = ⟨⟨0, Even.zero⟩, G.sourceVertex⟩ := by
  rfl

@[simp]
theorem toExtendedBipartite_target (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).target =
      ⟨⟨Fin.last n, hn⟩, G.targetVertex⟩ := by
  rfl

theorem toExtendedBipartite_src_even (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) {k : Fin n} (hk : Even k.val) (e : L k) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).src ⟨k, e⟩ =
      ⟨⟨k.castSucc, hk⟩, G.leftEnd k e⟩ := by
  change (if h : Even k.val then _ else _) = _
  simp [hk]

theorem toExtendedBipartite_src_odd (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) {k : Fin n} (hk : ¬ Even k.val)
    (e : L k) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).src ⟨k, e⟩ =
      ⟨⟨k.succ, by
        rcases Nat.not_even_iff_odd.mp hk with ⟨j, hj⟩
        exact ⟨j + 1, by simp [hj]; omega⟩⟩, G.rightEnd k e⟩ := by
  change (if h : Even k.val then _ else _) = _
  simp [hk]

theorem toExtendedBipartite_dst_even (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) {k : Fin n} (hk : Even k.val) (e : L k) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).dst ⟨k, e⟩ =
      ⟨⟨k.succ, by
        rcases hk with ⟨j, hj⟩
        exact ⟨j, by simp [hj]; omega⟩⟩, G.rightEnd k e⟩ := by
  change (if h : Even k.val then _ else _) = _
  simp [hk]

theorem toExtendedBipartite_dst_odd (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) {k : Fin n} (hk : ¬ Even k.val)
    (e : L k) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).dst ⟨k, e⟩ =
      ⟨⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩, G.leftEnd k e⟩ := by
  change (if h : Even k.val then _ else _) = _
  simp [hk]

/-- The flattened weighted line graph `\bar G'` of `G` (`main.tex:951-960`). -/
def flattenedGraph (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) :
    WeightedBipartiteGraph (EvenLayer n) (OddLayer n) (Fin n) :=
  lineGraph n hn (G.layerWeight w0 wLast) (fun i _ ↦ by
    unfold layerWeight
    split_ifs
    · exact hw0
    · exact Nat.cast_nonneg _
    · exact hwLast
    · exact zero_le_one)

/-- The isometric embedding `WalkSpace (Fin n) →ₗᵢ[ℂ] WalkSpace (TotalEdge L)` mapping `|s⟩ ↦ |s⟩`,
`|t⟩ ↦ |t⟩`, and each flattened edge `|k⟩` to the layer state
`|L_{k+1}⟩ = |L_{k+1}|^{-1/2} ∑_{e ∈ L_{k+1}} |e⟩` (`main.tex:947-950`). -/
noncomputable def flattenEmbed (G : HierarchicalGraph S L) :
    WalkSpace (Fin n) →ₗᵢ[ℂ] WalkSpace (TotalEdge L) where
  toLinearMap :=
    { toFun := fun z ↦
        WithLp.toLp 2
          (WithLp.fst z,
           WithLp.toLp 2 fun ⟨k, _⟩ ↦
             (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
               (WithLp.ofLp (WithLp.snd z)) k)
      map_add' := fun z₁ z₂ ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext rfl ?_
        apply WithLp.ofLp_injective 2
        ext ⟨k, _⟩
        change (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
            ((WithLp.ofLp (WithLp.snd z₁)) k + (WithLp.ofLp (WithLp.snd z₂)) k) =
          (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
            (WithLp.ofLp (WithLp.snd z₁)) k +
          (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
            (WithLp.ofLp (WithLp.snd z₂)) k
        exact mul_add _ _ _
      map_smul' := fun c z ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext rfl ?_
        apply WithLp.ofLp_injective 2
        ext ⟨k, _⟩
        change (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
            (c * (WithLp.ofLp (WithLp.snd z)) k) =
          c * ((((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
            (WithLp.ofLp (WithLp.snd z)) k)
        ring }
  norm_map' := fun z ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖WithLp.fst z‖ ^ 2 +
        ‖WithLp.toLp 2 (fun p : TotalEdge L ↦
          (((Real.sqrt (Fintype.card (L p.1)) : ℝ)⁻¹ : ℝ) : ℂ) *
            (WithLp.ofLp (WithLp.snd z)) p.1)‖ ^ 2 =
      ‖WithLp.fst z‖ ^ 2 + ‖WithLp.snd z‖ ^ 2
    congr 1
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcard_pos : (0 : ℝ) < Fintype.card (L k) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (G.edge_nonempty k))
    change ∑ _e : L k,
        ‖(((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
          (WithLp.ofLp (WithLp.snd z)) k‖ ^ 2 = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hcard_pos.le,
      ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]

/-- Equation `eqn:line1` (`main.tex:972-975`) for part `A`: summing the star states of `G'` over
all vertices in layer `S_i` (`i` even) equals `flattenEmbed (starA Gbar i)`. -/
private theorem sum_starA_layer (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) (i : EvenLayer n) :
    ∑ u : S i.1, (G.toExtendedBipartite hn w0 wLast hw0 hwLast).starA ⟨i, u⟩ =
      G.flattenEmbed ((G.flattenedGraph hn w0 wLast hw0 hwLast).starA i) := by
  classical
  let G' := G.toExtendedBipartite hn w0 wLast hw0 hwLast
  let Gbar := G.flattenedGraph hn w0 wLast hw0 hwLast
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change WithLp.fst (∑ u : S i.1, G'.starA ⟨i, u⟩) = WithLp.fst (Gbar.starA i)
    rw [WeightedBipartiteGraph.walkSpace_fst_sum, Gbar.starA_fst i]
    by_cases hi0 : i = ⟨0, Even.zero⟩
    · subst hi0
      have hterm : ∀ u : S 0, WithLp.fst (G'.starA ⟨⟨0, Even.zero⟩, u⟩) =
          if u = G.sourceVertex then ((Real.sqrt w0 : ℝ) : ℂ) • ketS else 0 := by
        intro u
        rw [G'.starA_fst]
        simp [G', toExtendedBipartite]
      simp [hterm, Gbar, flattenedGraph, layerWeight_zero]
    · have hterm : ∀ u : S i.1, WithLp.fst (G'.starA ⟨i, u⟩) = 0 := by
        intro u
        rw [G'.starA_fst]
        have hne : (⟨i, u⟩ : PartA S) ≠ G'.source := by
          intro h
          exact hi0 (congrArg Sigma.fst h)
        simp [hne]
      simp [hterm, hi0, Gbar, flattenedGraph]
  · apply WithLp.ofLp_injective 2
    ext ⟨k, e⟩
    change (WithLp.ofLp (WithLp.snd (∑ u : S i.1, G'.starA ⟨i, u⟩))) ⟨k, e⟩ =
      (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
        (WithLp.ofLp (WithLp.snd (Gbar.starA i))) k
    rw [WeightedBipartiteGraph.walkSpace_snd_sum, WithLp.ofLp_sum, Finset.sum_apply,
      Gbar.starA_snd_apply]
    have hcard_pos : 0 < Real.sqrt (Fintype.card (L k)) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (G.edge_nonempty k)))
    have hbar_w : Gbar.weight k = (Fintype.card (L k) : ℝ) := by
      simp [Gbar, flattenedGraph, layerWeight_layer]
    have hsrc_fst : (G'.src ⟨k, e⟩).1 = Gbar.src k := by
      apply Subtype.ext
      change ((G'.src ⟨k, e⟩).1).1 = (Gbar.src k).1
      rw [show Gbar = lineGraph n hn (G.layerWeight w0 wLast) _ from rfl, lineGraph_src_val]
      unfold G' toExtendedBipartite
      dsimp only
      split_ifs <;> rfl
    by_cases hmatch : Gbar.src k = i
    · have hterm : ∀ u : S i.1, (WithLp.ofLp (WithLp.snd (G'.starA ⟨i, u⟩))) ⟨k, e⟩ =
          if (⟨i, u⟩ : PartA S) = G'.src ⟨k, e⟩ then (1 : ℂ) else 0 := by
        intro u
        rw [G'.starA_snd_apply]
        have hw1 : G'.weight ⟨k, e⟩ = 1 := rfl
        by_cases h : G'.src ⟨k, e⟩ = ⟨i, u⟩
        · simp [h, hw1]
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      have hex : ∃ u₀ : S i.1, (⟨i, u₀⟩ : PartA S) = G'.src ⟨k, e⟩ := by
        rcases h : G'.src ⟨k, e⟩ with ⟨i', u'⟩
        have hii' : i' = i := by rw [← hmatch, ← hsrc_fst, h]
        subst hii'
        exact ⟨u', rfl⟩
      rcases hex with ⟨u₀, hu₀⟩
      have hterm2 : ∀ u : S i.1, (if (⟨i, u⟩ : PartA S) = G'.src ⟨k, e⟩ then (1 : ℂ) else 0) =
          if u = u₀ then 1 else 0 := by
        intro u
        rw [← hu₀]
        simp
      simp_rw [hterm2]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmatch, hbar_w]
      exact_mod_cast (inv_mul_cancel₀ hcard_pos.ne').symm
    · have hterm : ∀ u : S i.1, (WithLp.ofLp (WithLp.snd (G'.starA ⟨i, u⟩))) ⟨k, e⟩ = 0 := by
        intro u
        rw [G'.starA_snd_apply]
        have hne : G'.src ⟨k, e⟩ ≠ ⟨i, u⟩ := by
          intro h
          have := congrArg Sigma.fst h
          rw [hsrc_fst] at this
          exact hmatch this
        simp [hne]
      simp [hterm, hmatch]

/-- Equation `eqn:line1` (`main.tex:972-975`) for part `B`: summing the star states of `G'` over
all vertices in layer `S_i` (`i` odd) equals `flattenEmbed (starB Gbar i)`. -/
private theorem sum_starB_layer (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) (i : OddLayer n) :
    ∑ v : S i.1, (G.toExtendedBipartite hn w0 wLast hw0 hwLast).starB ⟨i, v⟩ =
      G.flattenEmbed ((G.flattenedGraph hn w0 wLast hw0 hwLast).starB i) := by
  classical
  let G' := G.toExtendedBipartite hn w0 wLast hw0 hwLast
  let Gbar := G.flattenedGraph hn w0 wLast hw0 hwLast
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change WithLp.fst (∑ v : S i.1, G'.starB ⟨i, v⟩) = WithLp.fst (Gbar.starB i)
    rw [WeightedBipartiteGraph.walkSpace_fst_sum, Gbar.starB_fst i]
    by_cases hil : i = ⟨Fin.last n, hn⟩
    · subst hil
      have hterm : ∀ v : S (Fin.last n), WithLp.fst (G'.starB ⟨⟨Fin.last n, hn⟩, v⟩) =
          if v = G.targetVertex then ((Real.sqrt wLast : ℝ) : ℂ) • ketT else 0 := by
        intro v
        rw [G'.starB_fst]
        simp [G', toExtendedBipartite]
      simp [hterm, Gbar, flattenedGraph, layerWeight_last]
    · have hterm : ∀ v : S i.1, WithLp.fst (G'.starB ⟨i, v⟩) = 0 := by
        intro v
        rw [G'.starB_fst]
        have hne : (⟨i, v⟩ : PartB S) ≠ G'.target := by
          intro h
          exact hil (congrArg Sigma.fst h)
        simp [hne]
      simp [hterm, hil, Gbar, flattenedGraph]
  · apply WithLp.ofLp_injective 2
    ext ⟨k, e⟩
    change (WithLp.ofLp (WithLp.snd (∑ v : S i.1, G'.starB ⟨i, v⟩))) ⟨k, e⟩ =
      (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
        (WithLp.ofLp (WithLp.snd (Gbar.starB i))) k
    rw [WeightedBipartiteGraph.walkSpace_snd_sum, WithLp.ofLp_sum, Finset.sum_apply,
      Gbar.starB_snd_apply]
    have hcard_pos : 0 < Real.sqrt (Fintype.card (L k)) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (G.edge_nonempty k)))
    have hbar_w : Gbar.weight k = (Fintype.card (L k) : ℝ) := by
      simp [Gbar, flattenedGraph, layerWeight_layer]
    have hdst_fst : (G'.dst ⟨k, e⟩).1 = Gbar.dst k := by
      apply Subtype.ext
      change ((G'.dst ⟨k, e⟩).1).1 = (Gbar.dst k).1
      rw [show Gbar = lineGraph n hn (G.layerWeight w0 wLast) _ from rfl, lineGraph_dst_val]
      unfold G' toExtendedBipartite
      dsimp only
      split_ifs <;> rfl
    by_cases hmatch : Gbar.dst k = i
    · have hterm : ∀ v : S i.1, (WithLp.ofLp (WithLp.snd (G'.starB ⟨i, v⟩))) ⟨k, e⟩ =
          if (⟨i, v⟩ : PartB S) = G'.dst ⟨k, e⟩ then (1 : ℂ) else 0 := by
        intro v
        rw [G'.starB_snd_apply]
        have hw1 : G'.weight ⟨k, e⟩ = 1 := rfl
        by_cases h : G'.dst ⟨k, e⟩ = ⟨i, v⟩
        · simp [h, hw1]
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      have hex : ∃ v₀ : S i.1, (⟨i, v₀⟩ : PartB S) = G'.dst ⟨k, e⟩ := by
        rcases h : G'.dst ⟨k, e⟩ with ⟨i', v'⟩
        have hii' : i' = i := by rw [← hmatch, ← hdst_fst, h]
        subst hii'
        exact ⟨v', rfl⟩
      rcases hex with ⟨v₀, hv₀⟩
      have hterm2 : ∀ v : S i.1, (if (⟨i, v⟩ : PartB S) = G'.dst ⟨k, e⟩ then (1 : ℂ) else 0) =
          if v = v₀ then 1 else 0 := by
        intro v
        rw [← hv₀]
        simp
      simp_rw [hterm2]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmatch, hbar_w]
      exact_mod_cast (inv_mul_cancel₀ hcard_pos.ne').symm
    · have hterm : ∀ v : S i.1, (WithLp.ofLp (WithLp.snd (G'.starB ⟨i, v⟩))) ⟨k, e⟩ = 0 := by
        intro v
        rw [G'.starB_snd_apply]
        have hne : G'.dst ⟨k, e⟩ ≠ ⟨i, v⟩ := by
          intro h
          have := congrArg Sigma.fst h
          rw [hdst_fst] at this
          exact hmatch this
        simp [hne]
      simp [hterm, hmatch]

/-- Key symmetry lemma (`main.tex:993`): for every vertex `u ∈ S_i` (`i` even) and every flattened
vector `z`, `|S_i| * ⟪ψ_u(G'), flattenEmbed z⟫ = ⟪ψ_{s_i}(Gbar'), z⟫`. -/
private theorem inner_starA_flattenEmbed (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast)
    (i : EvenLayer n) (u : S i.1) (z : WalkSpace (Fin n)) :
    ((Fintype.card (S i.1) : ℝ) : ℂ) *
        ⟪(G.toExtendedBipartite hn w0 wLast hw0 hwLast).starA ⟨i, u⟩, G.flattenEmbed z⟫_ℂ =
      ⟪(G.flattenedGraph hn w0 wLast hw0 hwLast).starA i, z⟫_ℂ := by
  classical
  let G' := G.toExtendedBipartite hn w0 wLast hw0 hwLast
  let Gbar := G.flattenedGraph hn w0 wLast hw0 hwLast
  have hinner_const : ∀ u₁ u₂ : S i.1,
      ⟪G'.starA ⟨i, u₁⟩, G.flattenEmbed z⟫_ℂ = ⟪G'.starA ⟨i, u₂⟩, G.flattenEmbed z⟫_ℂ := by
    intro u₁ u₂
    rw [G'.inner_starA, G'.inner_starA]
    congr 1
    · by_cases hi0 : i = ⟨0, Even.zero⟩
      · subst hi0
        have h1 : u₁ = G.sourceVertex := G.eq_sourceVertex u₁
        have h2 : u₂ = G.sourceVertex := G.eq_sourceVertex u₂
        subst h1; subst h2; rfl
      · have h1 : (⟨i, u₁⟩ : PartA S) ≠ G'.source := fun h ↦ hi0 (congrArg Sigma.fst h)
        have h2 : (⟨i, u₂⟩ : PartA S) ≠ G'.source := fun h ↦ hi0 (congrArg Sigma.fst h)
        simp [h1, h2]
    · rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlayer : ∀ (u₀ : S i.1),
          ∑ e : L k, (if G'.src ⟨k, e⟩ = ⟨i, u₀⟩ then
              ((Real.sqrt (G'.weight ⟨k, e⟩) : ℝ) : ℂ) *
                (WithLp.ofLp (WithLp.snd (G.flattenEmbed z))) ⟨k, e⟩
            else 0) =
          ((Finset.univ.filter fun e : L k ↦ G'.src ⟨k, e⟩ = ⟨i, u₀⟩).card : ℂ) *
            ((((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd z)) k) := by
        intro u₀
        rw [← Finset.sum_filter]
        have hval : ∀ e : L k,
            ((Real.sqrt (G'.weight ⟨k, e⟩) : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd (G.flattenEmbed z))) ⟨k, e⟩ =
            (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd z)) k := by
          intro e
          change ((Real.sqrt 1 : ℝ) : ℂ) *
            ((((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd z)) k) = _
          simp
        simp_rw [hval]
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hlayer u₁, hlayer u₂]
      congr 1
      have hcard_eq :
          (Finset.univ.filter fun e : L k ↦ G'.src ⟨k, e⟩ = ⟨i, u₁⟩).card =
          (Finset.univ.filter fun e : L k ↦ G'.src ⟨k, e⟩ = ⟨i, u₂⟩).card := by
        unfold G' toExtendedBipartite
        dsimp only
        split_ifs with hk
        · by_cases hi : (⟨k.castSucc, hk⟩ : EvenLayer n) = i
          · subst hi
            have h1 : (Finset.univ.filter fun e : L k ↦
                (⟨⟨k.castSucc, hk⟩, G.leftEnd k e⟩ : PartA S) = ⟨⟨k.castSucc, hk⟩, u₁⟩).card =
                G.degPlus k := by
              have : (Finset.univ.filter fun e : L k ↦
                  (⟨⟨k.castSucc, hk⟩, G.leftEnd k e⟩ : PartA S) = ⟨⟨k.castSucc, hk⟩, u₁⟩) =
                  (Finset.univ.filter fun e : L k ↦ G.leftEnd k e = u₁) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact G.card_leftEnd k u₁
            have h2 : (Finset.univ.filter fun e : L k ↦
                (⟨⟨k.castSucc, hk⟩, G.leftEnd k e⟩ : PartA S) = ⟨⟨k.castSucc, hk⟩, u₂⟩).card =
                G.degPlus k := by
              have : (Finset.univ.filter fun e : L k ↦
                  (⟨⟨k.castSucc, hk⟩, G.leftEnd k e⟩ : PartA S) = ⟨⟨k.castSucc, hk⟩, u₂⟩) =
                  (Finset.univ.filter fun e : L k ↦ G.leftEnd k e = u₂) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact G.card_leftEnd k u₂
            rw [h1, h2]
          · have h1 : ∀ e : L k, (⟨⟨k.castSucc, hk⟩, G.leftEnd k e⟩ : PartA S) ≠ ⟨i, u₁⟩ :=
              fun e h ↦ hi (congrArg Sigma.fst h)
            have h2 : ∀ e : L k, (⟨⟨k.castSucc, hk⟩, G.leftEnd k e⟩ : PartA S) ≠ ⟨i, u₂⟩ :=
              fun e h ↦ hi (congrArg Sigma.fst h)
            simp [h1, h2]
        · have hev : Even k.succ.val := by
            rcases Nat.not_even_iff_odd.mp hk with ⟨j, hj⟩
            exact ⟨j + 1, by simp [hj]; omega⟩
          by_cases hi : (⟨k.succ, hev⟩ : EvenLayer n) = i
          · subst hi
            have h1 : (Finset.univ.filter fun e : L k ↦
                (⟨⟨k.succ, hev⟩, G.rightEnd k e⟩ : PartA S) = ⟨⟨k.succ, hev⟩, u₁⟩).card =
                G.degMinus k := by
              have : (Finset.univ.filter fun e : L k ↦
                  (⟨⟨k.succ, hev⟩, G.rightEnd k e⟩ : PartA S) = ⟨⟨k.succ, hev⟩, u₁⟩) =
                  (Finset.univ.filter fun e : L k ↦ G.rightEnd k e = u₁) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact G.card_rightEnd k u₁
            have h2 : (Finset.univ.filter fun e : L k ↦
                (⟨⟨k.succ, hev⟩, G.rightEnd k e⟩ : PartA S) = ⟨⟨k.succ, hev⟩, u₂⟩).card =
                G.degMinus k := by
              have : (Finset.univ.filter fun e : L k ↦
                  (⟨⟨k.succ, hev⟩, G.rightEnd k e⟩ : PartA S) = ⟨⟨k.succ, hev⟩, u₂⟩) =
                  (Finset.univ.filter fun e : L k ↦ G.rightEnd k e = u₂) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact G.card_rightEnd k u₂
            rw [h1, h2]
          · have h1 : ∀ e : L k, (⟨⟨k.succ, hev⟩, G.rightEnd k e⟩ : PartA S) ≠ ⟨i, u₁⟩ :=
              fun e h ↦ hi (congrArg Sigma.fst h)
            have h2 : ∀ e : L k, (⟨⟨k.succ, hev⟩, G.rightEnd k e⟩ : PartA S) ≠ ⟨i, u₂⟩ :=
              fun e h ↦ hi (congrArg Sigma.fst h)
            simp [h1, h2]
      exact_mod_cast hcard_eq
  calc
    ((Fintype.card (S i.1) : ℝ) : ℂ) * ⟪G'.starA ⟨i, u⟩, G.flattenEmbed z⟫_ℂ
        = ∑ u' : S i.1, ⟪G'.starA ⟨i, u'⟩, G.flattenEmbed z⟫_ℂ := by
          have h : ∀ u' : S i.1, ⟪G'.starA ⟨i, u'⟩, G.flattenEmbed z⟫_ℂ =
              ⟪G'.starA ⟨i, u⟩, G.flattenEmbed z⟫_ℂ := fun u' ↦ hinner_const u' u
          simp_rw [h]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp
    _ = ⟪∑ u' : S i.1, G'.starA ⟨i, u'⟩, G.flattenEmbed z⟫_ℂ := (sum_inner _ _ _).symm
    _ = ⟪G.flattenEmbed (Gbar.starA i), G.flattenEmbed z⟫_ℂ := by
          rw [G.sum_starA_layer hn w0 wLast hw0 hwLast i]
    _ = ⟪Gbar.starA i, z⟫_ℂ := G.flattenEmbed.inner_map_map _ _

/-- Key symmetry lemma (`main.tex:993`): for every vertex `v ∈ S_i` (`i` odd) and every flattened
vector `z`, `|S_i| * ⟪ψ_v(G'), flattenEmbed z⟫ = ⟪ψ_{s_i}(Gbar'), z⟫`. -/
private theorem inner_starB_flattenEmbed (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast)
    (i : OddLayer n) (v : S i.1) (z : WalkSpace (Fin n)) :
    ((Fintype.card (S i.1) : ℝ) : ℂ) *
        ⟪(G.toExtendedBipartite hn w0 wLast hw0 hwLast).starB ⟨i, v⟩, G.flattenEmbed z⟫_ℂ =
      ⟪(G.flattenedGraph hn w0 wLast hw0 hwLast).starB i, z⟫_ℂ := by
  classical
  let G' := G.toExtendedBipartite hn w0 wLast hw0 hwLast
  let Gbar := G.flattenedGraph hn w0 wLast hw0 hwLast
  have hinner_const : ∀ v₁ v₂ : S i.1,
      ⟪G'.starB ⟨i, v₁⟩, G.flattenEmbed z⟫_ℂ = ⟪G'.starB ⟨i, v₂⟩, G.flattenEmbed z⟫_ℂ := by
    intro v₁ v₂
    rw [G'.inner_starB, G'.inner_starB]
    congr 1
    · by_cases hil : i = ⟨Fin.last n, hn⟩
      · subst hil
        have h1 : v₁ = G.targetVertex := G.eq_targetVertex v₁
        have h2 : v₂ = G.targetVertex := G.eq_targetVertex v₂
        subst h1; subst h2; rfl
      · have h1 : (⟨i, v₁⟩ : PartB S) ≠ G'.target := fun h ↦ hil (congrArg Sigma.fst h)
        have h2 : (⟨i, v₂⟩ : PartB S) ≠ G'.target := fun h ↦ hil (congrArg Sigma.fst h)
        simp [h1, h2]
    · rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlayer : ∀ (v₀ : S i.1),
          ∑ e : L k, (if G'.dst ⟨k, e⟩ = ⟨i, v₀⟩ then
              ((Real.sqrt (G'.weight ⟨k, e⟩) : ℝ) : ℂ) *
                (WithLp.ofLp (WithLp.snd (G.flattenEmbed z))) ⟨k, e⟩
            else 0) =
          ((Finset.univ.filter fun e : L k ↦ G'.dst ⟨k, e⟩ = ⟨i, v₀⟩).card : ℂ) *
            ((((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd z)) k) := by
        intro v₀
        rw [← Finset.sum_filter]
        have hval : ∀ e : L k,
            ((Real.sqrt (G'.weight ⟨k, e⟩) : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd (G.flattenEmbed z))) ⟨k, e⟩ =
            (((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd z)) k := by
          intro e
          change ((Real.sqrt 1 : ℝ) : ℂ) *
            ((((Real.sqrt (Fintype.card (L k)) : ℝ)⁻¹ : ℝ) : ℂ) *
              (WithLp.ofLp (WithLp.snd z)) k) = _
          simp
        simp_rw [hval]
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hlayer v₁, hlayer v₂]
      congr 1
      have hcard_eq :
          (Finset.univ.filter fun e : L k ↦ G'.dst ⟨k, e⟩ = ⟨i, v₁⟩).card =
          (Finset.univ.filter fun e : L k ↦ G'.dst ⟨k, e⟩ = ⟨i, v₂⟩).card := by
        unfold G' toExtendedBipartite
        dsimp only
        split_ifs with hk
        · have hodd : Odd k.succ.val := by
            rcases hk with ⟨j, hj⟩
            exact ⟨j, by simp [hj]; omega⟩
          by_cases hi : (⟨k.succ, hodd⟩ : OddLayer n) = i
          · subst hi
            have h1 : (Finset.univ.filter fun e : L k ↦
                (⟨⟨k.succ, hodd⟩, G.rightEnd k e⟩ : PartB S) = ⟨⟨k.succ, hodd⟩, v₁⟩).card =
                G.degMinus k := by
              have : (Finset.univ.filter fun e : L k ↦
                  (⟨⟨k.succ, hodd⟩, G.rightEnd k e⟩ : PartB S) = ⟨⟨k.succ, hodd⟩, v₁⟩) =
                  (Finset.univ.filter fun e : L k ↦ G.rightEnd k e = v₁) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact G.card_rightEnd k v₁
            have h2 : (Finset.univ.filter fun e : L k ↦
                (⟨⟨k.succ, hodd⟩, G.rightEnd k e⟩ : PartB S) = ⟨⟨k.succ, hodd⟩, v₂⟩).card =
                G.degMinus k := by
              have : (Finset.univ.filter fun e : L k ↦
                  (⟨⟨k.succ, hodd⟩, G.rightEnd k e⟩ : PartB S) = ⟨⟨k.succ, hodd⟩, v₂⟩) =
                  (Finset.univ.filter fun e : L k ↦ G.rightEnd k e = v₂) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact G.card_rightEnd k v₂
            rw [h1, h2]
          · have h1 : ∀ e : L k, (⟨⟨k.succ, hodd⟩, G.rightEnd k e⟩ : PartB S) ≠ ⟨i, v₁⟩ :=
              fun e h ↦ hi (congrArg Sigma.fst h)
            have h2 : ∀ e : L k, (⟨⟨k.succ, hodd⟩, G.rightEnd k e⟩ : PartB S) ≠ ⟨i, v₂⟩ :=
              fun e h ↦ hi (congrArg Sigma.fst h)
            simp [h1, h2]
        · have hodd : Odd k.val := Nat.not_even_iff_odd.mp hk
          by_cases hi : (⟨k.castSucc, hodd⟩ : OddLayer n) = i
          · subst hi
            have h1 : (Finset.univ.filter fun e : L k ↦
                (⟨⟨k.castSucc, hodd⟩, G.leftEnd k e⟩ : PartB S) = ⟨⟨k.castSucc, hodd⟩, v₁⟩).card =
                G.degPlus k := by
              have : (Finset.univ.filter fun e : L k ↦
                  (⟨⟨k.castSucc, hodd⟩, G.leftEnd k e⟩ : PartB S) = ⟨⟨k.castSucc, hodd⟩, v₁⟩) =
                  (Finset.univ.filter fun e : L k ↦ G.leftEnd k e = v₁) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact G.card_leftEnd k v₁
            have h2 : (Finset.univ.filter fun e : L k ↦
                (⟨⟨k.castSucc, hodd⟩, G.leftEnd k e⟩ : PartB S) = ⟨⟨k.castSucc, hodd⟩, v₂⟩).card =
                G.degPlus k := by
              have : (Finset.univ.filter fun e : L k ↦
                  (⟨⟨k.castSucc, hodd⟩, G.leftEnd k e⟩ : PartB S) = ⟨⟨k.castSucc, hodd⟩, v₂⟩) =
                  (Finset.univ.filter fun e : L k ↦ G.leftEnd k e = v₂) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact G.card_leftEnd k v₂
            rw [h1, h2]
          · have h1 : ∀ e : L k, (⟨⟨k.castSucc, hodd⟩, G.leftEnd k e⟩ : PartB S) ≠ ⟨i, v₁⟩ :=
              fun e h ↦ hi (congrArg Sigma.fst h)
            have h2 : ∀ e : L k, (⟨⟨k.castSucc, hodd⟩, G.leftEnd k e⟩ : PartB S) ≠ ⟨i, v₂⟩ :=
              fun e h ↦ hi (congrArg Sigma.fst h)
            simp [h1, h2]
      exact_mod_cast hcard_eq
  calc
    ((Fintype.card (S i.1) : ℝ) : ℂ) * ⟪G'.starB ⟨i, v⟩, G.flattenEmbed z⟫_ℂ
        = ∑ v' : S i.1, ⟪G'.starB ⟨i, v'⟩, G.flattenEmbed z⟫_ℂ := by
          have h : ∀ v' : S i.1, ⟪G'.starB ⟨i, v'⟩, G.flattenEmbed z⟫_ℂ =
              ⟪G'.starB ⟨i, v⟩, G.flattenEmbed z⟫_ℂ := fun v' ↦ hinner_const v' v
          simp_rw [h]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp
    _ = ⟪∑ v' : S i.1, G'.starB ⟨i, v'⟩, G.flattenEmbed z⟫_ℂ := (sum_inner _ _ _).symm
    _ = ⟪G.flattenEmbed (Gbar.starB i), G.flattenEmbed z⟫_ℂ := by
          rw [G.sum_starB_layer hn w0 wLast hw0 hwLast i]
    _ = ⟪Gbar.starB i, z⟫_ℂ := G.flattenEmbed.inner_map_map _ _

/-- **Proposition 9 (part A)** (`prp:flat`, `main.tex:963-996`):
`R_A(G')` restricted to the flattened subspace `range(flattenEmbed) = span {|L_0⟩, …, |L_{n+1}⟩}`
coincides with `R_{\bar A}(\bar G')`. -/
theorem reflectA_flattenEmbed (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) (z : WalkSpace (Fin n)) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).reflectA (G.flattenEmbed z) =
      G.flattenEmbed ((G.flattenedGraph hn w0 wLast hw0 hwLast).reflectA z) := by
  let G' := G.toExtendedBipartite hn w0 wLast hw0 hwLast
  let Gbar := G.flattenedGraph hn w0 wLast hw0 hwLast
  let p := Gbar.spanA.starProjection z
  let q := z - p
  have hp : p ∈ Gbar.spanA := Submodule.starProjection_apply_mem Gbar.spanA z
  have hq : q ∈ Gbar.spanAᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hz : z = p + q := (add_sub_cancel p z).symm
  have hp' : G.flattenEmbed p ∈ G'.spanA := by
    have hle : Gbar.spanA ≤ G'.spanA.comap G.flattenEmbed.toLinearMap := by
      rw [Gbar.spanA_le_iff]
      intro i
      rw [Submodule.mem_comap]
      change G.flattenEmbed (Gbar.starA i) ∈ G'.spanA
      rw [← G.sum_starA_layer hn w0 wLast hw0 hwLast i]
      exact Submodule.sum_mem _ fun u _ ↦ G'.starA_mem_spanA ⟨i, u⟩
    exact hle hp
  have hq' : G.flattenEmbed q ∈ G'.spanAᗮ := by
    rw [G'.mem_spanA_orthogonal_iff]
    rintro ⟨i, u⟩
    have hcard_ne : ((Fintype.card (S i.1) : ℝ) : ℂ) ≠ 0 := by
      have hpos : 0 < Fintype.card (S i.1) := Fintype.card_pos_iff.mpr ⟨u⟩
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
    have heq := G.inner_starA_flattenEmbed hn w0 wLast hw0 hwLast i u q
    have hzero : ⟪Gbar.starA i, q⟫_ℂ = 0 := (Gbar.mem_spanA_orthogonal_iff q).mp hq i
    rw [hzero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hcard_ne
  rw [hz, map_add, map_add, map_add,
    G'.reflectA_of_mem_spanA hp', G'.reflectA_of_mem_orthogonal hq',
    Gbar.reflectA_of_mem_spanA hp, Gbar.reflectA_of_mem_orthogonal hq, map_add, map_neg]

/-- **Proposition 9 (part B)** (`prp:flat`, `main.tex:963-996`):
`R_B(G')` restricted to the flattened subspace `range(flattenEmbed) = span {|L_0⟩, …, |L_{n+1}⟩}`
coincides with `R_{\bar B}(\bar G')`. -/
theorem reflectB_flattenEmbed (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) (z : WalkSpace (Fin n)) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).reflectB (G.flattenEmbed z) =
      G.flattenEmbed ((G.flattenedGraph hn w0 wLast hw0 hwLast).reflectB z) := by
  let G' := G.toExtendedBipartite hn w0 wLast hw0 hwLast
  let Gbar := G.flattenedGraph hn w0 wLast hw0 hwLast
  let p := Gbar.spanB.starProjection z
  let q := z - p
  have hp : p ∈ Gbar.spanB := Submodule.starProjection_apply_mem Gbar.spanB z
  have hq : q ∈ Gbar.spanBᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hz : z = p + q := (add_sub_cancel p z).symm
  have hp' : G.flattenEmbed p ∈ G'.spanB := by
    have hle : Gbar.spanB ≤ G'.spanB.comap G.flattenEmbed.toLinearMap := by
      rw [Gbar.spanB_le_iff]
      intro i
      rw [Submodule.mem_comap]
      change G.flattenEmbed (Gbar.starB i) ∈ G'.spanB
      rw [← G.sum_starB_layer hn w0 wLast hw0 hwLast i]
      exact Submodule.sum_mem _ fun v _ ↦ G'.starB_mem_spanB ⟨i, v⟩
    exact hle hp
  have hq' : G.flattenEmbed q ∈ G'.spanBᗮ := by
    rw [G'.mem_spanB_orthogonal_iff]
    rintro ⟨i, v⟩
    have hcard_ne : ((Fintype.card (S i.1) : ℝ) : ℂ) ≠ 0 := by
      have hpos : 0 < Fintype.card (S i.1) := Fintype.card_pos_iff.mpr ⟨v⟩
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
    have heq := G.inner_starB_flattenEmbed hn w0 wLast hw0 hwLast i v q
    have hzero : ⟪Gbar.starB i, q⟫_ℂ = 0 := (Gbar.mem_spanB_orthogonal_iff q).mp hq i
    rw [hzero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hcard_ne
  rw [hz, map_add, map_add, map_add,
    G'.reflectB_of_mem_spanB hp', G'.reflectB_of_mem_orthogonal hq',
    Gbar.reflectB_of_mem_spanB hp, Gbar.reflectB_of_mem_orthogonal hq, map_add, map_neg]

theorem walkStep_flattenEmbed (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) (z : WalkSpace (Fin n)) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).walkStep (G.flattenEmbed z) =
      G.flattenEmbed ((G.flattenedGraph hn w0 wLast hw0 hwLast).walkStep z) := by
  rw [WeightedBipartiteGraph.walkStep_apply, WeightedBipartiteGraph.walkStep_apply,
    G.reflectA_flattenEmbed, G.reflectB_flattenEmbed]

theorem negWalkStep_flattenEmbed (G : HierarchicalGraph S L) (hn : Odd n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) (z : WalkSpace (Fin n)) :
    (G.toExtendedBipartite hn w0 wLast hw0 hwLast).negWalkStep (G.flattenEmbed z) =
      G.flattenEmbed ((G.flattenedGraph hn w0 wLast hw0 hwLast).negWalkStep z) := by
  rw [WeightedBipartiteGraph.negWalkStep_apply, WeightedBipartiteGraph.negWalkStep_apply,
    G.walkStep_flattenEmbed, map_neg]

/-- **Theorem 8** (`thm:hierarchical`, `main.tex:864-872`):
Let `G'` be an extended 1-dimensional hierarchical graph of odd length `n` with positive dangling
weights `W_0 = w0`, `W_{n+1} = wLast` satisfying `C_{n+1} = 1`, and let `U = R_B R_A` be one step
of the quantum walk on `G'`. Then `-U` transduces `|s⟩` into `(-1)^{(n+1)/2} |t⟩` with
transduction complexity at most `(1/2) ∑_{k=1}^n (C_k + 1 / C_k)`. -/
theorem hierarchical_negWalkStep_transduces (G : HierarchicalGraph S L) (hn : Odd n)
    {w0 wLast : ℝ} (hw0 : 0 < w0) (hwLast : 0 < wLast)
    (hC : ratioC (G.layerWeight w0 wLast) (n + 1) = 1) :
    let G' := G.toExtendedBipartite hn w0 wLast hw0.le hwLast.le
    let σ : ℂ := (-1 : ℂ) ^ ((n + 1) / 2)
    Transduces G'.negWalkStep ketS (σ • ketT) ∧
      transductionComplexity G'.negWalkStep ketS ≤
        (1 / 2 : ℝ) * ∑ k : Fin n,
          (ratioC (G.layerWeight w0 wLast) (k.val + 1) +
            (ratioC (G.layerWeight w0 wLast) (k.val + 1))⁻¹) := by
  intro G' σ
  have hWpos : ∀ i ≤ n + 1, 0 < G.layerWeight w0 wLast i :=
    fun i _ ↦ G.layerWeight_pos hw0 hwLast i
  rcases lineGraph_negWalkStep_isTransduction hn (G.layerWeight w0 wLast) hWpos hC with
    ⟨vbar, hvbar_trans, hvbar_norm⟩
  let v : EuclideanSpace ℂ (TotalEdge L) :=
    WithLp.snd (G.flattenEmbed (WithLp.toLp 2 (0, vbar)))
  have hlift : ∀ p : PublicSpace,
      G.flattenEmbed (WithLp.toLp 2 (p, vbar)) = WithLp.toLp 2 (p, v) := by
    intro p
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl rfl
  have hv_trans : IsTransduction G'.negWalkStep ketS (σ • ketT) v := by
    rw [isTransduction_iff] at hvbar_trans ⊢
    rw [← hlift ketS, ← hlift (σ • ketT), G.negWalkStep_flattenEmbed]
    exact congrArg G.flattenEmbed hvbar_trans
  have hv_norm : ‖v‖ = ‖vbar‖ := by
    have hnorm := G.flattenEmbed.norm_map (WithLp.toLp 2 ((0 : PublicSpace), vbar))
    rw [hlift 0, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hnorm
    change ‖(0 : PublicSpace)‖ ^ 2 + ‖v‖ ^ 2 = ‖(0 : PublicSpace)‖ ^ 2 + ‖vbar‖ ^ 2 at hnorm
    have hsq : ‖v‖ ^ 2 = ‖vbar‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg vbar)).mp hsq
  refine ⟨(transduces_iff_exists _ _ _).mpr ⟨v, hv_trans⟩, ?_⟩
  calc
    transductionComplexity G'.negWalkStep ketS ≤ ‖v‖ ^ 2 :=
      transductionComplexity_le_of_isTransduction hv_trans
    _ = ‖vbar‖ ^ 2 := by rw [hv_norm]
    _ ≤ (1 / 2 : ℝ) * ∑ k : Fin n,
          (ratioC (G.layerWeight w0 wLast) (k.val + 1) +
            (ratioC (G.layerWeight w0 wLast) (k.val + 1))⁻¹) := hvbar_norm

end HierarchicalGraph

end Papers.arxiv_2404_19476

end
