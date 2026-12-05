module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Siqing Li, Xin Cao, Won-Yong
   Shin, "Faithful and Accurate Self-Attention Attribution for Message Passing Neural Networks
   via the Computation Tree Viewpoint", arXiv:2406.04612 (v2), https://arxiv.org/abs/2406.04612.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04612.Flows
public import Mathlib.Data.Matrix.Mul

/-!
# Self-Attention Attribution (`GAtt`) and Practical Matrix Computation

This module formalizes Definitions 2.3 and 2.4, Section 2.3, and Proposition 2.5 of Yong-Min Shin,
Siqing Li, Xin Cao, and Won-Yong Shin, *"Faithful and Accurate Self-Attention Attribution for
Message Passing Neural Networks via the Computation Tree Viewpoint"* (`arXiv:2406.04612v2`):

1. **Attention matrices and attention flows (`gatLayerMatrix`, `attentionFlow`)**: models layer-$l$
   attention matrices $\mathbf{A}(l)$ under the paper's entry convention
   $[\mathbf{A}(l)]_{j,i} = \alpha_{i,j}^l$, defines the attention flow
   $\alpha[\lambda_{v_0,v_1,w}^m] = [\alpha_{v_0,v_1}^{L-m+1}, \dots, \alpha_{*,w}^L]$, and proves
   the `1`-indexed position formula $\alpha[\lambda](k) = \alpha_{v_{k-1},v_k}^{L-m+k}$ alongside
   head-prepending and tail-appending decomposition lemmas.
2. **Edge attribution `GAtt` (`contribAdjust`, `firstAttentionWeight`, `gatt`)**: formalizes the
   contribution-adjustment factor $C(\alpha[\lambda]) = \prod_{2 \le k \le m} \alpha[\lambda](k)$
   ($1$ when $m = 1$) and the edge attribution score
   $\phi_{i,j}^v = \sum_{m'=1}^L \sum_{\lambda \in \Lambda_v^{m'}(e_{i,j})}
   C(\alpha[\lambda])\alpha[\lambda](1)$.
3. **Practical matrix-product computation (`cumulAttention`, Proposition 2.5)**: defines the
   cumulative attention matrix $\mathbf{C}_L(k) = \mathbf{A}(L)\mathbf{A}(L-1)\cdots
   \mathbf{A}(L-k+1)$ ($\mathbf{I}$ for $k = 0$), proves its walk-sum expansion over
   `D.finsetWalkLength`, and establishes Proposition 2.5
   ($\phi_{i,j}^v = \sum_{m=1}^L [\mathbf{C}_L(L-m)]_{v,j}[\mathbf{A}(m)]_{j,i}$) together with
   sharpness of the graph-support condition on $\mathbf{A}(l)$.

## Main declarations

- `Papers.arxiv_2406_04612.gatLayerMatrix`
- `Papers.arxiv_2406_04612.attentionFlow`
- `Papers.arxiv_2406_04612.getElem?_attentionFlow`
- `Papers.arxiv_2406_04612.contribAdjust`
- `Papers.arxiv_2406_04612.firstAttentionWeight`
- `Papers.arxiv_2406_04612.gatt`
- `Papers.arxiv_2406_04612.gatt_eq_sum_flows`
- `Papers.arxiv_2406_04612.cumulAttention`
- `Papers.arxiv_2406_04612.cumulAttention_apply_eq_sum_finsetWalkLength`
- `Papers.arxiv_2406_04612.gatt_eq_sum_cumulAttention`
- `Papers.arxiv_2406_04612.gatt_gatLayerMatrix_eq_sum_cumulAttention`
- `Papers.arxiv_2406_04612.gatt_gatDigraph_eq_sum_cumulAttention`
- `Papers.arxiv_2406_04612.exists_gatt_ne_sum_cumulAttention_without_support`

## Source correspondence

- `aaai25.tex` (`arXiv:2406.04612v2`):
  - Section 2.2: `gatLayerMatrix`,
    `gatLayerMatrix_apply`, `gatLayerMatrix_eq_zero_of_not_adj`.
  - Definition 2.3 (`\label{def:attentionflow}`, Eq. (1)): `attentionFlow`, `length_attentionFlow`,
    `getElem?_attentionFlow`, `attentionFlow_cons`, `attentionFlow_concat`.
  - Definition 2.4 (`\label{def:edgeattributiondefinition}`, Eq. (2)): `contribAdjust`,
    `firstAttentionWeight`, `gatt`, `gatt_eq_sum_flows`.
  - Section 2.3 & Proposition 2.5 (`\label{proposition:gattcomputation}`, Eq. (3)):
    `cumulAttention`, `cumulAttention_succ_left`, `cumulAttention_apply_eq_sum_finsetWalkLength`,
    `gatt_eq_sum_cumulAttention`, `gatt_gatLayerMatrix_eq_sum_cumulAttention`,
    `gatt_gatDigraph_eq_sum_cumulAttention`,
    `exists_gatt_ne_sum_cumulAttention_without_support`.
-/

public section

namespace Papers.arxiv_2406_04612

open Finset Function
open scoped Matrix

/-! ### GAT Layer Attention Matrices and Attention Flows -/

section AttentionFlow

variable {V R : Type*}

/-- Constructs the layer-`l` GAT attention matrix $\mathbf{A}(l)$ on a digraph `D` from edge
attention weights $\alpha_{i,j}^l$, following the paper's entry convention
$[\mathbf{A}(l)]_{j,i} = \alpha_{i,j}^l$ on directed edges `(i, j)` of `D` and `0` on non-edges. -/
def gatLayerMatrix [Zero R] (D : Digraph V) [DecidableRel D.Adj]
    (α : ℕ → V → V → R) (l : ℕ) : Matrix V V R :=
  Matrix.of fun j i ↦ if D.Adj i j then α l i j else 0

@[simp]
theorem gatLayerMatrix_apply [Zero R] (D : Digraph V) [DecidableRel D.Adj]
    (α : ℕ → V → V → R) (l : ℕ) (j i : V) :
    gatLayerMatrix D α l j i = if D.Adj i j then α l i j else 0 := by
  rfl

/-- Outside the directed edges of `D`, `gatLayerMatrix D α l` vanishes. -/
theorem gatLayerMatrix_eq_zero_of_not_adj [Zero R] (D : Digraph V) [DecidableRel D.Adj]
    (α : ℕ → V → V → R) (l : ℕ) {i j : V} (hnadj : ¬ D.Adj i j) :
    gatLayerMatrix D α l j i = 0 := by
  simp [hnadj]

/-- Given an `L`-layer attention-matrix family `A : ℕ → Matrix V V R` (with entry convention
`A l j i = α_{i,j}^l`) and a flow `lam : List (V × V)` of length `m = lam.length`, constructs the
attention flow $\alpha[\lambda] = [\alpha_{v_0,v_1}^{L-m+1}, \dots, \alpha_{*,w}^L]$. -/
def attentionFlow (L : ℕ) (A : ℕ → Matrix V V R) (lam : List (V × V)) : List R :=
  List.ofFn fun idx : Fin lam.length ↦
    A (L - lam.length + (idx : ℕ) + 1) lam[idx].2 lam[idx].1

lemma attentionFlow_def (L : ℕ) (A : ℕ → Matrix V V R) (lam : List (V × V)) :
    attentionFlow L A lam =
      List.ofFn fun idx : Fin lam.length ↦
        A (L - lam.length + (idx : ℕ) + 1) lam[idx].2 lam[idx].1 := by
  rfl

@[simp]
theorem length_attentionFlow (L : ℕ) (A : ℕ → Matrix V V R) (lam : List (V × V)) :
    (attentionFlow L A lam).length = lam.length := by
  simp [attentionFlow]

@[simp]
theorem attentionFlow_nil (L : ℕ) (A : ℕ → Matrix V V R) :
    attentionFlow L A ([] : List (V × V)) = [] := by
  simp [attentionFlow]

@[simp]
theorem attentionFlow_singleton (L : ℕ) (A : ℕ → Matrix V V R) (hL : 1 ≤ L) (e : V × V) :
    attentionFlow L A [e] = [A L e.2 e.1] := by
  have hsub : L - 1 + 0 + 1 = L := by omega
  simp [attentionFlow, hsub]

/-- `1`-indexed position formula for `attentionFlow`: for `1 ≤ k ≤ lam.length`, the `k`-th entry
(`0`-indexed `k - 1`) of `attentionFlow L A lam` maps `lam[k - 1]?` via
`e ↦ A (L - lam.length + k) e.2 e.1`. -/
theorem getElem?_attentionFlow (L : ℕ) (A : ℕ → Matrix V V R) (lam : List (V × V))
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ lam.length) :
    (attentionFlow L A lam)[k - 1]? =
      lam[k - 1]?.map fun e ↦ A (L - lam.length + k) e.2 e.1 := by
  have hlt : k - 1 < lam.length := by omega
  have hlt' : k - 1 < (attentionFlow L A lam).length := by
    rw [length_attentionFlow]
    exact hlt
  rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt]
  simp only [attentionFlow, List.getElem_ofFn, Fin.getElem_fin, Option.map_some, Option.some.injEq]
  have hidx : L - lam.length + (k - 1) + 1 = L - lam.length + k := by omega
  rw [hidx]

/-- Prepending a first edge `e` to a suffix `rest` of length `rest.length + 1 ≤ L` prepends
`A (L - rest.length) e.2 e.1` while keeping the suffix layers `attentionFlow L A rest` unchanged. -/
theorem attentionFlow_cons (L : ℕ) (A : ℕ → Matrix V V R) (e : V × V) (rest : List (V × V))
    (hL : rest.length + 1 ≤ L) :
    attentionFlow L A (e :: rest) =
      A (L - rest.length) e.2 e.1 :: attentionFlow L A rest := by
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  cases idx with
  | zero =>
    simp only [attentionFlow, List.getElem_ofFn, Fin.getElem_fin, List.length_cons,
      List.getElem_cons_zero]
    have h0 : L - (rest.length + 1) + 0 + 1 = L - rest.length := by omega
    rw [h0]
  | succ r =>
    simp only [attentionFlow, List.getElem_ofFn, Fin.getElem_fin, List.length_cons,
      List.getElem_cons_succ]
    have hr : L - (rest.length + 1) + (r + 1) + 1 = L - rest.length + r + 1 := by omega
    rw [hr]

/-- Appending a final edge `e` to a prefix `init` of length `init.length + 1 ≤ L` shifts the prefix
into layers up to `L - 1` and places `e` at layer `L`. -/
theorem attentionFlow_concat (L : ℕ) (A : ℕ → Matrix V V R) (init : List (V × V)) (e : V × V)
    (hL : init.length + 1 ≤ L) :
    attentionFlow L A (init ++ [e]) =
      attentionFlow (L - 1) A init ++ [A L e.2 e.1] := by
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  simp only [length_attentionFlow, List.length_append, List.length_singleton] at h1
  by_cases hlt : idx < init.length
  · have hlt_af : idx < (attentionFlow (L - 1) A init).length := by
      rw [length_attentionFlow]
      exact hlt
    rw [List.getElem_append_left hlt_af]
    simp only [attentionFlow, List.getElem_ofFn, Fin.getElem_fin, Fin.val_cast,
      List.length_append, List.length_singleton, List.getElem_append_left hlt]
    have hidx : L - (init.length + 1) + idx + 1 = L - 1 - init.length + idx + 1 := by omega
    rw [hidx]
  · have heq : idx = init.length := by omega
    subst heq
    have hge_af : (attentionFlow (L - 1) A init).length ≤ init.length := by
      rw [length_attentionFlow]
    rw [List.getElem_append_right hge_af]
    simp only [attentionFlow, List.getElem_ofFn, Fin.getElem_fin, Fin.val_cast,
      List.length_append, List.length_singleton, List.getElem_append_right (le_refl init.length),
      Nat.sub_self, List.getElem_singleton]
    have hidx : L - (init.length + 1) + init.length + 1 = L := by omega
    rw [hidx]

/-- Attention flows of length at most `L` depend on `A l` only for layers `l ∈ [1, L]`. -/
theorem attentionFlow_congr_layers {L : ℕ} {A B : ℕ → Matrix V V R} {lam : List (V × V)}
    (hlen : lam.length ≤ L)
    (hAB : ∀ l ∈ Finset.Icc 1 L, A l = B l) :
    attentionFlow L A lam = attentionFlow L B lam := by
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  simp only [length_attentionFlow] at h1
  simp only [attentionFlow, List.getElem_ofFn]
  have hmem : L - lam.length + idx + 1 ∈ Finset.Icc 1 L := by
    rw [Finset.mem_Icc]
    omega
  rw [hAB _ hmem]

end AttentionFlow

/-! ### Edge Attribution `GAtt` (Definition 2.4) -/

section GAtt

variable {V R : Type*}

/-- Contribution-adjustment factor $C(\alpha[\lambda]) = \prod_{2 \le k \le m} \alpha[\lambda](k)$
(`1` when `af` has length `1`). -/
def contribAdjust [Monoid R] (af : List R) : R :=
  af.tail.prod

@[simp]
theorem contribAdjust_nil [Monoid R] :
    contribAdjust ([] : List R) = 1 := by
  simp [contribAdjust]

/-- For a length-`1` attention flow `[x]`, `contribAdjust [x] = 1`. -/
theorem contribAdjust_singleton [Monoid R] (x : R) :
    contribAdjust [x] = 1 := by
  simp [contribAdjust]

@[simp]
theorem contribAdjust_cons [Monoid R] (x : R) (xs : List R) :
    contribAdjust (x :: xs) = xs.prod := by
  simp [contribAdjust]

/-- First-position attention weight $\alpha[\lambda](1)$ of an attention flow `af` (defaulting to
`0` on the empty list, which never occurs in `flowsOfLength`). -/
def firstAttentionWeight [Zero R] (af : List R) : R :=
  af.headD 0

@[simp]
theorem firstAttentionWeight_cons [Zero R] (x : R) (xs : List R) :
    firstAttentionWeight (x :: xs) = x := by
  rfl

/-- For every flow `lam ∈ flowsOfLength D L v m i j`, the initial attention weight
$\alpha[\lambda](1)$ equals `A (L - m + 1) j i` ($\alpha_{i,j}^{L - m + 1}$). -/
theorem firstAttentionWeight_of_mem_flowsOfLength [Fintype V] [Zero R]
    {D : Digraph V} {L m : ℕ} {v i j : V} (A : ℕ → Matrix V V R)
    {lam : List (V × V)} (h : lam ∈ flowsOfLength D L v m i j) :
    firstAttentionWeight (attentionFlow L A lam) = A (L - m + 1) j i := by
  obtain ⟨hm1, hmL, _⟩ := mem_flowsOfLength_iff.mp h
  have hlen : lam.length = m := length_of_mem_flowsOfLength h
  have hhead : lam[0]? = some (i, j) := first_edge_of_mem_flowsOfLength h
  cases lam with
  | nil =>
    simp only [List.length_nil] at hlen
    omega
  | cons e rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hhead
    subst hhead
    simp only [List.length_cons] at hlen
    have hrL : rest.length + 1 ≤ L := by omega
    rw [attentionFlow_cons L A (i, j) rest hrL, firstAttentionWeight_cons]
    have hidx : L - rest.length = L - m + 1 := by omega
    rw [hidx]

/-- Self-attention edge attribution score `GAtt` ($\phi_{i,j}^v$) of directed edge `(i, j)` for
target node `v` in an `L`-layer GAT:
$$\phi_{i,j}^v = \sum_{m'=1}^L \sum_{\lambda \in \Lambda_v^{m'}(e_{i,j})}
  C(\alpha[\lambda]) \alpha[\lambda](1).$$ -/
noncomputable def gatt [Fintype V] [CommSemiring R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) : R :=
  ∑ m ∈ Finset.Icc 1 L,
    ∑ lam ∈ flowsOfLength D L v m i j,
      contribAdjust (attentionFlow L A lam) * firstAttentionWeight (attentionFlow L A lam)

lemma gatt_def [Fintype V] [CommSemiring R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) :
    gatt D L A v i j =
      ∑ m ∈ Finset.Icc 1 L,
        ∑ lam ∈ flowsOfLength D L v m i j,
          contribAdjust (attentionFlow L A lam) *
            firstAttentionWeight (attentionFlow L A lam) := by
  rfl

/-- Equivalent single-sum formulation of `gatt` over the cumulative flow set
`flows D L v i j` ($\Lambda_v(e_{i,j})$). -/
theorem gatt_eq_sum_flows [Fintype V] [CommSemiring R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) :
    gatt D L A v i j =
      ∑ lam ∈ flows D L v i j,
        contribAdjust (attentionFlow L A lam) * firstAttentionWeight (attentionFlow L A lam) := by
  rw [gatt_def, sum_flows]

/-- `gatt D L A v i j` depends on `A l` only for layer indices `1 ≤ l ≤ L`. -/
theorem gatt_congr_layers [Fintype V] [CommSemiring R] (D : Digraph V) (L : ℕ)
    {A B : ℕ → Matrix V V R} (hAB : ∀ l ∈ Finset.Icc 1 L, A l = B l) (v i j : V) :
    gatt D L A v i j = gatt D L B v i j := by
  rw [gatt_def, gatt_def]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun lam hlam ↦ ?_
  have hlen : lam.length ≤ L :=
    (length_of_mem_flowsOfLength hlam).trans_le (Finset.mem_Icc.mp hm).2
  rw [attentionFlow_congr_layers hlen hAB]

/-- If `(i, j)` is not an edge of `D`, then `gatt D L A v i j = 0`. -/
theorem gatt_eq_zero_of_not_adj [Fintype V] [CommSemiring R] {D : Digraph V} (L : ℕ)
    (A : ℕ → Matrix V V R) (v : V) {i j : V} (hnadj : ¬ D.Adj i j) :
    gatt D L A v i j = 0 := by
  rw [gatt_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [flowsOfLength_eq_empty_of_not_adj hnadj, Finset.sum_empty]

end GAtt

/-! ### Practical Matrix Calculation of `GAtt` -/

section MatrixCalculation

variable {V R : Type*}

/-- Cumulative top-layer attention matrix product $\mathbf{C}_L(k)$:
$\mathbf{C}_L(0) = \mathbf{I}$ and
$\mathbf{C}_L(k) = \mathbf{A}(L)\mathbf{A}(L-1)\cdots \mathbf{A}(L-k+1)$ for $1 \le k \le L$. -/
def cumulAttention [Fintype V] [DecidableEq V] [Semiring R]
    (L : ℕ) (A : ℕ → Matrix V V R) : ℕ → Matrix V V R
  | 0 => 1
  | k + 1 => cumulAttention L A k * A (L - k)

@[simp]
theorem cumulAttention_zero [Fintype V] [DecidableEq V] [Semiring R]
    (L : ℕ) (A : ℕ → Matrix V V R) :
    cumulAttention L A 0 = 1 := by
  rfl

@[simp]
theorem cumulAttention_succ [Fintype V] [DecidableEq V] [Semiring R]
    (L : ℕ) (A : ℕ → Matrix V V R) (k : ℕ) :
    cumulAttention L A (k + 1) = cumulAttention L A k * A (L - k) := by
  rfl

/-- Single-step cumulative product $\mathbf{C}_L(1) = \mathbf{A}(L)$. -/
theorem cumulAttention_one [Fintype V] [DecidableEq V] [Semiring R]
    (L : ℕ) (A : ℕ → Matrix V V R) :
    cumulAttention L A 1 = A L := by
  simp [cumulAttention]

/-- Left-factorization identity $\mathbf{C}_L(k + 1) = \mathbf{A}(L)\mathbf{C}_{L - 1}(k)$ for
`k < L`. -/
theorem cumulAttention_succ_left [Fintype V] [DecidableEq V] [Semiring R]
    (L : ℕ) (A : ℕ → Matrix V V R) {k : ℕ} (hk : k < L) :
    cumulAttention L A (k + 1) = A L * cumulAttention (L - 1) A k := by
  induction k with
  | zero =>
    simp [cumulAttention]
  | succ k' ih =>
    have hk' : k' < L := Nat.lt_of_succ_lt hk
    have hsub : L - (k' + 1) = L - 1 - k' := by omega
    rw [cumulAttention_succ, ih hk', hsub, Matrix.mul_assoc, ← cumulAttention_succ]

/-- Walk-sum expansion of $\mathbf{C}_L(k)$: whenever `k ≤ L` and `A l` vanishes outside the edges
of `D` for `1 ≤ l ≤ L`, entry `[\mathbf{C}_L(k)]_{v, j}` equals the sum over all length-`k`
directed walks `q` from `j` to `v` in `D` of the product of attention weights along `q` in layers
`L - k + 1, ..., L`. -/
theorem cumulAttention_apply_eq_sum_finsetWalkLength [Fintype V] [DecidableEq V] [CommSemiring R]
    (D : Digraph V) {L k : ℕ} (hkL : k ≤ L)
    {A : ℕ → Matrix V V R}
    (hsupp : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, ¬ D.Adj u w → A l w u = 0)
    (v j : V) :
    cumulAttention L A k v j =
      ∑ q ∈ D.finsetWalkLength k j v, (attentionFlow L A (walkEdges q)).prod := by
  classical
  induction k generalizing L v with
  | zero =>
    rw [cumulAttention_zero, Digraph.finsetWalkLength_zero]
    split_ifs with hjv
    · subst hjv
      simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne (Ne.symm hjv)]
  | succ k ih =>
    have hk_lt : k < L := hkL
    have hkL' : k ≤ L - 1 := by omega
    have hL1 : 1 ≤ L := by omega
    have hsupp' : ∀ l ∈ Finset.Icc 1 (L - 1), ∀ u w : V, ¬ D.Adj u w → A l w u = 0 := by
      intro l hl
      refine hsupp l ?_
      rw [Finset.mem_Icc] at hl ⊢
      omega
    have hsuppL : ∀ u w : V, ¬ D.Adj u w → A L w u = 0 :=
      hsupp L (Finset.mem_Icc.mpr ⟨hL1, le_rfl⟩)
    have hdisj :
        (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint fun w : V ↦
          if hw : D.Adj w v then
            (D.finsetWalkLength k j w).map
              ⟨fun p ↦ p.cons ⟨hw⟩, fun p q hpq ↦ TauCeti.ArrowWalk.vertices_injective <| by
                have hv := congrArg TauCeti.ArrowWalk.vertices hpq
                simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                  List.append_cancel_right_eq] at hv
                exact hv⟩
          else ∅ := by
      intro w₁ _ w₂ _ hwne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      split_ifs at hp₁ with hw₁
      · split_ifs at hp₂ with hw₂
        · simp only [Finset.mem_map] at hp₁ hp₂
          rcases hp₁ with ⟨q₁, _, hq₁⟩
          rcases hp₂ with ⟨q₂, _, hq₂⟩
          have hedges : walkEdges (q₁.cons ⟨hw₁⟩) = walkEdges (q₂.cons ⟨hw₂⟩) :=
            congrArg walkEdges (hq₁.trans hq₂.symm)
          rw [walkEdges_cons, walkEdges_cons] at hedges
          have hlast := congrArg List.getLast? hedges
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
          exact hwne hlast.1
        · exact False.elim (Finset.notMem_empty _ hp₂)
      · exact False.elim (Finset.notMem_empty _ hp₁)
    have hlhs : cumulAttention L A (k + 1) v j =
        ∑ w : V, A L v w * cumulAttention (L - 1) A k w j := by
      rw [cumulAttention_succ_left L A hk_lt, Matrix.mul_apply]
    have hrhs :
        (∑ q ∈ D.finsetWalkLength (k + 1) j v, (attentionFlow L A (walkEdges q)).prod) =
          ∑ w : V,
            if hw : D.Adj w v then
              ∑ q ∈ (D.finsetWalkLength k j w).map
                ⟨fun p ↦ p.cons ⟨hw⟩, fun p q hpq ↦ TauCeti.ArrowWalk.vertices_injective <| by
                  have hv := congrArg TauCeti.ArrowWalk.vertices hpq
                  simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                    List.append_cancel_right_eq] at hv
                  exact hv⟩,
                (attentionFlow L A (walkEdges q)).prod
            else ∑ q ∈ (∅ : Finset (TauCeti.ArrowWalk D.AdjHom j v)),
              (attentionFlow L A (walkEdges q)).prod := by
      let S : V → Finset (TauCeti.ArrowWalk D.AdjHom j v) := fun w ↦
        if hw : D.Adj w v then
          (D.finsetWalkLength k j w).map
            ⟨fun p ↦ p.cons ⟨hw⟩, fun p q hpq ↦ TauCeti.ArrowWalk.vertices_injective <| by
              have hv := congrArg TauCeti.ArrowWalk.vertices hpq
              simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                List.append_cancel_right_eq] at hv
              exact hv⟩
        else ∅
      have hbiu :
          (∑ q ∈ D.finsetWalkLength (k + 1) j v, (attentionFlow L A (walkEdges q)).prod) =
            ∑ w : V, ∑ q ∈ S w, (attentionFlow L A (walkEdges q)).prod := by
        rw [Digraph.finsetWalkLength_succ]
        convert Finset.sum_biUnion (s := Finset.univ) (t := S)
          (f := fun q ↦ (attentionFlow L A (walkEdges q)).prod) hdisj
      exact hbiu.trans (Finset.sum_congr rfl fun w _ ↦ by dsimp [S]; split_ifs <;> rfl)
    refine hlhs.trans (Eq.trans ?_ hrhs.symm)
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hw
    · rw [Finset.sum_map, ih hkL' hsupp' w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqlen : q.length = k := Digraph.mem_finsetWalkLength_iff.mp hq
      have hlen_we : (walkEdges q).length + 1 ≤ L := by
        rw [length_walkEdges, hqlen]
        exact hkL
      change A L v w * (attentionFlow (L - 1) A (walkEdges q)).prod =
        (attentionFlow L A (walkEdges (q.cons ⟨hw⟩))).prod
      rw [walkEdges_cons, attentionFlow_concat L A (walkEdges q) (w, v) hlen_we,
        List.prod_append, List.prod_singleton, mul_comm]
    · rw [Finset.sum_empty, hsuppL w v hw, zero_mul]

/-- Matrix-product characterization of `gatt`: for an `L`-layer GAT whose attention matrices
$\mathbf{A}(l)$ (`1 ≤ l ≤ L`) vanish outside the directed edges of `D` ($[\mathbf{A}(l)]_{j,i} = 0$
whenever $e_{i,j} \notin \mathcal{E}$), `gatt D L A v i j` equals
$$\phi_{i,j}^v = \sum_{m=1}^L [\mathbf{C}_L(L - m)]_{v, j} [\mathbf{A}(m)]_{j, i}.$$ -/
theorem gatt_eq_sum_cumulAttention [Fintype V] [DecidableEq V] [CommSemiring R]
    (D : Digraph V) (L : ℕ) {A : ℕ → Matrix V V R}
    (hsupp : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, ¬ D.Adj u w → A l w u = 0)
    (v i j : V) :
    gatt D L A v i j =
      ∑ m ∈ Finset.Icc 1 L, cumulAttention L A (L - m) v j * A m j i := by
  classical
  have hterm :
      ∀ m' ∈ Finset.Icc 1 L,
        (∑ lam ∈ flowsOfLength D L v m' i j,
            contribAdjust (attentionFlow L A lam) * firstAttentionWeight (attentionFlow L A lam)) =
          cumulAttention L A (m' - 1) v j * A (L + 1 - m') j i := by
    intro m' hm'
    obtain ⟨hm1, hmL⟩ := Finset.mem_Icc.mp hm'
    have hlayer_eq : L - (m' - 1) = L + 1 - m' := by omega
    by_cases hadj : D.Adj i j
    · have hmap :
          (∑ lam ∈ flowsOfLength D L v m' i j,
              contribAdjust (attentionFlow L A lam) *
                firstAttentionWeight (attentionFlow L A lam)) =
            ∑ q ∈ D.finsetWalkLength (m' - 1) j v,
              contribAdjust (attentionFlow L A ((i, j) :: walkEdges q)) *
                firstAttentionWeight (attentionFlow L A ((i, j) :: walkEdges q)) := by
        rw [flowsOfLength_eq_map_finsetWalkLength hm1 hmL hadj, Finset.sum_map]
        rfl
      have hwalk_eq :
          ∀ q ∈ D.finsetWalkLength (m' - 1) j v,
            contribAdjust (attentionFlow L A ((i, j) :: walkEdges q)) *
                firstAttentionWeight (attentionFlow L A ((i, j) :: walkEdges q)) =
              (attentionFlow L A (walkEdges q)).prod * A (L + 1 - m') j i := by
        intro q hq
        have hqlen : q.length = m' - 1 := Digraph.mem_finsetWalkLength_iff.mp hq
        have hwe_le : (walkEdges q).length + 1 ≤ L := by
          rw [length_walkEdges, hqlen]
          omega
        rw [attentionFlow_cons L A (i, j) (walkEdges q) hwe_le, contribAdjust_cons,
          firstAttentionWeight_cons, length_walkEdges, hqlen, hlayer_eq]
      refine hmap.trans ((Finset.sum_congr rfl hwalk_eq).trans ?_)
      rw [← Finset.sum_mul,
        ← cumulAttention_apply_eq_sum_finsetWalkLength D (by omega) hsupp v j]
    · rw [flowsOfLength_eq_empty_of_not_adj hadj, Finset.sum_empty]
      have hl_mem : L + 1 - m' ∈ Finset.Icc 1 L := by
        rw [Finset.mem_Icc]
        omega
      rw [hsupp (L + 1 - m') hl_mem i j hadj, mul_zero]
  refine (gatt_def D L A v i j).trans ((Finset.sum_congr rfl hterm).trans ?_)
  refine Finset.sum_nbij (fun m' ↦ L + 1 - m') ?_ ?_ ?_ ?_
  · intro m' hm'
    rw [Finset.mem_Icc] at hm' ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    dsimp at hab
    omega
  · intro m hm
    simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_image] at hm ⊢
    refine ⟨L + 1 - m, ?_, ?_⟩ <;> omega
  · intro m' hm'
    rw [Finset.mem_Icc] at hm'
    have hsub : L - (L + 1 - m') = m' - 1 := by omega
    rw [hsub]

/-- Specialization of `gatt_eq_sum_cumulAttention` to edge-masked GAT attention matrices
`gatLayerMatrix D α` with zero external support assumptions. -/
theorem gatt_gatLayerMatrix_eq_sum_cumulAttention [Fintype V] [DecidableEq V] [CommSemiring R]
    (D : Digraph V) [DecidableRel D.Adj] (L : ℕ) (α : ℕ → V → V → R)
    (v i j : V) :
    gatt D L (gatLayerMatrix D α) v i j =
      ∑ m ∈ Finset.Icc 1 L,
        cumulAttention L (gatLayerMatrix D α) (L - m) v j * gatLayerMatrix D α m j i :=
  gatt_eq_sum_cumulAttention D L
    (fun l _ _ _ hnadj ↦ gatLayerMatrix_eq_zero_of_not_adj D α l hnadj) v i j

/-- Specialization of `gatt_eq_sum_cumulAttention` to an undirected `SimpleGraph V` equipped with
GAT self-loops (`gatDigraph G`). -/
theorem gatt_gatDigraph_eq_sum_cumulAttention [Fintype V] [DecidableEq V] [CommSemiring R]
    (G : SimpleGraph V) (L : ℕ) {A : ℕ → Matrix V V R}
    (hsupp : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, ¬ G.Adj u w → u ≠ w → A l w u = 0)
    (v i j : V) :
    gatt (gatDigraph G) L A v i j =
      ∑ m ∈ Finset.Icc 1 L, cumulAttention L A (L - m) v j * A m j i := by
  refine gatt_eq_sum_cumulAttention (gatDigraph G) L (fun l hl u w hnadj ↦ ?_) v i j
  rw [gatDigraph_adj, not_or] at hnadj
  exact hsupp l hl u w hnadj.1 hnadj.2

/-- Sharpness of graph support: if `A` has a nonzero entry on a pair `(i, j)` that is not an edge
of `D`, the identity between `gatt` and the cumulative matrix-product sum fails already for
`L = 1`. -/
theorem exists_gatt_ne_sum_cumulAttention_without_support :
    ∃ (D : Digraph Bool) (A : ℕ → Matrix Bool Bool ℝ) (v i j : Bool),
      gatt D 1 A v i j ≠
        ∑ m ∈ Finset.Icc 1 1, cumulAttention 1 A (1 - m) v j * A m j i := by
  refine ⟨⊥, fun _ ↦ 1, true, true, true, ?_⟩
  have h0 : gatt (⊥ : Digraph Bool) 1 (fun _ ↦ (1 : Matrix Bool Bool ℝ)) true true true = 0 :=
    gatt_eq_zero_of_not_adj 1 _ true (by simp)
  rw [h0]
  simp

end MatrixCalculation

end Papers.arxiv_2406_04612
