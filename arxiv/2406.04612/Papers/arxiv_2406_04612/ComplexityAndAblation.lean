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

public import Papers.arxiv_2406_04612.Attribution
public import PaperLib.Analysis.Matrix.SparsityNorm

/-!
# Sparsity Complexity Analysis, Ablation Variants, and Design Principles

This module formalizes Section 2.3 (memory/sparsity complexity bounds via `Matrix.entryZeroNorm`),
Section 3.1 (`AvgAtt`), Section 3.3 (`GAtt_sim` and `GAtt_avg`), and Table 4 (design principles
`P1` Proximity Effect and `P2` Contribution Adjustment) of Yong-Min Shin, Siqing Li, Xin Cao, and
Won-Yong Shin, *"Faithful and Accurate Self-Attention Attribution for Message Passing Neural
Networks via the Computation Tree Viewpoint"* (`arXiv:2406.04612v2`):

1. **Sparsity and memory complexity (Section 2.3)**: using the canonical entrywise `0`-norm
   `Matrix.entryZeroNorm` ($\|\cdot\|_0$), bounds layer storage by
   $\sum_{m=1}^L \|\mathbf{A}(m)\|_0 \le L|\mathcal{E}|$ (`D.arcCount`), bounds cumulative-product
   storage by $\|\mathbf{C}_L(k)\|_0 \le \|T^k\|_0 \le \|T^{L-1}\|_0$ on self-looped digraphs, and
   establishes the combined bound
   $\sum_{m=1}^L \|\mathbf{C}_L(L-m)\|_0 + \sum_{m=1}^L \|\mathbf{A}(m)\|_0 \le
   L\|T^{L-1}\|_0 + L|\mathcal{E}|$.
2. **Baseline and ablation methods (Sections 3.1 & 3.3)**: formalizes `avgAtt` (`AvgAtt`),
   `gattSim` (`GAtt_sim`, Eq. (4)), and `gattAvg` (`GAtt_avg`, Eq. (5)), proves
   `gattSim`'s walk-count matrix formula, `L = 1` coincidence `gatt_eq_gattSim_of_one_layer`, and
   `0 ≤ gatt ≤ gattSim` for `[0, 1]`-valued attention weights.
3. **Design principles `P1` and `P2` (Section 2.3 & Table 4)**: proves flow-multiplicity linear
   scaling for `gatt` and `gattSim` versus multiplicity invariance for `gattAvg` and `avgAtt`
   (`P1`), and proves downstream top-layer attenuation scaling for `gatt` and `gattAvg` on edges
   with `j ≠ v` versus complete insensitivity to off-edge downstream weights for `gattSim` and
   `avgAtt` (`P2`).

## Main declarations

- `Papers.arxiv_2406_04612.entryZeroNorm_le_arcCount`
- `Papers.arxiv_2406_04612.sum_entryZeroNorm_layers_le_arcCount`
- `Papers.arxiv_2406_04612.entryZeroNorm_cumulAttention_le_adjMatrix_pow`
- `Papers.arxiv_2406_04612.entryZeroNorm_adjMatrix_pow_mono_of_selfLoops`
- `Papers.arxiv_2406_04612.sum_entryZeroNorm_cumulAttention_add_layers_le`
- `Papers.arxiv_2406_04612.sum_entryZeroNorm_gatDigraph_le`
- `Papers.arxiv_2406_04612.avgAtt`
- `Papers.arxiv_2406_04612.gattSim`
- `Papers.arxiv_2406_04612.gattAvg`
- `Papers.arxiv_2406_04612.gattSim_eq_sum_walkCount`
- `Papers.arxiv_2406_04612.gatt_nonneg_and_le_gattSim`
- `Papers.arxiv_2406_04612.gatt_eq_card_flows_mul_of_const_adjusted`
- `Papers.arxiv_2406_04612.gattAvg_eq_const_of_const_adjusted`
- `Papers.arxiv_2406_04612.gatt_scale_top_layer_of_ne`
- `Papers.arxiv_2406_04612.gattAvg_scale_top_layer_of_ne`
- `Papers.arxiv_2406_04612.gattSim_congr_target_edge`
- `Papers.arxiv_2406_04612.avgAtt_congr_target_edge`

## Source correspondence

- `aaai25.tex` (`arXiv:2406.04612v2`):
  - Section 2.3 and Table 4:
    `gatt_eq_card_flows_mul_of_const_adjusted`, `gattSim_eq_card_flows_mul_of_const_weight`,
    `gattAvg_eq_const_of_const_adjusted`, `avgAtt_eq_const_of_const_weight`,
    `gatt_scale_top_layer_of_ne`, `gattAvg_scale_top_layer_of_ne`, `gattSim_congr_target_edge`,
    `avgAtt_congr_target_edge`.
  - Section 2.3 (Complexity Analysis): `entryZeroNorm_le_arcCount`,
    `sum_entryZeroNorm_layers_le_arcCount`, `entryZeroNorm_cumulAttention_le_adjMatrix_pow`,
    `entryZeroNorm_adjMatrix_pow_mono_of_selfLoops`, `sum_entryZeroNorm_cumulAttention_le`,
    `sum_entryZeroNorm_cumulAttention_add_layers_le`, `sum_entryZeroNorm_gatDigraph_le`.
  - Section 3.1 (Baseline Methods): `avgAtt`.
  - Section 3.3 (`\label{subsection:GAttsim}`, Eqs. (4)–(5)): `gattSim`, `gattAvg`,
    `gattSim_eq_sum_flows`, `gattSim_eq_sum_walkCount`, `gatt_eq_gattSim_of_one_layer`,
    `gatt_nonneg_and_le_gattSim`, `gattAvg_eq_gatt_div_card`, `gattAvg_mul_card`.
-/

public section

namespace Papers.arxiv_2406_04612

open Finset Function
open scoped Matrix

/-! ### Sparsity and Memory Complexity Bounds via `Matrix.entryZeroNorm` -/

section ComplexityAnalysis

variable {V R : Type*}

/-- Any matrix `M` supported on the edges of `D` (`¬ D.Adj u w → M w u = 0`) has at most
`D.arcCount` ($|\mathcal{E}|$) nonzero entries (`M.entryZeroNorm`). -/
theorem entryZeroNorm_le_arcCount [Fintype V] [Zero R] (D : Digraph V) {M : Matrix V V R}
    (hsupp : ∀ u w : V, ¬ D.Adj u w → M w u = 0) :
    M.entryZeroNorm ≤ D.arcCount := by
  classical
  rw [Matrix.entryZeroNorm_eq_card_filter, D.arcCount_eq_card_filter]
  refine Finset.card_le_card_of_injOn Prod.swap ?_ fun _ _ _ _ h ↦ Prod.swap_injective h
  intro p hp
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred, Prod.fst_swap,
    Prod.snd_swap] at hp ⊢
  by_contra hnadj
  exact hp (hsupp p.2 p.1 hnadj)

/-- Storing `L` graph-supported layer attention matrices $\mathbf{A}(1), \dots, \mathbf{A}(L)$
requires at most $L |\mathcal{E}|$ (`L * D.arcCount`) nonzero entries. -/
theorem sum_entryZeroNorm_layers_le_arcCount [Fintype V] [Zero R] (D : Digraph V) (L : ℕ)
    {A : ℕ → Matrix V V R}
    (hsupp : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, ¬ D.Adj u w → A l w u = 0) :
    ∑ m ∈ Finset.Icc 1 L, (A m).entryZeroNorm ≤ L * D.arcCount := by
  calc
    ∑ m ∈ Finset.Icc 1 L, (A m).entryZeroNorm ≤
        ∑ _m ∈ Finset.Icc 1 L, D.arcCount :=
      Finset.sum_le_sum fun m hm ↦ entryZeroNorm_le_arcCount D (hsupp m hm)
    _ = #(Finset.Icc 1 L) * D.arcCount := by simp
    _ ≤ L * D.arcCount := by
      rw [Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)

/-- For `k ≤ L` and graph-supported attention matrices `A`, the entrywise `0`-norm of
$\mathbf{C}_L(k)$ is bounded by $\|T^k\|_0$, where `T = D.adjMatrix R`. -/
theorem entryZeroNorm_cumulAttention_le_adjMatrix_pow [Fintype V] [DecidableEq V]
    [CommSemiring R] [CharZero R] (D : Digraph V) {L k : ℕ} (hkL : k ≤ L)
    {A : ℕ → Matrix V V R}
    (hsupp : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, ¬ D.Adj u w → A l w u = 0) :
    (cumulAttention L A k).entryZeroNorm ≤ (D.adjMatrix R ^ k).entryZeroNorm := by
  classical
  rw [Matrix.entryZeroNorm_eq_card_filter, Matrix.entryZeroNorm_eq_card_filter]
  refine Finset.card_le_card_of_injOn Prod.swap ?_ fun _ _ _ _ h ↦ Prod.swap_injective h
  intro p hp
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred, Prod.fst_swap,
    Prod.snd_swap] at hp ⊢
  rw [D.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk R k p.2 p.1]
  by_contra hnowalk
  apply hp
  rw [cumulAttention_apply_eq_sum_finsetWalkLength D hkL hsupp p.1 p.2]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  exact (hnowalk ⟨q, Digraph.mem_finsetWalkLength_iff.mp hq⟩).elim

/-- Appends `d` self-loops at `v` to extend a directed walk from `u` to `v` by length `d`. -/
private def appendSelfLoops {D : Digraph V} {u v : V} (hv : D.Adj v v) :
    ℕ → TauCeti.ArrowWalk D.AdjHom u v → TauCeti.ArrowWalk D.AdjHom u v
  | 0, p => p
  | d + 1, p => (appendSelfLoops hv d p).cons ⟨hv⟩

private theorem length_appendSelfLoops {D : Digraph V} {u v : V} (hv : D.Adj v v)
    (d : ℕ) (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (appendSelfLoops hv d p).length = p.length + d := by
  induction d with
  | zero => simp [appendSelfLoops]
  | succ d ih =>
    have hcons :
        TauCeti.ArrowWalk.length ((appendSelfLoops hv d p).cons ⟨hv⟩) =
          TauCeti.ArrowWalk.length (appendSelfLoops hv d p) + 1 := rfl
    change TauCeti.ArrowWalk.length ((appendSelfLoops hv d p).cons ⟨hv⟩) =
      TauCeti.ArrowWalk.length p + (d + 1)
    rw [hcons, ih]
    omega

/-- When every vertex of `D` carries a self-loop, the entrywise `0`-norm $\|T^k\|_0$ of powers of
the adjacency matrix `T = D.adjMatrix R` is monotonically nondecreasing in `k`. -/
theorem entryZeroNorm_adjMatrix_pow_mono_of_selfLoops [Fintype V] [DecidableEq V]
    [Semiring R] [CharZero R] {D : Digraph V} (hrefl : ∀ v : V, D.Adj v v)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (D.adjMatrix R ^ k₁).entryZeroNorm ≤ (D.adjMatrix R ^ k₂).entryZeroNorm := by
  classical
  rw [Matrix.entryZeroNorm_eq_card_filter, Matrix.entryZeroNorm_eq_card_filter]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rw [D.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk R k₁ p.1 p.2] at hp
  rw [D.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk R k₂ p.1 p.2]
  obtain ⟨q, hq⟩ := hp
  refine ⟨appendSelfLoops (hrefl p.2) (k₂ - k₁) q, ?_⟩
  rw [length_appendSelfLoops, hq]
  omega

/-- Storing all cumulative products $\mathbf{C}_L(L - m)$ across `1 ≤ m ≤ L` on a self-looped
digraph requires at most $L \|T^{L-1}\|_0$ nonzero entries. -/
theorem sum_entryZeroNorm_cumulAttention_le [Fintype V] [DecidableEq V]
    [CommSemiring R] [CharZero R] {D : Digraph V} (hrefl : ∀ v : V, D.Adj v v)
    (L : ℕ) {A : ℕ → Matrix V V R}
    (hsupp : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, ¬ D.Adj u w → A l w u = 0) :
    ∑ m ∈ Finset.Icc 1 L, (cumulAttention L A (L - m)).entryZeroNorm ≤
      L * (D.adjMatrix R ^ (L - 1)).entryZeroNorm := by
  calc
    ∑ m ∈ Finset.Icc 1 L, (cumulAttention L A (L - m)).entryZeroNorm ≤
        ∑ m ∈ Finset.Icc 1 L, (D.adjMatrix R ^ (L - m)).entryZeroNorm :=
      Finset.sum_le_sum fun m _ ↦
        entryZeroNorm_cumulAttention_le_adjMatrix_pow D (Nat.sub_le L m) hsupp
    _ ≤ ∑ _m ∈ Finset.Icc 1 L, (D.adjMatrix R ^ (L - 1)).entryZeroNorm := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
      exact entryZeroNorm_adjMatrix_pow_mono_of_selfLoops hrefl (by omega)
    _ = #(Finset.Icc 1 L) * (D.adjMatrix R ^ (L - 1)).entryZeroNorm := by simp
    _ = L * (D.adjMatrix R ^ (L - 1)).entryZeroNorm := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- Combined memory/sparsity bound: for an `L`-layer GAT on a self-looped digraph `D` with
graph-supported attention matrices `A`, the total number of nonzero entries across all cumulative
matrices $\mathbf{C}_L(L - m)$ and layer matrices $\mathbf{A}(m)$ (`1 ≤ m ≤ L`) is at most
$L \|T^{L - 1}\|_0 + L |\mathcal{E}|$. -/
theorem sum_entryZeroNorm_cumulAttention_add_layers_le [Fintype V] [DecidableEq V]
    [CommSemiring R] [CharZero R] {D : Digraph V} (hrefl : ∀ v : V, D.Adj v v)
    (L : ℕ) {A : ℕ → Matrix V V R}
    (hsupp : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, ¬ D.Adj u w → A l w u = 0) :
    (∑ m ∈ Finset.Icc 1 L, (cumulAttention L A (L - m)).entryZeroNorm) +
        (∑ m ∈ Finset.Icc 1 L, (A m).entryZeroNorm) ≤
      L * (D.adjMatrix R ^ (L - 1)).entryZeroNorm + L * D.arcCount :=
  Nat.add_le_add
    (sum_entryZeroNorm_cumulAttention_le hrefl L hsupp)
    (sum_entryZeroNorm_layers_le_arcCount D L hsupp)

/-- Specialization of `sum_entryZeroNorm_cumulAttention_add_layers_le` to `gatDigraph G` on an
undirected `SimpleGraph V`, discharging self-loops unconditionally via `gatDigraph_adj_self`. -/
theorem sum_entryZeroNorm_gatDigraph_le [Fintype V] [DecidableEq V]
    [CommSemiring R] [CharZero R] (G : SimpleGraph V) (L : ℕ)
    {A : ℕ → Matrix V V R}
    (hsupp : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, ¬ (gatDigraph G).Adj u w → A l w u = 0) :
    (∑ m ∈ Finset.Icc 1 L, (cumulAttention L A (L - m)).entryZeroNorm) +
        (∑ m ∈ Finset.Icc 1 L, (A m).entryZeroNorm) ≤
      L * ((gatDigraph G).adjMatrix R ^ (L - 1)).entryZeroNorm +
        L * (gatDigraph G).arcCount :=
  sum_entryZeroNorm_cumulAttention_add_layers_le (gatDigraph_adj_self G) L hsupp

end ComplexityAnalysis

/-! ### Baseline `AvgAtt`, Ablations `GAtt_sim` & `GAtt_avg`, and Design Principles `P1`/`P2` -/

section AblationsAndPrinciples

variable {V R : Type*}

/-- Baseline layer-averaged attribution `AvgAtt`: averages the edge attention weights `A l j i`
uniformly across layers `1 ≤ l ≤ L` without reference to target node `v` or the computation tree.
-/
noncomputable def avgAtt [Semifield R] (L : ℕ) (A : ℕ → Matrix V V R) (i j : V) : R :=
  (∑ l ∈ Finset.Icc 1 L, A l j i) / (L : R)

lemma avgAtt_def [Semifield R] (L : ℕ) (A : ℕ → Matrix V V R) (i j : V) :
    avgAtt L A i j = (∑ l ∈ Finset.Icc 1 L, A l j i) / (L : R) := by
  rfl

/-- Unadjusted flow-summing ablation variant `GAtt_sim`: sums the initial attention weights
$\alpha[\lambda](1)$ over all flows $\lambda \in \Lambda_v^m(e_{i,j})$ (`1 ≤ m ≤ L`), retaining
proximity multiplicity while omitting downstream contribution adjustment. -/
noncomputable def gattSim [Fintype V] [CommSemiring R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) : R :=
  ∑ m ∈ Finset.Icc 1 L,
    ∑ lam ∈ flowsOfLength D L v m i j,
      firstAttentionWeight (attentionFlow L A lam)

lemma gattSim_def [Fintype V] [CommSemiring R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) :
    gattSim D L A v i j =
      ∑ m ∈ Finset.Icc 1 L,
        ∑ lam ∈ flowsOfLength D L v m i j,
          firstAttentionWeight (attentionFlow L A lam) := by
  rfl

/-- Flow-averaged ablation variant `GAtt_avg`: divides the `gatt` double sum by the total flow
count $|\Lambda_v(e_{i,j})|$, retaining downstream contribution adjustment while normalizing away
flow multiplicity. -/
noncomputable def gattAvg [Fintype V] [Semifield R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) : R :=
  (∑ m ∈ Finset.Icc 1 L,
    ∑ lam ∈ flowsOfLength D L v m i j,
      contribAdjust (attentionFlow L A lam) * firstAttentionWeight (attentionFlow L A lam)) /
    (#(flows D L v i j) : R)

/-- `gattAvg` equals `gatt` divided by `#(flows D L v i j)`. -/
theorem gattAvg_eq_gatt_div_card [Fintype V] [Semifield R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) :
    gattAvg D L A v i j = gatt D L A v i j / (#(flows D L v i j) : R) := by
  rw [gatt_def]
  rfl

/-- Whenever `flows D L v i j` is nonempty over a characteristic-zero semifield, multiplying
`gattAvg D L A v i j` by `#(flows D L v i j)` recovers `gatt D L A v i j`. -/
theorem gattAvg_mul_card [Fintype V] [Semifield R] [CharZero R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) (hflows : (flows D L v i j).Nonempty) :
    gattAvg D L A v i j * (#(flows D L v i j) : R) = gatt D L A v i j := by
  rw [gattAvg_eq_gatt_div_card]
  have hne : (#(flows D L v i j) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hflows)
  exact div_mul_cancel₀ _ hne

/-- Single-sum representation of `gattSim` over `flows D L v i j`. -/
theorem gattSim_eq_sum_flows [Fintype V] [CommSemiring R] (D : Digraph V) (L : ℕ)
    (A : ℕ → Matrix V V R) (v i j : V) :
    gattSim D L A v i j =
      ∑ lam ∈ flows D L v i j, firstAttentionWeight (attentionFlow L A lam) := by
  rw [gattSim_def, sum_flows]

/-- Matrix / walk-count formula for `gattSim`: when `D.Adj i j`, `gattSim` replaces the weighted
cumulative matrix `cumulAttention L A (L - m) v j` with the raw directed walk count
`#(D.finsetWalkLength (L - m) j v) = (D.adjMatrix R ^ (L - m)) j v`. -/
theorem gattSim_eq_sum_walkCount [Fintype V] [DecidableEq V] [CommSemiring R]
    (D : Digraph V) (L : ℕ) (A : ℕ → Matrix V V R) (v : V) {i j : V} (hadj : D.Adj i j) :
    gattSim D L A v i j =
      ∑ m ∈ Finset.Icc 1 L, (D.adjMatrix R ^ (L - m)) j v * A m j i := by
  have hterm :
      ∀ m' ∈ Finset.Icc 1 L,
        (∑ lam ∈ flowsOfLength D L v m' i j, firstAttentionWeight (attentionFlow L A lam)) =
          (D.adjMatrix R ^ (m' - 1)) j v * A (L + 1 - m') j i := by
    intro m' hm'
    obtain ⟨hm1, hmL⟩ := Finset.mem_Icc.mp hm'
    have hconst :
        ∀ lam ∈ flowsOfLength D L v m' i j,
          firstAttentionWeight (attentionFlow L A lam) = A (L + 1 - m') j i := by
      intro lam hlam
      rw [firstAttentionWeight_of_mem_flowsOfLength A hlam]
      have hidx : L - m' + 1 = L + 1 - m' := by omega
      rw [hidx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      flowsOfLength_eq_map_finsetWalkLength hm1 hmL hadj, Finset.card_map,
      ← D.adjMatrix_pow_apply_eq_card_finsetWalkLength R (m' - 1) j v]
  refine (gattSim_def D L A v i j).trans ((Finset.sum_congr rfl hterm).trans ?_)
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

/-- For a single-layer (`L = 1`) GAT, every flow has length `1` (`contribAdjust = 1`), so `gatt`
coincides identically with `gattSim`. -/
theorem gatt_eq_gattSim_of_one_layer [Fintype V] [CommSemiring R] (D : Digraph V)
    (A : ℕ → Matrix V V R) (v i j : V) :
    gatt D 1 A v i j = gattSim D 1 A v i j := by
  rw [gatt_def, gattSim_def]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun lam hlam ↦ ?_
  have hm1 : m = 1 := by
    rw [Finset.mem_Icc] at hm
    omega
  subst hm1
  have hlen : (attentionFlow 1 A lam).length = 1 := by
    rw [length_attentionFlow, length_of_mem_flowsOfLength hlam]
  rcases List.length_eq_one_iff.mp hlen with ⟨x, hx⟩
  rw [hx, contribAdjust_singleton, one_mul]

private theorem list_prod_nonneg_and_le_one :
    ∀ {xs : List ℝ}, (∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) → 0 ≤ xs.prod ∧ xs.prod ≤ 1
  | [], _ => ⟨by norm_num, le_rfl⟩
  | x :: xs, h => by
    obtain ⟨hx0, hx1⟩ := h x List.mem_cons_self
    obtain ⟨hp0, hp1⟩ := list_prod_nonneg_and_le_one fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    rw [List.prod_cons]
    exact ⟨mul_nonneg hx0 hp0, (mul_le_mul_of_nonneg_right hx1 hp0).trans (by simpa using hp1)⟩

/-- For attention weights in `[0, 1]`, every edge attribution satisfies
`0 ≤ gatt D L A v i j ≤ gattSim D L A v i j`. -/
theorem gatt_nonneg_and_le_gattSim [Fintype V] (D : Digraph V) (L : ℕ)
    {A : ℕ → Matrix V V ℝ}
    (hbnd : ∀ l ∈ Finset.Icc 1 L, ∀ u w : V, 0 ≤ A l w u ∧ A l w u ≤ 1)
    (v i j : V) :
    0 ≤ gatt D L A v i j ∧ gatt D L A v i j ≤ gattSim D L A v i j := by
  rw [gatt_def, gattSim_def]
  have hterm :
      ∀ m ∈ Finset.Icc 1 L, ∀ lam ∈ flowsOfLength D L v m i j,
        0 ≤ contribAdjust (attentionFlow L A lam) * firstAttentionWeight (attentionFlow L A lam) ∧
          contribAdjust (attentionFlow L A lam) * firstAttentionWeight (attentionFlow L A lam) ≤
            firstAttentionWeight (attentionFlow L A lam) := by
    intro m hm lam hlam
    obtain ⟨hm1, hmL⟩ := Finset.mem_Icc.mp hm
    have hlen : lam.length = m := length_of_mem_flowsOfLength hlam
    have hmem_af : ∀ x ∈ attentionFlow L A lam, 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨idx, hidx, rfl⟩
      have hidx_lam : idx < lam.length := by simpa [length_attentionFlow] using hidx
      have hget := getElem?_attentionFlow L A lam (k := idx + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hidx,
        List.getElem?_eq_getElem hidx_lam, Option.map_some, Option.some.injEq] at hget
      rw [hget]
      have hl : L - lam.length + (idx + 1) ∈ Finset.Icc 1 L := by
        rw [Finset.mem_Icc]
        omega
      exact hbnd _ hl _ _
    have haf_ne : attentionFlow L A lam ≠ [] := by
      intro hnil
      have h0 := congrArg List.length hnil
      simp only [length_attentionFlow, hlen, List.length_nil] at h0
      omega
    rcases List.exists_cons_of_ne_nil haf_ne with ⟨w₁, ws, haf⟩
    have hws : ∀ x ∈ ws, 0 ≤ x ∧ x ≤ 1 :=
      fun x hx ↦ hmem_af x (haf ▸ List.mem_cons_of_mem w₁ hx)
    obtain ⟨hc0, hc1⟩ := list_prod_nonneg_and_le_one hws
    have hw0 : 0 ≤ firstAttentionWeight (attentionFlow L A lam) := by
      rw [firstAttentionWeight_of_mem_flowsOfLength A hlam]
      have hl1 : L - m + 1 ∈ Finset.Icc 1 L := by
        rw [Finset.mem_Icc]
        omega
      exact (hbnd _ hl1 i j).1
    rw [haf, contribAdjust_cons]
    rw [haf] at hw0
    exact ⟨mul_nonneg hc0 hw0, mul_le_of_le_one_left hw0 hc1⟩
  exact ⟨Finset.sum_nonneg fun m hm ↦ Finset.sum_nonneg fun lam hlam ↦ (hterm m hm lam hlam).1,
    Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun lam hlam ↦ (hterm m hm lam hlam).2⟩

/-- Proximity-multiplicity scaling for `gatt`: when every flow in `flows D L v i j` carries
adjusted contribution `c`, `gatt` equals `#(flows D L v i j) * c`, scaling linearly with the number
of occurrences of edge `(i, j)` in the computation tree. -/
theorem gatt_eq_card_flows_mul_of_const_adjusted [Fintype V] [CommSemiring R]
    (D : Digraph V) (L : ℕ) (A : ℕ → Matrix V V R) (v i j : V) (c : R)
    (hconst : ∀ lam ∈ flows D L v i j,
      contribAdjust (attentionFlow L A lam) * firstAttentionWeight (attentionFlow L A lam) = c) :
    gatt D L A v i j = (#(flows D L v i j) : R) * c := by
  rw [gatt_eq_sum_flows, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Proximity-multiplicity scaling for `gattSim`: when edge `(i, j)` has layer-constant weight
`A l j i = c` across `1 ≤ l ≤ L`, `gattSim` equals `#(flows D L v i j) * c`, scaling linearly with
the number of occurrences in the computation tree. -/
theorem gattSim_eq_card_flows_mul_of_const_weight [Fintype V] [CommSemiring R]
    (D : Digraph V) (L : ℕ) (A : ℕ → Matrix V V R) (v i j : V) (c : R)
    (hconst : ∀ l ∈ Finset.Icc 1 L, A l j i = c) :
    gattSim D L A v i j = (#(flows D L v i j) : R) * c := by
  rw [gattSim_def]
  have hterm :
      ∀ m ∈ Finset.Icc 1 L,
        (∑ lam ∈ flowsOfLength D L v m i j, firstAttentionWeight (attentionFlow L A lam)) =
          (#(flowsOfLength D L v m i j) : R) * c := by
    intro m hm
    obtain ⟨hm1, hmL⟩ := Finset.mem_Icc.mp hm
    have hl : L - m + 1 ∈ Finset.Icc 1 L := by
      rw [Finset.mem_Icc]
      omega
    have hlam_eq :
        ∀ lam ∈ flowsOfLength D L v m i j, firstAttentionWeight (attentionFlow L A lam) = c := by
      intro lam hlam
      rw [firstAttentionWeight_of_mem_flowsOfLength A hlam, hconst _ hl]
    rw [Finset.sum_congr rfl hlam_eq, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, card_flows, Nat.cast_sum]

/-- Multiplicity invariance of `gattAvg`: when `flows D L v i j` is nonempty and every flow carries
adjusted contribution `c`, `gattAvg D L A v i j = c` regardless of `#(flows D L v i j)`. -/
theorem gattAvg_eq_const_of_const_adjusted [Fintype V] [Semifield R] [CharZero R]
    (D : Digraph V) (L : ℕ) (A : ℕ → Matrix V V R) (v i j : V) (c : R)
    (hflows : (flows D L v i j).Nonempty)
    (hconst : ∀ lam ∈ flows D L v i j,
      contribAdjust (attentionFlow L A lam) * firstAttentionWeight (attentionFlow L A lam) = c) :
    gattAvg D L A v i j = c := by
  rw [gattAvg_eq_gatt_div_card, gatt_eq_card_flows_mul_of_const_adjusted D L A v i j c hconst]
  have hne : (#(flows D L v i j) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hflows)
  exact mul_div_cancel_left₀ c hne

/-- Multiplicity invariance of `avgAtt`: when `1 ≤ L` and `A l j i = c` across `1 ≤ l ≤ L`,
`avgAtt L A i j = c` regardless of `D`, target node `v`, or `#(flows D L v i j)`. -/
theorem avgAtt_eq_const_of_const_weight [Semifield R] [CharZero R]
    {L : ℕ} (hL : 1 ≤ L) (A : ℕ → Matrix V V R) (i j : V) (c : R)
    (hconst : ∀ l ∈ Finset.Icc 1 L, A l j i = c) :
    avgAtt L A i j = c := by
  rw [avgAtt_def, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hcard : L + 1 - 1 = L := by omega
  rw [hcard]
  have hne : (L : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel_left₀ c hne

/-- If `j ≠ v`, no flow of length `1` from `(i, j)` can terminate at the root `v`. -/
theorem flowsOfLength_one_eq_empty_of_ne [Fintype V] {D : Digraph V} {L : ℕ} {v i j : V}
    (hne : j ≠ v) :
    flowsOfLength D L v 1 i j = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro lam hlam
  have hfirst := first_edge_of_mem_flowsOfLength hlam
  obtain ⟨u, _, hlast⟩ := last_edge_of_mem_flowsOfLength hlam
  simp only [Nat.sub_self] at hlast
  have heq := hfirst.symm.trans hlast
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  exact hne heq.2

/-- Downstream contribution adjustment for `gatt`: for any edge `(i, j)` with `j ≠ v` (so every
flow from `(i, j)` to `v` traverses a top-layer edge into `v`), scaling the top-layer attention
matrix `A L` by `γ` while keeping lower layers unchanged scales `gatt` by `γ`. -/
theorem gatt_scale_top_layer_of_ne [Fintype V] [CommSemiring R]
    (D : Digraph V) (L : ℕ) (A B : ℕ → Matrix V V R) (γ : R)
    (hBL : B L = γ • A L) (hB_lt : ∀ l < L, B l = A l)
    {v : V} (i : V) {j : V} (hne : j ≠ v) :
    gatt D L B v i j = γ * gatt D L A v i j := by
  rw [gatt_def, gatt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmL⟩ := Finset.mem_Icc.mp hm
  by_cases hm_eq : m = 1
  · subst hm_eq
    simp [flowsOfLength_one_eq_empty_of_ne hne]
  · have hm2 : 2 ≤ m := by omega
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    have hlen : lam.length = m := length_of_mem_flowsOfLength hlam
    have hlam_ne : lam ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hlen
      omega
    rcases List.exists_cons_of_ne_nil hlam_ne with ⟨e₁, rest, rfl⟩
    simp only [List.length_cons] at hlen
    have hr_ne : rest ≠ [] := by
      intro hr0
      rw [hr0, List.length_nil] at hlen
      omega
    obtain ⟨init, elast, hrest'⟩ : ∃ init elast, init ++ [elast] = rest :=
      ⟨rest.dropLast, rest.getLast hr_ne, List.dropLast_append_getLast hr_ne⟩
    subst hrest'
    simp only [List.length_append, List.length_singleton] at hlen
    have hcons_le : (init ++ [elast]).length + 1 ≤ L := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hcat_le : init.length + 1 ≤ L := by omega
    rw [attentionFlow_cons L B e₁ (init ++ [elast]) hcons_le,
      attentionFlow_cons L A e₁ (init ++ [elast]) hcons_le,
      contribAdjust_cons, contribAdjust_cons, firstAttentionWeight_cons, firstAttentionWeight_cons,
      attentionFlow_concat L B init elast hcat_le,
      attentionFlow_concat L A init elast hcat_le,
      List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
    have hinit_congr :
        attentionFlow (L - 1) B init = attentionFlow (L - 1) A init := by
      refine attentionFlow_congr_layers (by omega) fun l hl ↦ hB_lt l ?_
      rw [Finset.mem_Icc] at hl
      omega
    have hfirst_lt : L - (init ++ [elast]).length < L := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [hinit_congr, hB_lt _ hfirst_lt, hBL, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Downstream contribution adjustment for `gattAvg`: for any edge `(i, j)` with `j ≠ v`, scaling
top-layer attention `A L` by `γ` while keeping lower layers unchanged scales `gattAvg` by `γ`. -/
theorem gattAvg_scale_top_layer_of_ne [Fintype V] [Semifield R]
    (D : Digraph V) (L : ℕ) (A B : ℕ → Matrix V V R) (γ : R)
    (hBL : B L = γ • A L) (hB_lt : ∀ l < L, B l = A l)
    {v : V} (i : V) {j : V} (hne : j ≠ v) :
    gattAvg D L B v i j = γ * gattAvg D L A v i j := by
  rw [gattAvg_eq_gatt_div_card, gattAvg_eq_gatt_div_card,
    gatt_scale_top_layer_of_ne D L A B γ hBL hB_lt i hne, mul_div_assoc]

/-- Insensitivity of `gattSim` to downstream attention weights: `gattSim D L A v i j` depends only
on the target edge's own weights `l ↦ A l j i` (`1 ≤ l ≤ L`) and is invariant to arbitrary changes
on all other edges. -/
theorem gattSim_congr_target_edge [Fintype V] [CommSemiring R]
    (D : Digraph V) (L : ℕ) {A B : ℕ → Matrix V V R} (v i j : V)
    (htarget : ∀ l ∈ Finset.Icc 1 L, A l j i = B l j i) :
    gattSim D L A v i j = gattSim D L B v i j := by
  rw [gattSim_def, gattSim_def]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun lam hlam ↦ ?_
  obtain ⟨hm1, hmL⟩ := Finset.mem_Icc.mp hm
  rw [firstAttentionWeight_of_mem_flowsOfLength A hlam,
    firstAttentionWeight_of_mem_flowsOfLength B hlam]
  refine htarget (L - m + 1) ?_
  rw [Finset.mem_Icc]
  omega

/-- Insensitivity of `avgAtt` to downstream attention weights: `avgAtt L A i j` depends only on
`l ↦ A l j i` (`1 ≤ l ≤ L`). -/
theorem avgAtt_congr_target_edge [Semifield R]
    (L : ℕ) {A B : ℕ → Matrix V V R} (i j : V)
    (htarget : ∀ l ∈ Finset.Icc 1 L, A l j i = B l j i) :
    avgAtt L A i j = avgAtt L B i j := by
  rw [avgAtt_def, avgAtt_def, Finset.sum_congr rfl htarget]

end AblationsAndPrinciples

end Papers.arxiv_2406_04612
