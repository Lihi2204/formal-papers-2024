module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.Combinatorics.SimpleGraph.TreeCounting
public import PaperLib.Probability.Percolation.RandomGraphProcess

/-!
# Preliminaries for Minimum Degree $k$ and $k$-Connectedness (Diskin–Geisler)

Paper-level preliminary bridges for Sahar Diskin and Anna Geisler, *Minimum degree $k$ and
$k$-connectedness usually arrive together* (`arXiv:2409.14398`,
`main.tex`, Sections 1–2, lines 76–124), built over
`PaperLib.Combinatorics.SimpleGraph.GraphTransport`,
`PaperLib.Combinatorics.SimpleGraph.TreeCounting`,
`PaperLib.Probability.Percolation.RandomGraphProcess`, and
`PaperLib.Probability.Percolation.Isoperimetry`:

1. **Deterministic hitting-time dominance (`main.tex` l.81)**:
   `ProbabilityTheory.RandomGraphProcess.hittingTime_minDegree_le_isVertexConnected` together with
   its `k = 1` `SimpleGraph.Connected` specialization
   `hittingTime_isVertexConnected_one_eq_connected` and `hittingTime_minDegree_one_le_connected`.
2. **Graph notation bridges (`main.tex` l.107–108)**:
   canonical `SimpleGraph.edgeBoundarySet` and `SimpleGraph.externalNeighborSet`, plus the
   restricted vertex degree `degIn` and the two-part degree lower-bound split
   `exists_degIn_ge_div_three_of_subset`.
3. **Rooted subtree counting (`main.tex` l.114, `[BFM98, Lemma 2]`)**:
   regular-graph specializations `ncard_rootedSubtrees_le_exp_mul_pow_of_regular` and
   `sum_ncard_rootedSubtrees_le_of_regular`.
4. **Percolation matching lemma (`main.tex` l.111, l.119–122, `[DEKK24, Lemma 3.8]`)**:
   non-asymptotic existential form `exists_delta_bondMeasure_exists_matching_ge` and
   sequence-of-graphs asymptotic form `exists_delta_bondMeasure_exists_matching_seq`.
5. **Deterministic `(P1) + (P2)` `k`-connectedness**:
   asymptotic host-graph connectivity `isVertexConnected_of_global_and_local_expansion`.
6. **Concrete non-vacuity witnesses** on `C₄` (`cycleGraph 4`) and `K₄` (`⊤ : SimpleGraph (Fin 4)`).

## Main declarations

- `Papers.arxiv_2409_14398.hittingTime_isVertexConnected_one_eq_connected`,
  `Papers.arxiv_2409_14398.hittingTime_minDegree_one_le_connected`.
- `Papers.arxiv_2409_14398.degIn`, `Papers.arxiv_2409_14398.degIn_def`,
  `Papers.arxiv_2409_14398.degIn_empty`, `Papers.arxiv_2409_14398.degIn_univ`,
  `Papers.arxiv_2409_14398.degIn_le_degree`, `Papers.arxiv_2409_14398.degIn_le_ncard`,
  `Papers.arxiv_2409_14398.degIn_mono`, `Papers.arxiv_2409_14398.degIn_union_le`,
  `Papers.arxiv_2409_14398.degIn_sdiff_add_degIn_inter`,
  `Papers.arxiv_2409_14398.degIn_disjoint_union`,
  `Papers.arxiv_2409_14398.exists_degIn_ge_div_three_of_subset`.
- `Papers.arxiv_2409_14398.ncard_rootedSubtrees_le_exp_mul_pow_of_regular`,
  `Papers.arxiv_2409_14398.sum_ncard_rootedSubtrees_le_of_regular`.
- `Papers.arxiv_2409_14398.exists_delta_bondMeasure_exists_matching_ge`,
  `Papers.arxiv_2409_14398.exists_delta_bondMeasure_exists_matching_seq`.
- `Papers.arxiv_2409_14398.isVertexConnected_of_global_and_local_expansion`.
- `Papers.arxiv_2409_14398.exists_nontrivial_prelim_witness_cycleFour`,
  `Papers.arxiv_2409_14398.exists_nontrivial_prelim_witness_topFour`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `l.81` (deterministic hitting-time dominance $\tau_k \le \tau_{kc}$,
    $\tau_1 \le \tau_{\mathrm{conn}}$):
    `ProbabilityTheory.RandomGraphProcess.hittingTime_minDegree_le_isVertexConnected`,
    `Papers.arxiv_2409_14398.hittingTime_isVertexConnected_one_eq_connected`,
    `Papers.arxiv_2409_14398.hittingTime_minDegree_one_le_connected`.
  - `l.87–90` (`(P1)` and `(P2)` deterministic host `k`-connectedness):
    `Papers.arxiv_2409_14398.isVertexConnected_of_global_and_local_expansion`.
  - `l.107–108` ($N_G(S)$, $E_G(S, S^C)$, $e_G(S, S^C)$, $\deg_G(v, S)$):
    `SimpleGraph.edgeBoundarySet`, `SimpleGraph.externalNeighborSet`,
    `Papers.arxiv_2409_14398.degIn`, `Papers.arxiv_2409_14398.degIn_def`,
    `Papers.arxiv_2409_14398.exists_degIn_ge_div_three_of_subset`.
  - `\label{l: trees}` (`l.114–116`):
    `Papers.arxiv_2409_14398.ncard_rootedSubtrees_le_exp_mul_pow_of_regular`,
    `Papers.arxiv_2409_14398.sum_ncard_rootedSubtrees_le_of_regular`.
  - `\label{l: matching}` (`l.111`, `l.119–122`):
    `Papers.arxiv_2409_14398.exists_delta_bondMeasure_exists_matching_ge`,
    `Papers.arxiv_2409_14398.exists_delta_bondMeasure_exists_matching_seq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph ProbabilityTheory.RandomGraphProcess
open scoped Finset

/-! ### 1. Deterministic hitting-time dominance (`main.tex` l.81) -/

section HittingTimeDominance

/-- On a finite vertex type with at least two vertices, `1`-vertex-connectivity has the same
hitting time as graph connectedness. -/
theorem hittingTime_isVertexConnected_one_eq_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hV : 2 ≤ Fintype.card V) (π : EdgeOrder G) :
    hittingTime G {H : SimpleGraph V | H.IsVertexConnected 1} π =
      hittingTime G {H : SimpleGraph V | H.Connected} π := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  congr 1
  ext H
  simp [isVertexConnected_one, hnt]

/-- On a finite graph with at least two vertices, the hitting time of minimum degree at least `1`
is deterministically at most the hitting time of connectedness. -/
theorem hittingTime_minDegree_one_le_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hV : 2 ≤ Fintype.card V) (π : EdgeOrder G) :
    hittingTime G {H : SimpleGraph V | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} π ≤
      hittingTime G {H : SimpleGraph V | H.Connected} π :=
  (hittingTime_minDegree_le_isVertexConnected 1 π).trans_eq
    (hittingTime_isVertexConnected_one_eq_connected G hV π)

end HittingTimeDominance

/-! ### 2. Graph notation bridges (`main.tex` l.107–108) -/

section GraphNotation

/-- Number of neighbors $\deg_G(v, S)$ of vertex $v$ inside vertex subset $S$. -/
noncomputable def degIn {V : Type*} (G : SimpleGraph V) (v : V) (S : Set V) : ℕ :=
  (G.neighborSet v ∩ S).ncard

/-- Definitional expansion of `degIn`. -/
theorem degIn_def {V : Type*} (G : SimpleGraph V) (v : V) (S : Set V) :
    degIn G v S = (G.neighborSet v ∩ S).ncard :=
  rfl

@[simp, grind =]
theorem degIn_empty {V : Type*} (G : SimpleGraph V) (v : V) :
    degIn G v ∅ = 0 := by
  simp [degIn_def]

@[simp, grind =]
theorem degIn_univ {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    degIn G v Set.univ = G.degree v := by
  rw [degIn_def, Set.inter_univ, ← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree]

/-- On a locally finite neighborhood, `degIn G v S` is at most `G.degree v`. -/
theorem degIn_le_degree {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)]
    (S : Set V) : degIn G v S ≤ G.degree v := by
  rw [degIn_def, ← degIn_univ G v, degIn_def, Set.inter_univ]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite (G.neighborSet v))

/-- For any finite subset `S`, `degIn G v S ≤ S.ncard`. -/
theorem degIn_le_ncard {V : Type*} (G : SimpleGraph V) (v : V) {S : Set V}
    (hS : S.Finite) : degIn G v S ≤ S.ncard := by
  rw [degIn_def]
  exact Set.ncard_le_ncard Set.inter_subset_right hS

/-- Monotonicity of `degIn G v ·` under subset inclusion on a locally finite neighborhood. -/
theorem degIn_mono {V : Type*} (G : SimpleGraph V) (v : V) [Finite (G.neighborSet v)]
    {A B : Set V} (hAB : A ⊆ B) : degIn G v A ≤ degIn G v B := by
  rw [degIn_def, degIn_def]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right (G.neighborSet v) hAB)
    ((Set.toFinite (G.neighborSet v)).subset Set.inter_subset_left)

/-- Subadditivity of `degIn G v ·` over set unions. -/
theorem degIn_union_le {V : Type*} (G : SimpleGraph V) (v : V) (A B : Set V) :
    degIn G v (A ∪ B) ≤ degIn G v A + degIn G v B := by
  rw [degIn_def, degIn_def, degIn_def, Set.inter_union_distrib_left]
  exact Set.ncard_union_le _ _

/-- Partition identity `degIn G v (A \ B) + degIn G v (A ∩ B) = degIn G v A`. -/
theorem degIn_sdiff_add_degIn_inter {V : Type*} (G : SimpleGraph V) (v : V)
    [Finite (G.neighborSet v)] (A B : Set V) :
    degIn G v (A \ B) + degIn G v (A ∩ B) = degIn G v A := by
  have hfin : (G.neighborSet v ∩ A).Finite :=
    (Set.toFinite (G.neighborSet v)).subset Set.inter_subset_left
  rw [degIn_def, degIn_def, degIn_def]
  have hdisj : Disjoint (G.neighborSet v ∩ (A \ B)) (G.neighborSet v ∩ (A ∩ B)) :=
    Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨_, hy⟩ ↦ hx.2 hy.2
  have hunion : (G.neighborSet v ∩ (A \ B)) ∪ (G.neighborSet v ∩ (A ∩ B)) =
      G.neighborSet v ∩ A := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [← Set.ncard_union_eq hdisj (hfin.subset (Set.inter_subset_inter_right _ Set.sdiff_subset))
    (hfin.subset (Set.inter_subset_inter_right _ Set.inter_subset_left)), hunion]

/-- Additivity of `degIn G v ·` on disjoint vertex subsets. -/
theorem degIn_disjoint_union {V : Type*} (G : SimpleGraph V) (v : V)
    [Finite (G.neighborSet v)] {A B : Set V} (hAB : Disjoint A B) :
    degIn G v (A ∪ B) = degIn G v A + degIn G v B := by
  have hfin : (G.neighborSet v).Finite := Set.toFinite _
  rw [degIn_def, degIn_def, degIn_def, Set.inter_union_distrib_left]
  exact Set.ncard_union_eq (hAB.mono Set.inter_subset_right Set.inter_subset_right)
    (hfin.subset Set.inter_subset_left) (hfin.subset Set.inter_subset_left)

/-- Two-part degree lower bound: in a `d`-regular graph, if `N_G(v) ⊆ A ∪ B ∪ K` with `A`, `B`
disjoint, `|K| ≤ k` (`K` finite), and `3 * k ≤ d`, then at least one of `deg_G(v, A)` or
`deg_G(v, B)` is at least `d / 3`. -/
theorem exists_degIn_ge_div_three_of_subset {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d k : ℕ} (hd : G.IsRegularOfDegree d) {K A B : Set V} (hKfin : K.Finite)
    (hK : K.ncard ≤ k) (hkd : 3 * k ≤ d) (hAB : Disjoint A B) {v : V}
    (hsub : G.neighborSet v ⊆ A ∪ B ∪ K) :
    (d : ℝ) / 3 ≤ (degIn G v A : ℝ) ∨ (d : ℝ) / 3 ≤ (degIn G v B : ℝ) := by
  have hcover : G.neighborSet v ∩ (A ∪ B ∪ K) = G.neighborSet v :=
    Set.inter_eq_left.mpr hsub
  have hd_le : d ≤ degIn G v A + degIn G v B + k := by
    calc d = G.degree v := (hd.degree_eq v).symm
      _ = degIn G v Set.univ := (degIn_univ G v).symm
      _ = degIn G v (A ∪ B ∪ K) := by rw [degIn_def, Set.inter_univ, ← hcover, ← degIn_def]
      _ ≤ degIn G v (A ∪ B) + degIn G v K := degIn_union_le G v (A ∪ B) K
      _ = degIn G v A + degIn G v B + degIn G v K := by rw [degIn_disjoint_union G v hAB]
      _ ≤ degIn G v A + degIn G v B + K.ncard := Nat.add_le_add_left (degIn_le_ncard G v hKfin) _
      _ ≤ degIn G v A + degIn G v B + k := Nat.add_le_add_left hK _
  have hd_le_r : (d : ℝ) ≤ (degIn G v A : ℝ) + (degIn G v B : ℝ) + (k : ℝ) := by
    exact_mod_cast hd_le
  have hkd_r : 3 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  by_contra! hnot
  linarith

end GraphNotation

/-! ### 3. Rooted subtree counting (Lemma 2.1, `main.tex` l.114) -/

section RootedSubtreeCounting

/-- On a finite `d`-regular graph, the number of `m`-vertex subtrees (`m ≥ 1`) rooted at a fixed
vertex `v` is at most `(e * d) ^ (m - 1)`. -/
theorem ncard_rootedSubtrees_le_exp_mul_pow_of_regular {V : Type*} [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (v : V) {d m : ℕ} (hd : G.IsRegularOfDegree d) (hm : 1 ≤ m) :
    ((G.rootedSubtrees v m).ncard : ℝ) ≤ (Real.exp 1 * (d : ℝ)) ^ (m - 1) :=
  G.ncard_rootedSubtrees_le_exp_mul_pow v (fun u ↦ (hd.degree_eq u).le) hm

/-- Summed rooted subtree upper bound: on an `n`-vertex `d`-regular graph, the total number of
`m`-vertex rooted subtrees (`m ≥ 1`) over all roots `v : V` is at most `n * (e * d) ^ (m - 1)`. -/
theorem sum_ncard_rootedSubtrees_le_of_regular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d m : ℕ} (hd : G.IsRegularOfDegree d) (hm : 1 ≤ m) :
    ∑ v : V, ((G.rootedSubtrees v m).ncard : ℝ) ≤
      (Fintype.card V : ℝ) * (Real.exp 1 * (d : ℝ)) ^ (m - 1) := by
  calc ∑ v : V, ((G.rootedSubtrees v m).ncard : ℝ)
      ≤ ∑ _v : V, (Real.exp 1 * (d : ℝ)) ^ (m - 1) :=
        Finset.sum_le_sum fun v _ ↦ ncard_rootedSubtrees_le_exp_mul_pow_of_regular G v hd hm
    _ = (Fintype.card V : ℝ) * (Real.exp 1 * (d : ℝ)) ^ (m - 1) := by simp

end RootedSubtreeCounting

/-! ### 4. Percolation matching lemma (Lemma 2.2, `main.tex` l.119–122) -/

section PercolationMatching

/-- **Non-asymptotic percolation matching lemma**: for any `δ₁ > 0`, there exists `δ₂ > 0`
depending only on `δ₁` such that in any finite `d`-regular graph (`d ≥ 1`) and any edge subset
`F ⊆ G.edgeFinset` with `0 ≤ s ≤ #F`, bond percolation at density `proj_[0,1](δ₁ / d)` contains an
open matching `M ⊆ F` of size at least `δ₂ * s / d` with probability at least
`1 - exp(-(δ₂ * s / d))`. -/
theorem exists_delta_bondMeasure_exists_matching_ge {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ δ₂ > (0 : ℝ), ∀ {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [G.LocallyFinite]
      {d : ℕ}, 1 ≤ d → G.IsRegularOfDegree d →
      ∀ (F : Finset (Sym2 V)), F ⊆ G.edgeFinset →
      ∀ s : ℝ, 0 ≤ s → s ≤ (#F : ℝ) →
        1 - Real.exp (-(δ₂ * s / (d : ℝ))) ≤
          (G.bondMeasure (Set.projIcc 0 1 zero_le_one (δ₁ / (d : ℝ)))).real
            {ω | ∃ M ⊆ F, (∀ e ∈ M, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true) ∧
              IsMatchingEdgeFinset M ∧ δ₂ * s / (d : ℝ) ≤ (#M : ℝ)} := by
  refine ⟨min δ₁ 1 / 24, by positivity, fun {V} G _ _ {d} hd hreg F hF s hs0 hsF ↦ ?_⟩
  exact bondMeasure_real_exists_matching_ge G hd (fun v ↦ (hreg.degree_eq v).le) hF hs0 hsF hδ₁

/-- **Asymptotic percolation matching lemma**: for a sequence of `d m`-regular graphs with
`d m → ∞`, edge sets `F m ⊆ (G m).edgeFinset` with `#(F m) ≥ s m` and `s m = Ω(d m)`, and fixed
`δ₁ > 0`, there exists `δ₂ > 0` such that eventually `δ₁ / d m ∈ [0, 1]` and `(G m)_{δ₁ / d m}`
contains a matching `M ⊆ F m` of size at least `δ₂ * s m / d m` with probability at least
`1 - exp(-(δ₂ * s m / d m))`. -/
theorem exists_delta_bondMeasure_exists_matching_seq {V : ℕ → Type*}
    (G : ∀ m, SimpleGraph (V m)) [∀ m, Fintype (G m).edgeSet] [∀ m, (G m).LocallyFinite]
    {d : ℕ → ℕ} (hd_tendsto : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hreg : ∀ᶠ m in Filter.atTop, (G m).IsRegularOfDegree (d m))
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {s : ℕ → ℝ}
    (hs : ∃ c₀ > (0 : ℝ), ∀ᶠ m in Filter.atTop, c₀ * (d m : ℝ) ≤ s m)
    (F : ∀ m, Finset (Sym2 (V m))) (hF : ∀ᶠ m in Filter.atTop, F m ⊆ (G m).edgeFinset)
    (hsF : ∀ᶠ m in Filter.atTop, s m ≤ (#(F m) : ℝ)) :
    ∃ δ₂ > (0 : ℝ), ∀ᶠ m in Filter.atTop,
      δ₁ / (d m : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - Real.exp (-(δ₂ * s m / (d m : ℝ))) ≤
        ((G m).bondMeasure (Set.projIcc 0 1 zero_le_one (δ₁ / (d m : ℝ)))).real
          {ω | ∃ M ⊆ F m, (∀ e ∈ M, ∃ he : e ∈ (G m).edgeSet, ω ⟨e, he⟩ = true) ∧
            IsMatchingEdgeFinset M ∧ δ₂ * s m / (d m : ℝ) ≤ (#M : ℝ)} := by
  obtain ⟨δ₂, hδ₂, hmatch⟩ := exists_delta_bondMeasure_exists_matching_ge hδ₁
  obtain ⟨c₀, hc₀, hsc₀⟩ := hs
  have hd_ge_one : ∀ᶠ m in Filter.atTop, 1 ≤ d m :=
    hd_tendsto.eventually_ge_atTop 1
  have hd_ge_delta : ∀ᶠ m in Filter.atTop, δ₁ ≤ (d m : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hd_tendsto).eventually_ge_atTop δ₁
  refine ⟨δ₂, hδ₂, ?_⟩
  filter_upwards [hreg, hsc₀, hF, hsF, hd_ge_one, hd_ge_delta] with
      m hm_reg hm_s hm_F hm_sF hm_d1 hm_dd
  have hd_pos : (0 : ℝ) < (d m : ℝ) := Nat.cast_pos.mpr hm_d1
  have hmem : δ₁ / (d m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hδ₁.le hd_pos.le, (div_le_one hd_pos).mpr hm_dd⟩
  have hs0 : 0 ≤ s m := (mul_nonneg hc₀.le (Nat.cast_nonneg (d m))).trans hm_s
  exact ⟨hmem, hmatch (G m) hm_d1 hm_reg (F m) hm_F (s m) hs0 hm_sF⟩

end PercolationMatching

/-! ### 5. Deterministic `(P1) + (P2)` `k`-connectedness -/

section ExpansionConnectivity

/-- Deterministic `(P1) + (P2)` `k`-connectedness: a sequence of finite `d m`-regular graphs with
`d m → ∞` and `|V m| → ∞` satisfying global edge expansion `c * |U|` for `2 * |U| ≤ |V m|` and
local near-regular edge expansion `(1 - ε) * d m * |U|` (`ε < 1 / 2`) for
`|U| ≤ C * d m * log |V m|` (`0 < C`) is eventually `k`-vertex-connected. -/
theorem isVertexConnected_of_global_and_local_expansion {V : ℕ → Type*}
    [∀ m, Fintype (V m)] (G : ∀ m, SimpleGraph (V m)) [∀ m, (G m).LocallyFinite]
    {d : ℕ → ℕ} (hd_tendsto : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hn_tendsto : Filter.Tendsto (fun m ↦ Fintype.card (V m)) Filter.atTop Filter.atTop)
    (hreg : ∀ᶠ m in Filter.atTop, (G m).IsRegularOfDegree (d m))
    (k : ℕ) {ε c C : ℝ} (hε : ε < 1 / 2) (hc : 0 < c) (hC : 0 < C)
    (hglob : ∀ᶠ m in Filter.atTop, ∀ U : Set (V m),
      2 * U.ncard ≤ Fintype.card (V m) →
        c * (U.ncard : ℝ) ≤ (((G m).edgeBoundarySet U).ncard : ℝ))
    (hloc : ∀ᶠ m in Filter.atTop, ∀ U : Set (V m),
      (U.ncard : ℝ) ≤ C * (d m : ℝ) * Real.log (Fintype.card (V m)) →
        (1 - ε) * (d m : ℝ) * (U.ncard : ℝ) ≤ (((G m).edgeBoundarySet U).ncard : ℝ)) :
    ∀ᶠ m in Filter.atTop, (G m).IsVertexConnected k := by
  have hd_pos_ev : ∀ᶠ m in Filter.atTop, 1 ≤ d m :=
    hd_tendsto.eventually_ge_atTop 1
  have hkd_ev : ∀ᶠ m in Filter.atTop, 3 * k ≤ d m :=
    hd_tendsto.eventually_ge_atTop (3 * k)
  have hkn_ev : ∀ᶠ m in Filter.atTop, 2 * k + 1 ≤ Fintype.card (V m) :=
    hn_tendsto.eventually_ge_atTop (2 * k + 1)
  have hlog_ev : ∀ᶠ m in Filter.atTop,
      (k : ℝ) < c * C * Real.log (Fintype.card (V m)) := by
    have htlog : Filter.Tendsto (fun m ↦ Real.log (Fintype.card (V m)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_tendsto)
    have hmul : Filter.Tendsto (fun m ↦ (c * C) * Real.log (Fintype.card (V m)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (mul_pos hc hC) htlog
    exact hmul.eventually_gt_atTop (k : ℝ)
  filter_upwards [hreg, hglob, hloc, hd_pos_ev, hkd_ev, hkn_ev, hlog_ev] with
      m hm_reg hm_glob hm_loc hm_d1 hm_kd hm_kn hm_log
  have hd_pos : (0 : ℝ) < (d m : ℝ) := Nat.cast_pos.mpr hm_d1
  have hkL : (k : ℝ) * (d m : ℝ) < c * (C * (d m : ℝ) * Real.log (Fintype.card (V m))) := by
    calc (k : ℝ) * (d m : ℝ)
        < (c * C * Real.log (Fintype.card (V m))) * (d m : ℝ) :=
          mul_lt_mul_of_pos_right hm_log hd_pos
      _ = c * (C * (d m : ℝ) * Real.log (Fintype.card (V m))) := by ring
  exact isVertexConnected_of_edgeBoundary_expansion (G := G m) hm_reg hε hc
    (fun U _ hU ↦ hm_glob U hU) (fun U _ hU ↦ hm_loc U hU) hm_kd hkL (by omega)

end ExpansionConnectivity

/-! ### 6. Concrete non-vacuity witnesses on `C₄` and `K₄` -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness on `C₄ = cycleGraph 4` (`2`-regular, non-complete): exercises
hitting-time dominance (`k = 1`), `SimpleGraph.externalNeighborSet`,
`exists_degIn_ge_div_three_of_subset`, and `exists_delta_bondMeasure_exists_matching_ge`
simultaneously. -/
theorem exists_nontrivial_prelim_witness_cycleFour :
    let C4 : SimpleGraph (Fin 4) := cycleGraph 4
    (∀ π : EdgeOrder C4,
      hittingTime C4 {H : SimpleGraph (Fin 4) | ∀ [DecidableRel H.Adj], 1 ≤ H.minDegree} π ≤
        hittingTime C4 {H : SimpleGraph (Fin 4) | H.Connected} π) ∧
    C4.externalNeighborSet {0, 1} = {2, 3} ∧
    ((2 : ℝ) / 3 ≤ (degIn C4 0 {1} : ℝ) ∨ (2 : ℝ) / 3 ≤ (degIn C4 0 {3} : ℝ)) ∧
    (∃ δ₂ > (0 : ℝ),
      (0 : ℝ) < 1 - Real.exp (-(δ₂ * 4 / (2 : ℕ))) ∧
      1 - Real.exp (-(δ₂ * 4 / (2 : ℕ))) ≤
        (C4.bondMeasure (Set.projIcc 0 1 zero_le_one ((1 : ℝ) / (2 : ℕ)))).real
          {ω | ∃ M ⊆ C4.edgeFinset,
            (∀ e ∈ M, ∃ he : e ∈ C4.edgeSet, ω ⟨e, he⟩ = true) ∧
            IsMatchingEdgeFinset M ∧ δ₂ * 4 / (2 : ℕ) ≤ (#M : ℝ)}) := by
  let C4 : SimpleGraph (Fin 4) := cycleGraph 4
  have hreg : C4.IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
  have hcard : Fintype.card C4.edgeSet = 4 := by
    rw [card_edgeSet]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π
    exact hittingTime_minDegree_one_le_connected C4 (by decide) π
  · ext v
    rw [mem_externalNeighborSet_iff]
    fin_cases v
    · simp
    · simp
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, 1, by simp, by decide⟩⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨by decide, 0, by simp, by decide⟩⟩
  · refine exists_degIn_ge_div_three_of_subset hreg (K := ∅) (k := 0) Set.finite_empty
      (by simp) (by decide) (Set.disjoint_iff.mpr fun x ⟨hx1, hx3⟩ ↦ by
        rw [Set.mem_singleton_iff] at hx1 hx3; exact absurd (hx1.symm.trans hx3) (by decide)) ?_
    intro w hw
    rw [mem_neighborSet] at hw
    fin_cases w
    · exact absurd hw (by decide)
    · simp
    · exact absurd hw (by decide)
    · simp
  · obtain ⟨δ₂, hδ₂, hmatch⟩ := exists_delta_bondMeasure_exists_matching_ge (δ₁ := 1) (by norm_num)
    refine ⟨δ₂, hδ₂, ?_, hmatch C4 (by decide) hreg C4.edgeFinset Finset.Subset.rfl 4 (by norm_num)
      (by rw [edgeFinset_card, hcard]; norm_num)⟩
    have hpos : (0 : ℝ) < δ₂ * 4 / (2 : ℕ) := by positivity
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)]

/-- Concrete non-vacuity witness on `K₄ = (⊤ : SimpleGraph (Fin 4))` (`3`-regular): exercises
`exists_degIn_ge_div_three_of_subset` with a nonempty separator `K = {3}` (`k = 1`) and
`sum_ncard_rootedSubtrees_le_of_regular` (`m = 2`). -/
theorem exists_nontrivial_prelim_witness_topFour :
    let K4 : SimpleGraph (Fin 4) := ⊤
    ((3 : ℝ) / 3 ≤ (degIn K4 0 {1} : ℝ) ∨ (3 : ℝ) / 3 ≤ (degIn K4 0 {2} : ℝ)) ∧
    ∑ v : Fin 4, ((K4.rootedSubtrees v 2).ncard : ℝ) ≤
      (Fintype.card (Fin 4) : ℝ) * (Real.exp 1 * (3 : ℕ)) ^ (2 - 1) := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  have hreg : K4.IsRegularOfDegree 3 := by
    simpa using IsRegularOfDegree.top (V := Fin 4)
  refine ⟨?_, sum_ncard_rootedSubtrees_le_of_regular K4 hreg (by decide)⟩
  refine exists_degIn_ge_div_three_of_subset hreg (K := {3}) (k := 1) (Set.finite_singleton 3)
    (by simp) (by decide) (Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
      rw [Set.mem_singleton_iff] at hx1 hx2; exact absurd (hx1.symm.trans hx2) (by decide)) ?_
  intro w hw
  rw [mem_neighborSet, top_adj] at hw
  fin_cases w <;> simp at hw ⊢

end NonVacuityWitnesses

end Papers.arxiv_2409_14398
