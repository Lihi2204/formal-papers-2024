module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.EvenCycleExtremal
public import Papers.arxiv_2411_15579.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteGirthZarankiewicz
import PaperLib.Combinatorics.ExtremalGraphTheory.WalkPowerInequality
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 6 Preliminaries: Even-Cycle Extremal Bounds, Balanced Bipartitions, and Padding

Formalizes the Section 6 cited theorems (`\label{THM:girth-upper}`, and Füredi–Naor–Verstraëte
2006) along with
bipartite subgraph extraction, balanced bipartition degree-power preservation, graph padding, and
the standard bipartition parts `leftPart`/`rightPart` for `arXiv:2411.15579` inside
`namespace Papers.arxiv_2411_15579`.

## Axiom disclosure

All declarations in this module (`thm_girth_upper`, `thm_nv05_c2k_zaran`, `thm_path_hom`,
`prop_w4_three_halves_norm`, `thm_furedi_naor_verstraete`, and all bipartite-subgraph,
balanced-bipartition, and padding API) use strictly standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter
open scoped SimpleGraph

/-! ### 1. Section 6 preliminary and cited theorems -/

/-- Lam–Verstraëte (2005) upper bound (`arXiv-version.tex`, lines
1285–1293): `ex(n, C_{≤ 2ℓ}) ≤ (1 / 2) * n ^ (1 + 1 / ℓ) + 2 ^ (ℓ ^ 2) * n` for `3 ≤ ℓ`. -/
theorem thm_girth_upper {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (n : ℕ) :
    (SimpleGraph.evenCycleExtremalNumber n ℓ : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) + (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) :=
  SimpleGraph.extremalNumber_free_evenCycles_le hℓ n

/-- Naor–Verstraëte (2005) asymmetric bipartite Zarankiewicz bound (`arXiv-version.tex`, lines
1295–1313) for `C_{≤ 2ℓ}`-free bipartite graphs. -/
theorem thm_nv05_c2k_zaran {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {U W : Finset V} (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hfree : IsEvenCycleFreeUpTo ℓ G) :
    (Odd ℓ → (#G.edgeFinset : ℝ) ≤
        4 * (((#U * #W : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ))) + (#W : ℝ) + (#U : ℝ))) ∧
    (Even ℓ → (#G.edgeFinset : ℝ) ≤
        4 * (((#U * #W : ℝ)) ^ ((1 : ℝ) / 2) * (#U : ℝ) ^ (1 / (ℓ : ℝ)) +
          (#W : ℝ) + (#U : ℝ))) ∧
    (1 ≤ #U → #U ≤ #W → (#G.edgeFinset : ℝ) ≤
        4 * (((#U * #W : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ))) + (#W : ℝ) + (#U : ℝ))) ∧
    (1 ≤ #U → 1 ≤ #W → (#U : ℝ) ≤ (#W : ℝ) ^ (((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) →
      (#G.edgeFinset : ℝ) ≤ 12 * (#W : ℝ)) := by
  have hf := isEvenCycleFreeUpTo_iff.mp hfree
  have h12 := SimpleGraph.card_edgeFinset_le_of_isBipartiteWith_free_evenCycles hUW hℓ hf
  exact ⟨h12.1, h12.2,
    fun h1 h2 ↦
      SimpleGraph.card_edgeFinset_le_of_isBipartiteWith_free_evenCycles_of_le hUW hℓ hf h1 h2,
    fun h1 h2 h3 ↦ SimpleGraph.card_edgeFinset_le_twelve_mul_of_rpow_le hUW hℓ hf h1 h2 h3⟩

/-- Erdős–Simonovits (1982) and Sağlam (2018) walk-power inequality (`arXiv-version.tex`, lines
1324–1330), where `W_{m+1}(G) = G.adjWalkCount m`. -/
theorem thm_path_hom {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hpar : Even k ∨ Odd ℓ) :
    ((G.adjWalkCount ℓ : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
      ((G.adjWalkCount k : ℝ) / (Fintype.card V : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
  G.walkCount_rpow_le_of_even_or_odd hℓ hℓk hpar

/-- Cauchy–Schwarz lower bound on `3`-walks (`arXiv-version.tex`,
lines 1332–1356): `G.degreePower (3 / 2) ^ 2 / |V| ≤ G.adjWalkCount 3`. -/
theorem prop_w4_three_halves_norm {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreePower (3 / 2) ^ 2 / (Fintype.card V : ℝ) ≤ (G.adjWalkCount 3 : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
  exact G.degreePower_three_halves_sq_le_mul_adjWalkCount_three

/-- Füredi–Naor–Verstraëte (2006) `{C_4, C_6}`-free subgraph theorem (`arXiv-version.tex`,
lines 1575–1581). -/
theorem thm_furedi_naor_verstraete {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (hC6 : (SimpleGraph.cycleGraph 6).Free G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsEvenCycleFreeUpTo 3 H ∧
      ∀ [DecidableRel H.Adj] (v : V), (G.degree v : ℝ) / 2 ≤ (H.degree v : ℝ) := by
  obtain ⟨H, hHG, hC4, hC6H, hdeg⟩ :=
    G.exists_subgraph_free_cycleGraph_four_six_degree_ge hbip hC6
  refine ⟨H, hHG, isEvenCycleFreeUpTo_iff.mpr fun k hk2 hk3 ↦ ?_, fun [DecidableRel H.Adj] v ↦ ?_⟩
  · rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> assumption
  · have h2 : (G.degree v : ℝ) ≤ 2 * (H.degree v : ℝ) := by exact_mod_cast hdeg v
    linarith

/-! ### 2. Bipartite subgraphs, balanced bipartitions, and graph padding -/

/-- The spanning bipartite subgraph `G[A, B]` keeping edges of `G` with one endpoint in `A` and the
other in `B`. -/
@[expose] def graphBipartiteSubgraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ ⟨h, m⟩ ↦ ⟨h.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

lemma graphBipartiteSubgraph_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    graphBipartiteSubgraph G A B = ⟨fun u v ↦ G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)),
      ⟨fun _ _ ⟨h, m⟩ ↦ ⟨h.symm, by tauto⟩⟩, ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩⟩ := rfl

/-- Decidability of adjacency in `graphBipartiteSubgraph G A B`. -/
instance instDecidableRelGraphBipartiteSubgraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    DecidableRel (graphBipartiteSubgraph G A B).Adj := fun _ _ ↦ by
  dsimp only [graphBipartiteSubgraph]; infer_instance

@[simp]
lemma graphBipartiteSubgraph_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {u v : V} :
    (graphBipartiteSubgraph G A B).Adj u v ↔
      G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := Iff.rfl

lemma graphBipartiteSubgraph_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) : graphBipartiteSubgraph G A B ≤ G := fun _ _ h ↦ h.1

private lemma free_of_le {W V : Type*} {F : SimpleGraph W} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (hfree : F.Free G₂) : F.Free G₁ :=
  fun ⟨f⟩ ↦ hfree ⟨{ toHom := (SimpleGraph.Hom.ofLE hle).comp f.toHom, injective' := f.injective }⟩

lemma isEvenCycleFreeUpTo_of_le {V : Type*} {ℓ : ℕ} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (hfree : IsEvenCycleFreeUpTo ℓ G₂) : IsEvenCycleFreeUpTo ℓ G₁ :=
  isEvenCycleFreeUpTo_iff.mpr fun k hk2 hkℓ ↦
    free_of_le hle (isEvenCycleFreeUpTo_iff.mp hfree k hk2 hkℓ)

lemma isEvenCycleFreeUpTo_iff_free_evenCycleFamily {V : Type*} {ℓ : ℕ}
    {G : SimpleGraph V} : IsEvenCycleFreeUpTo ℓ G ↔ ∀ F ∈ evenCycleFamily ℓ, F.2.Free G :=
  isEvenCycleFreeUpTo_iff.trans
    ⟨fun h _ hF ↦ by rcases mem_evenCycleFamily_iff.mp hF with ⟨_, _, _, rfl⟩; exact h _ ‹_› ‹_›,
     fun h k _ _ ↦ h ⟨2 * k, _⟩ (mem_evenCycleFamily_iff.mpr ⟨k, ‹_›, ‹_›, rfl⟩)⟩

lemma isBipartiteWith_graphBipartiteSubgraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {A B : Finset V} (hdisj : Disjoint A B) :
    (graphBipartiteSubgraph G A B).IsBipartiteWith (A : Set V) (B : Set V) :=
  ⟨Finset.disjoint_coe.mpr hdisj, fun _ _ h ↦ h.2⟩

lemma neighborFinset_graphBipartiteSubgraph_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    {u : V} (hu : u ∈ A) :
    (graphBipartiteSubgraph G A B).neighborFinset u = B.filter (G.Adj u) := by
  ext v; simp [SimpleGraph.mem_neighborFinset, graphBipartiteSubgraph_adj]
  have := Finset.disjoint_left.mp hdisj hu; tauto

lemma neighborFinset_graphBipartiteSubgraph_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    {v : V} (hv : v ∈ B) :
    (graphBipartiteSubgraph G A B).neighborFinset v = A.filter (G.Adj v) := by
  ext u; simp [SimpleGraph.mem_neighborFinset, graphBipartiteSubgraph_adj]
  have := Finset.disjoint_right.mp hdisj hv; tauto

lemma degree_graphBipartiteSubgraph_eq_of_isBipartiteWith {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ A : Finset V}
    (hG : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (hAV₁ : A ⊆ V₁) {u : V} (hu : u ∈ A) :
    (graphBipartiteSubgraph G A V₂).degree u = G.degree u := by
  rw [← (graphBipartiteSubgraph G A V₂).card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree, neighborFinset_graphBipartiteSubgraph_left G
      ((Finset.disjoint_coe.mp hG.disjoint).mono_left hAV₁) hu]
  congr 1; ext v; simp only [mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨hG.mem_of_mem_adj (hAV₁ hu) hadj, hadj⟩⟩

private lemma choose_mul_balanced_ge {n : ℕ} (hn : 2 ≤ n) :
    n.choose (n / 2) ≤ 2 * (2 * (n - 2).choose (n / 2 - 1)) := by
  set a := n / 2
  have h1 : a * n.choose a = n * (n - 1).choose (a - 1) := by
    simpa [Nat.choose_one_right, mul_comm] using
      Nat.choose_mul (n := n) (k := a) (s := 1) (by omega)
  have hs1 : (n - 1).choose (a - 1) = (n - 1).choose (n - a) := by
    rw [← Nat.choose_symm (by omega : a - 1 ≤ n - 1)]; congr 1; omega
  have hs2 : (n - 1 - 1).choose (n - a - 1) = (n - 2).choose (a - 1) := by
    rw [show n - 1 - 1 = n - 2 by omega, ← Nat.choose_symm (by omega : a - 1 ≤ n - 2)]
    congr 1; omega
  have h2 : (n - a) * (n - 1).choose (n - a) = (n - 1) * (n - 2).choose (a - 1) := by
    simpa [Nat.choose_one_right, hs2, mul_comm] using
      Nat.choose_mul (n := n - 1) (k := n - a) (s := 1) (by omega)
  have hpar : n * (n - 1) ≤ 4 * a * (n - a) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> rw [show a = k by dsimp [a]; omega] <;>
      [zify [show k ≤ 2 * k by omega, show 1 ≤ 2 * k by omega];
        zify [show k ≤ 2 * k + 1 by omega, show 1 ≤ 2 * k + 1 by omega]] <;> nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by omega) (by omega) : 0 < n * (n - 1))
  calc (n * (n - 1)) * n.choose a ≤ (4 * a * (n - a)) * n.choose a := Nat.mul_le_mul_right _ hpar
    _ = (n * (n - 1)) * (2 * (2 * (n - 2).choose (a - 1))) := by
        rw [show 4 * a * (n - a) * n.choose a = 4 * ((n - a) * (a * n.choose a)) by ring,
          h1, hs1, mul_left_comm (n - a) n, h2]; ring

private lemma card_powersetCard_mem_notMem {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    {x y : Fin n} (hxy : x ≠ y) :
    #(((univ : Finset (Fin n)).powersetCard a).filter fun S ↦ x ∈ S ∧ y ∉ S) =
      (n - 2).choose (a - 1) := by
  rw [show n - 2 = #((univ.erase x).erase y) by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩),
      card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]; omega, ← card_powersetCard]
  refine card_bij (fun S _ ↦ S.erase x) (fun S hS ↦ mem_powersetCard.mpr ⟨fun z hz ↦ by
      rcases mem_erase.mp hz with ⟨hzx, hzS⟩; exact mem_erase.mpr
        ⟨fun hzy ↦ (mem_filter.mp hS).2.2 (hzy ▸ hzS), mem_erase.mpr ⟨hzx, mem_univ z⟩⟩,
      by rw [card_erase_of_mem (mem_filter.mp hS).2.1,
        (mem_powersetCard.mp (mem_filter.mp hS).1).2]⟩)
    (fun _ h₁ _ h₂ h ↦ by
      rw [← insert_erase (mem_filter.mp h₁).2.1, ← insert_erase (mem_filter.mp h₂).2.1, h])
    fun T hT ↦ by
      rcases mem_powersetCard.mp hT with ⟨hTU, hTc⟩
      have hxT : x ∉ T := fun hx ↦ (mem_erase.mp (mem_erase.mp (hTU hx)).2).1 rfl
      exact ⟨insert x T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_insert_of_notMem hxT, hTc]; omega⟩, mem_insert_self x T,
        by rw [mem_insert, not_or]; exact ⟨hxy.symm, fun hy ↦ (mem_erase.mp (hTU hy)).1 rfl⟩⟩,
        erase_insert hxT⟩

/-- Balanced bipartition lemma: for `p ≥ 1`, every graph `G` on `Fin n` admits a balanced
bipartition `(S, univ \ S)` with `G.degreePower p ≤ 2^p * G[S, univ \ S].degreePower p`. -/
lemma exists_balanced_bipartite_degreePower_ge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {p : ℝ} (hp : 1 ≤ p) :
    ∃ S : Finset (Fin n), #S = n / 2 ∧
      G.degreePower p ≤ (2 : ℝ) ^ p * (graphBipartiteSubgraph G S (univ \ S)).degreePower p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  by_cases hn : 2 ≤ n
  · set a := n / 2; let 𝒮 := (univ : Finset (Fin n)).powersetCard a
    have h𝒮_ne : 𝒮.Nonempty := card_pos.mp (by
      rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_pos (by omega))
    have h𝒮R_pos : (0 : ℝ) < (#𝒮 : ℝ) := Nat.cast_pos.mpr h𝒮_ne.card_pos
    have hsep : ∀ {v w : Fin n}, v ≠ w →
        #(𝒮.filter fun S ↦ (v ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ v ∉ S)) = 2 * (n - 2).choose (a - 1) :=
      fun {v w} hvw ↦ by
        rw [show (𝒮.filter fun S ↦ (v ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ v ∉ S)) =
            (𝒮.filter fun S ↦ v ∈ S ∧ w ∉ S) ∪ (𝒮.filter fun S ↦ w ∈ S ∧ v ∉ S) by
            ext S; simp only [mem_union, mem_filter]; tauto,
          card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1),
          card_powersetCard_mem_notMem hn (by omega) hvw,
          card_powersetCard_mem_notMem hn (by omega) hvw.symm, two_mul]
    have hv_avg : ∀ v : Fin n, ((G.degree v : ℝ) / 2) ^ p ≤
        (∑ S ∈ 𝒮, ((graphBipartiteSubgraph G S (univ \ S)).degree v : ℝ) ^ p) / (#𝒮 : ℝ) := by
      intro v
      have hsum_deg : ∑ S ∈ 𝒮, (graphBipartiteSubgraph G S (univ \ S)).degree v =
          G.degree v * (2 * (n - 2).choose (a - 1)) := by
        have hdegS : ∀ S : Finset (Fin n), (graphBipartiteSubgraph G S (univ \ S)).degree v =
            #((G.neighborFinset v).filter fun w ↦ (v ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ v ∉ S)) := fun S ↦ by
          rw [← (graphBipartiteSubgraph G S (univ \ S)).card_neighborFinset_eq_degree]; congr 1
          ext w; simp [SimpleGraph.mem_neighborFinset, graphBipartiteSubgraph_adj]; tauto
        calc ∑ S ∈ 𝒮, (graphBipartiteSubgraph G S (univ \ S)).degree v
            = ∑ S ∈ 𝒮, ∑ w ∈ G.neighborFinset v,
                if (v ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ v ∉ S) then 1 else 0 :=
              sum_congr rfl fun S _ ↦ by rw [hdegS, card_eq_sum_ones, sum_filter]
          _ = ∑ w ∈ G.neighborFinset v, ∑ S ∈ 𝒮,
                if (v ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ v ∉ S) then 1 else 0 := sum_comm
          _ = ∑ _w ∈ G.neighborFinset v, 2 * (n - 2).choose (a - 1) :=
              sum_congr rfl fun w hw ↦ by
                rw [← sum_filter, ← card_eq_sum_ones]
                exact hsep (G.ne_of_adj ((G.mem_neighborFinset v w).mp hw))
          _ = G.degree v * (2 * (n - 2).choose (a - 1)) := by
              rw [sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
      have hgeR : (G.degree v : ℝ) / 2 ≤
          (∑ S ∈ 𝒮, ((graphBipartiteSubgraph G S (univ \ S)).degree v : ℝ)) / (#𝒮 : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) h𝒮R_pos]
        have hcast : ((G.degree v * #𝒮 : ℕ) : ℝ) ≤
            ((2 * ∑ S ∈ 𝒮, (graphBipartiteSubgraph G S (univ \ S)).degree v : ℕ) : ℝ) := by
          refine Nat.cast_le.mpr ?_; rw [hsum_deg, show #𝒮 = n.choose a by simp [𝒮]]
          exact (Nat.mul_le_mul_left _ (choose_mul_balanced_ge hn)).trans_eq (by ring)
        push_cast at hcast; linarith
      have hpm := Finset.rpow_sum_div_card_le h𝒮_ne (fun S _ ↦
        Nat.cast_nonneg ((graphBipartiteSubgraph G S (univ \ S)).degree v)) zero_lt_one hp
      simp only [Real.rpow_one, div_one] at hpm
      have hp2 := Real.rpow_le_rpow (by positivity) hpm hp_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hp2
      exact (Real.rpow_le_rpow (by positivity) hgeR hp_pos.le).trans hp2
    have htot : (1 / 2 : ℝ) ^ p * G.degreePower p ≤
        (∑ S ∈ 𝒮, (graphBipartiteSubgraph G S (univ \ S)).degreePower p) / (#𝒮 : ℝ) := by
      rw [SimpleGraph.degreePower_def]
      calc (1 / 2 : ℝ) ^ p * ∑ v : Fin n, (G.degree v : ℝ) ^ p
          = ∑ v : Fin n, ((G.degree v : ℝ) / 2) ^ p := by
            rw [mul_sum]; refine sum_congr rfl fun v _ ↦ ?_
            rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity),
              Real.div_rpow (by positivity) (by positivity), Real.one_rpow]; ring
        _ ≤ ∑ v : Fin n, (∑ S ∈ 𝒮,
              ((graphBipartiteSubgraph G S (univ \ S)).degree v : ℝ) ^ p) / (#𝒮 : ℝ) :=
            sum_le_sum fun v _ ↦ hv_avg v
        _ = (∑ S ∈ 𝒮, (graphBipartiteSubgraph G S (univ \ S)).degreePower p) / (#𝒮 : ℝ) := by
            rw [← sum_div, sum_comm]; simp_rw [SimpleGraph.degreePower_def]
    obtain ⟨S, hS, hS_ge⟩ : ∃ S ∈ 𝒮, (1 / 2 : ℝ) ^ p * G.degreePower p ≤
        (graphBipartiteSubgraph G S (univ \ S)).degreePower p := by
      by_contra! hlt; have hsum_lt := sum_lt_sum_of_nonempty h𝒮_ne hlt
      rw [sum_const, nsmul_eq_mul] at hsum_lt; linarith [(le_div_iff₀ h𝒮R_pos).mp htot]
    have hinv : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_one_div_cancel (by norm_num),
        Real.one_rpow]
    exact ⟨S, (mem_powersetCard.mp hS).2, (by rw [← mul_assoc, hinv, one_mul] :
      G.degreePower p = (2 : ℝ) ^ p * ((1 / 2 : ℝ) ^ p * G.degreePower p)).symm ▸
      mul_le_mul_of_nonneg_left hS_ge (by positivity)⟩
  · refine ⟨∅, by simp; omega, ?_⟩
    rw [show G.degreePower p = 0 from by
      rw [SimpleGraph.degreePower_def]; refine sum_eq_zero fun v _ ↦ ?_
      have hd0 : G.degree v = 0 := by
        rw [← G.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw; have := G.ne_of_adj ((G.mem_neighborFinset v w).mp hw); omega
      simp [hd0, Real.zero_rpow hp_pos.ne']]
    exact mul_nonneg (by positivity) (SimpleGraph.degreePower_nonneg _ p)

private lemma map_degree_apply {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V ↪ W) [DecidableRel (G.map f).Adj] (v : V) :
    (G.map f).degree (f v) = G.degree v := by
  classical
  rw [← (G.map f).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine (card_bij (fun u _ ↦ f u) (fun u hu ↦ ((G.map f).mem_neighborFinset (f v) (f u)).mpr
      (SimpleGraph.map_adj_apply.mpr ((G.mem_neighborFinset v u).mp hu)))
    (fun _ _ _ _ h ↦ f.injective h) fun w hw ↦ ?_).symm
  rcases (SimpleGraph.map_adj f G (f v) w).mp (((G.map f).mem_neighborFinset (f v) w).mp hw) with
    ⟨_, v', hadj, hu', rfl⟩
  obtain rfl := f.injective hu'; exact ⟨v', (G.mem_neighborFinset _ v').mpr hadj, rfl⟩

private lemma map_degreePower_eq {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V ↪ W) [DecidableRel (G.map f).Adj] {p : ℝ} (hp : 0 < p) :
    (G.map f).degreePower p = G.degreePower p := by
  classical
  rw [SimpleGraph.degreePower_def, SimpleGraph.degreePower_def,
    ← sum_subset (subset_univ ((univ : Finset V).map f)), sum_map]
  · exact sum_congr rfl fun v _ ↦ by rw [map_degree_apply G f v]
  · intro w _ hw
    have h0 : (G.map f).degree w = 0 := by
      rw [← (G.map f).card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz; rcases (SimpleGraph.map_adj f G w z).mp
        (((G.map f).mem_neighborFinset w z).mp hz) with ⟨u', _, _, rfl, _⟩
      exact hw (mem_map.mpr ⟨u', mem_univ u', rfl⟩)
    simp [h0, Real.zero_rpow hp.ne']

/-- Embedding a finite graph via `f : V ↪ W` preserves `graphNorm G p` for `0 < p`. -/
lemma graphNorm_map {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (f : V ↪ W)
    {p : ℝ} (hp : 0 < p) : graphNorm (G.map f) p = graphNorm G p := by
  classical
  rw [graphNorm_eq_degreePower, graphNorm_eq_degreePower]
  exact map_degreePower_eq G f hp

private lemma cycleGraph_free_map {V W : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : V ↪ W) (hfree : (SimpleGraph.cycleGraph m).Free G) :
    (SimpleGraph.cycleGraph m).Free (G.map f) := by
  have : NeZero m := ⟨by omega⟩; rintro ⟨c⟩
  have hmem : ∀ i : Fin m, ∃ v : V, f v = c i := fun i ↦ by
    rcases (SimpleGraph.map_adj f G (c i) (c (i + 1))).mp
      (c.toHom.map_adj (TauCeti.cycleGraph_adj_add_one hm i)) with ⟨u', _, _, hu', _⟩
    exact ⟨u', hu'⟩
  let g : Fin m → V := fun i ↦ Classical.choose (hmem i)
  have hg : ∀ i : Fin m, f (g i) = c i := fun i ↦ Classical.choose_spec (hmem i)
  exact hfree ⟨{
    toHom := { toFun := g, map_rel' := fun {i j} hij ↦
      SimpleGraph.map_adj_apply.mp (by rw [hg i, hg j]; exact c.toHom.map_adj hij) }
    injective' := fun i j hij ↦ c.injective (by
      have hfg : f (g i) = f (g j) := congrArg f hij; rwa [hg i, hg j] at hfg) }⟩

lemma isEvenCycleFreeUpTo_map {V W : Type*} {G : SimpleGraph V} {ℓ : ℕ} (f : V ↪ W)
    (hfree : IsEvenCycleFreeUpTo ℓ G) : IsEvenCycleFreeUpTo ℓ (G.map f) :=
  isEvenCycleFreeUpTo_iff.mpr fun k hk2 hkℓ ↦
    cycleGraph_free_map (by omega) f (isEvenCycleFreeUpTo_iff.mp hfree k hk2 hkℓ)

private noncomputable def bipartitePadEmbedding {n m : ℕ} (S : Finset (Fin n))
    (hm₁ : #S ≤ m) (hm₂ : #(univ \ S) ≤ m) : Fin n ↪ Fin m ⊕ Fin m where
  toFun v := if hv : v ∈ S then Sum.inl (Fin.castLE hm₁ (S.equivFin ⟨v, hv⟩))
    else Sum.inr (Fin.castLE hm₂ ((univ \ S).equivFin ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩))
  inj' u v huv := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ↓reduceDIte] at huv
    · exact congrArg Subtype.val (S.equivFin.injective (Fin.castLE_injective hm₁ (Sum.inl.inj huv)))
    · exact nomatch huv
    · exact nomatch huv
    · exact congrArg Subtype.val
        ((univ \ S).equivFin.injective (Fin.castLE_injective hm₂ (Sum.inr.inj huv)))

private lemma bipartitePadEmbedding_of_mem {n m : ℕ} {S : Finset (Fin n)}
    (hm₁ : #S ≤ m) (hm₂ : #(univ \ S) ≤ m) {v : Fin n} (hv : v ∈ S) :
    bipartitePadEmbedding S hm₁ hm₂ v = Sum.inl (Fin.castLE hm₁ (S.equivFin ⟨v, hv⟩)) := by
  change (if hv' : v ∈ S then Sum.inl (Fin.castLE hm₁ (S.equivFin ⟨v, hv'⟩))
    else Sum.inr (Fin.castLE hm₂ ((univ \ S).equivFin ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv'⟩⟩))) = _
  simp only [hv, ↓reduceDIte]

private lemma bipartitePadEmbedding_of_notMem {n m : ℕ} {S : Finset (Fin n)}
    (hm₁ : #S ≤ m) (hm₂ : #(univ \ S) ≤ m) {v : Fin n} (hv : v ∉ S) :
    bipartitePadEmbedding S hm₁ hm₂ v =
      Sum.inr (Fin.castLE hm₂ ((univ \ S).equivFin ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩)) := by
  change (if hv' : v ∈ S then Sum.inl (Fin.castLE hm₁ (S.equivFin ⟨v, hv'⟩))
    else Sum.inr (Fin.castLE hm₂ ((univ \ S).equivFin ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv'⟩⟩))) = _
  simp only [hv, ↓reduceDIte]

/-- Padding a `C_{≤ 2ℓ}`-free bipartite graph on `Fin n` into `Fin n ⊕ Fin n` bounds its
`p`-degree power by `bipartiteFamilyPNormTuran n n (evenCycleFamily ℓ) p`. -/
lemma pad_bipartite_degreePower_le {n ℓ : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (S : Finset (Fin n))
    (hH_bip : H.IsBipartiteWith (S : Set (Fin n)) ((univ \ S : Finset (Fin n)) : Set (Fin n)))
    (hH_free : IsEvenCycleFreeUpTo ℓ H) {p : ℝ} (hp : 0 < p) :
    H.degreePower p ≤ bipartiteFamilyPNormTuran n n (evenCycleFamily ℓ) p := by
  classical
  let emb := bipartitePadEmbedding S ((card_le_univ S).trans (by rw [Fintype.card_fin]))
    ((card_le_univ _).trans (by rw [Fintype.card_fin]))
  have hbip_map : (H.map emb).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, h⟩; exact nomatch h), fun x y h ↦ ?_⟩
    rcases (SimpleGraph.map_adj _ _ x y).mp h with ⟨u, v, huv, rfl, rfl⟩
    rcases hH_bip.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl
        ⟨⟨_, (bipartitePadEmbedding_of_mem _ _ (mem_coe.mp hu)).symm⟩,
         ⟨_, (bipartitePadEmbedding_of_notMem _ _ (mem_sdiff.mp (mem_coe.mp hv)).2).symm⟩⟩
    · exact Or.inr
        ⟨⟨_, (bipartitePadEmbedding_of_notMem _ _ (mem_sdiff.mp (mem_coe.mp hu)).2).symm⟩,
         ⟨_, (bipartitePadEmbedding_of_mem _ _ (mem_coe.mp hv)).symm⟩⟩
  rw [← map_degreePower_eq H emb hp, ← graphNorm_eq_degreePower, bipartiteFamilyPNormTuran_def]
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨H.map emb, ⟨hbip_map,
    isEvenCycleFreeUpTo_iff_free_evenCycleFamily.mp (isEvenCycleFreeUpTo_map emb hH_free)⟩, rfl⟩

/-! ### 3. Standard bipartition parts of `Fin n ⊕ Fin n` -/

/-- The left vertex part `V₁ = {Sum.inl i | i : Fin n}` of `Fin n ⊕ Fin n`. -/
def leftPart (n : ℕ) : Finset (Fin n ⊕ Fin n) := univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Definitional unfolding of `leftPart n`. -/
lemma leftPart_def (n : ℕ) :
    leftPart n = univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by rfl

/-- The right vertex part `V₂ = {Sum.inr j | j : Fin n}` of `Fin n ⊕ Fin n`. -/
def rightPart (n : ℕ) : Finset (Fin n ⊕ Fin n) := univ.map ⟨Sum.inr, Sum.inr_injective⟩

/-- Definitional unfolding of `rightPart n`. -/
lemma rightPart_def (n : ℕ) :
    rightPart n = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by rfl

@[simp]
lemma mem_leftPart_iff {n : ℕ} {x : Fin n ⊕ Fin n} :
    x ∈ leftPart n ↔ ∃ i : Fin n, Sum.inl i = x := by
  simp [leftPart_def]

@[simp]
lemma mem_rightPart_iff {n : ℕ} {x : Fin n ⊕ Fin n} :
    x ∈ rightPart n ↔ ∃ j : Fin n, Sum.inr j = x := by
  simp [rightPart_def]

@[simp]
lemma card_leftPart (n : ℕ) : #(leftPart n) = n := by simp [leftPart_def]

@[simp]
lemma card_rightPart (n : ℕ) : #(rightPart n) = n := by simp [rightPart_def]

lemma disjoint_leftPart_rightPart (n : ℕ) : Disjoint (leftPart n) (rightPart n) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rcases mem_leftPart_iff.mp hx₁ with ⟨_, rfl⟩
  rcases mem_rightPart_iff.mp hx₂ with ⟨_, h⟩
  exact nomatch h

lemma leftPart_union_rightPart (n : ℕ) : leftPart n ∪ rightPart n = univ := by
  ext x; cases x <;> simp

lemma isBipartiteWith_parts_iff {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)} :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ↔
      G.IsBipartiteWith (leftPart n : Set (Fin n ⊕ Fin n)) (rightPart n : Set (Fin n ⊕ Fin n)) := by
  have hL : (leftPart n : Set (Fin n ⊕ Fin n)) = Set.range Sum.inl := by ext; simp
  have hR : (rightPart n : Set (Fin n ⊕ Fin n)) = Set.range Sum.inr := by ext; simp
  rw [hL, hR]

end Papers.arxiv_2411_15579
