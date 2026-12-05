module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhao, Xiao-Dong Zhang, "Localized
   version of hypergraph Erdős-Gallai Theorem", arXiv:2404.00873,
   https://arxiv.org/abs/2404.00873v1, DOI: https://doi.org/10.1016/j.disc.2024.114293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00873.CycleAndTerminalLemmas
public import Papers.arxiv_2404_00873.PathRearrangement

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of Good Vertex Subsets in the Long-Path Regime (`k > r ≥ 3`)

This module formalizes the existence of a good vertex subset $S \in \mathcal{S}_r(\mathcal{H})$
with either $|S| < |\mathcal{H}|$ or $|\mathcal{H}| = k + 1$ for finite connected $r$-uniform
hypergraphs whose longest Berge path has length $k > r \ge 3$, from Section 3 of Kai Zhao and
Xiao-Dong Zhang, *Localized version of hypergraph Erdős-Gallai Theorem* (`arXiv:2404.00873`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.goodSet_vertexSet_of_bergeCycle_succ`: in a finite connected
  $r$-uniform hypergraph with $3 \le r < k = \mathrm{maxBergePathLength}(\mathcal{H})$ containing a
  Berge cycle of length $k + 1$, the full vertex set $V(\mathcal{H})$ belongs to
  $\mathcal{S}_r(\mathcal{H})$ and $|\mathcal{H}| = k + 1$.
- `Papers.arxiv_2404_00873.exists_longPath_goodSet`: for $3 \le r < k$, every finite connected
  $r$-uniform hypergraph $\mathcal{H}$ with longest Berge path length $k$ admits
  $S \in \mathcal{S}_r(\mathcal{H})$ satisfying $|S| < |\mathcal{H}|$ or $|\mathcal{H}| = k + 1$.
- `Papers.arxiv_2404_00873.nonempty_goodSets_of_gt`: $\mathcal{S}_r(\mathcal{H})$ is nonempty
  whenever $3 \le r < \mathrm{maxBergePathLength}(\mathcal{H})$.

## Source correspondence

- `main.tex`, Section 3, Theorem 3.9 (`\label{thy}`, L513–666,
  including Claim L568 Cases 1–3 and the crossing-cycle construction L665):
  `goodSet_vertexSet_of_bergeCycle_succ`, `exists_longPath_goodSet`, `nonempty_goodSets_of_gt`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph
open scoped Finset

section LongPathGoodSet

variable {V : Type*}

/-! ### Full-vertex good set from a Berge `(k + 1)`-cycle -/

/-- In a finite connected `r`-uniform hypergraph `H` (`3 ≤ r < k`) with longest Berge path length
`k`, if `H` contains a Berge cycle of length `k + 1`, then `V(H) ∈ goodSets r H` and
`H.order = k + 1`. -/
theorem goodSet_vertexSet_of_bergeCycle_succ {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hr : 3 ≤ r) (hrk : r < k) (hu : H.IsUniform r) (hconn : H.IsConnected)
    (hk : maxBergePathLength H = k) {v₀ : V} {c : H.Walk v₀ v₀} (hc : c.IsCycle)
    (hclen : c.length = k + 1) :
    V(H) ∈ goodSets r H ∧ H.order = k + 1 := by
  have h2 : ∀ e ∈ E(H), 2 ≤ e.ncard := fun e he ↦ by
    rw [hu.ncard_eq he]; omega
  obtain ⟨_, horder, hweight⟩ :=
    vertexSet_eq_and_edgeBergePathWeight_eq_of_bergeCycle_succ hV hconn h2 hk hc hclen
  refine ⟨?_, horder⟩
  rw [mem_goodSets_iff, isGoodSet_iff]
  refine ⟨Set.Subset.rfl, ((isConnected_def H).mp hconn).1, fun e he ↦ ?_, ?_⟩
  · rw [hk]
    exact hweight e (mem_incEdgesSet_iff.mp he).1
  · rw [incEdgesSet_vertexSet (hu.hasNonemptyEdges (by omega)), ← size_def, ← order_def, horder,
      hk, edgeWeightFn_of_ge (by omega) (by omega)]
    have hsize : H.size ≤ (k + 1).choose r := by
      simpa [horder] using size_le_choose_order hV hu
    have hmul : (k + 1) * k.choose (r - 1) = (k + 1).choose r * r := by
      have h := Nat.add_one_mul_choose_eq k (r - 1)
      rwa [show r - 1 + 1 = r by omega] at h
    have hmulR :
        ((k + 1 : ℕ) : ℝ) * ((k.choose (r - 1) : ℕ) : ℝ) =
          (((k + 1).choose r : ℕ) : ℝ) * (r : ℝ) := by
      exact_mod_cast hmul
    have hrhs :
        (((k.choose (r - 1) : ℕ) : ℝ) / (r : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          (((k + 1).choose r : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linarith
    rw [hrhs]
    exact_mod_cast hsize

/-! ### Path-rearrangement averaging pass and subset-counting helpers -/

private lemma isPath_getVert_ne {H : Hypergraph V} {u v : V} {w : H.Walk u v}
    (hw : w.IsPath) {a b : ℕ} (ha : a ≤ w.length) (hb : b ≤ w.length) (hab : a ≠ b) :
    w.getVert a ≠ w.getVert b := by
  have ha' : a < w.vertices.length := by rw [w.length_vertices]; omega
  have hb' : b < w.vertices.length := by rw [w.length_vertices]; omega
  rw [← walk_vertices_getElem_eq_getVert w a ha', ← walk_vertices_getElem_eq_getVert w b hb']
  exact fun h ↦ hab ((List.Nodup.getElem_inj_iff hw.1).mp h)

private lemma isCycle_close_isPath {H : Hypergraph V} {a b : V} {q : H.Walk a b}
    (hq : q.IsPath) (hqlen : 1 ≤ q.length) {f : Set V} (hf : f ∈ E(H))
    (hb : b ∈ f) (ha : a ∈ f) (hf_not : f ∉ q.edges) :
    ∃ c : H.Walk b b, c.IsCycle ∧ c.length = q.length + 1 := by
  have hba : b ≠ a := by
    have hneq := isPath_getVert_ne hq (Nat.zero_le _) le_rfl (by omega)
    simpa [Walk.getVert_zero, walk_getVert_length] using hneq.symm
  refine ⟨Walk.cons f hf hb ha hba q, ?_, Walk.length_cons _ _ _ _ _ _⟩
  rw [Walk.isCycle_iff, Walk.length_cons, Walk.vertices_cons, List.tail_cons, Walk.edges_cons]
  exact ⟨by omega, hq.1, List.nodup_cons.mpr ⟨hf_not, hq.2⟩⟩

/-- One pass of the path-rearrangement averaging argument on a longest Berge path `P : H.Walk u v`:
either `terminalVerts F` is already a good vertex subset of size `< H.order`, or some rearrangement
`Q ∈ pathRearrangements P` ends at a vertex `w` incident to more than `edgeWeightFn r k - 2`
hyperedges outside `P.edges`. -/
private lemma rearrangement_pass_goodSet_or_exists_end {H : Hypergraph V} (hV : V(H).Finite)
    {r k : ℕ} (hr : 3 ≤ r) (hrk : r < k) (hu : H.IsUniform r) (hk : maxBergePathLength H = k)
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k) :
    (∃ S ∈ goodSets r H, S.ncard < H.order) ∨
      ∃ (w : V) (Q : H.Walk u w),
        ⟨w, Q⟩ ∈ pathRearrangements P ∧
        edgeWeightFn r k - 2 <
          ((setIncEdges (E(H) \ {e : Set V | e ∈ P.edges}) {w}).ncard : ℝ) := by
  classical
  obtain ⟨F, hF_ne, hF_sub, _, hF_inc⟩ := exists_pathRearrangement_subset_incEdges_le_real hP
  let T : Set V := terminalVerts F
  have hT_ne : T.Nonempty := terminalVerts_nonempty hF_ne
  have hT_sub : T ⊆ V(H) := fun x hx ↦
    P.mem_vertexSet_of_mem_vertices (terminalVerts_subset_vertices hF_sub hx)
  have hT_fin : T.Finite := hV.subset hT_sub
  have hu_not : u ∉ T := start_notMem_terminalVerts hF_sub (by omega)
  have hT_lt : T.ncard < H.order := by
    have hins : insert u T ⊆ V(H) := Set.insert_subset P.start_mem hT_sub
    have hle := Set.ncard_le_ncard hins hV
    rw [Set.ncard_insert_of_notMem hu_not hT_fin, ← order_def] at hle
    omega
  have hT_wt : ∀ e ∈ incEdgesSet H T, edgeBergePathWeight H e = maxBergePathLength H := by
    intro e he
    obtain ⟨heE, x, hxe, hxT⟩ := mem_incEdgesSet_iff.mp he
    obtain ⟨Q, hQF⟩ := mem_terminalVerts_iff.mp hxT
    have hQP : ⟨x, Q⟩ ∈ pathRearrangements P := hF_sub hQF
    have hQpath : Q.IsPath := (mem_pathRearrangements_iff.mp hQP).1
    have hQlen : Q.length = maxBergePathLength H := by
      rw [length_eq_of_mem_pathRearrangements hP hQP, hPlen, hk]
    have he_inc : e ∈ H.incEdges x := by
      rw [← incEdgesSet_singleton, mem_incEdgesSet_iff]
      exact ⟨heE, x, hxe, rfl⟩
    have h2 : 2 ≤ e.ncard := by rw [hu.ncard_eq heE]; omega
    exact edgeBergePathWeight_eq_max_of_mem_incEdges_end hV hQpath hQlen he_inc h2
  by_cases hgood : ((incEdgesSet H T).ncard : ℝ) ≤
      edgeWeightFn r (maxBergePathLength H) * (T.ncard : ℝ)
  · exact Or.inl ⟨T, mem_goodSets_iff.mpr (isGoodSet_iff.mpr ⟨hT_sub, hT_ne, hT_wt, hgood⟩),
      hT_lt⟩
  · right
    have hgt : edgeWeightFn r k * (T.ncard : ℝ) < ((incEdgesSet H T).ncard : ℝ) := by
      rw [hk] at hgood
      exact lt_of_not_ge hgood
    let EP : Set (Set V) := {e : Set V | e ∈ P.edges}
    let E_out : Set (Set V) := E(H) \ EP
    have hinc_sub : incEdgesSet H T ⊆ setIncEdges EP T ∪ setIncEdges E_out T := by
      intro e he
      obtain ⟨heE, hne⟩ := mem_incEdgesSet_iff.mp he
      by_cases heP : e ∈ EP
      · exact Or.inl (mem_setIncEdges_iff.mpr ⟨heP, hne⟩)
      · exact Or.inr (mem_setIncEdges_iff.mpr ⟨⟨heE, heP⟩, hne⟩)
    have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
    have hEP_fin : (setIncEdges EP T).Finite :=
      finite_setIncEdges (hE_fin.subset fun _ h ↦ P.mem_edgeSet_of_mem_edges h) T
    have hEout_fin : E_out.Finite := hE_fin.subset Set.sdiff_subset
    have hunion_ncard :
        (incEdgesSet H T).ncard ≤
          (setIncEdges EP T).ncard + (setIncEdges E_out T).ncard :=
      (Set.ncard_le_ncard hinc_sub (hEP_fin.union (finite_setIncEdges hEout_fin T))).trans
        (Set.ncard_union_le _ _)
    have hunion_real :
        ((incEdgesSet H T).ncard : ℝ) ≤
          ((setIncEdges EP T).ncard : ℝ) + ((setIncEdges E_out T).ncard : ℝ) := by
      exact_mod_cast hunion_ncard
    have hout_gt :
        (edgeWeightFn r k - 2) * (T.ncard : ℝ) + 1 < ((setIncEdges E_out T).ncard : ℝ) := by
      linarith
    by_contra! hall
    let T_fin : Finset V := hT_fin.toFinset
    let g : V → Finset (Set V) := fun w ↦ (finite_setIncEdges hEout_fin {w}).toFinset
    have hsub_biUnion : (finite_setIncEdges hEout_fin T).toFinset ⊆ T_fin.biUnion g := by
      intro e he
      obtain ⟨he_out, w, hwe, hwT⟩ :=
        mem_setIncEdges_iff.mp ((finite_setIncEdges hEout_fin T).mem_toFinset.mp he)
      exact Finset.mem_biUnion.mpr ⟨w, hT_fin.mem_toFinset.mpr hwT,
        (finite_setIncEdges hEout_fin {w}).mem_toFinset.mpr
          (mem_setIncEdges_iff.mpr ⟨he_out, w, hwe, rfl⟩)⟩
    have hcard_sum : (setIncEdges E_out T).ncard ≤ ∑ w ∈ T_fin, (g w).card := by
      rw [Set.ncard_eq_toFinset_card _ (finite_setIncEdges hEout_fin T)]
      exact (Finset.card_le_card hsub_biUnion).trans Finset.card_biUnion_le
    have hreal_sum :
        ((setIncEdges E_out T).ncard : ℝ) ≤ (edgeWeightFn r k - 2) * (T.ncard : ℝ) := by
      calc ((setIncEdges E_out T).ncard : ℝ)
        _ ≤ ((∑ w ∈ T_fin, (g w).card : ℕ) : ℝ) := by exact_mod_cast hcard_sum
        _ = ∑ w ∈ T_fin, ((setIncEdges E_out {w}).ncard : ℝ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Set.ncard_eq_toFinset_card _ (finite_setIncEdges hEout_fin {w})]
        _ ≤ ∑ _w ∈ T_fin, (edgeWeightFn r k - 2) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            obtain ⟨Q, hQF⟩ := mem_terminalVerts_iff.mp (hT_fin.mem_toFinset.mp hw)
            exact hall w Q (hF_sub hQF)
        _ = (edgeWeightFn r k - 2) * (T.ncard : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card T hT_fin, mul_comm]
    linarith

/-- If every `e ∈ D` is a finite `r`-element set (`1 ≤ r`) containing `x₀ ∉ S` and contained in
`insert x₀ S`, then `D.ncard ≤ S.card.choose (r - 1)`. -/
private lemma ncard_le_choose_pred_of_subset_insert {S : Finset V} {x₀ : V} (hx₀ : x₀ ∉ S)
    {D : Set (Set V)} (hD_fin : D.Finite) {r : ℕ} (hr1 : 1 ≤ r)
    (hD : ∀ e ∈ D, e.Finite ∧ e.ncard = r ∧ x₀ ∈ e ∧ e ⊆ insert x₀ (S : Set V)) :
    D.ncard ≤ S.card.choose (r - 1) := by
  classical
  rw [Set.ncard_eq_toFinset_card D hD_fin, ← Finset.card_powersetCard (r - 1) S]
  refine Finset.card_le_card_of_injOn (fun e ↦ S.filter (· ∈ e))
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
  · obtain ⟨hefin, hecard, hx₀e, hesub⟩ := hD e (hD_fin.mem_toFinset.mp (Finset.mem_coe.mp he))
    have hcoe : ((S.filter (· ∈ e) : Finset V) : Set V) = e \ {x₀} := by
      ext y
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hyS, hye⟩ ↦ ⟨hye, fun h ↦ hx₀ (h ▸ hyS)⟩, fun ⟨hye, hyne⟩ ↦ ?_⟩
      rcases hesub hye with rfl | hyS
      · exact absurd rfl hyne
      · exact ⟨hyS, hye⟩
    have hdiff_card : (e \ {x₀}).ncard = r - 1 := by
      have hins : insert x₀ (e \ {x₀}) = e := Set.insert_sdiff_self_of_mem hx₀e
      have hnc := Set.ncard_insert_of_notMem (s := e \ {x₀}) (a := x₀) (by simp) hefin.sdiff
      rw [hins, hecard] at hnc
      omega
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← Set.ncard_coe_finset, hcoe, hdiff_card]
  · obtain ⟨_, _, hx₀1, hsub1⟩ := hD e₁ (hD_fin.mem_toFinset.mp (Finset.mem_coe.mp he₁))
    obtain ⟨_, _, hx₀2, hsub2⟩ := hD e₂ (hD_fin.mem_toFinset.mp (Finset.mem_coe.mp he₂))
    ext y
    have h := Finset.ext_iff.mp hEq y
    simp only [Finset.mem_filter] at h
    refine ⟨fun hy1 ↦ ?_, fun hy2 ↦ ?_⟩
    · rcases hsub1 hy1 with rfl | hyS
      · exact hx₀2
      · exact (h.mp ⟨hyS, hy1⟩).2
    · rcases hsub2 hy2 with rfl | hyS
      · exact hx₀1
      · exact (h.mpr ⟨hyS, hy2⟩).2

/-- A `3`-element subset of `{x₀, x₁, x₂, x₃}` (with pairwise distinct vertices) containing `x₀`
and `x₁` is either `{x₀, x₁, x₂}` or `{x₀, x₁, x₃}`. -/
private lemma three_subset_four_of_pair {x₀ x₁ x₂ x₃ : V} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h03 : x₀ ≠ x₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) {f : Set V} (hfin : f.Finite)
    (hcard : f.ncard = 3) (h0 : x₀ ∈ f) (h1 : x₁ ∈ f) (hsub : f ⊆ {x₀, x₁, x₂, x₃}) :
    f = {x₀, x₁, x₂} ∨ f = {x₀, x₁, x₃} := by
  by_cases h2 : x₂ ∈ f
  · left
    have hsub' : ({x₀, x₁, x₂} : Set V) ⊆ f := by
      intro y hy; rcases hy with rfl | rfl | rfl <;> assumption
    have hnc : ({x₀, x₁, x₂} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
    exact (Set.eq_of_subset_of_ncard_le hsub' (by omega) hfin).symm
  · right
    have h3 : x₃ ∈ f := by
      by_contra h3
      have hsub01 : f ⊆ {x₀, x₁} := fun y hy ↦ by
        rcases hsub hy with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hy h2
        · exact absurd hy h3
      have hle := Set.ncard_le_ncard hsub01 (Set.toFinite _)
      rw [Set.ncard_pair h01, hcard] at hle
      omega
    have hsub' : ({x₀, x₁, x₃} : Set V) ⊆ f := by
      intro y hy; rcases hy with rfl | rfl | rfl <;> assumption
    have hnc : ({x₀, x₁, x₃} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h01, h03]), Set.ncard_pair h13]
    exact (Set.eq_of_subset_of_ncard_le hsub' (by omega) hfin).symm

private lemma nodup_map_getVert {H : Hypergraph V} {u v : V} {P : H.Walk u v} (hP : P.IsPath)
    {L : List ℕ} (hL : L.Nodup) (hle : ∀ i ∈ L, i ≤ P.length) :
    (L.map P.getVert).Nodup :=
  hL.map_on fun i hi j hj hEq ↦
    Classical.byContradiction fun hij ↦ isPath_getVert_ne hP (hle i hi) (hle j hj) hij hEq

private lemma nodup_four {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

private lemma nodup_five {α : Type*} {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : [a, b, c, d, e].Nodup := by
  simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

private lemma both_mem_of_distinct_or_eq {E : Set (Set V)} {A B e e' : Set V} (hne : e ≠ e')
    (heE : e ∈ E) (he'E : e' ∈ E) (he : e = A ∨ e = B) (he' : e' = A ∨ e' = B) :
    A ∈ E ∧ B ∈ E ∧ (B = e ∨ B = e') := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨heE, he'E, Or.inr rfl⟩
  · exact ⟨he'E, heE, Or.inl rfl⟩
  · exact absurd rfl hne

/-! ### Case `r = 3, k = 4, 1 ∈ I, 3 ∈ J` five-cycle construction -/

private lemma exists_five_cycle_of_r3_k4_ends {H : Hypergraph V} (hV : V(H).Finite)
    (hu : H.IsUniform 3) (hk : maxBergePathLength H = 4) {a b : V} {P : H.Walk a b}
    (hP : P.IsPath) (hPlen : P.length = 4) {e'₁ e'₄ : Set V}
    (he'₁_E : e'₁ ∈ E(H)) (he'₁_not : e'₁ ∉ P.edges) (ha_e'₁ : a ∈ e'₁)
    (hv1_e'₁ : P.getVert 1 ∈ e'₁) (he'₁_sub : e'₁ ⊆ {x : V | x ∈ P.vertices} \ {b})
    (he'₄_E : e'₄ ∈ E(H)) (he'₄_not : e'₄ ∉ P.edges) (hb_e'₄ : b ∈ e'₄)
    (hv3_e'₄ : P.getVert 3 ∈ e'₄) (he'₄_sub : e'₄ ⊆ {x : V | x ∈ P.vertices} \ {a}) :
    ∃ (z : V) (c : H.Walk z z), c.IsCycle ∧ c.length = 5 := by
  let v₀ : V := P.getVert 0; let v₁ : V := P.getVert 1; let v₂ : V := P.getVert 2
  let v₃ : V := P.getVert 3; let v₄ : V := P.getVert 4
  have hv₀_eq : v₀ = a := Walk.getVert_zero P
  have hv₄_eq : v₄ = b := by dsimp [v₄]; rw [← hPlen, walk_getVert_length]
  have hv_ne : ∀ {i j : ℕ}, i ≤ 4 → j ≤ 4 → i ≠ j → P.getVert i ≠ P.getVert j :=
    fun hi hj hij ↦ isPath_getVert_ne hP (by omega) (by omega) hij
  have h01 : v₀ ≠ v₁ := hv_ne (by decide) (by decide) (by decide)
  have h02 : v₀ ≠ v₂ := hv_ne (by decide) (by decide) (by decide)
  have h03 : v₀ ≠ v₃ := hv_ne (by decide) (by decide) (by decide)
  have h04 : v₀ ≠ v₄ := hv_ne (by decide) (by decide) (by decide)
  have h12 : v₁ ≠ v₂ := hv_ne (by decide) (by decide) (by decide)
  have h13 : v₁ ≠ v₃ := hv_ne (by decide) (by decide) (by decide)
  have h14 : v₁ ≠ v₄ := hv_ne (by decide) (by decide) (by decide)
  have h23 : v₂ ≠ v₃ := hv_ne (by decide) (by decide) (by decide)
  have h24 : v₂ ≠ v₄ := hv_ne (by decide) (by decide) (by decide)
  have h34 : v₃ ≠ v₄ := hv_ne (by decide) (by decide) (by decide)
  have hPV : {x : V | x ∈ P.vertices} ⊆ {v₀, v₁, v₂, v₃, v₄} := fun x hx ↦ by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [walk_vertices_getElem_eq_getVert P m hm]; rw [P.length_vertices, hPlen] at hm
    match m with
    | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl))) | _ + 5 => omega
  let e₁ : Set V := P.edges[0]'(by rw [P.length_edges]; omega)
  let e₂ : Set V := P.edges[1]'(by rw [P.length_edges]; omega)
  let e₃ : Set V := P.edges[2]'(by rw [P.length_edges]; omega)
  let e₄ : Set V := P.edges[3]'(by rw [P.length_edges]; omega)
  have he₁_E : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have he₂_E : e₂ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have he₃_E : e₃ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have he₄_E : e₄ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hv₀_1 : v₀ ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).1
  have hv₁_1 : v₁ ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1
  have hv₁_2 : v₁ ∈ e₂ := (walk_getVert_adj_getEdge P ⟨1, by omega⟩).1
  have hv₂_2 : v₂ ∈ e₂ := (walk_getVert_adj_getEdge P ⟨1, by omega⟩).2.1
  have hv₂_3 : v₂ ∈ e₃ := (walk_getVert_adj_getEdge P ⟨2, by omega⟩).1
  have hv₃_3 : v₃ ∈ e₃ := (walk_getVert_adj_getEdge P ⟨2, by omega⟩).2.1
  have hv₃_4 : v₃ ∈ e₄ := (walk_getVert_adj_getEdge P ⟨3, by omega⟩).1
  have hv₄_4 : v₄ ∈ e₄ := (walk_getVert_adj_getEdge P ⟨3, by omega⟩).2.1
  have he_ne : ∀ (i j : Fin 4), i ≠ j →
      P.edges[i.val]'(by rw [P.length_edges]; omega) ≠
        P.edges[j.val]'(by rw [P.length_edges]; omega) :=
    fun i j hij hEq ↦ hij (Fin.ext ((List.Nodup.getElem_inj_iff hP.2).mp hEq))
  have he12 : e₁ ≠ e₂ := he_ne 0 1 (by decide); have he13 : e₁ ≠ e₃ := he_ne 0 2 (by decide)
  have he14 : e₁ ≠ e₄ := he_ne 0 3 (by decide); have he23 : e₂ ≠ e₃ := he_ne 1 2 (by decide)
  have he24 : e₂ ≠ e₄ := he_ne 1 3 (by decide); have he34 : e₃ ≠ e₄ := he_ne 2 3 (by decide)
  -- Alternate longest path `P_alt1 : H.Walk v₀ v₄` replacing `e₁` by `e'₁`.
  let P_alt1 : H.Walk v₀ v₄ :=
    Walk.cons e'₁ he'₁_E (hv₀_eq.symm ▸ ha_e'₁) hv1_e'₁ h01
      (Walk.cons e₂ he₂_E hv₁_2 hv₂_2 h12
        (Walk.cons e₃ he₃_E hv₂_3 hv₃_3 h23
          (Walk.single e₄ he₄_E hv₃_4 hv₄_4 h34)))
  have hP_alt1 : P_alt1.IsPath := by
    rw [Walk.isPath_iff]
    simp only [P_alt1, Walk.vertices_cons, Walk.vertices_single, Walk.edges_cons, Walk.edges_single]
    exact ⟨nodup_map_getVert (L := [0, 1, 2, 3, 4]) hP (by decide) (by simp [hPlen]),
      nodup_four (fun h ↦ he'₁_not (h ▸ List.getElem_mem _))
        (fun h ↦ he'₁_not (h ▸ List.getElem_mem _)) (fun h ↦ he'₁_not (h ▸ List.getElem_mem _))
        he23 he24 he34⟩
  have hP_alt1_len : P_alt1.length = maxBergePathLength H := by
    simp [P_alt1, Walk.length_cons, Walk.length_single, hk]
  have he₁_not_alt1 : e₁ ∉ P_alt1.edges := by
    simp only [P_alt1, Walk.edges_cons, Walk.edges_single, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro (h | h | h | h)
    · exact he'₁_not (h ▸ List.getElem_mem _)
    · exact he12 h
    · exact he13 h
    · exact he14 h
  have he₁_inc : e₁ ∈ H.incEdges v₀ := by
    rw [← incEdgesSet_singleton, mem_incEdgesSet_iff]; exact ⟨he₁_E, v₀, hv₀_1, rfl⟩
  have he₁_sub_all : e₁ ⊆ {v₀, v₁, v₂, v₃, v₄} := fun x hxe ↦ by
    simpa [P_alt1, Walk.vertices_cons, Walk.vertices_single] using
      subset_vertices_of_mem_incEdges_start_longest hV hP_alt1 hP_alt1_len he₁_inc he₁_not_alt1 hxe
  by_cases hv4_e₁ : v₄ ∈ e₁
  · obtain ⟨c, hc, hclen⟩ :=
      isCycle_close_isPath hP_alt1 (by rw [hP_alt1_len, hk]; omega) he₁_E hv4_e₁ hv₀_1 he₁_not_alt1
    exact ⟨v₄, c, hc, by rw [hclen, hP_alt1_len, hk]⟩
  -- Alternate longest path `P_alt4 : H.Walk v₄ v₀` replacing `e₄` by `e'₄`.
  let P_alt4 : H.Walk v₄ v₀ :=
    Walk.cons e'₄ he'₄_E (hv₄_eq.symm ▸ hb_e'₄) hv3_e'₄ h34.symm
      (Walk.cons e₃ he₃_E hv₃_3 hv₂_3 h23.symm
        (Walk.cons e₂ he₂_E hv₂_2 hv₁_2 h12.symm
          (Walk.single e₁ he₁_E hv₁_1 hv₀_1 h01.symm)))
  have hP_alt4 : P_alt4.IsPath := by
    rw [Walk.isPath_iff]
    simp only [P_alt4, Walk.vertices_cons, Walk.vertices_single, Walk.edges_cons, Walk.edges_single]
    exact ⟨nodup_map_getVert (L := [4, 3, 2, 1, 0]) hP (by decide) (by simp [hPlen]),
      nodup_four (fun h ↦ he'₄_not (h ▸ List.getElem_mem _))
        (fun h ↦ he'₄_not (h ▸ List.getElem_mem _)) (fun h ↦ he'₄_not (h ▸ List.getElem_mem _))
        he23.symm he13.symm he12.symm⟩
  have hP_alt4_len : P_alt4.length = maxBergePathLength H := by
    simp [P_alt4, Walk.length_cons, Walk.length_single, hk]
  have he₄_not_alt4 : e₄ ∉ P_alt4.edges := by
    simp only [P_alt4, Walk.edges_cons, Walk.edges_single, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro (h | h | h | h)
    · exact he'₄_not (h ▸ List.getElem_mem _)
    · exact he34.symm h
    · exact he24.symm h
    · exact he14.symm h
  have he₄_inc : e₄ ∈ H.incEdges v₄ := by
    rw [← incEdgesSet_singleton, mem_incEdgesSet_iff]; exact ⟨he₄_E, v₄, hv₄_4, rfl⟩
  have he₄_sub_all : e₄ ⊆ {v₀, v₁, v₂, v₃, v₄} := fun x hxe ↦ by
    have hx : x = v₄ ∨ x = v₃ ∨ x = v₂ ∨ x = v₁ ∨ x = v₀ := by
      simpa [P_alt4, Walk.vertices_cons, Walk.vertices_single] using
        subset_vertices_of_mem_incEdges_start_longest hV hP_alt4 hP_alt4_len he₄_inc
          he₄_not_alt4 hxe
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  by_cases hv0_e₄ : v₀ ∈ e₄
  · obtain ⟨c, hc, hclen⟩ :=
      isCycle_close_isPath hP_alt4 (by rw [hP_alt4_len, hk]; omega) he₄_E hv0_e₄ hv₄_4 he₄_not_alt4
    exact ⟨v₀, c, hc, by rw [hclen, hP_alt4_len, hk]⟩
  -- Pin down `{e₁, e'₁}` and `{e₄, e'₄}`.
  have he₁_sub : e₁ ⊆ {v₀, v₁, v₂, v₃} := fun x hxe ↦ by
    rcases he₁_sub_all hxe with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hxe hv4_e₁ | simp
  have he'₁_sub4 : e'₁ ⊆ {v₀, v₁, v₂, v₃} := fun x hxe ↦ by
    obtain ⟨hxP, hxb⟩ := he'₁_sub hxe
    rcases hPV hxP with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hv₄_eq hxb | simp
  have he₄_sub : e₄ ⊆ {v₃, v₄, v₁, v₂} := fun x hxe ↦ by
    rcases he₄_sub_all hxe with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hxe hv0_e₄ | simp
  have he'₄_sub4 : e'₄ ⊆ {v₃, v₄, v₁, v₂} := fun x hxe ↦ by
    obtain ⟨hxP, hxa⟩ := he'₄_sub hxe
    rcases hPV hxP with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hv₀_eq hxa | simp
  obtain ⟨hg₁₂_E, hg₁₃_E, -⟩ := both_mem_of_distinct_or_eq
    (fun h : e₁ = e'₁ ↦ he'₁_not (h ▸ List.getElem_mem _)) he₁_E he'₁_E
    (three_subset_four_of_pair h01 h02 h03 h12 h13
      (hu.finite_of_mem he₁_E) (hu.ncard_eq he₁_E) hv₀_1 hv₁_1 he₁_sub)
    (three_subset_four_of_pair h01 h02 h03 h12 h13
      (hu.finite_of_mem he'₁_E) (hu.ncard_eq he'₁_E) (hv₀_eq.symm ▸ ha_e'₁) hv1_e'₁ he'₁_sub4)
  obtain ⟨hg₁₄_E, hg₂₄_E, hg₂₄_origin⟩ := both_mem_of_distinct_or_eq
    (fun h : e₄ = e'₄ ↦ he'₄_not (h ▸ List.getElem_mem _)) he₄_E he'₄_E
    (three_subset_four_of_pair h34 h13.symm h23.symm h14.symm h24.symm
      (hu.finite_of_mem he₄_E) (hu.ncard_eq he₄_E) hv₃_4 hv₄_4 he₄_sub)
    (three_subset_four_of_pair h34 h13.symm h23.symm h14.symm h24.symm
      (hu.finite_of_mem he'₄_E) (hu.ncard_eq he'₄_E) hv3_e'₄ (hv₄_eq.symm ▸ hb_e'₄) he'₄_sub4)
  let g₁₂ : Set V := {v₀, v₁, v₂}
  let g₁₃ : Set V := {v₀, v₁, v₃}
  let g₁₄ : Set V := {v₃, v₄, v₁}
  let g₂₄ : Set V := {v₃, v₄, v₂}
  -- Explicit 5-cycle: `v₀ -g₁₂-> v₂ -e₃-> v₃ -g₂₄-> v₄ -g₁₄-> v₁ -g₁₃-> v₀`.
  let c₅ : H.Walk v₀ v₀ :=
    Walk.cons g₁₂ hg₁₂_E (by simp [g₁₂]) (by simp [g₁₂]) h02
      (Walk.cons e₃ he₃_E hv₂_3 hv₃_3 h23
        (Walk.cons g₂₄ hg₂₄_E (by simp [g₂₄]) (by simp [g₂₄]) h34
          (Walk.cons g₁₄ hg₁₄_E (by simp [g₁₄]) (by simp [g₁₄]) h14.symm
            (Walk.single g₁₃ hg₁₃_E (by simp [g₁₃]) (by simp [g₁₃]) h01.symm))))
  refine ⟨v₀, c₅, ?_, by simp [c₅, Walk.length_cons, Walk.length_single]⟩
  rw [Walk.isCycle_iff]
  simp only [c₅, Walk.length_cons, Walk.length_single, Walk.vertices_cons, Walk.vertices_single,
    List.tail_cons, Walk.edges_cons, Walk.edges_single]
  refine ⟨by omega,
    nodup_map_getVert (L := [2, 3, 4, 1, 0]) hP (by decide) (by simp [hPlen]),
    nodup_five ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro h; have : v₃ ∈ g₁₂ := h ▸ hv₃_3
    simp [g₁₂, Ne.symm h03, Ne.symm h13, Ne.symm h23] at this
  · intro h; have : v₀ ∈ g₂₄ := h ▸ (by simp [g₁₂]); simp [g₂₄, h03, h04, h02] at this
  · intro h; have : v₀ ∈ g₁₄ := h ▸ (by simp [g₁₂]); simp [g₁₄, h03, h04, h01] at this
  · intro h; have : v₂ ∈ g₁₃ := h ▸ (by simp [g₁₂])
    simp [g₁₃, Ne.symm h02, Ne.symm h12, h23] at this
  · rcases hg₂₄_origin with hEq | hEq
    · change e₃ ≠ {v₃, v₄, v₂}; rw [hEq]; exact he34
    · change e₃ ≠ {v₃, v₄, v₂}; rw [hEq]; exact fun h ↦ he'₄_not (h ▸ List.getElem_mem _)
  · intro h; have : v₂ ∈ g₁₄ := h ▸ hv₂_3; simp [g₁₄, h23, h24, Ne.symm h12] at this
  · intro h; have : v₂ ∈ g₁₃ := h ▸ hv₂_3; simp [g₁₃, Ne.symm h02, Ne.symm h12, h23] at this
  · intro h; have : v₂ ∈ g₁₄ := h ▸ (by simp [g₂₄]); simp [g₁₄, h23, h24, Ne.symm h12] at this
  · intro h; have : v₄ ∈ g₁₃ := h ▸ (by simp [g₂₄])
    simp [g₁₃, Ne.symm h04, Ne.symm h14, Ne.symm h34] at this
  · intro h; have : v₄ ∈ g₁₃ := h ▸ (by simp [g₁₄])
    simp [g₁₃, Ne.symm h04, Ne.symm h14, Ne.symm h34] at this

/-! ### Crossing-cycle construction from `t ∈ I ∩ (J + 1)` -/

private lemma exists_bergeCycle_succ_of_crossing_edges {H : Hypergraph V} {k t : ℕ}
    {a b : V} {P : H.Walk a b} (hP : P.IsPath) (hPlen : P.length = k)
    (ht1 : 1 ≤ t) (htk : t ≤ k - 1) {e h : Set V}
    (heE : e ∈ E(H)) (he_not : e ∉ P.edges) (ha_e : a ∈ e) (ht_e : P.getVert t ∈ e)
    (hhE : h ∈ E(H)) (hh_not : h ∉ P.edges) (hb_h : b ∈ h) (htm1_h : P.getVert (t - 1) ∈ h)
    (he_ne_h : e ≠ h) :
    ∃ (z : V) (c : H.Walk z z), c.IsCycle ∧ c.length = k + 1 := by
  have htm1_le : t - 1 ≤ P.length := by omega
  have ht_le : t ≤ P.length := by omega
  have hne_tm1_b : P.getVert (t - 1) ≠ b := by
    have hne := isPath_getVert_ne hP (a := t - 1) (b := P.length) htm1_le le_rfl (by omega)
    rwa [walk_getVert_length] at hne
  let p₁ : H.Walk a (P.getVert (t - 1)) := P.take (t - 1) htm1_le
  let p_tail : H.Walk b (P.getVert t) := (walkDrop P t ht_le).reverse
  let p₂ : H.Walk (P.getVert (t - 1)) (P.getVert t) :=
    Walk.cons h hhE htm1_h hb_h hne_tm1_b p_tail
  let Q : H.Walk a (P.getVert t) := p₁.append p₂
  have hQv_eq : Q.vertices = P.vertices.take t ++ (P.vertices.drop t).reverse := by
    rw [Walk.vertices_append, ← List.cons_append, ← p₁.vertices_eq_cons_tail]
    simp only [p₁, p₂, p_tail, Walk.vertices_take, Walk.vertices_cons, List.tail_cons,
      Walk.vertices_reverse, vertices_walkDrop]
    rw [show t - 1 + 1 = t by omega]
  have hQv_perm : Q.vertices.Perm P.vertices := by
    rw [hQv_eq]
    exact ((List.Perm.refl _).append (List.reverse_perm _)).trans (by rw [List.take_append_drop])
  have hQe_eq : Q.edges = P.edges.take (t - 1) ++ (h :: (P.edges.drop t).reverse) := by
    simp [Q, p₁, p₂, p_tail, Walk.edges_append, Walk.edges_take, Walk.edges_cons,
      Walk.edges_reverse, edges_walkDrop]
  have htm1_edges : t - 1 < P.edges.length := by rw [P.length_edges]; omega
  have hQe_perm : (P.edges[t - 1]'htm1_edges :: Q.edges).Perm (h :: P.edges) := by
    rw [hQe_eq]
    have hsp :
        P.edges = P.edges.take (t - 1) ++ (P.edges[t - 1]'htm1_edges :: P.edges.drop t) := by
      have hd : P.edges.drop (t - 1) = P.edges[t - 1]'htm1_edges :: P.edges.drop t := by
        simpa [show t - 1 + 1 = t by omega] using List.drop_eq_getElem_cons htm1_edges
      rw [← hd, List.take_append_drop]
    conv_rhs => rw [hsp]
    rw [List.perm_iff_count]
    intro f
    simp only [List.count_append, List.count_cons, List.count_reverse]
    omega
  have hQ : Q.IsPath := by
    have hnd := hQe_perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hh_not, hP.2⟩)
    exact ⟨hQv_perm.nodup_iff.mpr hP.1, (List.nodup_cons.mp hnd).2⟩
  have hQlen : Q.length = k := by
    simp only [Q, p₁, p₂, p_tail, Walk.length_append, Walk.length_take, Walk.length_cons,
      Walk.length_reverse, length_walkDrop, hPlen]
    omega
  have he_not_Q : e ∉ Q.edges := by
    rw [hQe_eq, List.mem_append, List.mem_cons, List.mem_reverse]
    rintro (h1 | rfl | h3)
    · exact he_not (List.mem_of_mem_take h1)
    · exact he_ne_h rfl
    · exact he_not (List.mem_of_mem_drop h3)
  obtain ⟨c, hc, hclen⟩ := isCycle_close_isPath hQ (by omega) heE ht_e ha_e he_not_Q
  exact ⟨P.getVert t, c, hc, by omega⟩

/-! ### Main existence theorem for good sets when `k > r ≥ 3` -/

/-- For any finite connected `r`-uniform hypergraph `H` whose longest Berge path has length `k`
with `3 ≤ r < k`, there exists a good vertex subset `S ∈ goodSets r H` such that either
`S.ncard < H.order` or `H.order = k + 1`. -/
theorem exists_longPath_goodSet {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hr : 3 ≤ r) (hrk : r < k) (hu : H.IsUniform r) (hconn : H.IsConnected)
    (hk : maxBergePathLength H = k) :
    ∃ S ∈ goodSets r H, S.ncard < H.order ∨ H.order = k + 1 := by
  classical
  obtain ⟨u₀, v₀, P₀, hP₀, hP₀len⟩ :=
    exists_isPath_length_eq_maxBergePathLength hV ((isConnected_def H).mp hconn).1
  rw [hk] at hP₀len
  -- Pass 1: rearrange `P₀` from `u₀`.
  rcases rearrangement_pass_goodSet_or_exists_end hV hr hrk hu hk hP₀ hP₀len with
    ⟨S, hS, hlt⟩ | ⟨a, P₁, hP₁_mem, ha_gt₀⟩
  · exact ⟨S, hS, Or.inl hlt⟩
  -- Pass 2: reverse `P₁` and rearrange from `a`.
  have hP₁rev_all := reverse_of_mem_pathRearrangements hP₁_mem
  have hP₁rev : P₁.reverse.IsPath := hP₁rev_all.1
  have hP₁rev_edges : {e : Set V | e ∈ P₁.reverse.edges} = {e : Set V | e ∈ P₀.edges} :=
    hP₁rev_all.2.2
  have hP₁rev_len : P₁.reverse.length = k := by
    rw [Walk.length_reverse, length_eq_of_mem_pathRearrangements hP₀ hP₁_mem, hP₀len]
  rcases rearrangement_pass_goodSet_or_exists_end hV hr hrk hu hk hP₁rev hP₁rev_len with
    ⟨S, hS, hlt⟩ | ⟨b, P, hP_mem, hb_gt₁⟩
  · exact ⟨S, hS, Or.inl hlt⟩
  have hP_all := mem_pathRearrangements_iff.mp hP_mem
  have hP : P.IsPath := hP_all.1
  have hP_edges_eq : {e : Set V | e ∈ P.edges} = {e : Set V | e ∈ P₁.reverse.edges} :=
    hP_all.2.2
  have hPlen : P.length = k := by
    rw [length_eq_of_mem_pathRearrangements hP₁rev hP_mem, hP₁rev_len]
  have hEdges_eq_P₀ : {e : Set V | e ∈ P.edges} = {e : Set V | e ∈ P₀.edges} :=
    hP_edges_eq.trans hP₁rev_edges
  let E_out : Set (Set V) := E(H) \ {e : Set V | e ∈ P.edges}
  let D_a : Set (Set V) := setIncEdges E_out {a}
  let D_b : Set (Set V) := setIncEdges E_out {b}
  have ha_gt : edgeWeightFn r k - 2 < (D_a.ncard : ℝ) := by
    simpa [D_a, E_out, hEdges_eq_P₀] using ha_gt₀
  have hb_gt : edgeWeightFn r k - 2 < (D_b.ncard : ℝ) := by
    simpa [D_b, E_out, hP_edges_eq] using hb_gt₁
  -- Check whether an edge outside `P.edges` joins both endpoints `a` and `b`.
  by_cases hchord : ∃ h ∈ E_out, a ∈ h ∧ b ∈ h
  · obtain ⟨h, ⟨hhE, hh_not⟩, ha_h, hb_h⟩ := hchord
    obtain ⟨c, hc, hclen⟩ := isCycle_close_isPath hP (by omega) hhE hb_h ha_h hh_not
    obtain ⟨hVgood, hord⟩ :=
      goodSet_vertexSet_of_bergeCycle_succ hV hr hrk hu hconn hk hc (by omega)
    exact ⟨V(H), hVgood, Or.inr hord⟩
  push Not at hchord
  -- Index sets `I, J ⊆ [1, k - 1]` and shifted set `J_shift = J + 1 ⊆ [2, k]`.
  let I : Finset ℕ := (Finset.Icc 1 (k - 1)).filter (fun i ↦ ∃ e ∈ D_a, P.getVert i ∈ e)
  let J : Finset ℕ := (Finset.Icc 1 (k - 1)).filter (fun j ↦ ∃ e ∈ D_b, P.getVert j ∈ e)
  let J_shift : Finset ℕ := J.image (· + 1)
  have hJ_shift_card : J_shift.card = J.card :=
    Finset.card_image_of_injective J (add_left_injective 1)
  have hIJ_sub : I ∪ J_shift ⊆ Finset.Icc 1 k := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxI | hxJ
    · have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hxI).1
      exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxJ
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hIJ_union_le : (I ∪ J_shift).card ≤ k := by
    have hle := Finset.card_le_card hIJ_sub
    rw [Nat.card_Icc] at hle
    omega
  have hIJ_ie : (I ∪ J_shift).card + (I ∩ J_shift).card = I.card + J.card := by
    rw [Finset.card_union_add_card_inter, hJ_shift_card]
  -- Containment of `D_a` and `D_b` edges in `P.vertices \ {b}` and `P.vertices \ {a}`.
  have hDa_sub : ∀ e ∈ D_a, a ∈ e ∧ e ⊆ {x : V | x ∈ P.vertices} \ {b} := by
    intro e he
    obtain ⟨⟨heE, he_not⟩, x, hxe, hxa⟩ := mem_setIncEdges_iff.mp he
    rw [Set.mem_singleton_iff] at hxa; subst x
    have he_inc : e ∈ H.incEdges a := by
      rw [← incEdgesSet_singleton, mem_incEdgesSet_iff]; exact ⟨heE, a, hxe, rfl⟩
    have hsub := subset_vertices_of_mem_incEdges_start_longest hV hP (hPlen.trans hk.symm)
      he_inc he_not
    exact ⟨hxe, fun y hye ↦ ⟨hsub hye, fun hyb ↦ hchord e ⟨heE, he_not⟩ hxe (hyb ▸ hye)⟩⟩
  have hDb_sub : ∀ e ∈ D_b, b ∈ e ∧ e ⊆ {x : V | x ∈ P.vertices} \ {a} := by
    intro e he
    obtain ⟨⟨heE, he_not⟩, x, hxe, hxb⟩ := mem_setIncEdges_iff.mp he
    rw [Set.mem_singleton_iff] at hxb; subst x
    have he_inc : e ∈ H.incEdges b := by
      rw [← incEdgesSet_singleton, mem_incEdgesSet_iff]; exact ⟨heE, b, hxe, rfl⟩
    have he_not_rev : e ∉ P.reverse.edges := by rw [Walk.edges_reverse]; simpa using he_not
    have hsub := subset_vertices_of_mem_incEdges_start_longest hV hP.reverse
      (by rw [Walk.length_reverse, hPlen, hk]) he_inc he_not_rev
    refine ⟨hxe, fun y hye ↦ ⟨?_, fun hya ↦ hchord e ⟨heE, he_not⟩ (hya ▸ hye) hxe⟩⟩
    have hyr : y ∈ P.reverse.vertices := hsub hye
    rwa [Walk.vertices_reverse, List.mem_reverse] at hyr
  -- Binomial upper bounds on `D_a.ncard` and `D_b.ncard`.
  have hEout_fin : E_out.Finite :=
    (H.finite_edgeSet_of_finite_vertexSet hV).subset Set.sdiff_subset
  have hDa_choose : D_a.ncard ≤ I.card.choose (r - 1) := by
    have ha_not_S : a ∉ I.image P.getVert := fun haS ↦ by
      obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp haS
      have hi_cc := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
      exact isPath_getVert_ne hP (a := 0) (b := i) (by omega) (by omega) (by omega)
        ((Walk.getVert_zero P).trans hEq.symm)
    refine (ncard_le_choose_pred_of_subset_insert ha_not_S (finite_setIncEdges hEout_fin {a})
      (by omega) fun e he ↦ ?_).trans (Nat.choose_le_choose (r - 1) Finset.card_image_le)
    have heE : e ∈ E(H) := (mem_setIncEdges_iff.mp he).1.1
    obtain ⟨hae, hesub⟩ := hDa_sub e he
    refine ⟨hu.finite_of_mem heE, hu.ncard_eq heE, hae, fun y hye ↦ ?_⟩
    obtain ⟨hyP, hyb⟩ := hesub hye
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hyP
    rw [walk_vertices_getElem_eq_getVert P i hi_lt] at hye hyb ⊢
    rw [P.length_vertices, hPlen] at hi_lt
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · exact Or.inl (Walk.getVert_zero P)
    · have hik : i ≠ k := fun hEq ↦ hyb (by
        rw [Set.mem_singleton_iff, hEq, ← hPlen, walk_getVert_length])
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩, e, he, hye⟩, rfl⟩))
  have hDb_choose : D_b.ncard ≤ J.card.choose (r - 1) := by
    have hb_not_S : b ∉ J.image P.getVert := fun hbS ↦ by
      obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hbS
      have hj_cc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hgk : P.getVert k = b := by rw [← hPlen, walk_getVert_length]
      exact isPath_getVert_ne hP (a := j) (b := k) (by omega) (by omega) (by omega)
        (hEq.trans hgk.symm)
    refine (ncard_le_choose_pred_of_subset_insert hb_not_S (finite_setIncEdges hEout_fin {b})
      (by omega) fun e he ↦ ?_).trans (Nat.choose_le_choose (r - 1) Finset.card_image_le)
    have heE : e ∈ E(H) := (mem_setIncEdges_iff.mp he).1.1
    obtain ⟨hbe, hesub⟩ := hDb_sub e he
    refine ⟨hu.finite_of_mem heE, hu.ncard_eq heE, hbe, fun y hye ↦ ?_⟩
    obtain ⟨hyP, hya⟩ := hesub hye
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hyP
    rw [walk_vertices_getElem_eq_getVert P j hj_lt] at hye hya ⊢
    rw [P.length_vertices, hPlen] at hj_lt
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj_lt) with rfl | hj_lt_k
    · exact Or.inl (by rw [← hPlen, walk_getVert_length])
    · have hj0 : j ≠ 0 := fun hEq ↦ hya (by rw [Set.mem_singleton_iff, hEq, Walk.getVert_zero])
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, e, he, hye⟩, rfl⟩))
  -- Claim (L568): either `(I ∩ J_shift).Nonempty` or `H` contains a Berge `(k + 1)`-cycle.
  have hClaim :
      (I ∩ J_shift).Nonempty ∨ ∃ (z : V) (c : H.Walk z z), c.IsCycle ∧ c.length = k + 1 := by
    have hcases :
        ((4 ≤ r ∧ r + 1 ≤ k) ∨ (r = 3 ∧ 6 ≤ k)) ∨ (r = 3 ∧ k = 5) ∨ (r = 3 ∧ k = 4) := by
      omega
    rcases hcases with hCase1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have hI_half : (k : ℝ) / 2 < (I.card : ℝ) :=
        half_lt_of_edgeWeightFn_sub_two_lt_choose hCase1
          (ha_gt.trans_le (by exact_mod_cast hDa_choose))
      have hJ_half : (k : ℝ) / 2 < (J.card : ℝ) :=
        half_lt_of_edgeWeightFn_sub_two_lt_choose hCase1
          (hb_gt.trans_le (by exact_mod_cast hDb_choose))
      have hsum_gt : k < I.card + J.card := by
        exact_mod_cast (by linarith : (k : ℝ) < (I.card : ℝ) + (J.card : ℝ))
      exact Finset.card_pos.mp (by omega)
    · left
      have hf35 : edgeWeightFn 3 5 = (10 : ℝ) / 3 := by
        rw [edgeWeightFn_of_ge (by omega) (by omega)]; norm_num [Nat.choose]
      have hDa_ge2 : 2 ≤ D_a.ncard := by exact_mod_cast (by linarith : (1 : ℝ) < (D_a.ncard : ℝ))
      have hDb_ge2 : 2 ≤ D_b.ncard := by exact_mod_cast (by linarith : (1 : ℝ) < (D_b.ncard : ℝ))
      have hI_ge3 : 3 ≤ I.card := by
        have hch := hDa_ge2.trans hDa_choose
        match hIc : I.card with | 0 | 1 | 2 => simp [hIc] at hch | _ + 3 => omega
      have hJ_ge3 : 3 ≤ J.card := by
        have hch := hDb_ge2.trans hDb_choose
        match hJc : J.card with | 0 | 1 | 2 => simp [hJc] at hch | _ + 3 => omega
      exact Finset.card_pos.mp (by omega)
    · have hf34 : edgeWeightFn 3 4 = 2 := by
        rw [edgeWeightFn_of_ge (by omega) (by omega)]; norm_num [Nat.choose]
      have hDa_ge1 : 1 ≤ D_a.ncard := by exact_mod_cast (by linarith : (0 : ℝ) < (D_a.ncard : ℝ))
      have hDb_ge1 : 1 ≤ D_b.ncard := by exact_mod_cast (by linarith : (0 : ℝ) < (D_b.ncard : ℝ))
      have hI_ge2 : 2 ≤ I.card := by
        have hch := hDa_ge1.trans hDa_choose
        match hIc : I.card with | 0 | 1 => simp [hIc] at hch | _ + 2 => omega
      have hJ_ge2 : 2 ≤ J.card := by
        have hch := hDb_ge1.trans hDb_choose
        match hJc : J.card with | 0 | 1 => simp [hJc] at hch | _ + 2 => omega
      by_cases h13 : 1 ∈ I ∧ 3 ∈ J
      · right
        obtain ⟨e'₁, he'₁_Da, hv1_e'₁⟩ := (Finset.mem_filter.mp h13.1).2
        obtain ⟨e'₄, he'₄_Db, hv3_e'₄⟩ := (Finset.mem_filter.mp h13.2).2
        obtain ⟨⟨he'₁_E, he'₁_not⟩, -⟩ := mem_setIncEdges_iff.mp he'₁_Da
        obtain ⟨⟨he'₄_E, he'₄_not⟩, -⟩ := mem_setIncEdges_iff.mp he'₄_Db
        exact exists_five_cycle_of_r3_k4_ends hV hu hk hP hPlen
          he'₁_E he'₁_not (hDa_sub e'₁ he'₁_Da).1 hv1_e'₁ (hDa_sub e'₁ he'₁_Da).2
          he'₄_E he'₄_not (hDb_sub e'₄ he'₄_Db).1 hv3_e'₄ (hDb_sub e'₄ he'₄_Db).2
      · left
        rcases not_and_or.mp h13 with h1_not | h3_not
        · have hsub24 : I ∪ J_shift ⊆ Finset.Icc 2 4 := fun x hx ↦ by
            rcases Finset.mem_union.mp hx with hxI | hxJ
            · have hcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hxI).1
              have hne1 : x ≠ 1 := fun hEq ↦ h1_not (hEq ▸ hxI)
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxJ
              have hcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hle3 : (I ∪ J_shift).card ≤ 3 := (Finset.card_le_card hsub24).trans (by decide)
          exact Finset.card_pos.mp (by omega)
        · have hsub13 : I ∪ J_shift ⊆ Finset.Icc 1 3 := fun x hx ↦ by
            rcases Finset.mem_union.mp hx with hxI | hxJ
            · exact (Finset.mem_filter.mp hxI).1
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxJ
              have hcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
              have hne3 : j ≠ 3 := fun hEq ↦ h3_not (hEq ▸ hj)
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hle3 : (I ∪ J_shift).card ≤ 3 := (Finset.card_le_card hsub13).trans (by decide)
          exact Finset.card_pos.mp (by omega)
  -- Conclude from `hClaim` via a crossing `(k + 1)`-cycle or direct `(k + 1)`-cycle.
  obtain ⟨_, c, hc, hclen⟩ : ∃ (z : V) (c : H.Walk z z), c.IsCycle ∧ c.length = k + 1 := by
    rcases hClaim with ⟨t, ht⟩ | hcyc
    · obtain ⟨htI, htJ⟩ := Finset.mem_inter.mp ht
      obtain ⟨ht_cc, e, he_Da, ht_e⟩ := Finset.mem_filter.mp htI
      obtain ⟨j, hjJ, hjt⟩ := Finset.mem_image.mp htJ
      obtain ⟨_, h, hh_Db, hj_h⟩ := Finset.mem_filter.mp hjJ
      obtain ⟨⟨he_E, he_not⟩, -⟩ := mem_setIncEdges_iff.mp he_Da
      obtain ⟨⟨hh_E, hh_not⟩, -⟩ := mem_setIncEdges_iff.mp hh_Db
      rw [show j = t - 1 by omega] at hj_h
      have ha_e : a ∈ e := (hDa_sub e he_Da).1
      have hb_h : b ∈ h := (hDb_sub h hh_Db).1
      exact exists_bergeCycle_succ_of_crossing_edges hP hPlen
        (Finset.mem_Icc.mp ht_cc).1 (Finset.mem_Icc.mp ht_cc).2
        he_E he_not ha_e ht_e hh_E hh_not hb_h hj_h
        (fun hEq ↦ hchord e ⟨he_E, he_not⟩ ha_e (hEq ▸ hb_h))
    · exact hcyc
  obtain ⟨hVgood, hord⟩ := goodSet_vertexSet_of_bergeCycle_succ hV hr hrk hu hconn hk hc hclen
  exact ⟨V(H), hVgood, Or.inr hord⟩

/-- For any finite connected `r`-uniform hypergraph `H` with `3 ≤ r` and
`r < maxBergePathLength H`, the family `goodSets r H` of good vertex subsets is nonempty. -/
theorem nonempty_goodSets_of_gt {H : Hypergraph V} (hV : V(H).Finite) {r : ℕ}
    (hr : 3 ≤ r) (hrk : r < maxBergePathLength H) (hu : H.IsUniform r)
    (hconn : H.IsConnected) :
    (goodSets r H).Nonempty := by
  obtain ⟨S, hS, -⟩ := exists_longPath_goodSet hV hr hrk hu hconn rfl
  exact ⟨S, hS⟩

end LongPathGoodSet

end Papers.arxiv_2404_00873
