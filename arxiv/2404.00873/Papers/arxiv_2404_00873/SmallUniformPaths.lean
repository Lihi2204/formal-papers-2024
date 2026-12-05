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

import Mathlib.Combinatorics.Hall.Basic

/-!
# Spanning-Edge Berge Paths on `(r + 1)`-Vertex and Complete Uniform Hypergraphs

This module formalizes the small-order and complete-hypergraph Berge path existence and localized
edge-weight results from Section 4 of Kai Zhao and Xiao-Dong Zhang, *Localized version of
hypergraph Erdős-Gallai Theorem* (`arXiv:2404.00873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.edges_eq_edgeSet_of_isPath_length_eq_size`,
  `Papers.arxiv_2404_00873.exists_isPath_length_eq_size_of_order_eq_succ`,
  `Papers.arxiv_2404_00873.exists_isPath_length_eq_size_of_four_le`,
  `Papers.arxiv_2404_00873.edgeBergePathWeight_eq_size_of_order_eq_succ`: Berge paths of length
  $|E(\mathcal{H})|$ between distinct vertices on $(r + 1)$-vertex $r$-uniform hypergraphs via
  Hall's marriage theorem on vertex complements, and $p_{\mathcal{H}}(e) = |E(\mathcal{H})|$ for
  $r \ge 3$ and $|E(\mathcal{H})| \le r$.
- `Papers.arxiv_2404_00873.two_le_size_of_isConnected_of_order_gt`,
  `Papers.arxiv_2404_00873.exists_isPath_start_length_eq_size`,
  `Papers.arxiv_2404_00873.exists_isPath_start_length_eq_size_of_isConnected`,
  `Papers.arxiv_2404_00873.not_exists_isPath_start_of_size_eq_one_counterexample`: sharp
  repaired starting-vertex Berge path existence for $2 \le |E(\mathcal{H})| < r$ (or under
  connectivity for $1 \le |E(\mathcal{H})| < r$), and the `Fin 4` counterexample at
  $|E(\mathcal{H})| = 1$.
- `Papers.arxiv_2404_00873.isCompleteUniform_order_eq`,
  `Papers.arxiv_2404_00873.isCompleteUniform_of_lt_order`: connectivity, Hamiltonian Berge
  paths, maximum path length, and edge path weights on complete $r$-uniform hypergraphs.

## Source correspondence

- `main.tex`, Section 4, Lemma 4.1 (`\label{le6}`, L675–678):
  `exists_isPath_length_eq_size_of_order_eq_succ`, `exists_isPath_length_eq_size_of_four_le`,
  `edgeBergePathWeight_eq_size_of_order_eq_succ`.
- `main.tex`, Section 4, Corollary 4.2 (`\label{coro-path}`,
  L680–686, applied at L792): `two_le_size_of_isConnected_of_order_gt`,
  `exists_isPath_start_length_eq_size`, `exists_isPath_start_length_eq_size_of_isConnected`,
  `not_exists_isPath_start_of_size_eq_one_counterexample`.
- `main.tex`, Section 4 (L692–693, L716–719, L732–737, L762–764,
  L792–796): `isCompleteUniform_order_eq`, `isCompleteUniform_of_lt_order`.

## Formalization Notes

In `arXiv:2404.00873v1` Section 4, Corollary 4.2 (`\label{coro-path}`, L680–686), allowing
$|E(\mathcal{H})| = 1$ without connectivity on $|V(\mathcal{H})| = r + 1$ leaves one isolated
vertex outside the sole $r$-edge: on `Fin 4` with $r = 3$ and $E = \{\{0, 1, 2\}\}$, no Berge
path of length $1$ starts at $3$ (`not_exists_isPath_start_of_size_eq_one_counterexample`).
Requiring $2 \le |E(\mathcal{H})| < r$ (`exists_isPath_start_length_eq_size`), or connectivity as
at L792 (`exists_isPath_start_length_eq_size_of_isConnected`), restores the claim.
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph
open scoped Finset

/-! ### Walk construction from indexed vertex and hyperedge sequences -/

section WalkSeqHelpers

variable {V : Type*}

private def walkCopy {H : Hypergraph V} {u u' v v' : V} (w : H.Walk u v) (hu : u = u')
    (hv : v = v') : H.Walk u' v' := hu ▸ hv ▸ w

@[simp] private lemma vertices_walkCopy {H : Hypergraph V} {u u' v v' : V} (w : H.Walk u v)
    (hu : u = u') (hv : v = v') : (walkCopy w hu hv).vertices = w.vertices := by
  subst hu; subst hv; rfl

@[simp] private lemma edges_walkCopy {H : Hypergraph V} {u u' v v' : V} (w : H.Walk u v)
    (hu : u = u') (hv : v = v') : (walkCopy w hu hv).edges = w.edges := by
  subst hu; subst hv; rfl

@[simp] private lemma length_walkCopy {H : Hypergraph V} {u u' v v' : V} (w : H.Walk u v)
    (hu : u = u') (hv : v = v') : (walkCopy w hu hv).length = w.length := by
  subst hu; subst hv; rfl

private def walkOfSeq (H : Hypergraph V) :
    ∀ (k : ℕ) (f : Fin (k + 1) → V) (_hv0 : f 0 ∈ V(H)) (g : Fin k → Set V)
      (_hg : ∀ i : Fin k, g i ∈ E(H) ∧ f i.castSucc ∈ g i ∧ f i.succ ∈ g i ∧
        f i.castSucc ≠ f i.succ),
      H.Walk (f 0) (f (Fin.last k))
  | 0, _, hv0, _, _ => Walk.nil hv0
  | k + 1, f, _, g, hg =>
    let f' : Fin (k + 1) → V := fun i ↦ f i.succ
    let g' : Fin k → Set V := fun i ↦ g i.succ
    have h0 := hg 0
    have hf0g : f 0 ∈ g 0 := by have h := h0.2.1; rwa [Fin.castSucc_zero] at h
    have hv1 : f' 0 ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet h0.1 h0.2.2.1
    have hne : f 0 ≠ f (Fin.succ 0) := by have h := h0.2.2.2; rwa [Fin.castSucc_zero] at h
    Walk.cons (g 0) h0.1 hf0g h0.2.2.1 hne
      (walkOfSeq H k f' hv1 g' fun i ↦ by
        dsimp only [f', g']; rw [Fin.succ_castSucc]; exact hg i.succ)

private lemma walkOfSeq_spec (H : Hypergraph V) :
    ∀ (k : ℕ) (f : Fin (k + 1) → V) (hv0 : f 0 ∈ V(H)) (g : Fin k → Set V)
      (hg : ∀ i : Fin k, g i ∈ E(H) ∧ f i.castSucc ∈ g i ∧ f i.succ ∈ g i ∧
        f i.castSucc ≠ f i.succ),
      (walkOfSeq H k f hv0 g hg).vertices = List.ofFn f ∧
      (walkOfSeq H k f hv0 g hg).edges = List.ofFn g ∧
      (walkOfSeq H k f hv0 g hg).length = k
  | 0, _, _, _, _ => by simp [walkOfSeq]
  | k + 1, f, _, g, hg => by
    let f' : Fin (k + 1) → V := fun i ↦ f i.succ
    let g' : Fin k → Set V := fun i ↦ g i.succ
    have h0 := hg 0
    have hv1 : f' 0 ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet h0.1 h0.2.2.1
    obtain ⟨hv, he, hl⟩ := walkOfSeq_spec H k f' hv1 g' fun i ↦ by
      dsimp only [f', g']; rw [Fin.succ_castSucc]; exact hg i.succ
    exact ⟨by dsimp only [walkOfSeq]; rw [Walk.vertices_cons, hv, List.ofFn_succ (f := f)],
      by dsimp only [walkOfSeq]; rw [Walk.edges_cons, he, List.ofFn_succ (f := g)],
      by dsimp only [walkOfSeq]; rw [Walk.length_cons, hl]⟩

/-- In a hypergraph with finite vertex set, any Berge path of length `H.size` traverses every
hyperedge of `H`. -/
theorem edges_eq_edgeSet_of_isPath_length_eq_size {H : Hypergraph V} (hV : V(H).Finite)
    {u v : V} {w : H.Walk u v} (hw : w.IsPath) (hlen : w.length = H.size) :
    {e : Set V | e ∈ w.edges} = E(H) := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hsub : {e : Set V | e ∈ w.edges} ⊆ E(H) := fun _ he ↦ w.mem_edgeSet_of_mem_edges he
  have hcard : {e : Set V | e ∈ w.edges}.ncard = E(H).ncard := by
    have hset : {e : Set V | e ∈ w.edges} = (w.edges.toFinset : Set (Set V)) := by ext e; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hw.2, w.length_edges, hlen,
      size_def]
  exact Set.eq_of_subset_of_ncard_le hsub hcard.symm.le hE

end WalkSeqHelpers

/-! ### Hall Berge-path existence on `(r + 1)`-vertex `r`-uniform hypergraphs (Lemma 4.1) -/

section OrderEqSuccPaths

variable {V : Type*}

private def missingVerts (H : Hypergraph V) : Set V :=
  {x ∈ V(H) | V(H) \ {x} ∈ E(H)}

private lemma sdiff_singleton_injOn {S : Set V} :
    Set.InjOn (fun x : V ↦ S \ {x}) S := by
  intro x hx y _ hEq
  dsimp only at hEq
  by_contra hne
  have hx_mem : x ∈ S \ {y} := ⟨hx, hne⟩
  rw [← hEq] at hx_mem
  exact hx_mem.2 rfl

private lemma missingVerts_finite_and_ncard {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) (horder : H.order = r + 1) :
    missingVerts H ⊆ V(H) ∧ (missingVerts H).Finite ∧ (missingVerts H).ncard = H.size ∧
      (fun x : V ↦ V(H) \ {x}) '' missingVerts H = E(H) := by
  have hsub : missingVerts H ⊆ V(H) := fun _ hx ↦ hx.1
  have hfin : (missingVerts H).Finite := hV.subset hsub
  have himg : (fun x : V ↦ V(H) \ {x}) '' missingVerts H = E(H) := by
    ext e
    refine ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx.2, fun he ↦ ?_⟩
    have heV : e ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet he
    have hdiff_card : (V(H) \ e).ncard = 1 := by
      rw [Set.ncard_sdiff heV (hu.finite_of_mem he), ← order_def, horder, hu.ncard_eq he]; omega
    obtain ⟨x, hx_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hx_mem : x ∈ V(H) \ e := hx_eq ▸ Set.mem_singleton x
    have he_eq : V(H) \ {x} = e := by
      ext y
      rw [← hx_eq]
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨hyV, hyn⟩ ↦ Classical.byContradiction fun hye ↦ hyn ⟨hyV, hye⟩,
        fun hye ↦ ⟨heV hye, fun ⟨_, hne⟩ ↦ hne hye⟩⟩
    exact ⟨x, ⟨hx_mem.1, he_eq.symm ▸ he⟩, he_eq⟩
  refine ⟨hsub, hfin, ?_, himg⟩
  rw [size_def, ← himg, (sdiff_singleton_injOn.mono hsub).ncard_image]

private lemma exists_two_step_isPath {H : Hypergraph V} {y₁ y₂ u v z : V}
    (hy₁ : y₁ ∈ missingVerts H) (hy₂ : y₂ ∈ missingVerts H) (hy : y₁ ≠ y₂)
    (huV : u ∈ V(H)) (hvV : v ∈ V(H)) (hzV : z ∈ V(H))
    (huv : u ≠ v) (huz : u ≠ z) (hzv : z ≠ v)
    (huy₁ : u ≠ y₁) (hzy₁ : z ≠ y₁) (hzy₂ : z ≠ y₂) (hvy₂ : v ≠ y₂) :
    ∃ w : H.Walk u v, w.IsPath ∧ w.length = 2 := by
  obtain ⟨hy₁V, hy₁E⟩ := hy₁
  obtain ⟨hy₂V, hy₂E⟩ := hy₂
  let e₁ : Set V := V(H) \ {y₁}
  let e₂ : Set V := V(H) \ {y₂}
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun hEq ↦ hy (sdiff_singleton_injOn hy₁V hy₂V hEq)
  have hze₂ : z ∈ e₂ := ⟨hzV, Set.mem_singleton_iff.not.mpr hzy₂⟩
  have hve₂ : v ∈ e₂ := ⟨hvV, Set.mem_singleton_iff.not.mpr hvy₂⟩
  have hue₁ : u ∈ e₁ := ⟨huV, Set.mem_singleton_iff.not.mpr huy₁⟩
  have hze₁ : z ∈ e₁ := ⟨hzV, Set.mem_singleton_iff.not.mpr hzy₁⟩
  let w₂ : H.Walk z v := Walk.single e₂ hy₂E hze₂ hve₂ hzv
  let w : H.Walk u v := Walk.cons e₁ hy₁E hue₁ hze₁ huz w₂
  refine ⟨w, ?_, by dsimp only [w, w₂]; rw [Walk.length_cons, Walk.length_single]⟩
  dsimp only [w, w₂]
  rw [Walk.isPath_iff, Walk.vertices_cons, Walk.vertices_single, Walk.edges_cons,
    Walk.edges_single]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_false_eq_true, and_true]
  exact ⟨⟨fun h ↦ h.elim huz huv, hzv⟩, he₁_ne_e₂⟩

private lemma edgeBergePathWeight_le_size {H : Hypergraph V} (hV : V(H).Finite) (e : Set V) :
    edgeBergePathWeight H e ≤ H.size := by
  rw [edgeBergePathWeight_def]
  rcases Set.eq_empty_or_nonempty
      {k : ℕ | ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ e ∈ w.edges ∧ w.length = k}
      with h0 | hne
  · simp [h0]
  · refine csSup_le hne ?_
    rintro _ ⟨_, _, w, hw, _, rfl⟩
    exact Walk.IsPath.length_le_size hw hV

private lemma exists_missingVerts_pair {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) (horder : H.order = r + 1) (hm2 : H.size = 2) :
    ∃ x₁ x₂, x₁ ∈ missingVerts H ∧ x₂ ∈ missingVerts H ∧ x₁ ≠ x₂ := by
  obtain ⟨-, -, hXcard, -⟩ := missingVerts_finite_and_ncard hV hu horder
  obtain ⟨x₁, x₂, hx_ne, hX_eq⟩ := Set.ncard_eq_two.mp (hXcard.trans hm2)
  exact ⟨x₁, x₂, hX_eq ▸ Set.mem_insert x₁ _,
    hX_eq ▸ Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂), hx_ne⟩

private lemma exists_mem_sdiff_of_ncard_lt (A : Set V) {B : Set V} (hB : B.Finite)
    (hlt : B.ncard < A.ncard) : (A \ B).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
  exact absurd (Set.ncard_le_ncard hempty hB) (not_le.mpr hlt)

private lemma ncard_insert_three_le (a b c : V) : ({a, b, c} : Set V).ncard ≤ 3 :=
  (Set.ncard_insert_le a _).trans <| Nat.add_le_add_right
    ((Set.ncard_insert_le b _).trans (by rw [Set.ncard_singleton])) 1

private lemma ncard_insert_four_le (a b c d : V) : ({a, b, c, d} : Set V).ncard ≤ 4 :=
  (Set.ncard_insert_le a _).trans (Nat.add_le_add_right (ncard_insert_three_le b c d) 1)

private lemma hall_condition_complement_path {m : ℕ} (hm : 3 ≤ m) (f : Fin (m + 1) ↪ V)
    (Xfin : Finset V) (hXcard : Xfin.card = m) [DecidableEq V] :
    let T : ↥Xfin → Finset (Fin m) := fun x ↦
      Finset.univ.filter fun i : Fin m ↦ (x : V) ≠ f i.castSucc ∧ (x : V) ≠ f i.succ
    ∀ s : Finset ↥Xfin, s.card ≤ (s.biUnion T).card := by
  intro T s
  let S' : Finset V := s.map (Function.Embedding.subtype _)
  have hS'card : S'.card = s.card := Finset.card_map _
  have hs_le_m : s.card ≤ m :=
    (Finset.card_le_univ s).trans ((Fintype.card_coe Xfin).trans hXcard).le
  let B : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ S' ⊆ ({f i.castSucc, f i.succ} : Finset V)
  have hcompl : s.biUnion T = Finset.univ \ B := by
    ext i
    simp only [T, B, S', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.subset_iff, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨x, hxX, hxs, h1, h2⟩ hsub ↦ (hsub ⟨x, hxX, hxs, rfl⟩).elim h1 h2, fun hnot ↦ ?_⟩
    push Not at hnot
    obtain ⟨_, ⟨y, hyX, hys, rfl⟩, h1, h2⟩ := hnot
    exact ⟨y, hyX, hys, h1, h2⟩
  have hpart : (s.biUnion T).card = m - B.card := by
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
      Fintype.card_fin]
  rcases eq_or_lt_of_le (Nat.zero_le s.card) with hs0 | hs_pos
  · omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs_pos) with hs1 | hs_gt1
    · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (hS'card.trans hs1.symm)
      have hB_le : B.card ≤ 2 := by
        by_cases hfk : ∃ k : Fin (m + 1), f k = x₀
        · obtain ⟨k, rfl⟩ := hfk
          have hB_mem : ∀ i ∈ B, i.val = k.val ∨ i.val + 1 = k.val := fun i hi ↦ by
            rcases Finset.mem_insert.mp
              ((Finset.mem_filter.mp hi).2 (hx₀ ▸ Finset.mem_singleton_self _)) with h1 | h2
            · left; simpa using (congrArg Fin.val (f.injective h1)).symm
            · right
              simpa using (congrArg Fin.val (f.injective (Finset.mem_singleton.mp h2))).symm
          calc B.card ≤ (Finset.univ : Finset Bool).card :=
              Finset.card_le_card_of_injOn (fun i : Fin m ↦ decide (i.val = k.val))
                (fun _ _ ↦ Finset.mem_univ _) fun i hi j hj hEq ↦ by
                  have hi' := hB_mem i hi; have hj' := hB_mem j hj
                  by_cases hik : i.val = k.val <;>
                    simp only [hik, decide_true, decide_false, Bool.true_eq, Bool.false_eq,
                      decide_eq_true_eq, decide_eq_false_iff_not] at hEq <;>
                    exact Fin.ext (by omega)
            _ = 2 := by decide
        · have hB_empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
            rcases Finset.mem_insert.mp
              ((Finset.mem_filter.mp hi).2 (hx₀ ▸ Finset.mem_singleton_self _)) with rfl | h2
            · exact hfk ⟨i.castSucc, rfl⟩
            · exact hfk ⟨i.succ, (Finset.mem_singleton.mp h2).symm⟩
          simp [hB_empty]
      omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs_gt1) with hs2 | hs_ge3
      · have hB_le : B.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
          have hi_eq : S' = {f i.castSucc, f i.succ} := Finset.eq_of_subset_of_card_le
            (Finset.mem_filter.mp hi).2 (by rw [hS'card, ← hs2]; exact Finset.card_insert_le _ _)
          have hj_eq : S' = {f j.castSucc, f j.succ} := Finset.eq_of_subset_of_card_le
            (Finset.mem_filter.mp hj).2 (by rw [hS'card, ← hs2]; exact Finset.card_insert_le _ _)
          have hpair := hi_eq.symm.trans hj_eq
          have hv1 : i.val = j.val ∨ i.val = j.val + 1 := by
            rcases Finset.mem_insert.mp (hpair ▸ Finset.mem_insert_self _ _) with h | h
            · left; simpa using congrArg Fin.val (f.injective h)
            · right; simpa using congrArg Fin.val (f.injective (Finset.mem_singleton.mp h))
          have hv2 : i.val + 1 = j.val ∨ i.val + 1 = j.val + 1 := by
            rcases Finset.mem_insert.mp
              (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h | h
            · left; simpa using congrArg Fin.val (f.injective h)
            · right; simpa using congrArg Fin.val (f.injective (Finset.mem_singleton.mp h))
          exact Fin.ext (by omega)
        omega
      · have hB_empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          have hle := Finset.card_le_card (Finset.mem_filter.mp hi).2
          have hpair : ({f i.castSucc, f i.succ} : Finset V).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          omega
        rw [hB_empty, Finset.card_empty] at hpart; omega

/-- In a finite `r`-uniform hypergraph `H` of order `r + 1` with `H.size ≤ r` satisfying either
`4 ≤ r ∧ 2 ≤ H.size` or `3 ≤ r ∧ 3 ≤ H.size`, every pair of distinct vertices `u, v ∈ V(H)` is
joined by a Berge path of length `H.size` traversing `E(H)`. -/
theorem exists_isPath_length_eq_size_of_order_eq_succ {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (horder : H.order = r + 1) (hsize_le : H.size ≤ r)
    (hcond : (4 ≤ r ∧ 2 ≤ H.size) ∨ (3 ≤ r ∧ 3 ≤ H.size))
    {u v : V} (huV : u ∈ V(H)) (hvV : v ∈ V(H)) (huv : u ≠ v) :
    ∃ w : H.Walk u v, w.IsPath ∧ w.length = H.size ∧ {e : Set V | e ∈ w.edges} = E(H) := by
  classical
  suffices hex : ∃ w : H.Walk u v, w.IsPath ∧ w.length = H.size by
    obtain ⟨w, hw, hlen⟩ := hex
    exact ⟨w, hw, hlen, edges_eq_edgeSet_of_isPath_length_eq_size hV hw hlen⟩
  obtain ⟨_, hXfin, hXcard, -⟩ := missingVerts_finite_and_ncard hV hu horder
  have hVcard : V(H).ncard = r + 1 := by rwa [← order_def]
  by_cases hm2 : H.size = 2
  · have hr4 : 4 ≤ r := by omega
    obtain ⟨x₁, x₂, hx₁, hx₂, hx_ne⟩ := exists_missingVerts_pair hV hu horder hm2
    obtain ⟨z, hzV, hz_not⟩ := exists_mem_sdiff_of_ncard_lt V(H)
      (((Set.finite_singleton v).insert u).insert x₂ |>.insert x₁)
      (by have := ncard_insert_four_le x₁ x₂ u v; omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
    obtain ⟨hzx₁, hzx₂, hzu, hzv⟩ := hz_not
    rw [hm2]
    by_cases huvx : u ≠ x₁ ∧ v ≠ x₂
    · exact exists_two_step_isPath hx₁ hx₂ hx_ne huV hvV hzV huv (Ne.symm hzu) hzv
        huvx.1 hzx₁ hzx₂ huvx.2
    · have huvx' : u ≠ x₂ ∧ v ≠ x₁ :=
        if hux₁ : u = x₁ then ⟨hux₁ ▸ hx_ne, hux₁ ▸ huv.symm⟩
        else have hvx₂ : v = x₂ := Classical.byContradiction fun h ↦ huvx ⟨hux₁, h⟩
          ⟨hvx₂ ▸ huv, hvx₂ ▸ hx_ne.symm⟩
      exact exists_two_step_isPath hx₂ hx₁ hx_ne.symm huV hvV hzV huv (Ne.symm hzu) hzv
        huvx'.1 hzx₂ hzx₁ huvx'.2
  · have hm3 : 3 ≤ H.size := by omega
    set m := H.size
    let R : Set V := V(H) \ {u, v}
    have hRfin : R.Finite := hV.sdiff
    have huv_sub : ({u, v} : Set V) ⊆ V(H) := fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
    have hRcard : hRfin.toFinset.card = r - 1 := by
      rw [← Set.ncard_eq_toFinset_card R hRfin, Set.ncard_sdiff huv_sub, hVcard,
        Set.ncard_pair huv]
      omega
    obtain ⟨S, hSR, hScard⟩ :=
      Finset.exists_subset_card_eq (s := hRfin.toFinset) (n := m - 1) (by omega)
    have hS_mem : ∀ x ∈ S.toList, x ∈ V(H) ∧ x ≠ u ∧ x ≠ v := fun x hx ↦ by
      have hxR : x ∈ R := hRfin.mem_toFinset.mp (hSR (Finset.mem_toList.mp hx))
      exact ⟨hxR.1, fun h ↦ hxR.2 (Or.inl h), fun h ↦ hxR.2 (Or.inr h)⟩
    let L : List V := u :: (S.toList ++ [v])
    have hS_len : S.toList.length = m - 1 := by rw [Finset.length_toList, hScard]
    have hL_len : L.length = m + 1 := by
      change (S.toList ++ [v]).length + 1 = m + 1
      rw [List.length_append, hS_len, List.length_singleton]; omega
    have hL_nodup : L.Nodup := by
      rw [List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨fun huS ↦ (hS_mem u huS).2.1 rfl, huv⟩,
        List.nodup_append.mpr ⟨Finset.nodup_toList S, List.nodup_singleton v,
          fun x hx y hy hxy ↦ (hS_mem x hx).2.2 (hxy.trans (List.mem_singleton.mp hy))⟩⟩
    have hL_mem_V : ∀ y ∈ L, y ∈ V(H) := fun y hy ↦ by
      rw [List.mem_cons, List.mem_append, List.mem_singleton] at hy
      rcases hy with rfl | hS | rfl
      · exact huV
      · exact (hS_mem _ hS).1
      · exact hvV
    have hL_V : ∀ k : Fin (m + 1), L[k.val]'(by omega) ∈ V(H) :=
      fun k ↦ hL_mem_V _ (List.getElem_mem _)
    let f : Fin (m + 1) ↪ V :=
      ⟨fun k ↦ L[k.val]'(by omega),
       fun k₁ k₂ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp h)⟩
    have hf0 : f 0 = u := rfl
    have hflast : f (Fin.last m) = v := by
      have hget : ∀ (ys : List V) (n : ℕ) (hn : n = ys.length + 1),
          (u :: (ys ++ [v]))[n]'(by simp [hn]) = v := fun ys n hn ↦ by subst hn; simp
      exact hget S.toList m (by omega)
    let Xfin : Finset V := hXfin.toFinset
    have hXfin_card : Xfin.card = m := by rw [← Set.ncard_eq_toFinset_card _ hXfin, hXcard]
    let T : ↥Xfin → Finset (Fin m) := fun x ↦
      Finset.univ.filter fun i : Fin m ↦ (x : V) ≠ f i.castSucc ∧ (x : V) ≠ f i.succ
    obtain ⟨τ, hτ_inj, hτ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp
        (hall_condition_complement_path hm3 f Xfin hXfin_card)
    let eτ : ↥Xfin ≃ Fin m := Equiv.ofBijective τ <|
      (Fintype.bijective_iff_injective_and_card τ).mpr
        ⟨hτ_inj, by rw [Fintype.card_coe, hXfin_card, Fintype.card_fin]⟩
    let g : Fin m → Set V := fun i ↦ V(H) \ {(eτ.symm i : V)}
    have hg_step : ∀ i : Fin m, g i ∈ E(H) ∧ f i.castSucc ∈ g i ∧ f i.succ ∈ g i ∧
        f i.castSucc ≠ f i.succ := fun i ↦ by
      have hxX : (eτ.symm i : V) ∈ missingVerts H := hXfin.mem_toFinset.mp (eτ.symm i).2
      have hiT : i ∈ T (eτ.symm i) := by
        have h := hτ_mem (eτ.symm i)
        change eτ (eτ.symm i) ∈ T (eτ.symm i) at h
        rwa [eτ.apply_symm_apply] at h
      obtain ⟨hne1, hne2⟩ := (Finset.mem_filter.mp hiT).2
      have hcs_ne : f i.castSucc ≠ f i.succ := fun hEq ↦ by
        have hv := congrArg Fin.val (f.injective hEq)
        simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
      exact ⟨hxX.2, ⟨hL_V i.castSucc, hne1.symm⟩, ⟨hL_V i.succ, hne2.symm⟩, hcs_ne⟩
    have hg_inj : Function.Injective g := fun i j hij ↦ eτ.symm.injective <| Subtype.ext <|
      sdiff_singleton_injOn (hXfin.mem_toFinset.mp (eτ.symm i).2).1
        (hXfin.mem_toFinset.mp (eτ.symm j).2).1 hij
    let w₀ := walkOfSeq H m f (hL_V 0) g hg_step
    obtain ⟨hw₀_v, hw₀_e, hw₀_l⟩ := walkOfSeq_spec H m f (hL_V 0) g hg_step
    let w : H.Walk u v := walkCopy w₀ hf0 hflast
    refine ⟨w, ?_, by dsimp only [w]; rw [length_walkCopy, hw₀_l]⟩
    dsimp only [w]
    rw [Walk.isPath_iff, vertices_walkCopy, edges_walkCopy, hw₀_v, hw₀_e, List.nodup_ofFn,
      List.nodup_ofFn]
    exact ⟨f.injective, hg_inj⟩

/-- In a finite `r`-uniform hypergraph `H` with `4 ≤ r`, `H.order = r + 1`, and
`2 ≤ H.size < r + 1`, every pair of distinct vertices `u, v ∈ V(H)` is joined by a Berge path of
length `H.size`. -/
theorem exists_isPath_length_eq_size_of_four_le {H : Hypergraph V} {r : ℕ} (hr : 4 ≤ r)
    (hV : V(H).Finite) (hu : H.IsUniform r) (horder : H.order = r + 1) (hsize_ge : 2 ≤ H.size)
    (hsize_lt : H.size < r + 1) {u v : V} (huV : u ∈ V(H)) (hvV : v ∈ V(H)) (huv : u ≠ v) :
    ∃ w : H.Walk u v, w.IsPath ∧ w.length = H.size := by
  obtain ⟨w, hw, hlen, -⟩ := exists_isPath_length_eq_size_of_order_eq_succ hV hu horder
    (Nat.le_of_lt_succ hsize_lt) (Or.inl ⟨hr, hsize_ge⟩) huV hvV huv
  exact ⟨w, hw, hlen⟩

/-- In a finite `r`-uniform hypergraph `H` with `3 ≤ r`, `H.order = r + 1`, and `H.size ≤ r`,
every hyperedge `e ∈ E(H)` has localized Berge-path weight `edgeBergePathWeight H e = H.size`. -/
theorem edgeBergePathWeight_eq_size_of_order_eq_succ {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r)
    (hV : V(H).Finite) (hu : H.IsUniform r) (horder : H.order = r + 1) (hsize_le : H.size ≤ r)
    {e : Set V} (he : e ∈ E(H)) :
    edgeBergePathWeight H e = H.size := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hsize_pos : 1 ≤ H.size := by
    rw [size_def]
    exact Nat.pos_of_ne_zero fun h0 ↦ Set.notMem_empty e ((Set.ncard_eq_zero hE).mp h0 ▸ he)
  refine le_antisymm (edgeBergePathWeight_le_size hV e) ?_
  rcases eq_or_lt_of_le hsize_pos with hsize1 | hsize_gt1
  · rw [← hsize1]
    exact one_le_edgeBergePathWeight hV he (by rw [hu.ncard_eq he]; omega)
  · have hex_path : ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ w.length = H.size := by
      by_cases hr3m2 : r = 3 ∧ H.size = 2
      · obtain ⟨rfl, hm2⟩ := hr3m2
        obtain ⟨x₁, x₂, hx₁, hx₂, hx_ne⟩ := exists_missingVerts_pair hV hu horder hm2
        obtain ⟨z, hzV, hz_not⟩ := exists_mem_sdiff_of_ncard_lt V(H)
          ((Set.finite_singleton x₂).insert x₁)
          (by rw [Set.ncard_pair hx_ne, ← order_def, horder]; omega)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
        obtain ⟨w, hw, hlen⟩ := exists_two_step_isPath hx₁ hx₂ hx_ne hx₂.1 hx₁.1 hzV
          hx_ne.symm (Ne.symm hz_not.2) hz_not.1 hx_ne.symm hz_not.1 hz_not.2 hx_ne
        exact ⟨x₂, x₁, w, hw, hlen.trans hm2.symm⟩
      · obtain ⟨u, huV, v, hvV, huv⟩ := (Set.one_lt_ncard hV).mp
          (by rw [← order_def, horder]; omega)
        obtain ⟨w, hw, hlen, -⟩ := exists_isPath_length_eq_size_of_order_eq_succ hV hu horder
          hsize_le (by omega) huV hvV huv
        exact ⟨u, v, w, hw, hlen⟩
    obtain ⟨u, v, w, hw, hlen⟩ := hex_path
    have he_edges : e ∈ w.edges := by
      change e ∈ {f : Set V | f ∈ w.edges}
      rwa [edges_eq_edgeSet_of_isPath_length_eq_size hV hw hlen]
    exact hlen ▸ Walk.IsPath.length_le_edgeBergePathWeight hw hV he_edges

end OrderEqSuccPaths

/-! ### Repaired starting-vertex Berge path corollary and single-edge counterexample -/

section StartVertexPaths

variable {V : Type*}

/-- Every finite connected `r`-uniform hypergraph with `1 ≤ r` and `r < H.order` has at least two
hyperedges. -/
theorem two_le_size_of_isConnected_of_order_gt {H : Hypergraph V} {r : ℕ} (hr : 1 ≤ r)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hconn : H.IsConnected) (hgt : r < H.order) :
    2 ≤ H.size := by
  by_contra hlt
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  obtain ⟨-, hreach⟩ := isConnected_iff_exists_walk.mp hconn
  rcases eq_or_lt_of_le (Nat.zero_le H.size) with hsize0 | hsize_pos
  · have hempty : E(H) = ∅ := (Set.ncard_eq_zero hE).mp (size_def H ▸ hsize0.symm)
    obtain ⟨u, huV, v, hvV, huv⟩ := (Set.one_lt_ncard hV).mp (by rw [← order_def]; omega)
    obtain ⟨w⟩ := hreach huV hvV
    have h0 : 0 < w.edges.length := by rw [w.length_edges]; exact w.length_pos_of_ne huv
    exact Set.notMem_empty _ (hempty ▸ w.mem_edgeSet_of_mem_edges (List.getElem_mem h0))
  · obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp (by rw [← size_def]; omega : E(H).ncard = 1)
    have he : e ∈ E(H) := he_eq ▸ Set.mem_singleton e
    obtain ⟨u, hue⟩ := (hu.hasNonemptyEdges hr) e he
    obtain ⟨v, hvV, hv_not⟩ := exists_mem_sdiff_of_ncard_lt V(H) (hu.finite_of_mem he)
      (by rw [hu.ncard_eq he, ← order_def]; exact hgt)
    obtain ⟨w⟩ := hreach hvV (H.mem_vertexSet_of_mem_edgeSet he hue)
    cases w with
    | nil => exact hv_not hue
    | cons f hf hvf _ _ _ => exact hv_not (Set.mem_singleton_iff.mp (he_eq ▸ hf) ▸ hvf)

/-- Sharp repaired starting-vertex Berge path corollary: in a finite `r`-uniform hypergraph `H`
with `H.order = r + 1` and `2 ≤ H.size < r`, for every `v ∈ V(H)` there exists a Berge path of
length `H.size` starting at `v`. -/
theorem exists_isPath_start_length_eq_size {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) (horder : H.order = r + 1) (hsize_ge : 2 ≤ H.size)
    (hsize_lt : H.size < r) {v : V} (hvV : v ∈ V(H)) :
    ∃ (u : V) (w : H.Walk v u), w.IsPath ∧ w.length = H.size := by
  classical
  by_cases hr4 : 4 ≤ r
  · obtain ⟨u, huV, huv⟩ := exists_mem_sdiff_of_ncard_lt V(H) (Set.finite_singleton v)
      (by rw [Set.ncard_singleton, ← order_def, horder]; omega)
    obtain ⟨w, hw, hlen⟩ := exists_isPath_length_eq_size_of_four_le hr4 hV hu horder hsize_ge
      (by omega) hvV huV (Ne.symm (Set.mem_singleton_iff.not.mp huv))
    exact ⟨u, w, hw, hlen⟩
  · have hr3 : r = 3 := by omega
    have hm2 : H.size = 2 := by omega
    subst hr3
    obtain ⟨x₁, x₂, hx₁, hx₂, hx_ne⟩ := exists_missingVerts_pair hV hu horder hm2
    obtain ⟨y₁, y₂, hy₁, hy₂, hy_ne, hvy₁⟩ :
        ∃ y₁ y₂, y₁ ∈ missingVerts H ∧ y₂ ∈ missingVerts H ∧ y₁ ≠ y₂ ∧ v ≠ y₁ :=
      if hvx₁ : v = x₁ then ⟨x₂, x₁, hx₂, hx₁, hx_ne.symm, hvx₁ ▸ hx_ne⟩
      else ⟨x₁, x₂, hx₁, hx₂, hx_ne, hvx₁⟩
    obtain ⟨z, hzV, hz_not⟩ := exists_mem_sdiff_of_ncard_lt V(H)
      (((Set.finite_singleton y₂).insert y₁).insert v)
      (by have := ncard_insert_three_le v y₁ y₂; rw [← order_def, horder]; omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
    obtain ⟨w, hw, hlen⟩ := exists_two_step_isPath hy₁ hy₂ hy_ne hvV hy₁.1 hzV
      hvy₁ (Ne.symm hz_not.1) hz_not.2.1 hvy₁ hz_not.2.1 hz_not.2.2 hy_ne
    exact ⟨y₁, w, hw, hlen.trans hm2.symm⟩

/-- Connected form of the starting-vertex Berge path corollary: in a finite connected `r`-uniform
hypergraph `H` with `H.order = r + 1` and `1 ≤ H.size < r`, every `v ∈ V(H)` starts a Berge path
of length `H.size`. -/
theorem exists_isPath_start_length_eq_size_of_isConnected {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hconn : H.IsConnected) (horder : H.order = r + 1)
    (hsize_ge : 1 ≤ H.size) (hsize_lt : H.size < r) {v : V} (hvV : v ∈ V(H)) :
    ∃ (u : V) (w : H.Walk v u), w.IsPath ∧ w.length = H.size := by
  have hr1 : 1 ≤ r := Nat.le_of_lt (lt_of_le_of_lt hsize_ge hsize_lt)
  exact exists_isPath_start_length_eq_size hV hu horder
    (two_le_size_of_isConnected_of_order_gt hr1 hV hu hconn (by omega)) hsize_lt hvV

/-- Counterexample showing that the hypothesis `2 ≤ H.size` (or `H.IsConnected`) in
`exists_isPath_start_length_eq_size` cannot be weakened to `1 ≤ H.size`: on `Fin 4` with `r = 3`,
the `3`-uniform hypergraph with sole hyperedge `{0, 1, 2}` has order `4` and size `1 < 3`, yet has
no Berge path of length `1` starting at the isolated vertex `3`. -/
theorem not_exists_isPath_start_of_size_eq_one_counterexample :
    ∃ H : TauCeti.UniformHypergraph 3 (Fin 4),
      H.toHypergraph.IsUniform 3 ∧
      H.toHypergraph.order = 3 + 1 ∧
      H.toHypergraph.size = 1 ∧
      (3 : Fin 4) ∈ V(H.toHypergraph) ∧
      ¬ ∃ (u : Fin 4) (w : H.toHypergraph.Walk 3 u), w.IsPath ∧ w.length = 1 := by
  let e₀ : Finset (Fin 4) := {0, 1, 2}
  let H : TauCeti.UniformHypergraph 3 (Fin 4) :=
    { edges := {e₀}
      edge_card := fun e he ↦ by rw [Finset.mem_singleton] at he; subst he; decide }
  refine ⟨H, H.isUniform_toHypergraph, ?_, ?_, by simp, ?_⟩
  · rw [order_def, H.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  · rw [H.toHypergraph_size]
    change #({e₀} : Finset (Finset (Fin 4))) = 1; decide
  · rintro ⟨_, w, _, hlen⟩
    cases w with
    | nil => simp at hlen
    | cons e he h3 _ _ _ =>
      rw [H.toHypergraph_edgeSet] at he
      obtain ⟨f, hf, rfl⟩ := he
      rw [show H.edges = {e₀} from rfl, Finset.mem_singleton] at hf
      subst hf
      change (3 : Fin 4) ∈ (e₀ : Set (Fin 4)) at h3
      simp [e₀] at h3

end StartVertexPaths

/-! ### Complete uniform hypergraphs: connectivity, Hamiltonian Berge paths, and edge weights -/

section CompleteUniformPaths

variable {V : Type*}

private lemma add_mod_eq_or_sub {c a b : ℕ} (ha : a < c) (hb : b < c) :
    (a + b < c ∧ (a + b) % c = a + b) ∨ (c ≤ a + b ∧ (a + b) % c = a + b - c) := by
  by_cases hlt : a + b < c
  · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
  · have hge : c ≤ a + b := by omega
    exact Or.inr ⟨hge, by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]⟩

private def cyclicEmb {c r : ℕ} (hc : 0 < c) (hrc : r < c) (m : Fin c) : Fin r ↪ Fin c :=
  ⟨fun t ↦ ⟨(m.val + t.val) % c, Nat.mod_lt _ hc⟩, fun t₁ t₂ hEq ↦ by
    have hv : (m.val + t₁.val) % c = (m.val + t₂.val) % c := congrArg Fin.val hEq
    have h1 := add_mod_eq_or_sub m.isLt (t₁.isLt.trans hrc)
    have h2 := add_mod_eq_or_sub m.isLt (t₂.isLt.trans hrc)
    exact Fin.ext (by omega)⟩

@[simp]
private lemma cyclicEmb_val {c r : ℕ} (hc : 0 < c) (hrc : r < c) (m : Fin c) (t : Fin r) :
    (cyclicEmb hc hrc m t).val = (m.val + t.val) % c := rfl

private def cyclicInterval {c : ℕ} (hc : 0 < c) (r : ℕ) (hrc : r < c) (m : Fin c) :
    Finset (Fin c) :=
  (Finset.univ : Finset (Fin r)).map (cyclicEmb hc hrc m)

private lemma card_cyclicInterval {c : ℕ} (hc : 0 < c) {r : ℕ} (hrc : r < c) (m : Fin c) :
    (cyclicInterval hc r hrc m).card = r := by simp [cyclicInterval]

private lemma self_mem_cyclicInterval {c : ℕ} (hc : 0 < c) {r : ℕ} (hr : 1 ≤ r) (hrc : r < c)
    (m : Fin c) : m ∈ cyclicInterval hc r hrc m :=
  Finset.mem_map.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, Fin.ext (by simp [Nat.mod_eq_of_lt m.isLt])⟩

private lemma succ_mem_cyclicInterval {c : ℕ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) (hrc : r < c)
    (m : Fin c) : ⟨(m.val + 1) % c, Nat.mod_lt _ hc⟩ ∈ cyclicInterval hc r hrc m :=
  Finset.mem_map.mpr ⟨⟨1, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma pred_notMem_cyclicInterval {c : ℕ} (hc : 0 < c) {r : ℕ} (hrc : r < c)
    (m : Fin c) : ⟨(m.val + (c - 1)) % c, Nat.mod_lt _ hc⟩ ∉ cyclicInterval hc r hrc m := by
  rw [cyclicInterval, Finset.mem_map]
  rintro ⟨t, -, hEq⟩
  have hv : (m.val + t.val) % c = (m.val + (c - 1)) % c := congrArg Fin.val hEq
  have h1 := add_mod_eq_or_sub m.isLt (t.isLt.trans hrc)
  have h2 := add_mod_eq_or_sub m.isLt (by omega : c - 1 < c)
  omega

private lemma cyclicInterval_injective {c : ℕ} (hc : 0 < c) {r : ℕ} (hr : 1 ≤ r) (hrc : r < c) :
    Function.Injective (cyclicInterval hc r hrc) := by
  intro m₁ m₂ hEq
  obtain ⟨t, -, ht⟩ := Finset.mem_map.mp (hEq ▸ self_mem_cyclicInterval hc hr hrc m₁)
  rcases eq_or_lt_of_le (Nat.zero_le t.val) with ht0 | ht_pos
  · exact ht.symm.trans (Fin.ext (by simp [← ht0, Nat.mod_eq_of_lt m₂.isLt]))
  · exfalso
    let s : Fin r := ⟨t.val - 1, by omega⟩
    have hs_mem : cyclicEmb hc hrc m₂ s ∈ cyclicInterval hc r hrc m₂ :=
      Finset.mem_map_of_mem _ (Finset.mem_univ s)
    have hs_eq_pred : cyclicEmb hc hrc m₂ s = ⟨(m₁.val + (c - 1)) % c, Nat.mod_lt _ hc⟩ := by
      apply Fin.ext; simp only [cyclicEmb_val]
      have hm₁_val : (m₂.val + t.val) % c = m₁.val := congrArg Fin.val ht
      have h1 := add_mod_eq_or_sub m₂.isLt (by omega : t.val - 1 < c)
      have h2 := add_mod_eq_or_sub m₂.isLt (t.isLt.trans hrc)
      have h3 := add_mod_eq_or_sub m₁.isLt (by omega : c - 1 < c)
      change (m₂.val + (t.val - 1)) % c = (m₁.val + (c - 1)) % c; omega
    rw [hs_eq_pred, ← hEq] at hs_mem
    exact pred_notMem_cyclicInterval hc hrc m₁ hs_mem

private lemma vertReachable_of_mem_walk_vertices {H : Hypergraph V} :
    ∀ {u v x : V} (w : H.Walk u v), x ∈ w.vertices → H.VertReachable u x
  | _, _, _, Walk.nil hu, hx => by
    rcases List.mem_singleton.mp hx with rfl; exact VertReachable.refl hu
  | _, _, _, Walk.cons _ he hu hv _ p, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact VertReachable.refl (H.mem_vertexSet_of_mem_edgeSet he hu)
    · exact (VertReachable.of_mem_edgeSet he hu hv).trans (vertReachable_of_mem_walk_vertices p hx)

private lemma exists_spanning_cycle_and_path_of_isCompleteUniform {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hV : V(H).Finite) (hc : IsCompleteUniform H r) (hlt : r < H.order)
    {u : V} (huV : u ∈ V(H)) :
    (∃ c : H.Walk u u, c.IsCycle ∧ c.length = H.order) ∧
    ∃ (v : V) (p : H.Walk u v),
      p.IsPath ∧ p.length = H.order - 1 ∧ {x : V | x ∈ p.vertices} = V(H) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, H.order = n + 1 := ⟨H.order - 1, by omega⟩
  have hc_pos : 0 < n + 1 := Nat.succ_pos n
  have hrc : r < n + 1 := by omega
  let _ : Fintype V(H) := hV.fintype
  have hcardV : Fintype.card V(H) = n + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← order_def, hn]
  let ψ : Fin (n + 1) ≃ V(H) := (Fintype.equivFinOfCardEq hcardV).symm
  let φ : Fin (n + 1) ≃ V(H) := (Equiv.swap (0 : Fin (n + 1)) (ψ.symm ⟨u, huV⟩)).trans ψ
  have hφ0 : (φ 0 : V) = u := by simp [φ]
  let embV : Fin (n + 1) ↪ V := φ.toEmbedding.trans (Function.Embedding.subtype _)
  let E : Fin (n + 1) → Finset V := fun m ↦ (cyclicInterval hc_pos r hrc m).map embV
  let g : Fin (n + 1) → Set V := fun m ↦ (E m : Set V)
  have hg_mem : ∀ m : Fin (n + 1), g m ∈ E(H) := fun m ↦
    (isCompleteUniform_iff.mp hc).2 (g m)
      (fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩; exact (φ k).2)
      (E m).finite_toSet (by rw [Set.ncard_coe_finset, Finset.card_map, card_cyclicInterval])
  have hg_inj : Function.Injective g := fun m₁ m₂ hEq ↦
    cyclicInterval_injective hc_pos (by omega) hrc <| Finset.ext fun k ↦ by
      simpa [E] using Finset.ext_iff.mp (Finset.coe_injective hEq) (embV k)
  let f : Fin (n + 2) → V := fun i ↦ embV ⟨i.val % (n + 1), Nat.mod_lt _ hc_pos⟩
  have hf0 : f 0 = u := by change embV ⟨0 % (n + 1), _⟩ = u; simpa [Nat.zero_mod, embV] using hφ0
  have hflast : f (Fin.last (n + 1)) = u := by
    change embV ⟨(n + 1) % (n + 1), _⟩ = u; simpa [Nat.mod_self, embV] using hφ0
  have hg_step : ∀ m : Fin (n + 1), g m ∈ E(H) ∧ f m.castSucc ∈ g m ∧ f m.succ ∈ g m ∧
      f m.castSucc ≠ f m.succ := fun m ↦ by
    have hcs_idx : (⟨m.castSucc.val % (n + 1), Nat.mod_lt _ hc_pos⟩ : Fin (n + 1)) = m :=
      Fin.ext (by simp [Nat.mod_eq_of_lt m.isLt])
    have hcs : f m.castSucc ∈ g m := by
      change embV ⟨m.castSucc.val % (n + 1), _⟩ ∈ (E m : Set V)
      rw [hcs_idx, Finset.mem_coe, Finset.mem_map' embV]
      exact self_mem_cyclicInterval hc_pos (by omega) hrc m
    have hsu : f m.succ ∈ g m := by
      change embV ⟨(m.val + 1) % (n + 1), _⟩ ∈ (E m : Set V)
      rw [Finset.mem_coe, Finset.mem_map' embV]
      exact succ_mem_cyclicInterval hc_pos hr hrc m
    have hne : f m.castSucc ≠ f m.succ := by
      change embV ⟨m.castSucc.val % (n + 1), _⟩ ≠ embV ⟨(m.val + 1) % (n + 1), _⟩
      rw [hcs_idx]; intro hEq
      have hv : m.val = (m.val + 1) % (n + 1) := congrArg Fin.val (embV.injective hEq)
      have hmod := add_mod_eq_or_sub m.isLt (by omega : 1 < n + 1); omega
    exact ⟨hg_mem m, hcs, hsu, hne⟩
  let w₀ := walkOfSeq H (n + 1) f (hf0 ▸ huV) g hg_step
  obtain ⟨hw₀_v, hw₀_e, hw₀_l⟩ := walkOfSeq_spec H (n + 1) f (hf0 ▸ huV) g hg_step
  let cyc : H.Walk u u := walkCopy w₀ hf0 hflast
  have hcyc_tail : cyc.vertices.tail =
      List.ofFn (fun m : Fin (n + 1) ↦ embV ⟨(m.val + 1) % (n + 1), Nat.mod_lt _ hc_pos⟩) := by
    rw [vertices_walkCopy, hw₀_v, List.ofFn_succ, List.tail_cons]; rfl
  have hsucc_inj : Function.Injective
      (fun m : Fin (n + 1) ↦ embV ⟨(m.val + 1) % (n + 1), Nat.mod_lt _ hc_pos⟩) := by
    intro m₁ m₂ hEq
    have hv : (m₁.val + 1) % (n + 1) = (m₂.val + 1) % (n + 1) :=
      congrArg Fin.val (embV.injective hEq)
    have h1 := add_mod_eq_or_sub m₁.isLt (by omega : 1 < n + 1)
    have h2 := add_mod_eq_or_sub m₂.isLt (by omega : 1 < n + 1)
    exact Fin.ext (by omega)
  have hcyc : cyc.IsCycle := by
    rw [Walk.isCycle_iff, length_walkCopy, hw₀_l, hcyc_tail, edges_walkCopy, hw₀_e,
      List.nodup_ofFn, List.nodup_ofFn]
    exact ⟨by omega, hsucc_inj, hg_inj⟩
  let p := cyc.take n (by rw [length_walkCopy, hw₀_l]; omega)
  have hp_v : p.vertices = List.ofFn embV := by
    rw [Walk.vertices_take, vertices_walkCopy, hw₀_v]
    refine List.ext_getElem (by rw [List.length_take, List.length_ofFn, List.length_ofFn]; omega)
      fun m _ hm₂ ↦ ?_
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    exact congrArg embV (Fin.ext (Nat.mod_eq_of_lt (by rw [List.length_ofFn] at hm₂; exact hm₂)))
  have hp : p.IsPath := by
    rw [Walk.isPath_iff, hp_v, Walk.edges_take, edges_walkCopy, hw₀_e, List.nodup_ofFn]
    exact ⟨embV.injective, (List.nodup_ofFn.mpr hg_inj).take⟩
  have hp_set : {x : V | x ∈ p.vertices} = V(H) := by
    ext x; rw [Set.mem_ofPred_eq, hp_v, List.mem_ofFn]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (φ m).2, fun hxV ↦ ⟨φ.symm ⟨x, hxV⟩, by simp [embV]⟩⟩
  refine ⟨⟨cyc, hcyc, by rw [length_walkCopy, hw₀_l, hn]⟩,
    cyc.getVert n, p, hp, by rw [Walk.length_take, hn]; omega, hp_set⟩

/-- A finite complete `r`-uniform hypergraph `H` (`2 ≤ r`) of order `r` has size `1`, is
connected, and satisfies `edgeBergePathWeight H e = 1` for every `e ∈ E(H)`. -/
theorem isCompleteUniform_order_eq {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) (hV : V(H).Finite)
    (hc : IsCompleteUniform H r) (horder : H.order = r) :
    H.size = 1 ∧ H.IsConnected ∧ ∀ e ∈ E(H), edgeBergePathWeight H e = 1 := by
  have hu : H.IsUniform r := hc.isUniform
  have hsize : H.size = 1 := by
    rw [(isCompleteUniform_iff_size_eq_choose hV hu).mp hc, horder, Nat.choose_self]
  have hVE : V(H) ∈ E(H) :=
    (isCompleteUniform_iff.mp hc).2 V(H) Set.Subset.rfl hV (order_def H ▸ horder)
  have hconn : H.IsConnected := by
    rw [isConnected_def]
    refine ⟨Set.nonempty_of_ncard_ne_zero (by rw [← order_def, horder]; omega),
      fun u huV v hvV ↦ VertReachable.of_mem_edgeSet hVE huV hvV⟩
  refine ⟨hsize, hconn, fun e he ↦ le_antisymm
    ((edgeBergePathWeight_le_size hV e).trans hsize.le)
    (one_le_edgeBergePathWeight hV he (by rw [hu.ncard_eq he]; exact hr))⟩

/-- A finite complete `r`-uniform hypergraph `H` (`2 ≤ r`) with `r < H.order` is connected, admits
a Hamiltonian Berge path of length `H.order - 1` starting from every vertex in `V(H)`, has
`maxBergePathLength H = H.order - 1`, and satisfies `edgeBergePathWeight H e = H.order - 1` for
every `e ∈ E(H)`. -/
theorem isCompleteUniform_of_lt_order {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) (hV : V(H).Finite)
    (hc : IsCompleteUniform H r) (hlt : r < H.order) :
    H.IsConnected ∧
      (∀ u ∈ V(H), ∃ (v : V) (w : H.Walk u v),
        w.IsPath ∧ w.length = H.order - 1 ∧ {x : V | x ∈ w.vertices} = V(H)) ∧
      maxBergePathLength H = H.order - 1 ∧
      ∀ e ∈ E(H), edgeBergePathWeight H e = H.order - 1 := by
  obtain ⟨u₀, hu₀⟩ : V(H).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [← order_def]; omega)
  obtain ⟨⟨cyc₀, hcyc₀, hcyc₀_len⟩, _, p₀, hp₀, hp₀_len, hp₀_set⟩ :=
    exists_spanning_cycle_and_path_of_isCompleteUniform hr hV hc hlt hu₀
  have hmem_p₀ : ∀ {z : V}, z ∈ V(H) → z ∈ p₀.vertices := fun hz ↦ by
    change _ ∈ {z : V | z ∈ p₀.vertices}; rwa [hp₀_set]
  have hconn : H.IsConnected := (isConnected_def H).mpr ⟨⟨u₀, hu₀⟩, fun _ hx _ hy ↦
    (vertReachable_of_mem_walk_vertices p₀ (hmem_p₀ hx)).symm.trans
      (vertReachable_of_mem_walk_vertices p₀ (hmem_p₀ hy))⟩
  have hmax : maxBergePathLength H = H.order - 1 := by
    refine le_antisymm ?_ (hp₀_len ▸ Walk.IsPath.length_le_maxBergePathLength hp₀ hV)
    rw [maxBergePathLength_def]
    refine csSup_le ⟨0, u₀, u₀, Walk.nil hu₀, Walk.isPath_nil hu₀, rfl⟩ ?_
    rintro _ ⟨_, _, w, hw, rfl⟩
    have := hw.length_add_one_le_order hV; omega
  exact ⟨hconn,
    fun u huV ↦ (exists_spanning_cycle_and_path_of_isCompleteUniform hr hV hc hlt huV).2,
    hmax, edgeBergePathWeight_eq_of_bergeCycle_succ hV hconn
      (fun e he ↦ by rw [hc.isUniform.ncard_eq he]; exact hr) hmax hcyc₀
      (by rw [hcyc₀_len]; omega)⟩

end CompleteUniformPaths

end Papers.arxiv_2404_00873
