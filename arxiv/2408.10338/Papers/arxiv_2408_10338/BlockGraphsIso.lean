module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.BlockGraphsLogSpace

import Mathlib.Tactic.Linarith

/-!
# Correctness of the LogSpace Labelled Block-Cut Tree (Lemma 7, §4.1)

This module proves exact correctness of the deterministic logarithmic-space block-cut tree
construction `blockCutTreeGraph` from `BlockGraphsLogSpace`:

* `blockCutTreeGraph_iso`: for every finite block graph `G`, `blockCutTreeGraph G` is
  label-preserving isomorphic to `G.induced.blockCutGraph` with `blockCutLabel`.
* `blockCutTreeGraph_isTree`: `(blockCutTreeGraph G).1.induced.IsTree`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity
open SimpleGraph Set

/-! ### Part 1: Aligned `filterMap` Color Recovery and Local Predicate Specs -/

private theorem filterMap_aligned_getD {α : Type*} [DecidableEq α] (l : List ℕ) (hnd : l.Nodup)
    (f : ℕ → Option α) (g : ℕ → Option ℕ)
    (hdom : ∀ k ∈ l, (f k).isSome = (g k).isSome)
    (hinj : ∀ k₁ ∈ l, ∀ k₂ ∈ l, ∀ a, f k₁ = some a → f k₂ = some a → k₁ = k₂)
    {k : ℕ} (hk : k ∈ l) {a : α} {c : ℕ} (hf : f k = some a) (hg : g k = some c) :
    (l.filterMap g).getD ((l.filterMap f).idxOf a) 0 = c := by
  induction l with
  | nil => simp at hk
  | cons x xs ih =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hdom_xs : ∀ j ∈ xs, (f j).isSome = (g j).isSome := fun j hj =>
      hdom j (List.mem_cons_of_mem _ hj)
    have hinj_xs : ∀ k₁ ∈ xs, ∀ k₂ ∈ xs, ∀ b, f k₁ = some b → f k₂ = some b → k₁ = k₂ :=
      fun k₁ h1 k₂ h2 b hb1 hb2 =>
        hinj k₁ (List.mem_cons_of_mem _ h1) k₂ (List.mem_cons_of_mem _ h2) b hb1 hb2
    rcases List.mem_cons.mp hk with rfl | hk_xs
    · simp [hf, hg]
    · cases hfx : f x with
      | none =>
        have hgx : g x = none := by
          have := hdom x List.mem_cons_self; rw [hfx] at this
          cases h : g x <;> simp_all
        simp only [List.filterMap_cons_none hfx, List.filterMap_cons_none hgx]
        exact ih hnd_xs hdom_xs hinj_xs hk_xs
      | some ax =>
        cases hgx : g x with
        | none =>
          have := hdom x List.mem_cons_self; rw [hfx, hgx] at this; simp at this
        | some cx =>
          simp only [List.filterMap_cons_some hfx, List.filterMap_cons_some hgx]
          by_cases hax : ax = a
          · subst hax
            have hxk : x = k := hinj x List.mem_cons_self k (List.mem_cons_of_mem _ hk_xs) ax
              hfx hf
            exact absurd (hxk ▸ hk_xs) hx_not
          · rw [List.idxOf_cons_ne _ hax, List.getD_cons_succ]
            exact ih hnd_xs hdom_xs hinj_xs hk_xs

theorem graphIsFirstVert_lt {G : Graph} {i : ℕ} (h : graphIsFirstVert G i = true) :
    i < G.vertices.length :=
  ((graphIsFirstVert_eq_true_iff G i).mp h).1

theorem isCutVertIdx_iff_not_clique (G : Graph) (c : ℕ) :
    isCutVertIdx G c = true ↔
      ∃ hc : graphIsFirstVert G c = true,
        ¬G.induced.IsClique (G.induced.neighborSet (vertOfFirstIdx G hc)) := by
  rw [isCutVertIdx_eq]
  set L := G.vertices.length
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨hc, idx, hidx, ⟨⟨⟨⟨⟨hu, hv⟩, hlt⟩, hcu⟩, hcv⟩, hnadj⟩⟩
    refine ⟨hc, fun hcl => ?_⟩
    have hadj_u : G.induced.Adj (vertOfFirstIdx G hc) (vertOfFirstIdx G hu) :=
      (graphAdjIdx_iff_induced G hc hu).mp hcu
    have hadj_v : G.induced.Adj (vertOfFirstIdx G hc) (vertOfFirstIdx G hv) :=
      (graphAdjIdx_iff_induced G hc hv).mp hcv
    have hne : vertOfFirstIdx G hu ≠ vertOfFirstIdx G hv := fun heq => by
      have := congrArg (firstVertOf G) heq
      rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at this
      omega
    have huv := hcl hadj_u hadj_v hne
    have htrue : graphAdjIdx G (idx / L) (idx % L) = true :=
      (graphAdjIdx_iff_induced G hu hv).mpr huv
    simp [htrue] at hnadj
  · rintro ⟨hc, hnotcl⟩
    refine ⟨hc, ?_⟩
    unfold SimpleGraph.IsClique Set.Pairwise at hnotcl
    push Not at hnotcl
    obtain ⟨a, ha, b, hb, hab, hnadj⟩ := hnotcl
    have hne_idx : firstVertOf G a ≠ firstVertOf G b := (firstVertOf_injective G).ne hab
    have hpair : ∃ u v : {x // x ∈ G.vertices},
        G.induced.Adj (vertOfFirstIdx G hc) u ∧ G.induced.Adj (vertOfFirstIdx G hc) v ∧
          firstVertOf G u < firstVertOf G v ∧ ¬G.induced.Adj u v := by
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact ⟨a, b, ha, hb, hlt, hnadj⟩
      · exact ⟨b, a, hb, ha, hgt, fun h => hnadj h.symm⟩
    obtain ⟨u, v, hcu, hcv, hlt, huv⟩ := hpair
    have hu_lt : firstVertOf G u < L := firstVertOf_lt G u
    have hv_lt : firstVertOf G v < L := firstVertOf_lt G v
    have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hu_lt
    let idx := firstVertOf G u * L + firstVertOf G v
    have hdiv : idx / L = firstVertOf G u := by
      dsimp only [idx]; rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hv_lt,
        Nat.add_zero]
    have hmod : idx % L = firstVertOf G v := by
      dsimp only [idx]; rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
    have hidx_lt : idx < L * L := by
      have : (firstVertOf G u + 1) * L ≤ L * L := Nat.mul_le_mul_right L hu_lt
      dsimp only [idx]; nlinarith
    have hcu' : graphAdjIdx G c (firstVertOf G u) = true := by
      rw [← firstVertOf_vertOfFirstIdx G hc]
      exact (graphAdjIdx_firstVertOf G (vertOfFirstIdx G hc) u).mpr hcu
    have hcv' : graphAdjIdx G c (firstVertOf G v) = true := by
      rw [← firstVertOf_vertOfFirstIdx G hc]
      exact (graphAdjIdx_firstVertOf G (vertOfFirstIdx G hc) v).mpr hcv
    have huv' : graphAdjIdx G (firstVertOf G u) (firstVertOf G v) = false := by
      cases h : graphAdjIdx G (firstVertOf G u) (firstVertOf G v)
      · rfl
      · exact absurd ((graphAdjIdx_firstVertOf G u v).mp h) huv
    exact ⟨idx, hidx_lt, ⟨⟨⟨⟨⟨by rw [hdiv]; exact graphIsFirstVert_firstVertOf G u,
      by rw [hmod]; exact graphIsFirstVert_firstVertOf G v⟩, by rwa [hdiv, hmod]⟩,
      by rwa [hdiv]⟩, by rwa [hmod]⟩, by rwa [hdiv, hmod]⟩⟩

/-- Closed common neighborhood of two vertices `u, v` in `G.induced`. -/
@[expose]
def edgeCliqueSet {G : Graph} (u v : {x // x ∈ G.vertices}) :
    Set {x // x ∈ G.vertices} :=
  {w | w = u ∨ w = v ∨ (G.induced.Adj u w ∧ G.induced.Adj v w)}

/-- Membership characterization of `edgeCliqueSet u v`. -/
theorem mem_edgeCliqueSet_iff {G : Graph} {u v w : {x // x ∈ G.vertices}} :
    w ∈ edgeCliqueSet u v ↔ w = u ∨ w = v ∨ (G.induced.Adj u w ∧ G.induced.Adj v w) := by
  rfl

theorem inEdgeBlockIdx_iff {G : Graph} {u v : {x // x ∈ G.vertices}} (x : ℕ) :
    inEdgeBlockIdx G (firstVertOf G u) (firstVertOf G v) x = true ↔
      ∃ hx : graphIsFirstVert G x = true, vertOfFirstIdx G hx ∈ edgeCliqueSet u v := by
  rw [inEdgeBlockIdx_eq]; unfold edgeCliqueSet
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, (hxu | hxv) | ⟨hux, hvx⟩⟩
    · refine ⟨hx, Or.inl (firstVertOf_injective G (by rw [firstVertOf_vertOfFirstIdx, hxu]))⟩
    · refine ⟨hx, Or.inr (Or.inl
        (firstVertOf_injective G (by rw [firstVertOf_vertOfFirstIdx, hxv])))⟩
    · have hu := graphIsFirstVert_firstVertOf G u
      have hv := graphIsFirstVert_firstVertOf G v
      have h1 := (graphAdjIdx_iff_induced G hu hx).mp hux
      have h2 := (graphAdjIdx_iff_induced G hv hx).mp hvx
      rw [vertOfFirstIdx_firstVertOf] at h1 h2
      exact ⟨hx, Or.inr (Or.inr ⟨h1, h2⟩)⟩
  · rintro ⟨hx, hmem⟩
    refine ⟨hx, ?_⟩
    rcases hmem with rfl | rfl | ⟨hux, hvx⟩
    · exact Or.inl (Or.inl (firstVertOf_vertOfFirstIdx G hx).symm)
    · exact Or.inl (Or.inr (firstVertOf_vertOfFirstIdx G hx).symm)
    · right
      have hu := graphIsFirstVert_firstVertOf G u
      have hv := graphIsFirstVert_firstVertOf G v
      exact ⟨(graphAdjIdx_iff_induced G hu hx).mpr (by rwa [vertOfFirstIdx_firstVertOf]),
        (graphAdjIdx_iff_induced G hv hx).mpr (by rwa [vertOfFirstIdx_firstVertOf])⟩

private theorem edgeBlockSize_eq_ncard {G : Graph} (u v : {x // x ∈ G.vertices}) :
    edgeBlockSize G (firstVertOf G u) (firstVertOf G v) = (edgeCliqueSet u v).ncard := by
  classical
  rw [edgeBlockSize_eq]
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range G.vertices.length).filter
      (inEdgeBlockIdx G (firstVertOf G u) (firstVertOf G v))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd, Set.ncard_eq_toFinset_card' (edgeCliqueSet u v)]
  refine Finset.card_bij
    (fun x hx =>
      let h := (inEdgeBlockIdx_iff x).mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
      vertOfFirstIdx G h.choose)
    (fun x hx => Set.mem_toFinset.mpr
      ((inEdgeBlockIdx_iff x).mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).2).choose_spec)
    (fun x₁ h₁ x₂ h₂ heq => by
      have p₁ := (inEdgeBlockIdx_iff x₁).mp (List.mem_filter.mp (List.mem_toFinset.mp h₁)).2
      have p₂ := (inEdgeBlockIdx_iff x₂).mp (List.mem_filter.mp (List.mem_toFinset.mp h₂)).2
      have := congrArg (firstVertOf G) heq
      rwa [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at this)
    (fun w hw => by
      have hmem : firstVertOf G w ∈ ((List.range G.vertices.length).filter
          (inEdgeBlockIdx G (firstVertOf G u) (firstVertOf G v))).toFinset := by
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        refine ⟨firstVertOf_lt G w, (inEdgeBlockIdx_iff (firstVertOf G w)).mpr ?_⟩
        exact ⟨graphIsFirstVert_firstVertOf G w, by
          rw [vertOfFirstIdx_firstVertOf]; exact Set.mem_toFinset.mp hw⟩
      exact ⟨firstVertOf G w, hmem, vertOfFirstIdx_firstVertOf G w⟩)

theorem isCanonBlockRep_iff (G : Graph) (u v : ℕ) :
    isCanonBlockRep G u v = true ↔
      ∃ (hu : graphIsFirstVert G u = true) (hv : graphIsFirstVert G v = true),
        u < v ∧ G.induced.Adj (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) ∧
        ∀ w ∈ edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv),
          firstVertOf G w ≠ u → v ≤ firstVertOf G w := by
  rw [isCanonBlockRep_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
    List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨hu, hv⟩, hlt⟩, hadj⟩, hmin⟩
    have hadj' : G.induced.Adj (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) :=
      (graphAdjIdx_iff_induced G hu hv).mp hadj
    refine ⟨hu, hv, hlt, hadj', fun w hw hwu => ?_⟩
    by_contra hlt'
    have hltw : firstVertOf G w < v := by omega
    have hin : inEdgeBlockIdx G u v (firstVertOf G w) = true := by
      rw [← firstVertOf_vertOfFirstIdx G hu, ← firstVertOf_vertOfFirstIdx G hv,
        inEdgeBlockIdx_iff]
      exact ⟨graphIsFirstVert_firstVertOf G w, by rwa [vertOfFirstIdx_firstVertOf]⟩
    exact hmin (firstVertOf G w) (firstVertOf_lt G w) ⟨⟨hin, hwu⟩, hltw⟩
  · rintro ⟨hu, hv, hlt, hadj, hmin⟩
    refine ⟨⟨⟨⟨hu, hv⟩, hlt⟩, (graphAdjIdx_iff_induced G hu hv).mpr hadj⟩, fun x hx hbad => ?_⟩
    obtain ⟨⟨hin, hne⟩, hxlt⟩ := hbad
    rw [← firstVertOf_vertOfFirstIdx G hu, ← firstVertOf_vertOfFirstIdx G hv,
      inEdgeBlockIdx_iff] at hin
    obtain ⟨hxf, hw⟩ := hin
    have hge := hmin (vertOfFirstIdx G hxf) hw (by rwa [firstVertOf_vertOfFirstIdx])
    rw [firstVertOf_vertOfFirstIdx] at hge
    omega

theorem existsUnique_two_smallest_indices {G : Graph} (S : Set {x // x ∈ G.vertices})
    (hcard : 2 ≤ S.ncard) :
    ∃! p : ℕ × ℕ,
      ∃ (hu : graphIsFirstVert G p.1 = true) (hv : graphIsFirstVert G p.2 = true),
        p.1 < p.2 ∧ vertOfFirstIdx G hu ∈ S ∧ vertOfFirstIdx G hv ∈ S ∧
        ∀ w ∈ S, firstVertOf G w = p.1 ∨ p.2 ≤ firstVertOf G w := by
  classical
  let A : Finset ℕ := S.toFinset.image (firstVertOf G)
  have hAcard : 2 ≤ A.card := by
    rw [Finset.card_image_of_injective _ (firstVertOf_injective G),
      ← Set.ncard_eq_toFinset_card' S]
    exact hcard
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let u := A.min' hAne
  have hu_mem : u ∈ A := Finset.min'_mem A hAne
  have hA'ne : (A.erase u).Nonempty := by
    have : 1 ≤ (A.erase u).card := by rw [Finset.card_erase_of_mem hu_mem]; omega
    exact Finset.card_pos.mp this
  let v := (A.erase u).min' hA'ne
  have hv_mem' : v ∈ A.erase u := Finset.min'_mem _ hA'ne
  have hv_mem : v ∈ A := Finset.mem_of_mem_erase hv_mem'
  have hvu_ne : v ≠ u := Finset.ne_of_mem_erase hv_mem'
  have huv_le : u ≤ v := Finset.min'_le A v hv_mem
  have huv_lt : u < v := lt_of_le_of_ne huv_le hvu_ne.symm
  obtain ⟨wu, hwuS, hwu_eq⟩ := Finset.mem_image.mp hu_mem
  obtain ⟨wv, hwvS, hwv_eq⟩ := Finset.mem_image.mp hv_mem
  have hu_first : graphIsFirstVert G u = true := hwu_eq ▸ graphIsFirstVert_firstVertOf G wu
  have hv_first : graphIsFirstVert G v = true := hwv_eq ▸ graphIsFirstVert_firstVertOf G wv
  have hvu_eq : vertOfFirstIdx G hu_first = wu := by
    apply firstVertOf_injective G; rw [firstVertOf_vertOfFirstIdx, hwu_eq]
  have hvv_eq : vertOfFirstIdx G hv_first = wv := by
    apply firstVertOf_injective G; rw [firstVertOf_vertOfFirstIdx, hwv_eq]
  refine ⟨(u, v), ⟨hu_first, hv_first, huv_lt, hvu_eq ▸ Set.mem_toFinset.mp hwuS,
    hvv_eq ▸ Set.mem_toFinset.mp hwvS, fun w hw => ?_⟩, ?_⟩
  · have hwA : firstVertOf G w ∈ A := Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hw)
    by_cases heq : firstVertOf G w = u
    · exact Or.inl heq
    · exact Or.inr (Finset.min'_le (A.erase u) _ (Finset.mem_erase.mpr ⟨heq, hwA⟩))
  · rintro ⟨u', v'⟩ ⟨hu', hv', hlt', hu'S, hv'S, hmin'⟩
    have hu'A : u' ∈ A := by
      change (u', v').1 ∈ A
      rw [← firstVertOf_vertOfFirstIdx G hu']
      exact Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hu'S)
    have hv'A : v' ∈ A := by
      change (u', v').2 ∈ A
      rw [← firstVertOf_vertOfFirstIdx G hv']
      exact Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hv'S)
    have hu_le_u' : u ≤ u' := Finset.min'_le A u' hu'A
    have hu'_le_u : u' ≤ u := by
      rcases hmin' wu (Set.mem_toFinset.mp hwuS) with heq | hge
      · omega
      · omega
    have hu_eq : u' = u := by omega
    subst hu_eq
    have hv_le_v' : v ≤ v' :=
      Finset.min'_le (A.erase u) v' (Finset.mem_erase.mpr ⟨by omega, hv'A⟩)
    have hv'_le_v : v' ≤ v := by
      rcases hmin' wv (Set.mem_toFinset.mp hwvS) with heq | hge
      · rw [hwv_eq] at heq; exact absurd heq hvu_ne
      · rwa [hwv_eq] at hge
    exact Prod.ext rfl (by omega)

/-! ### Part 2: Exact Isomorphism of `blockCutTreeGraph G` with `G.induced.blockCutGraph` -/

private theorem blockCutVertAt_inj (G : Graph) :
    ∀ k₁ ∈ List.range (G.vertices.length + G.vertices.length * G.vertices.length),
      ∀ k₂ ∈ List.range (G.vertices.length + G.vertices.length * G.vertices.length),
        ∀ a, blockCutVertAt G k₁ = some a → blockCutVertAt G k₂ = some a → k₁ = k₂ := by
  intro k₁ _ k₂ _ a h1 h2
  rw [blockCutVertAt_eq] at h1 h2
  dsimp only at h1 h2
  by_cases hk1 : k₁ < G.vertices.length <;> by_cases hk2 : k₂ < G.vertices.length
  · simp only [hk1, hk2, ↓reduceIte] at h1 h2
    split_ifs at h1 h2
    injection h1 with e1; injection h2 with e2; omega
  · simp only [hk1, hk2, ↓reduceIte] at h1 h2
    split_ifs at h1 h2
    injection h1 with e1; injection h2 with e2; omega
  · simp only [hk1, hk2, ↓reduceIte] at h1 h2
    split_ifs at h1 h2
    injection h1 with e1; injection h2 with e2; omega
  · simp only [hk1, hk2, ↓reduceIte] at h1 h2
    split_ifs at h1 h2
    injection h1 with e1; injection h2 with e2; omega

private theorem blockCutVertAt_isSome_eq_colorAt (G : Graph) (k : ℕ) :
    (blockCutVertAt G k).isSome = (blockCutColorAt G k).isSome := by
  rw [blockCutVertAt_eq, blockCutColorAt_eq]
  by_cases hk : k < G.vertices.length
  · simp only [hk, ↓reduceIte]; cases isCutVertIdx G k <;> rfl
  · simp only [hk, ↓reduceIte]
    cases isCanonBlockRep G ((k - G.vertices.length) / G.vertices.length)
      ((k - G.vertices.length) % G.vertices.length) <;> rfl

/-- **Lemma 7 (`lem:labBlock`, correctness, `main.tex:500-513`)**: for every finite block graph `G`,
`blockCutTreeGraph G` is label-preserving isomorphic to `G.induced.blockCutGraph` with
`blockCutLabel`. -/
theorem blockCutTreeGraph_iso {G : Graph} (hB : IsBlockGraph G.induced) :
    ∃ ψ : (blockCutTreeGraph G).1.induced ≃g G.induced.blockCutGraph,
      ∀ x, blockCutLabel G.induced (ψ x) =
        colorOf (blockCutTreeGraph G).1 (blockCutTreeGraph G).2 x.1 := by
  classical
  have hV := numFirstVerts_eq_card G
  have hneV : Nonempty {x // x ∈ G.vertices} := hB.1.nonempty
  have hposV : 1 ≤ numFirstVerts G := by
    have : 0 < Nat.card {x // x ∈ G.vertices} := Nat.card_pos_iff.mpr ⟨hneV, inferInstance⟩
    omega
  by_cases hn1 : numFirstVerts G = 1
  · have hcard1 : Nat.card {x // x ∈ G.vertices} = 1 := by omega
    have hbc : blockCutTreeGraph G = (⟨[0], []⟩, [1]) := by
      rw [blockCutTreeGraph_eq]; simp [hn1]
    rw [hbc]
    have hsubV : Subsingleton {x // x ∈ G.vertices} :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨v₀⟩ := hneV
    have hnocut : ∀ w : {x // x ∈ G.vertices}, ¬G.induced.IsCutVertex w := fun w hw => by
      rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hw
      obtain ⟨a, _, haw, -, -, -⟩ := hw
      exact haw (Subsingleton.elim a w)
    have hall_blk : ∀ B : G.induced.BlockVertex, (B : Set {x // x ∈ G.vertices}) = Set.univ :=
      fun B => by
        ext x; simp only [Set.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := B.2.nonempty
        rwa [Subsingleton.elim x y]
    have huniqBC : ∀ x y : G.induced.BlockCutVertex, x = y := by
      rintro (B₁ | c₁) (B₂ | c₂)
      · exact congrArg Sum.inl (Subtype.ext ((hall_blk B₁).trans (hall_blk B₂).symm))
      · exact absurd c₂.2 (hnocut c₂.1)
      · exact absurd c₁.2 (hnocut c₁.1)
      · exact absurd c₁.2 (hnocut c₁.1)
    have hsubBC : Subsingleton G.induced.BlockCutVertex := ⟨huniqBC⟩
    have hsub0 : Subsingleton {x // x ∈ ([0] : List ℕ)} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ =>
        Subtype.ext (by simp only [List.mem_singleton] at ha hb; exact ha.trans hb.symm)⟩
    have hB₀ : ∃ B : G.induced.BlockVertex, v₀ ∈ (B : Set _) := by
      have hconn : (G.induced.induce ({v₀} : Set _)).Connected :=
        (SimpleGraph.connected_iff _).mpr
          ⟨fun a b => by rw [show a = b from Subtype.ext (a.2.trans b.2.symm)], ⟨⟨v₀, rfl⟩⟩⟩
      have hnc : ∀ z : ({v₀} : Set _), ¬(G.induced.induce ({v₀} : Set _)).IsCutVertex z :=
        fun z hz => by
          rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hz
          obtain ⟨a, _, haz, -, -, -⟩ := hz
          exact haz (Subtype.ext (a.2.trans z.2.symm))
      obtain ⟨B, hB', hsub⟩ := SimpleGraph.exists_isBlock_superset hconn hnc
      exact ⟨⟨B, hB'⟩, hsub rfl⟩
    obtain ⟨B₀, _⟩ := hB₀
    let e : {x // x ∈ ([0] : List ℕ)} ≃ G.induced.BlockCutVertex :=
      ⟨fun _ => .inl B₀, fun _ => ⟨0, by simp⟩,
        fun a => Subsingleton.elim _ a, fun b => Subsingleton.elim _ b⟩
    refine ⟨⟨e, fun {a b} => ?_⟩, fun ⟨x, hx⟩ => ?_⟩
    · have hab : a = b := Subsingleton.elim a b
      subst hab; simp
    · simp only [List.mem_singleton] at hx
      subst hx
      change B₀.1.ncard = [1].getD (List.idxOf 0 [0]) 0
      rw [hall_blk B₀, Set.ncard_univ, hcard1]
      rfl
  · -- Case `2 ≤ numFirstVerts G`
    have h2le : 2 ≤ numFirstVerts G := by omega
    have h2card : 2 ≤ Nat.card {x // x ∈ G.vertices} := by omega
    set L := G.vertices.length
    have hLpos : 0 < L := lt_of_lt_of_le (by omega) (numFirstVerts_le_length G)
    let vs := (List.range (L + L * L)).filterMap (blockCutVertAt G)
    let cs := (List.range (L + L * L)).filterMap (blockCutColorAt G)
    let es := (List.range (L * (L * L))).filterMap (blockCutEdgeAt G)
    have hbc_eq : blockCutTreeGraph G = (⟨vs, es⟩, cs) := by
      rw [blockCutTreeGraph_eq]; simp [show numFirstVerts G ≠ 0 by omega, hn1, vs, cs, es, L]
    rw [hbc_eq]
    have hmem_vs (x : ℕ) : x ∈ vs ↔
        (∃ c < L, isCutVertIdx G c = true ∧ x = 2 * c + 1) ∨
        (∃ u < L, ∃ v < L, isCanonBlockRep G u v = true ∧ x = 2 * (u * L + v)) := by
      simp only [vs, List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨k, hk, hvk⟩
        rw [blockCutVertAt_eq] at hvk
        by_cases hkL : k < G.vertices.length
        · simp only [hkL, ↓reduceIte] at hvk
          split_ifs at hvk with hcut
          injection hvk with hx; exact Or.inl ⟨k, hkL, hcut, hx.symm⟩
        · simp only [hkL, ↓reduceIte] at hvk
          split_ifs at hvk with hrep
          injection hvk with hx
          set idx := k - L
          have hidx_lt : idx < L * L := by omega
          have hu_lt : idx / L < L := (Nat.div_lt_iff_lt_mul hLpos).mpr hidx_lt
          have hv_lt : idx % L < L := Nat.mod_lt _ hLpos
          have hdm : (idx / L) * L + idx % L = idx := by
            have := Nat.div_add_mod idx L; rw [Nat.mul_comm] at this; exact this
          exact Or.inr ⟨idx / L, hu_lt, idx % L, hv_lt, hrep, by rw [hdm]; exact hx.symm⟩
      · rintro (⟨c, hcL, hcut, rfl⟩ | ⟨u, huL, v, hvL, hrep, rfl⟩)
        · refine ⟨c, by omega, ?_⟩
          rw [blockCutVertAt_eq]; simp [L, hcL, hcut]
        · have hidx_lt : u * L + v < L * L := by
            have : (u + 1) * L ≤ L * L := Nat.mul_le_mul_right L huL
            nlinarith
          have hdiv : (u * L + v) / L = u := by
            rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
          have hmod : (u * L + v) % L = v := by
            rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
          refine ⟨L + (u * L + v), by omega, ?_⟩
          rw [blockCutVertAt_eq]
          have hge : ¬(L + (u * L + v) < G.vertices.length) := by omega
          simp [hge, L, hdiv, hmod, hrep]
    have hmem_es (a b : ℕ) : (a, b) ∈ es ↔
        ∃ c < L, ∃ u < L, ∃ v < L,
          isCutVertIdx G c = true ∧ isCanonBlockRep G u v = true ∧
          inEdgeBlockIdx G u v c = true ∧ a = 2 * c + 1 ∧ b = 2 * (u * L + v) := by
      simp only [es, List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨eidx, heidx, he⟩
        rw [blockCutEdgeAt_eq] at he
        dsimp only at he
        split_ifs at he with hcond
        injection he with hpair
        have ha : 2 * (eidx / (L * L)) + 1 = a := congrArg Prod.fst hpair
        have hb : 2 * (eidx % (L * L)) = b := congrArg Prod.snd hpair
        simp only [Bool.and_eq_true] at hcond
        have hL2pos : 0 < L * L := Nat.mul_pos hLpos hLpos
        have hcL : eidx / (L * L) < L := (Nat.div_lt_iff_lt_mul hL2pos).mpr heidx
        have hbL2 : eidx % (L * L) < L * L := Nat.mod_lt _ hL2pos
        have huL : (eidx % (L * L)) / L < L := (Nat.div_lt_iff_lt_mul hLpos).mpr hbL2
        have hvL : (eidx % (L * L)) % L < L := Nat.mod_lt _ hLpos
        have hdm : ((eidx % (L * L)) / L) * L + (eidx % (L * L)) % L = eidx % (L * L) := by
          have := Nat.div_add_mod (eidx % (L * L)) L; rw [Nat.mul_comm] at this; exact this
        exact ⟨eidx / (L * L), hcL, (eidx % (L * L)) / L, huL, (eidx % (L * L)) % L, hvL,
          hcond.1.1, hcond.1.2, hcond.2, ha.symm, by rw [hdm]; exact hb.symm⟩
      · rintro ⟨c, hcL, u, huL, v, hvL, hcut, hrep, hin, rfl, rfl⟩
        have hbL2 : u * L + v < L * L := by
          have : (u + 1) * L ≤ L * L := Nat.mul_le_mul_right L huL
          nlinarith
        have hL2pos : 0 < L * L := Nat.mul_pos hLpos hLpos
        let eidx := c * (L * L) + (u * L + v)
        have heidx_lt : eidx < L * (L * L) := by
          have : (c + 1) * (L * L) ≤ L * (L * L) := Nat.mul_le_mul_right _ hcL
          dsimp only [eidx]; nlinarith
        have hdiv1 : eidx / (L * L) = c := by
          dsimp only [eidx]; rw [Nat.mul_comm _ (L * L), Nat.mul_add_div hL2pos,
            Nat.div_eq_of_lt hbL2, Nat.add_zero]
        have hmod1 : eidx % (L * L) = u * L + v := by
          dsimp only [eidx]; rw [Nat.mul_comm _ (L * L), Nat.mul_add_mod, Nat.mod_eq_of_lt hbL2]
        have hdiv2 : (u * L + v) / L = u := by
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
        have hmod2 : (u * L + v) % L = v := by
          rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
        refine ⟨eidx, heidx_lt, ?_⟩
        rw [blockCutEdgeAt_eq]; dsimp only; rw [hdiv1, hmod1, hdiv2, hmod2]
        simp [hcut, hrep, hin]
    -- Every block `B` of `G.induced` has `2 ≤ B.ncard` and equals `edgeCliqueSet u v` for its
    -- unique canonical smallest index pair `(u, v)`.
    have hblk_card : ∀ B : G.induced.BlockVertex, 2 ≤ B.1.ncard := fun B => by
      obtain ⟨v, hv⟩ := B.2.nonempty
      have hex : ∃ w : {x // x ∈ G.vertices}, w ≠ v := by
        by_contra h; push Not at h
        have _ : Subsingleton {x // x ∈ G.vertices} := ⟨fun a b => (h a).trans (h b).symm⟩
        have : Nat.card {x // x ∈ G.vertices} ≤ 1 := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
        omega
      obtain ⟨w, hwne⟩ := hex
      obtain ⟨p⟩ := hB.1 v w
      cases hp : p with
      | nil => exact absurd rfl hwne
      | @cons _ u _ huv _ =>
        by_contra hlt
        have h1 : B.1.ncard = 1 := by
          have hpos := (Set.ncard_pos (Set.toFinite B.1)).mpr B.2.nonempty
          omega
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
        have hxv : v = x := by simpa [hx] using hv
        subst hxv
        have hcl : G.induced.IsClique ({v, u} : Set _) := fun a ha b hb hab => by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          all_goals first | exact (hab rfl).elim | exact huv | exact huv.symm
        have hpair_conn : (G.induced.induce ({v, u} : Set _)).Connected :=
          (SimpleGraph.connected_iff _).mpr ⟨fun a b => by
            by_cases hab : a = b
            · rw [hab]
            · exact SimpleGraph.Adj.reachable (hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab)),
            ⟨⟨v, by simp⟩⟩⟩
        have hpair_nc : ∀ z : ({v, u} : Set _),
            ¬(G.induced.induce ({v, u} : Set _)).IsCutVertex z := fun z hz => by
          rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hz
          obtain ⟨a, b, haz, hbz, -, hall⟩ := hz
          by_cases hab : a = b
          · subst hab; have hm := hall .nil; simp at hm; exact haz hm.symm
          · have hadj : (G.induced.induce ({v, u} : Set _)).Adj a b :=
              hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
            have hm := hall (.cons hadj .nil); simp at hm; exact hm.elim haz.symm hbz.symm
        have heq := B.2.eq_of_subset hpair_conn hpair_nc (by rw [hx]; simp)
        have huB : u ∈ (B : Set _) := by rw [heq]; simp
        rw [hx, Set.mem_singleton_iff] at huB
        exact huv.ne' huB
    have hblk_rep (B : G.induced.BlockVertex) :
        ∃! p : ℕ × ℕ, p.1 < L ∧ p.2 < L ∧ isCanonBlockRep G p.1 p.2 = true ∧
          ∃ (hu : graphIsFirstVert G p.1 = true) (hv : graphIsFirstVert G p.2 = true),
            (B : Set _) = edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) := by
      obtain ⟨⟨u, v⟩, ⟨hu, hv, hlt, huB, hvB, hmin⟩, huniq⟩ :=
        existsUnique_two_smallest_indices B.1 (hblk_card B)
      have hne : vertOfFirstIdx G hu ≠ vertOfFirstIdx G hv := fun h => by
        have := congrArg (firstVertOf G) h
        rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at this; omega
      have hadj : G.induced.Adj (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) :=
        hB.2 B.1 B.2 huB hvB hne
      obtain ⟨B', ⟨huB', hvB', hB'eq⟩, _⟩ := block_of_adj_eq_closedCommonNeighbors hB hadj
      have hBB' : B = B' := by
        apply Subtype.ext
        by_contra hneB
        have hnil := B.2.mem_support_of_ne B'.2 hneB huB huB' hvB hvB'
          (SimpleGraph.Walk.nil : G.induced.Walk _ _)
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hnil
        exact hadj.ne hnil
      have hBeq : (B : Set _) = edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) := by
        rw [hBB']; exact hB'eq
      have hrep : isCanonBlockRep G u v = true :=
        (isCanonBlockRep_iff G u v).mpr ⟨hu, hv, hlt, hadj, fun w hw hwu => by
          rcases hmin w (hBeq ▸ hw) with heq | hge
          · exact absurd heq hwu
          · exact hge⟩
      refine ⟨(u, v), ⟨graphIsFirstVert_lt hu, graphIsFirstVert_lt hv, hrep, hu, hv, hBeq⟩, ?_⟩
      rintro ⟨u', v'⟩ ⟨_, _, hrep', hu', hv', hBeq'⟩
      obtain ⟨hu'', hv'', hlt'', hadj'', hmin''⟩ := (isCanonBlockRep_iff G u' v').mp hrep'
      refine huniq (u', v') ⟨hu'', hv'', hlt'', ?_, ?_, fun w hw => ?_⟩
      · rw [hBeq']; exact Or.inl rfl
      · rw [hBeq']; exact Or.inr (Or.inl rfl)
      · by_cases hwu : firstVertOf G w = u'
        · exact Or.inl hwu
        · exact Or.inr (hmin'' w (hBeq' ▸ hw) hwu)
    -- Map `G.induced.BlockCutVertex` to `{x // x ∈ vs}` and back!
    let toVert : G.induced.BlockCutVertex → {x // x ∈ vs} := fun z =>
      match z with
      | .inl B =>
        let p := (hblk_rep B).choose
        let hp := (hblk_rep B).choose_spec.1
        ⟨2 * (p.1 * L + p.2), (hmem_vs _).mpr (Or.inr ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2.1, rfl⟩)⟩
      | .inr c =>
        have hcut : isCutVertIdx G (firstVertOf G c.1) = true :=
          (isCutVertIdx_iff_not_clique G _).mpr ⟨graphIsFirstVert_firstVertOf G c.1, by
            rw [vertOfFirstIdx_firstVertOf]
            exact (isCutVertex_iff_not_isClique_neighborSet_of_isBlockGraph hB c.1).mp c.2⟩
        ⟨2 * firstVertOf G c.1 + 1,
          (hmem_vs _).mpr (Or.inl ⟨firstVertOf G c.1, firstVertOf_lt G c.1, hcut, rfl⟩)⟩
    have hfromVert : ∀ x : {x // x ∈ vs}, ∃! z : G.induced.BlockCutVertex, toVert z = x := by
      intro ⟨x, hx⟩
      rcases (hmem_vs x).mp hx with ⟨c, hcL, hcut, rfl⟩ | ⟨u, huL, v, hvL, hrep, rfl⟩
      · obtain ⟨hcf, hnotcl⟩ := (isCutVertIdx_iff_not_clique G c).mp hcut
        let cv : G.induced.CutVertex :=
          ⟨vertOfFirstIdx G hcf,
            (isCutVertex_iff_not_isClique_neighborSet_of_isBlockGraph hB _).mpr hnotcl⟩
        refine ⟨.inr cv, Subtype.ext (by
            simp only [toVert, cv, firstVertOf_vertOfFirstIdx]), fun z hz => ?_⟩
        cases z with
        | inl B =>
          have hval := congrArg Subtype.val hz
          simp only [toVert] at hval; omega
        | inr c' =>
          have hval := congrArg Subtype.val hz
          simp only [toVert] at hval
          have hidx : firstVertOf G c'.1 = c := by omega
          exact congrArg Sum.inr (Subtype.ext (firstVertOf_injective G
            (hidx.trans (firstVertOf_vertOfFirstIdx G hcf).symm)))
      · obtain ⟨hu, hv, hlt, hadj, _⟩ := (isCanonBlockRep_iff G u v).mp hrep
        obtain ⟨B, ⟨_, _, hBeq⟩, _⟩ := block_of_adj_eq_closedCommonNeighbors hB hadj
        have hp_eq : (hblk_rep B).choose = (u, v) :=
          (hblk_rep B).unique (hblk_rep B).choose_spec.1 ⟨huL, hvL, hrep, hu, hv, hBeq⟩
        refine ⟨.inl B, Subtype.ext (by simp only [toVert, hp_eq]), fun z hz => ?_⟩
        cases z with
        | inr c' =>
          have hval := congrArg Subtype.val hz
          simp only [toVert] at hval; omega
        | inl B' =>
          have hval := congrArg Subtype.val hz
          simp only [toVert] at hval
          set p' := (hblk_rep B').choose
          have hp' := (hblk_rep B').choose_spec.1
          have hidx_eq : p'.1 * L + p'.2 = u * L + v := by omega
          have hp1 : p'.1 = u := by
            have h1 := congrArg (· / L) hidx_eq
            rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp'.2.1, Nat.add_zero,
              Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero] at h1
            exact h1
          have hp2 : p'.2 = v := by
            have h2 := congrArg (· % L) hidx_eq
            rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp'.2.1,
              Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL] at h2
            exact h2
          obtain ⟨hu', hv', hB'eq⟩ := hp'.2.2.2
          have hu_eq : vertOfFirstIdx G hu' = vertOfFirstIdx G hu :=
            firstVertOf_injective G (by rw [firstVertOf_vertOfFirstIdx,
              firstVertOf_vertOfFirstIdx, hp1])
          have hv_eq : vertOfFirstIdx G hv' = vertOfFirstIdx G hv :=
            firstVertOf_injective G (by rw [firstVertOf_vertOfFirstIdx,
              firstVertOf_vertOfFirstIdx, hp2])
          exact congrArg Sum.inl (Subtype.ext (by rw [hB'eq, hu_eq, hv_eq, hBeq]; rfl))
    let invVert : {x // x ∈ vs} → G.induced.BlockCutVertex := fun x => (hfromVert x).choose
    let e : {x // x ∈ vs} ≃ G.induced.BlockCutVertex :=
      ⟨invVert, toVert,
        fun x => (hfromVert x).choose_spec.1,
        fun z => (hfromVert (toVert z)).unique (hfromVert (toVert z)).choose_spec.1 rfl⟩
    -- Check `e` preserves adjacency AND labels!
    have hadj_to : ∀ z₁ z₂ : G.induced.BlockCutVertex,
        (⟨vs, es⟩ : Graph).induced.Adj (toVert z₁) (toVert z₂) ↔
          G.induced.blockCutGraph.Adj z₁ z₂ := by
      intro z₁ z₂
      simp only [Graph.induced_adj]
      rcases z₁ with B₁ | c₁ <;> rcases z₂ with B₂ | c₂
      · -- block-block: both sides false (even-even cannot be in `es`)
        simp only [G.induced.not_blockCutGraph_adj_block_block, iff_false]
        rintro ⟨_, hm | hm⟩ <;>
          (obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := (hmem_es _ _).mp hm
           simp only [toVert] at ha; omega)
      · -- block-cut
        rw [G.induced.blockCutGraph_adj_block_cutVertex]
        set p := (hblk_rep B₁).choose
        have hp : p.1 < L ∧ p.2 < L ∧ isCanonBlockRep G p.1 p.2 = true ∧
            ∃ (hu : graphIsFirstVert G p.1 = true) (hv : graphIsFirstVert G p.2 = true),
              (B₁ : Set _) = edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) :=
          (hblk_rep B₁).choose_spec.1
        obtain ⟨hu, hv, hB₁eq⟩ := hp.2.2.2
        have hcut : isCutVertIdx G (firstVertOf G c₂.1) = true :=
          (isCutVertIdx_iff_not_clique G _).mpr ⟨graphIsFirstVert_firstVertOf G c₂.1, by
            rw [vertOfFirstIdx_firstVertOf]
            exact (isCutVertex_iff_not_isClique_neighborSet_of_isBlockGraph hB c₂.1).mp c₂.2⟩
        constructor
        · rintro ⟨_, h1 | h2⟩
          · obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := (hmem_es _ _).mp h1
            simp only [toVert] at ha; omega
          · obtain ⟨c', _, u', _, v', _, _, _, hin, ha, hb⟩ := (hmem_es _ _).mp h2
            simp only [toVert] at ha hb
            change 2 * (p.1 * L + p.2) = 2 * (u' * L + v') at hb
            have hc_eq : c' = firstVertOf G c₂.1 := by omega
            have hidx_eq : u' * L + v' = p.1 * L + p.2 := by omega
            have hu_eq : u' = p.1 := by
              have h1 := congrArg (· / L) hidx_eq
              rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega : v' < L),
                Nat.add_zero,
                Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp.2.1,
                  Nat.add_zero] at h1
              exact h1
            have hv_eq : v' = p.2 := by
              have h2 := congrArg (· % L) hidx_eq
              rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : v' < L),
                Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2.1] at h2
              exact h2
            rw [hc_eq, hu_eq, hv_eq, ← firstVertOf_vertOfFirstIdx G hu,
              ← firstVertOf_vertOfFirstIdx G hv, inEdgeBlockIdx_iff] at hin
            obtain ⟨hcf, hmem⟩ := hin
            have heqc : vertOfFirstIdx G hcf = c₂.1 := vertOfFirstIdx_firstVertOf G c₂.1
            rw [hB₁eq]; exact heqc ▸ hmem
        · intro hcB
          refine ⟨by simp only [toVert]; omega, Or.inr ((hmem_es _ _).mpr ?_)⟩
          refine ⟨firstVertOf G c₂.1, firstVertOf_lt G c₂.1, p.1, hp.1, p.2, hp.2.1,
            hcut, hp.2.2.1, ?_, rfl, rfl⟩
          rw [← firstVertOf_vertOfFirstIdx G hu, ← firstVertOf_vertOfFirstIdx G hv,
            inEdgeBlockIdx_iff]
          exact ⟨graphIsFirstVert_firstVertOf G c₂.1, by
            rw [vertOfFirstIdx_firstVertOf, ← hB₁eq]; exact hcB⟩
      · -- cut-block (symmetric!)
        rw [G.induced.blockCutGraph_adj_cutVertex_block]
        set p := (hblk_rep B₂).choose
        have hp : p.1 < L ∧ p.2 < L ∧ isCanonBlockRep G p.1 p.2 = true ∧
            ∃ (hu : graphIsFirstVert G p.1 = true) (hv : graphIsFirstVert G p.2 = true),
              (B₂ : Set _) = edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) :=
          (hblk_rep B₂).choose_spec.1
        obtain ⟨hu, hv, hB₂eq⟩ := hp.2.2.2
        have hcut : isCutVertIdx G (firstVertOf G c₁.1) = true :=
          (isCutVertIdx_iff_not_clique G _).mpr ⟨graphIsFirstVert_firstVertOf G c₁.1, by
            rw [vertOfFirstIdx_firstVertOf]
            exact (isCutVertex_iff_not_isClique_neighborSet_of_isBlockGraph hB c₁.1).mp c₁.2⟩
        constructor
        · rintro ⟨_, h1 | h2⟩
          · obtain ⟨c', _, u', _, v', _, _, _, hin, ha, hb⟩ := (hmem_es _ _).mp h1
            simp only [toVert] at ha hb
            change 2 * (p.1 * L + p.2) = 2 * (u' * L + v') at hb
            have hc_eq : c' = firstVertOf G c₁.1 := by omega
            have hidx_eq : u' * L + v' = p.1 * L + p.2 := by omega
            have hu_eq : u' = p.1 := by
              have h1 := congrArg (· / L) hidx_eq
              rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega : v' < L),
                Nat.add_zero,
                Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp.2.1,
                  Nat.add_zero] at h1
              exact h1
            have hv_eq : v' = p.2 := by
              have h2 := congrArg (· % L) hidx_eq
              rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : v' < L),
                Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2.1] at h2
              exact h2
            rw [hc_eq, hu_eq, hv_eq, ← firstVertOf_vertOfFirstIdx G hu,
              ← firstVertOf_vertOfFirstIdx G hv, inEdgeBlockIdx_iff] at hin
            obtain ⟨hcf, hmem⟩ := hin
            have heqc : vertOfFirstIdx G hcf = c₁.1 := vertOfFirstIdx_firstVertOf G c₁.1
            rw [hB₂eq]; exact heqc ▸ hmem
          · obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := (hmem_es _ _).mp h2
            simp only [toVert] at ha; omega
        · intro hcB
          refine ⟨by simp only [toVert]; omega, Or.inl ((hmem_es _ _).mpr ?_)⟩
          refine ⟨firstVertOf G c₁.1, firstVertOf_lt G c₁.1, p.1, hp.1, p.2, hp.2.1,
            hcut, hp.2.2.1, ?_, rfl, rfl⟩
          rw [← firstVertOf_vertOfFirstIdx G hu, ← firstVertOf_vertOfFirstIdx G hv,
            inEdgeBlockIdx_iff]
          exact ⟨graphIsFirstVert_firstVertOf G c₁.1, by
            rw [vertOfFirstIdx_firstVertOf, ← hB₂eq]; exact hcB⟩
      · -- cut-cut: both sides false
        simp only [G.induced.not_blockCutGraph_adj_cutVertex_cutVertex, iff_false]
        rintro ⟨_, hm | hm⟩ <;>
          (obtain ⟨_, _, _, _, _, _, _, _, _, _, hb⟩ := (hmem_es _ _).mp hm
           simp only [toVert] at hb; omega)
    refine ⟨⟨e, fun {x y} => ?_⟩, fun x => ?_⟩
    · have := hadj_to (e x) (e y)
      rw [show toVert (e x) = x from e.symm_apply_apply x,
        show toVert (e y) = y from e.symm_apply_apply y] at this
      exact this.symm
    · -- Label preservation via `filterMap_aligned_getD`!
      change blockCutLabel G.induced (e x) = colorOf ({ vertices := vs, edges := es } : Graph) cs x
      have hx_val : x.1 = (toVert (e x)).1 := congrArg Subtype.val (e.symm_apply_apply x).symm
      simp only [colorOf, hx_val]
      cases hz : e x with
      | inr c =>
        have hcut : isCutVertIdx G (firstVertOf G c.1) = true :=
          (isCutVertIdx_iff_not_clique G _).mpr ⟨graphIsFirstVert_firstVertOf G c.1, by
            rw [vertOfFirstIdx_firstVertOf]
            exact (isCutVertex_iff_not_isClique_neighborSet_of_isBlockGraph hB c.1).mp c.2⟩
        have hcol := filterMap_aligned_getD (List.range (L + L * L)) List.nodup_range
          (blockCutVertAt G) (blockCutColorAt G)
          (fun k _ => blockCutVertAt_isSome_eq_colorAt G k)
          (blockCutVertAt_inj G)
          (k := firstVertOf G c.1) (a := 2 * firstVertOf G c.1 + 1) (c := 1)
          (List.mem_range.mpr (by have := firstVertOf_lt G c.1; omega))
          (by rw [blockCutVertAt_eq]; simp [firstVertOf_lt G c.1, hcut])
          (by rw [blockCutColorAt_eq]; simp [firstVertOf_lt G c.1, hcut])
        simp only [blockCutLabel_inr, toVert]
        exact hcol.symm
      | inl B =>
        set p := (hblk_rep B).choose
        have hp : p.1 < L ∧ p.2 < L ∧ isCanonBlockRep G p.1 p.2 = true ∧
            ∃ (hu : graphIsFirstVert G p.1 = true) (hv : graphIsFirstVert G p.2 = true),
              (B : Set _) = edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) :=
          (hblk_rep B).choose_spec.1
        obtain ⟨hu, hv, hBeq⟩ := hp.2.2.2
        have hidx_lt : p.1 * L + p.2 < L * L := by
          have h1 : (p.1 + 1) * L ≤ L * L := Nat.mul_le_mul_right L hp.1
          have h2 : p.2 < L := hp.2.1
          nlinarith
        have hdiv : (p.1 * L + p.2) / L = p.1 := by
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp.2.1, Nat.add_zero]
        have hmod : (p.1 * L + p.2) % L = p.2 := by
          rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2.1]
        have hge : ¬(L + (p.1 * L + p.2) < G.vertices.length) := by omega
        have hcol := filterMap_aligned_getD (List.range (L + L * L)) List.nodup_range
          (blockCutVertAt G) (blockCutColorAt G)
          (fun k _ => blockCutVertAt_isSome_eq_colorAt G k)
          (blockCutVertAt_inj G)
          (k := L + (p.1 * L + p.2)) (a := 2 * (p.1 * L + p.2)) (c := edgeBlockSize G p.1 p.2)
          (List.mem_range.mpr (by omega : L + (p.1 * L + p.2) < L + L * L))
          (by rw [blockCutVertAt_eq]; simp [hge, L, hdiv, hmod, hp.2.2.1])
          (by rw [blockCutColorAt_eq]; simp [hge, L, hdiv, hmod, hp.2.2.1])
        simp only [blockCutLabel_inl, toVert]
        change B.1.ncard = cs.getD (vs.idxOf (2 * (p.1 * L + p.2))) 0
        rw [hcol, ← firstVertOf_vertOfFirstIdx G hu, ← firstVertOf_vertOfFirstIdx G hv,
          edgeBlockSize_eq_ncard, ← hBeq]

/-- For every finite block graph `G`, `(blockCutTreeGraph G).1.induced` is a tree. -/
theorem blockCutTreeGraph_isTree {G : Graph} (hB : IsBlockGraph G.induced) :
    (blockCutTreeGraph G).1.induced.IsTree := by
  obtain ⟨ψ, _⟩ := blockCutTreeGraph_iso hB
  have hT : G.induced.blockCutGraph.IsTree := SimpleGraph.blockCutGraph_isTree_iff.mpr hB.1
  have : Nonempty {v // v ∈ (blockCutTreeGraph G).1.vertices} :=
    ⟨ψ.symm hT.connected.nonempty.some⟩
  exact ⟨⟨fun a b => by simpa using (hT.connected (ψ a) (ψ b)).map ψ.symm.toHom⟩,
    hT.isAcyclic.comap ψ.toHom ψ.injective⟩


end Papers.arxiv_2408_10338
