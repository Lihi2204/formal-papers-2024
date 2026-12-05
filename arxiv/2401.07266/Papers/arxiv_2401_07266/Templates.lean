module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ForestMatching
public import Papers.arxiv_2401_07266.Defs

/-!
# Template Graphs, Infinite Host Graphs, and Left-Part Degree Bounds

Template graphs (`K₂ ∪ \overline{K_{m-2}}`, `K_k + (K₂ ∪ \overline{K_{m-2}})`,
`K_k + (∞ · K_{1, d+1})`), finite-truncation compactness lemmas, edge-count identities
(including `card_edgeFinset_join_top_eq`), and bounded-degree lemmas for joins `K_k + X` supporting
Byrne, Desai, and Tait (`arXiv:2401.07266`, `main2.tex`, Sections 1.2, 2.1, and 2.2).

## Main declarations

- `Papers.«arxiv-2401.07266».edgePlusBot`, `Papers.«arxiv-2401.07266».edgePlusBotIsoSumBot`,
  `Papers.«arxiv-2401.07266».joinTopEdgeBot`,
  `Papers.«arxiv-2401.07266».card_edgeFinset_join_top`,
  `Papers.«arxiv-2401.07266».card_edgeFinset_join_top_eq`,
  `Papers.«arxiv-2401.07266».card_edgeFinset_joinTopEdgeBot`,
  `Papers.«arxiv-2401.07266».connected_join_top`,
  `Papers.«arxiv-2401.07266».connected_joinTopEdgeBot`
- `Papers.«arxiv-2401.07266».infiniteJoinStars`,
  `Papers.«arxiv-2401.07266».exists_isContained_join_sigmaStars_fin_of_not_familyFree`,
  `Papers.«arxiv-2401.07266».exists_isContained_completeBipartite_fin_of_not_familyFree_infinite`
- `Papers.«arxiv-2401.07266».copyLeftMinDegree`,
  `Papers.«arxiv-2401.07266».exists_deg_bound_of_free_join`,
  `Papers.«arxiv-2401.07266».exists_deg_bound_of_free_join_of_eventually`,
  `Papers.«arxiv-2401.07266».leftMinDegree_c4_join_witness`

## Source correspondence

Corresponds to `main2.tex` (`\label{Thm big ex spex}` template
graphs in Section 1.2 and bounded-degree deduction at the start of `\label{matching argument 1}`,
lines 226–227).
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

private lemma card_edgeFinset_congr_dec' {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) :
    (@edgeFinset V G (@fintypeEdgeSet V G _ d₁)).card =
      (@edgeFinset V G (@fintypeEdgeSet V G _ d₂)).card := by
  have h : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst h; rfl

/-- The simple graph `K₂ ∪ \overline{K_{m - 2}}` on `Fin m`, with a single edge `{0, 1}` when
`2 ≤ m` and no edges when `m < 2`. -/
@[expose] def edgePlusBot (m : ℕ) : SimpleGraph (Fin m) where
  Adj a b := (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)
  symm.symm _ _ h := by tauto
  loopless.irrefl _ h := by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega

/-- Decidability of adjacency in `edgePlusBot m`. -/
instance instDecidableRelEdgePlusBotAdj (m : ℕ) : DecidableRel (edgePlusBot m).Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)))

theorem edgePlusBot_def (m : ℕ) :
    (edgePlusBot m).Adj = fun a b ↦ (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) := by rfl

@[simp, grind =] theorem edgePlusBot_adj {m : ℕ} {a b : Fin m} :
    (edgePlusBot m).Adj a b ↔ (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) := by rfl

/-- Exact edge count of `edgePlusBot m`: `1` when `2 ≤ m` and `0` otherwise. -/
theorem card_edgeFinset_edgePlusBot (m : ℕ) :
    (edgePlusBot m).edgeFinset.card = if 2 ≤ m then 1 else 0 := by
  split_ifs with hm
  · rw [show (edgePlusBot m).edgeFinset = {s(⟨0, by omega⟩, ⟨1, by omega⟩)} from by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff]; rfl,
      Finset.card_singleton]
  · have hbot : (edgePlusBot m).edgeFinset = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet, edgePlusBot_adj] at he; omega
    rw [hbot, Finset.card_empty]

@[simp] theorem card_edgeFinset_edgePlusBot_of_le {m : ℕ} (hm : 2 ≤ m) :
    (edgePlusBot m).edgeFinset.card = 1 := by simp [card_edgeFinset_edgePlusBot, hm]

/-- Every vertex of `edgePlusBot m` has degree at most `1`, so `(edgePlusBot m).maxDegree ≤ 1`. -/
theorem maxDegree_edgePlusBot_le_one (m : ℕ) : (edgePlusBot m).maxDegree ≤ 1 := by
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  by_cases hm : 2 ≤ m
  · by_cases hv0 : v.val = 0
    · have hsub : (edgePlusBot m).neighborFinset v ⊆ {⟨1, by omega⟩} := fun w hw ↦ by
        rw [mem_neighborFinset, edgePlusBot_adj] at hw
        exact Finset.mem_singleton.mpr (Fin.ext (by simp; omega))
      exact (Finset.card_le_card hsub).trans (by simp)
    · by_cases hv1 : v.val = 1
      · have hsub : (edgePlusBot m).neighborFinset v ⊆ {⟨0, by omega⟩} := fun w hw ↦ by
          rw [mem_neighborFinset, edgePlusBot_adj] at hw
          exact Finset.mem_singleton.mpr (Fin.ext (by simp; omega))
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : (edgePlusBot m).neighborFinset v = ∅ := by
          ext w; simp only [mem_neighborFinset, edgePlusBot_adj, Finset.notMem_empty, iff_false]
          omega
        rw [hsub, Finset.card_empty]; omega
  · have hsub : (edgePlusBot m).neighborFinset v = ∅ := by
      ext w; simp only [mem_neighborFinset, edgePlusBot_adj, Finset.notMem_empty, iff_false]; omega
    rw [hsub, Finset.card_empty]; omega

/-- Canonical isomorphism `edgePlusBot m ≃g K₂ ⊕g \overline{K_{m - 2}}` for `2 ≤ m`. -/
def edgePlusBotIsoSumBot {m : ℕ} (hm : 2 ≤ m) :
    edgePlusBot m ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (m - 2))) :=
  let fwd : Fin m → Fin 2 ⊕ Fin (m - 2) := fun a ↦
    if h : a.val < 2 then .inl ⟨a.val, h⟩ else .inr ⟨a.val - 2, by omega⟩
  { toFun := fwd
    invFun := fun | .inl i => ⟨i.val, by omega⟩ | .inr j => ⟨j.val + 2, by omega⟩
    left_inv := fun a ↦ by dsimp only [fwd]; split_ifs <;> simp only [Fin.ext_iff]; omega
    right_inv := fun
      | .inl i => by have hi : i.val < 2 := i.isLt; dsimp only [fwd]; simp only [hi, ↓reduceDIte]
      | .inr j => by
        have hj : ¬ j.val + 2 < 2 := by omega
        dsimp only [fwd]; simp only [hj, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega
    map_rel_iff' := fun {a b} ↦ by
      change ((⊤ ⊕g ⊥).Adj (fwd a) (fwd b)) ↔ (edgePlusBot m).Adj a b
      dsimp only [fwd]; split_ifs <;> simp [edgePlusBot_adj] <;> omega }

/-- The complete join `K_k + (K₂ ∪ \overline{K_{m - 2}})` on `Fin k ⊕ Fin m`. -/
@[expose] def joinTopEdgeBot (k m : ℕ) : SimpleGraph (Fin k ⊕ Fin m) :=
  (⊤ : SimpleGraph (Fin k)).join (edgePlusBot m)

/-- Decidability of adjacency in `joinTopEdgeBot k m`. -/
instance instDecidableRelJoinTopEdgeBotAdj (k m : ℕ) : DecidableRel (joinTopEdgeBot k m).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin k)) (edgePlusBot m)

theorem joinTopEdgeBot_def (k m : ℕ) :
    joinTopEdgeBot k m = (⊤ : SimpleGraph (Fin k)).join (edgePlusBot m) := by rfl

@[simp, grind =] theorem joinTopEdgeBot_adj_inl {k m : ℕ} {u v : Fin k} :
    (joinTopEdgeBot k m).Adj (.inl u) (.inl v) ↔ u ≠ v := by rfl

@[simp, grind =] theorem joinTopEdgeBot_adj_inr {k m : ℕ} {a b : Fin m} :
    (joinTopEdgeBot k m).Adj (.inr a) (.inr b) ↔
      (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) := by rfl

@[simp, grind .] theorem joinTopEdgeBot_adj_inl_inr {k m : ℕ} (u : Fin k) (a : Fin m) :
    (joinTopEdgeBot k m).Adj (.inl u) (.inr a) := by trivial

@[simp, grind .] theorem joinTopEdgeBot_adj_inr_inl {k m : ℕ} (a : Fin m) (u : Fin k) :
    (joinTopEdgeBot k m).Adj (.inr a) (.inl u) := by trivial

/-- Exact edge count of `(⊤ : SimpleGraph (Fin k)).join X` on an arbitrary finite type `U`. -/
theorem card_edgeFinset_join_top {U : Type*} [Fintype U] (k : ℕ) (X : SimpleGraph U)
    [DecidableRel X.Adj] : ((⊤ : SimpleGraph (Fin k)).join X).edgeFinset.card =
      k.choose 2 + k * Fintype.card U + X.edgeFinset.card := by
  rw [card_edgeFinset_join, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; ring

/-- Exact edge count of `(⊤ : SimpleGraph (Fin k)).join X` for `X : SimpleGraph (Fin m)`. -/
theorem card_edgeFinset_join_top_eq (k m : ℕ) (X : SimpleGraph (Fin m)) [DecidableRel X.Adj] :
    ((⊤ : SimpleGraph (Fin k)).join X).edgeFinset.card =
      k.choose 2 + k * m + X.edgeFinset.card := by simpa using card_edgeFinset_join_top k X

/-- Exact edge count of `joinTopEdgeBot k m`. -/
theorem card_edgeFinset_joinTopEdgeBot (k m : ℕ) :
    (joinTopEdgeBot k m).edgeFinset.card = k.choose 2 + k * m + if 2 ≤ m then 1 else 0 := by
  change ((⊤ : SimpleGraph (Fin k)).join (edgePlusBot m)).edgeFinset.card = _
  rw [card_edgeFinset_congr_dec' _
    (instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin k)) (edgePlusBot m)),
    card_edgeFinset_join_top_eq, card_edgeFinset_edgePlusBot]

/-- For `1 ≤ k`, `(⊤ : SimpleGraph (Fin k)).join X` is connected. -/
theorem connected_join_top {U : Type*} {k : ℕ} (hk : 1 ≤ k) (X : SimpleGraph U) :
    ((⊤ : SimpleGraph (Fin k)).join X).Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; exact connected_join_of_left connected_top

/-- For `1 ≤ k`, `joinTopEdgeBot k m` is connected. -/
theorem connected_joinTopEdgeBot {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : (joinTopEdgeBot k m).Connected :=
  connected_join_top hk (edgePlusBot m)

/-- Every `(⊤ : SimpleGraph (Fin k)).join X` contains `completeBipartiteGraph (Fin k) U`. -/
theorem completeBipartiteGraph_le_join_top {U : Type*} (k : ℕ) (X : SimpleGraph U) :
    completeBipartiteGraph (Fin k) U ≤ (⊤ : SimpleGraph (Fin k)).join X := by
  rintro (a | b) (a' | b') hadj <;> simp at hadj ⊢

/-- The infinite host graph `K_k + (∞ · K_{1, d + 1})` on `Fin k ⊕ (Σ _ : ℕ, Fin (d + 2))`. -/
def infiniteJoinStars (k d : ℕ) : SimpleGraph (Fin k ⊕ (Σ _ : ℕ, Fin (d + 2))) :=
  (⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : ℕ ↦ starGraph (0 : Fin (d + 2)))

theorem infiniteJoinStars_def (k d : ℕ) :
    infiniteJoinStars k d =
      (⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : ℕ ↦ starGraph (0 : Fin (d + 2))) := by rfl

/-- Finite truncation for `infiniteJoinStars k d`: if `infiniteJoinStars k d` is not `ℱ`-free,
then some `F ∈ ℱ` embeds into a finite truncation `K_k + (m · K_{1, d + 1})`. -/
theorem exists_isContained_join_sigmaStars_fin_of_not_familyFree {k d : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hnot : ¬ FamilyFree ℱ (infiniteJoinStars k d)) :
    ∃ F ∈ ℱ, ∃ m : ℕ, F.2 ⊑ (⊤ : SimpleGraph (Fin k)).join
      (sigmaGraph fun _ : Fin m ↦ starGraph (0 : Fin (d + 2))) := by
  rw [familyFree_iff] at hnot; push Not at hnot; obtain ⟨F, hF, ⟨f⟩⟩ := hnot
  let m : ℕ := max 1 (Finset.univ.sup fun x : Fin F.1 ↦ match f x with
    | .inl _ => 0 | .inr ⟨i, _⟩ => i + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_lt : ∀ (x : Fin F.1) (i : ℕ) (j : Fin (d + 2)), f x = .inr ⟨i, j⟩ → i < m :=
    fun x i j hx ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      ((Finset.le_sup (f := fun y : Fin F.1 ↦ match f y with
        | .inl _ => 0 | .inr ⟨i', _⟩ => i' + 1) (Finset.mem_univ x)).trans_eq'
        (by simp [hx]) |>.trans (le_max_right _ _))
  let gfun : Fin F.1 → Fin k ⊕ (Σ _ : Fin m, Fin (d + 2)) := fun x ↦
    match f x with | .inl a => .inl a | .inr ⟨i, j⟩ => .inr ⟨⟨i % m, Nat.mod_lt _ hm1⟩, j⟩
  have hg_inl : ∀ {x a}, f x = .inl a → gfun x = .inl a := fun hx ↦ by simp [gfun, hx]
  have hg_inr : ∀ {x i j} (hx : f x = .inr ⟨i, j⟩),
      gfun x = .inr ⟨⟨i, hm_lt x i j hx⟩, j⟩ := fun {x i j} hx ↦ by
    simp [gfun, hx, Nat.mod_eq_of_lt (hm_lt x i j hx)]
  refine ⟨F, hF, m, ⟨⟨⟨gfun, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩⟩
  · have hadj := f.toHom.map_adj hxy; simp only [Copy.toHom_apply] at hadj
    cases hx : f x <;> cases hy : f y
    · rw [hg_inl hx, hg_inl hy]; rw [hx, hy] at hadj; exact hadj
    · rename_i py; rcases py with ⟨iy, jy⟩; rw [hg_inl hx, hg_inr hy]; exact join_adj_inl_inr _ _
    · rename_i px _; rcases px with ⟨ix, jx⟩; rw [hg_inr hx, hg_inl hy]; exact join_adj_inr_inl _ _
    · rename_i px py; rcases px with ⟨ix, jx⟩; rcases py with ⟨iy, jy⟩
      rw [hx, hy, infiniteJoinStars_def, join_adj_inr, sigmaGraph_adj_mk] at hadj
      rcases hadj with ⟨rfl, hadj'⟩; rw [hg_inr hx, hg_inr hy]; exact join_adj_inr.mpr ⟨rfl, hadj'⟩
  · change gfun x = gfun y at hxy; cases hx : f x <;> cases hy : f y
    · rw [hg_inl hx, hg_inl hy, Sum.inl.injEq] at hxy
      exact f.injective (hx.trans (congrArg Sum.inl hxy) |>.trans hy.symm)
    · rename_i py; rcases py with ⟨iy, jy⟩; rw [hg_inl hx, hg_inr hy] at hxy; simp at hxy
    · rename_i px _; rcases px with ⟨ix, jx⟩; rw [hg_inr hx, hg_inl hy] at hxy; simp at hxy
    · rename_i px py; rcases px with ⟨ix, jx⟩; rcases py with ⟨iy, jy⟩
      rw [hg_inr hx, hg_inr hy, Sum.inr.injEq, Sigma.mk.inj_iff] at hxy
      obtain rfl : ix = iy := congrArg Fin.val hxy.1
      obtain rfl : jx = jy := eq_of_heq hxy.2
      exact f.injective (hx.trans hy.symm)

/-- Finite truncation for `completeBipartiteGraph (Fin r) ℕ`: any finite graph `F` contained in
`K_{r, ∞}` is contained in `K_{r, m}` for some `m ≥ 1`. -/
theorem exists_isContained_completeBipartite_fin_of_isContained_nat {W : Type*} [Finite W]
    {r : ℕ} {F : SimpleGraph W} (hsub : F ⊑ completeBipartiteGraph (Fin r) ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ F ⊑ completeBipartiteGraph (Fin r) (Fin m) := by
  have := Fintype.ofFinite W; obtain ⟨f⟩ := hsub
  let m : ℕ := max 1 (Finset.univ.sup fun w : W ↦ match f w with | .inl _ => 0 | .inr j => j + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_lt : ∀ (w : W) (j : ℕ), f w = .inr j → j < m := fun w j hw ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self j) ((Finset.le_sup (f := fun u : W ↦ match f u with
      | .inl _ => 0 | .inr n => n + 1) (Finset.mem_univ w)).trans_eq' (by simp [hw]) |>.trans
      (le_max_right _ _))
  let gfun : W → Fin r ⊕ Fin m := fun w ↦
    match f w with | .inl a => .inl a | .inr j => .inr ⟨j % m, Nat.mod_lt _ hm1⟩
  have hg_inl : ∀ {w a}, f w = .inl a → gfun w = .inl a := fun hw ↦ by simp [gfun, hw]
  have hg_inr : ∀ {w j} (hw : f w = .inr j), gfun w = .inr ⟨j, hm_lt w j hw⟩ := fun {w j} hw ↦ by
    simp [gfun, hw, Nat.mod_eq_of_lt (hm_lt w j hw)]
  refine ⟨m, hm1, ⟨⟨⟨gfun, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩⟩
  · have hadj := f.toHom.map_adj hxy; simp only [Copy.toHom_apply] at hadj
    cases hx : f x <;> cases hy : f y
    · rw [hx, hy] at hadj; simp at hadj
    · rw [hg_inl hx, hg_inr hy]; simp
    · rw [hg_inr hx, hg_inl hy]; simp
    · rw [hx, hy] at hadj; simp at hadj
  · change gfun x = gfun y at hxy; cases hx : f x <;> cases hy : f y
    · rw [hg_inl hx, hg_inl hy, Sum.inl.injEq] at hxy
      exact f.injective (hx.trans (congrArg Sum.inl hxy) |>.trans hy.symm)
    · rw [hg_inl hx, hg_inr hy] at hxy; simp at hxy
    · rw [hg_inr hx, hg_inl hy] at hxy; simp at hxy
    · rw [hg_inr hx, hg_inr hy, Sum.inr.injEq, Fin.ext_iff] at hxy
      exact f.injective (hx.trans (congrArg Sum.inr hxy) |>.trans hy.symm)

/-- Finite truncation for `completeBipartiteGraph (Fin (k + 1)) ℕ`: if it is not `ℱ`-free, then
some `F ∈ ℱ` embeds into `completeBipartiteGraph (Fin (k + 1)) (Fin m)` for some `m ≥ 1`. -/
theorem exists_isContained_completeBipartite_fin_of_not_familyFree_infinite {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hnot : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    ∃ F ∈ ℱ, ∃ m : ℕ, 1 ≤ m ∧ F.2 ⊑ completeBipartiteGraph (Fin (k + 1)) (Fin m) := by
  rw [familyFree_iff] at hnot; push Not at hnot; obtain ⟨F, hF, hcont⟩ := hnot
  obtain ⟨m, hm, hsub⟩ := exists_isContained_completeBipartite_fin_of_isContained_nat hcont
  exact ⟨F, hF, m, hm, hsub⟩

/-- Monotonicity of `completeBipartiteGraph (Fin k) (Fin m)` in `m`. -/
theorem completeBipartiteGraph_isContained_of_le {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    completeBipartiteGraph (Fin k) (Fin m₁) ⊑ completeBipartiteGraph (Fin k) (Fin m₂) := by
  refine ⟨⟨⟨Sum.map id (Fin.castLE hm), fun {x y} hxy ↦ ?_⟩,
    Function.injective_id.sumMap (Fin.castLE_injective hm)⟩⟩
  rcases x with a | b <;> rcases y with a' | b' <;> simp_all

/-- If `F` eventually avoids `K_{k, n - k}`, then `F` avoids `K_{k, m}` for every `m : ℕ`. -/
theorem free_completeBipartiteGraph_fin_of_eventually_free {W : Type*} {k : ℕ} {F : SimpleGraph W}
    (h : ∀ᶠ n in Filter.atTop, F.Free (completeBipartiteGraph (Fin k) (Fin (n - k)))) (m : ℕ) :
    F.Free (completeBipartiteGraph (Fin k) (Fin m)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  intro hsub; exact hN (max N (k + m)) (le_max_left _ _)
    (hsub.trans (completeBipartiteGraph_isContained_of_le (by omega)))

private lemma not_exists_indep_of_free_completeBipartite {W : Type*} [Fintype W] {k : ℕ}
    {F : SimpleGraph W} (hfree : F.Free (completeBipartiteGraph (Fin k) (Fin (Fintype.card W))))
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) (i₀ : Fin (k + 1)) (B : Finset W)
    (hB_out : ∀ w : W, w ∉ B → ∃ i : Fin (k + 1), f w = .inl i ∧ i ≠ i₀)
    (hB_ind : ∀ w₁ ∈ B, ∀ w₂ ∈ B, ¬ F.Adj w₁ w₂) : False := by
  classical
  have hcardL : (Finset.univ.erase i₀).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
  let eqvL : (Finset.univ.erase i₀ : Finset (Fin (k + 1))) ≃ Fin k :=
    (Finset.univ.erase i₀).equivFin.trans (finCongr hcardL)
  let leftIdx : W → Fin (k + 1) := fun w ↦ match f w with | .inl i => i | .inr _ => i₀
  have hleft : ∀ {w : W}, w ∉ B → leftIdx w ≠ i₀ ∧ f w = .inl (leftIdx w) := fun {w} hw ↦ by
    obtain ⟨i, hfw, hi⟩ := hB_out w hw; simp [leftIdx, hfw, hi]
  let gfun : W → Fin k ⊕ Fin (Fintype.card W) := fun w ↦
    if hw : w ∈ B then .inr (Fin.castLE (Finset.card_le_univ B) (B.equivFin ⟨w, hw⟩))
    else if hli : leftIdx w = i₀ then .inr ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩
    else .inl (eqvL ⟨leftIdx w, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩⟩)
  have hg_B : ∀ {w : W} (hw : w ∈ B),
      gfun w = .inr (Fin.castLE (Finset.card_le_univ B) (B.equivFin ⟨w, hw⟩)) :=
    fun hw ↦ by simp [gfun, hw]
  have hg_out : ∀ {w : W} (hw : w ∉ B),
      gfun w = .inl (eqvL ⟨leftIdx w, Finset.mem_erase.mpr ⟨(hleft hw).1, Finset.mem_univ _⟩⟩) :=
    fun hw ↦ by simp only [gfun, hw, ↓reduceDIte, (hleft hw).1]
  refine hfree ⟨⟨⟨gfun, fun {w₁ w₂} h12 ↦ ?_⟩, fun w₁ w₂ hgw ↦ ?_⟩⟩
  · by_cases h1 : w₁ ∈ B <;> by_cases h2 : w₂ ∈ B
    · exact (hB_ind w₁ h1 w₂ h2 h12).elim
    · rw [hg_B h1, hg_out h2]; simp
    · rw [hg_out h1, hg_B h2]; simp
    · have hadj := f.toHom.map_adj h12; simp only [Copy.toHom_apply] at hadj
      rw [(hleft h1).2, (hleft h2).2] at hadj; simp at hadj
  · change gfun w₁ = gfun w₂ at hgw
    by_cases h1 : w₁ ∈ B <;> by_cases h2 : w₂ ∈ B
    · rw [hg_B h1, hg_B h2, Sum.inr.injEq] at hgw
      exact congrArg Subtype.val (B.equivFin.injective (Fin.castLE_injective _ hgw))
    · rw [hg_B h1, hg_out h2] at hgw; simp at hgw
    · rw [hg_out h1, hg_B h2] at hgw; simp at hgw
    · rw [hg_out h1, hg_out h2, Sum.inl.injEq] at hgw
      exact f.injective ((hleft h1).2.trans
        (congrArg Sum.inl (congrArg Subtype.val (eqvL.injective hgw))) |>.trans (hleft h2).2.symm)

/-- Every left-part vertex `Sum.inl i` lies in the range of any copy `f` of `F` in `K_{k+1, ∞}`
when `F` avoids `K_{k, |V(F)|}`. -/
theorem inl_mem_range_of_copy_completeBipartite {W : Type*} [Fintype W] {k : ℕ}
    {F : SimpleGraph W} (hfree : F.Free (completeBipartiteGraph (Fin k) (Fin (Fintype.card W))))
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) (i : Fin (k + 1)) :
    Sum.inl i ∈ Set.range f := by
  classical
  by_contra hnot
  refine not_exists_indep_of_free_completeBipartite hfree f i
    (Finset.univ.filter fun w : W ↦ (f w).isRight) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ hadj ↦ ?_)
  · cases hfw : f w with
    | inl j => exact ⟨j, rfl, fun hij ↦ hnot ⟨w, hfw.trans (congrArg Sum.inl hij)⟩⟩
    | inr _ => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by simp [hfw]⟩) hw
  · have h1 := (Finset.mem_filter.mp hw₁).2; have h2 := (Finset.mem_filter.mp hw₂).2
    have hmap := f.toHom.map_adj hadj; simp only [Copy.toHom_apply] at hmap
    cases hf1 : f w₁ <;> cases hf2 : f w₂ <;> simp_all

/-- Every vertex mapped to `Sum.inl i` by a copy `f : F.Copy K_{k+1, ∞}` has degree at least `1`
when `F` avoids `K_{k, |V(F)|}`. -/
theorem one_le_degree_of_copy_completeBipartite_inl {W : Type*} [Fintype W] {k : ℕ}
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (hfree : F.Free (completeBipartiteGraph (Fin k) (Fin (Fintype.card W))))
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) {w₀ : W} {i₀ : Fin (k + 1)}
    (hw₀ : f w₀ = Sum.inl i₀) : 1 ≤ F.degree w₀ := by
  classical
  by_contra hlt; have hdeg0 : F.degree w₀ = 0 := by omega
  refine not_exists_indep_of_free_completeBipartite hfree f i₀
    (insert w₀ (Finset.univ.filter fun w : W ↦ (f w).isRight)) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ hadj ↦ ?_)
  · have hne : w ≠ w₀ := fun h ↦ hw (h ▸ Finset.mem_insert_self _ _)
    cases hfw : f w with
    | inl i => exact ⟨i, rfl, fun hii ↦ hne (f.injective (hfw.trans (congrArg Sum.inl hii) |>.trans
        hw₀.symm))⟩
    | inr _ => exact absurd (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, by simp [hfw]⟩)) hw
  · have hno_w₀ : ∀ v : W, ¬ F.Adj w₀ v := fun v hv ↦ by
      have hpos : 0 < F.degree w₀ := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset F w₀ v).mpr hv⟩
      omega
    rcases Finset.mem_insert.mp hw₁ with rfl | hw₁'
    · exact hno_w₀ w₂ hadj
    · rcases Finset.mem_insert.mp hw₂ with rfl | hw₂'
      · exact hno_w₀ w₁ hadj.symm
      · have h1 := (Finset.mem_filter.mp hw₁').2; have h2 := (Finset.mem_filter.mp hw₂').2
        have hmap := f.toHom.map_adj hadj; simp only [Copy.toHom_apply] at hmap
        cases hf1 : f w₁ <;> cases hf2 : f w₂ <;> simp_all

/-- The preimage of the left part under `f : F.Copy K_{k+1, ∞}` is an independent set in `F`. -/
theorem isIndepSet_preimage_inl_of_copy_completeBipartite {W : Type*} {k : ℕ}
    {F : SimpleGraph W} (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    F.IsIndepSet {w : W | (f w).isLeft} := by
  intro u _ v _ _ hadj
  have hmap := f.toHom.map_adj hadj; simp only [Copy.toHom_apply] at hmap
  cases hfu : f u <;> cases hfv : f v <;> simp_all

/-- Every neighbor of a left-part vertex under `f : F.Copy K_{k+1, ∞}` maps to the right part. -/
theorem isRight_of_adj_inl_of_copy_completeBipartite {W : Type*} {k : ℕ} {F : SimpleGraph W}
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) {w w' : W} {i : Fin (k + 1)}
    (hw : f w = Sum.inl i) (hadj : F.Adj w w') : (f w').isRight := by
  have hmap := f.toHom.map_adj hadj; simp only [Copy.toHom_apply] at hmap
  cases hfw' : f w' <;> simp_all

/-- Exactly `k + 1` vertices of `W` map to the left part under `f : F.Copy K_{k+1, ∞}` when `F`
avoids `K_{k, |V(F)|}`. -/
theorem card_filter_isLeft_of_copy_completeBipartite {W : Type*} [Fintype W] {k : ℕ}
    {F : SimpleGraph W} (hfree : F.Free (completeBipartiteGraph (Fin k) (Fin (Fintype.card W))))
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    (Finset.univ.filter fun w : W ↦ (f w).isLeft).card = k + 1 := by
  classical
  have hinl := inl_mem_range_of_copy_completeBipartite hfree f
  let pre : Fin (k + 1) → W := fun i ↦ Classical.choose (hinl i)
  have hpre : ∀ i : Fin (k + 1), f (pre i) = .inl i := fun i ↦ Classical.choose_spec (hinl i)
  have heq : Finset.univ.filter (fun w : W ↦ (f w).isLeft) = Finset.univ.image pre := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hw; cases hfw : f w with
      | inl i => exact ⟨i, f.injective ((hpre i).trans hfw.symm)⟩
      | inr _ => simp [hfw] at hw
    · rintro ⟨i, rfl⟩; simp [hpre i]
  have hpre_inj : Function.Injective pre := fun i j hij ↦ by
    have heq' := congrArg f hij; rw [hpre i, hpre j] at heq'; exact Sum.inl.inj heq'
  rw [heq, Finset.card_image_of_injective _ hpre_inj, Finset.card_univ, Fintype.card_fin]

/-- Minimum `F`-degree among the vertices mapped to the left part `Fin (k + 1)` by a copy
`f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)`. -/
noncomputable def copyLeftMinDegree {W : Type*} [Fintype W] {k : ℕ} (F : SimpleGraph W)
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) : ℕ := by
  classical
  exact if h : (Finset.univ.filter fun w : W ↦ (f w).isLeft).Nonempty
    then (Finset.univ.filter fun w : W ↦ (f w).isLeft).inf' h fun w ↦ F.degree w else 0

theorem copyLeftMinDegree_def {W : Type*} [Fintype W] {k : ℕ} (F : SimpleGraph W)
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    copyLeftMinDegree F f = (by
      classical
      exact if h : (Finset.univ.filter fun w : W ↦ (f w).isLeft).Nonempty
        then (Finset.univ.filter fun w : W ↦ (f w).isLeft).inf' h fun w ↦ F.degree w else 0) := by
  rfl

/-- If `F` avoids `K_{k, |V(F)|}`, then `1 ≤ copyLeftMinDegree F f`. -/
theorem one_le_copyLeftMinDegree {W : Type*} [Fintype W] {k : ℕ} {F : SimpleGraph W}
    (hfree : F.Free (completeBipartiteGraph (Fin k) (Fin (Fintype.card W))))
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) : 1 ≤ copyLeftMinDegree F f := by
  classical
  have hcard := card_filter_isLeft_of_copy_completeBipartite hfree f
  have hne : (Finset.univ.filter fun w : W ↦ (f w).isLeft).Nonempty := Finset.card_pos.mp (by omega)
  rw [copyLeftMinDegree_def, dite_eq_left_of_eq_true (eq_true hne)]
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := Finset.exists_mem_eq_inf' hne fun w ↦ F.degree w
  rw [hw₀_eq]; have hw₀_left := (Finset.mem_filter.mp hw₀_mem).2
  cases hfw₀ : f w₀ with
  | inl i₀ => exact one_le_degree_of_copy_completeBipartite_inl hfree f hfw₀
  | inr _ => simp [hfw₀] at hw₀_left

/-- `copyLeftMinDegree F f ≤ Fintype.card W`. -/
theorem copyLeftMinDegree_le_card {W : Type*} [Fintype W] {k : ℕ} (F : SimpleGraph W)
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    copyLeftMinDegree F f ≤ Fintype.card W := by
  classical
  rw [copyLeftMinDegree_def]; split_ifs with h
  · obtain ⟨w₀, _, hw₀_eq⟩ := Finset.exists_mem_eq_inf' h fun w ↦ F.degree w
    rw [hw₀_eq]; exact (F.degree_lt_card_verts w₀).le
  · exact Nat.zero_le _

/-- Degree bound for the right part of an `F`-free join `(⊤ : SimpleGraph (Fin k)).join X` in
terms of `copyLeftMinDegree F f`. -/
theorem degree_le_sub_one_of_free_join {W U : Type*} [Fintype W] [Fintype U] {k : ℕ}
    {F : SimpleGraph W} (hfree : F.Free (completeBipartiteGraph (Fin k) (Fin (Fintype.card W))))
    (f : F.Copy (completeBipartiteGraph (Fin (k + 1)) ℕ)) (X : SimpleGraph U)
    [DecidableRel X.Adj] (hjoin : F.Free ((⊤ : SimpleGraph (Fin k)).join X))
    (hsize : Fintype.card W ≤ Fintype.card U + k) (u : U) :
    X.degree u ≤ copyLeftMinDegree F f - 1 := by
  classical
  let L : Finset W := Finset.univ.filter fun w : W ↦ (f w).isLeft
  have hL_card : L.card = k + 1 := card_filter_isLeft_of_copy_completeBipartite hfree f
  have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w₀, hw₀_L, hw₀_min⟩ := Finset.exists_mem_eq_inf' hL_ne fun w ↦ F.degree w
  have hδ_eq : copyLeftMinDegree F f = F.degree w₀ := by
    rw [copyLeftMinDegree_def, dite_eq_left_of_eq_true (eq_true hL_ne), ← hw₀_min]
  rw [hδ_eq]; by_contra! hgt; have hdeg_le : F.degree w₀ ≤ X.degree u := by omega
  let L' : Finset W := L.erase w₀; let N₀ : Finset W := F.neighborFinset w₀
  let R : Finset W := Finset.univ \ L; let R_rem : Finset W := R \ N₀
  have hL'_card : L'.card = k := by rw [Finset.card_erase_of_mem hw₀_L, hL_card]; omega
  have hN₀_sub_R : N₀ ⊆ R := fun w hw ↦ by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ w, fun hwL ↦ ?_⟩
    have hadj := (mem_neighborFinset F w₀ w).mp hw
    have hL1 := (Finset.mem_filter.mp hw₀_L).2; have hL2 := (Finset.mem_filter.mp hwL).2
    cases hf1 : f w₀ with
    | inl i₀ => have hr := isRight_of_adj_inl_of_copy_completeBipartite f hf1 hadj
                cases hf2 : f w <;> simp_all
    | inr _ => simp [hf1] at hL1
  have hN₀_card : N₀.card = F.degree w₀ := F.card_neighborFinset_eq_degree w₀
  have hR_card : R.card + L.card = Fintype.card W := by
    rw [← Finset.card_univ (α := W)]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
  have hR_rem_card : R_rem.card + N₀.card = R.card := Finset.card_sdiff_add_card_eq_card hN₀_sub_R
  have hnb_card : N₀.card ≤ (X.neighborFinset u).card := by
    rwa [X.card_neighborFinset_eq_degree, hN₀_card]
  obtain ⟨S_nb, hS_nb_sub, hS_nb_card⟩ := Finset.exists_subset_card_eq hnb_card
  have hu_not_Snb : u ∉ S_nb := fun huS ↦ X.notMem_neighborFinset_self u (hS_nb_sub huS)
  let usedU : Finset U := insert u S_nb
  have husedU_card : usedU.card = 1 + N₀.card := by
    rw [Finset.card_insert_of_notMem hu_not_Snb, hS_nb_card, add_comm]
  let availU : Finset U := Finset.univ \ usedU
  have havailU_card : R_rem.card ≤ availU.card := by
    have hU : availU.card + usedU.card = Fintype.card U := by
      rw [← Finset.card_univ (α := U)]
      exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedU)
    omega
  let eqvL : L' ≃ Fin k := L'.equivFin.trans (finCongr hL'_card)
  let eqvNb : N₀ ≃ S_nb := N₀.equivFin.trans (S_nb.equivFinOfCardEq hS_nb_card).symm
  let embRem : R_rem ↪ availU := R_rem.equivFin.toEmbedding.trans
    ((Fin.castLEEmb havailU_card).trans availU.equivFin.symm.toEmbedding)
  let mapR : W → U := fun w ↦ if w = w₀ then u else if hN : w ∈ N₀ then (eqvNb ⟨w, hN⟩).1
    else if hRr : w ∈ R_rem then (embRem ⟨w, hRr⟩).1 else u
  let gfun : W → Fin k ⊕ U := fun w ↦ if hL' : w ∈ L' then .inl (eqvL ⟨w, hL'⟩) else .inr (mapR w)
  have hpartR : ∀ w : W, w ∉ L' → w = w₀ ∨ w ∈ N₀ ∨ w ∈ R_rem := fun w hwL' ↦ by
    by_cases hw₀ : w = w₀
    · exact Or.inl hw₀
    · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hl ↦
        hwL' (Finset.mem_erase.mpr ⟨hw₀, hl⟩)⟩
      by_cases hwN : w ∈ N₀ <;> [exact Or.inr (Or.inl hwN);
        exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hwR, hwN⟩))]
  have hm_w₀ : mapR w₀ = u := by simp [mapR]
  have hm_N : ∀ {w} (h : w ∈ N₀), mapR w = (eqvNb ⟨w, h⟩).1 := fun {w} h ↦ by
    have hne : w ≠ w₀ := fun h0 ↦ F.loopless.irrefl w₀ (h0 ▸ (mem_neighborFinset F w₀ w).mp h)
    simp [mapR, hne, h]
  have hm_Rr : ∀ {w} (h : w ∈ R_rem), mapR w = (embRem ⟨w, h⟩).1 := fun {w} h ↦ by
    have hne : w ≠ w₀ := fun h0 ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (h0 ▸ hw₀_L)
    simp [mapR, hne, (Finset.mem_sdiff.mp h).2, h]
  have hav_disj : ∀ x ∈ availU, x ≠ u ∧ x ∉ S_nb := fun x hx ↦ by
    have hnu := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun h ↦ hnu (h ▸ Finset.mem_insert_self u S_nb),
      fun h ↦ hnu (Finset.mem_insert_of_mem h)⟩
  have hg_L' : ∀ {w} (h : w ∈ L'), gfun w = .inl (eqvL ⟨w, h⟩) := fun h ↦ by simp [gfun, h]
  have hg_notL' : ∀ {w}, w ∉ L' → gfun w = .inr (mapR w) := fun h ↦ by simp [gfun, h]
  refine hjoin ⟨⟨⟨gfun, fun {w₁ w₂} h12 ↦ ?_⟩, fun w₁ w₂ hgw ↦ ?_⟩⟩
  · have hind := isIndepSet_preimage_inl_of_copy_completeBipartite f
    have hnot_both_L : ¬ (w₁ ∈ L ∧ w₂ ∈ L) := fun ⟨h1, h2⟩ ↦
      hind (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 h12.ne h12
    have hnot_both_R : ¬ (w₁ ∉ L ∧ w₂ ∉ L) := fun ⟨h1, h2⟩ ↦ by
      have hL1 : ¬ (f w₁).isLeft := fun hl ↦ h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hl⟩)
      have hL2 : ¬ (f w₂).isLeft := fun hl ↦ h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, hl⟩)
      have hmap := f.toHom.map_adj h12; simp only [Copy.toHom_apply] at hmap
      cases hf1 : f w₁ <;> cases hf2 : f w₂ <;> simp_all
    have hw₀_not_L' : w₀ ∉ L' := Finset.notMem_erase w₀ L
    have hnotL'_of_notL : ∀ {w}, w ∉ L → w ∉ L' := fun hw hl ↦ hw (Finset.mem_erase.mp hl).2
    by_cases h1 : w₁ ∈ L
    · have h2 : w₂ ∉ L := fun h2 ↦ hnot_both_L ⟨h1, h2⟩
      rw [hg_notL' (hnotL'_of_notL h2)]
      by_cases h10 : w₁ = w₀
      · subst h10; have hw₂_N₀ : w₂ ∈ N₀ := (mem_neighborFinset F w₁ w₂).mpr h12
        rw [hg_notL' hw₀_not_L', hm_w₀, hm_N hw₂_N₀, join_adj_inr]
        exact (X.mem_neighborFinset u _).mp (hS_nb_sub (eqvNb ⟨w₂, hw₂_N₀⟩).2)
      · rw [hg_L' (Finset.mem_erase.mpr ⟨h10, h1⟩)]; exact join_adj_inl_inr _ _
    · have h2 : w₂ ∈ L := by_contra fun h2 ↦ hnot_both_R ⟨h1, h2⟩
      rw [hg_notL' (hnotL'_of_notL h1)]
      by_cases h20 : w₂ = w₀
      · subst h20; have hw₁_N₀ : w₁ ∈ N₀ := (mem_neighborFinset F w₂ w₁).mpr h12.symm
        rw [hg_notL' hw₀_not_L', hm_w₀, hm_N hw₁_N₀, join_adj_inr]
        exact ((X.mem_neighborFinset u _).mp (hS_nb_sub (eqvNb ⟨w₁, hw₁_N₀⟩).2)).symm
      · rw [hg_L' (Finset.mem_erase.mpr ⟨h20, h2⟩)]; exact join_adj_inr_inl _ _
  · change gfun w₁ = gfun w₂ at hgw
    by_cases h1 : w₁ ∈ L' <;> by_cases h2 : w₂ ∈ L'
    · rw [hg_L' h1, hg_L' h2, Sum.inl.injEq] at hgw; exact congrArg Subtype.val (eqvL.injective hgw)
    · rw [hg_L' h1, hg_notL' h2] at hgw; simp at hgw
    · rw [hg_notL' h1, hg_L' h2] at hgw; simp at hgw
    · rw [hg_notL' h1, hg_notL' h2, Sum.inr.injEq] at hgw
      rcases hpartR w₁ h1 with rfl | h1' | h1' <;> rcases hpartR w₂ h2 with h2' | h2' | h2'
      · exact h2'.symm
      · rw [hm_w₀, hm_N h2'] at hgw; exact (hu_not_Snb (hgw ▸ (eqvNb ⟨w₂, h2'⟩).2)).elim
      · rw [hm_w₀, hm_Rr h2'] at hgw; exact ((hav_disj _ (embRem ⟨w₂, h2'⟩).2).1 hgw.symm).elim
      · subst h2'; rw [hm_N h1', hm_w₀] at hgw
        exact (hu_not_Snb (hgw.symm ▸ (eqvNb ⟨w₁, h1'⟩).2)).elim
      · rw [hm_N h1', hm_N h2'] at hgw
        exact congrArg Subtype.val (eqvNb.injective (Subtype.ext hgw))
      · rw [hm_N h1', hm_Rr h2'] at hgw
        exact ((hav_disj _ (embRem ⟨w₂, h2'⟩).2).2 (hgw ▸ (eqvNb ⟨w₁, h1'⟩).2)).elim
      · subst h2'; rw [hm_Rr h1', hm_w₀] at hgw
        exact ((hav_disj _ (embRem ⟨w₁, h1'⟩).2).1 hgw).elim
      · rw [hm_Rr h1', hm_N h2'] at hgw
        exact ((hav_disj _ (embRem ⟨w₁, h1'⟩).2).2 (hgw.symm ▸ (eqvNb ⟨w₂, h2'⟩).2)).elim
      · rw [hm_Rr h1', hm_Rr h2'] at hgw
        exact congrArg Subtype.val (embRem.injective (Subtype.ext hgw))

/-- **Left-part minimum degree and bounded-degree lemma for `K_k + X`**: if `F` embeds in
`K_{k + 1, ∞}` and avoids `K_{k, |V(F)|}`, then there exists `δ ≥ 1` (`δ ≤ |V(F)|`) such that
for any finite graph `X : SimpleGraph U` with `|V(F)| ≤ |U| + k`, `F`-freeness of `K_k + X`
forces `X.degree u ≤ δ - 1` for all `u : U`. -/
theorem exists_deg_bound_of_free_join {W : Type*} [Fintype W] {k : ℕ} {F : SimpleGraph W}
    (hsub : F ⊑ completeBipartiteGraph (Fin (k + 1)) ℕ)
    (hfree : F.Free (completeBipartiteGraph (Fin k) (Fin (Fintype.card W)))) :
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ Fintype.card W ∧
      ∀ {U : Type*} [Fintype U] (X : SimpleGraph U) [DecidableRel X.Adj],
        F.Free ((⊤ : SimpleGraph (Fin k)).join X) → Fintype.card W ≤ Fintype.card U + k →
          ∀ u : U, X.degree u ≤ δ - 1 := by
  obtain ⟨f⟩ := hsub
  exact ⟨copyLeftMinDegree F f, one_le_copyLeftMinDegree hfree f, copyLeftMinDegree_le_card F f,
    fun {U} _ X _ hjoin hsize u ↦ degree_le_sub_one_of_free_join hfree f X hjoin hsize u⟩

/-- Corollary of `exists_deg_bound_of_free_join` from eventual freeness of `K_{k, n - k}`. -/
theorem exists_deg_bound_of_free_join_of_eventually {W : Type*} [Fintype W] {k : ℕ}
    {F : SimpleGraph W} (hsub : F ⊑ completeBipartiteGraph (Fin (k + 1)) ℕ)
    (hfree : ∀ᶠ n in Filter.atTop, F.Free (completeBipartiteGraph (Fin k) (Fin (n - k)))) :
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ Fintype.card W ∧
      ∀ {U : Type*} [Fintype U] (X : SimpleGraph U) [DecidableRel X.Adj],
        F.Free ((⊤ : SimpleGraph (Fin k)).join X) → Fintype.card W ≤ Fintype.card U + k →
          ∀ u : U, X.degree u ≤ δ - 1 :=
  exists_deg_bound_of_free_join hsub
    (free_completeBipartiteGraph_fin_of_eventually_free hfree (Fintype.card W))

private lemma card_edgeFinset_le_maxDegree_add_of_copy_join_one {W U : Type*} [Fintype W]
    [Fintype U] {F : SimpleGraph W} [DecidableRel F.Adj] {X : SimpleGraph U} [DecidableRel X.Adj]
    (f : F.Copy ((⊤ : SimpleGraph (Fin 1)).join X)) :
    F.edgeFinset.card ≤ F.maxDegree + X.edgeFinset.card := by
  classical
  let E₁ : Finset (Sym2 W) := F.edgeFinset.filter fun e ↦ ∃ w ∈ e, f w = .inl 0
  let E₂ : Finset (Sym2 W) := F.edgeFinset \ E₁
  have hsplit : E₂.card + E₁.card = F.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hE₁ : E₁.card ≤ F.maxDegree := by
    by_cases hex : ∃ w₀ : W, f w₀ = .inl 0
    · obtain ⟨w₀, hw₀⟩ := hex
      exact (Finset.card_le_card fun e he ↦ by
        obtain ⟨heF, w, hwe, hfw⟩ := Finset.mem_filter.mp he
        obtain rfl : w = w₀ := f.injective (hfw.trans hw₀.symm)
        exact F.mem_incidenceFinset.mpr ⟨F.mem_edgeFinset.mp heF, hwe⟩).trans
        ((F.card_incidenceFinset_eq_degree w₀).le.trans (F.degree_le_maxDegree w₀))
    · have hemp : E₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        obtain ⟨_, w, _, hfw⟩ := Finset.mem_filter.mp he; exact hex ⟨w, hfw⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  let embW : Sym2 W ↪ Sym2 (Fin 1 ⊕ U) := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  let embU : Sym2 U ↪ Sym2 (Fin 1 ⊕ U) := ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  have hE₂ : E₂.card ≤ X.edgeFinset.card := by
    calc E₂.card = (E₂.map embW).card := (Finset.card_map embW).symm
      _ ≤ (X.edgeFinset.map embU).card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨heF, he1⟩ := Finset.mem_sdiff.mp he
        induction e using Sym2.ind with | _ u v =>
        have hadjJ := f.toHom.map_adj (F.mem_edgeFinset.mp heF)
        simp only [Copy.toHom_apply] at hadjJ
        cases hfu : f u with
        | inl i => obtain rfl : i = 0 := Subsingleton.elim i 0
                   exact (he1 (Finset.mem_filter.mpr ⟨heF, u, Sym2.mem_mk_left u v, hfu⟩)).elim
        | inr a => cases hfv : f v with
          | inl i => obtain rfl : i = 0 := Subsingleton.elim i 0
                     exact (he1 (Finset.mem_filter.mpr ⟨heF, v, Sym2.mem_mk_right u v, hfv⟩)).elim
          | inr b =>
            rw [hfu, hfv, join_adj_inr] at hadjJ
            exact Finset.mem_map.mpr ⟨s(a, b), X.mem_edgeFinset.mpr hadjJ, by
              simp [embW, embU, hfu, hfv]⟩
      _ = X.edgeFinset.card := Finset.card_map embU
  omega

/-- Non-vacuity witness for `exists_deg_bound_of_free_join` on `F = K_{2, 2}` (`k = 1`): `K_{2, 2}`
embeds into `K_{2, ∞}`, avoids `K_{1, 4}`, and avoids `joinTopEdgeBot 1 4`, witnessing
`∀ u : Fin 4, (edgePlusBot 4).degree u ≤ 1`. -/
theorem leftMinDegree_c4_join_witness :
    let F := completeBipartiteGraph (Fin 2) (Fin 2)
    F ⊑ completeBipartiteGraph (Fin 2) ℕ ∧
      F.Free (completeBipartiteGraph (Fin 1) (Fin 4)) ∧
      F.Free (joinTopEdgeBot 1 4) ∧
      ∀ u : Fin 4, (edgePlusBot 4).degree u ≤ 1 := by
  classical
  intro F
  have hF_e : F.edgeFinset.card = 4 := by
    rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, coe_edgeFinset,
      encard_edgeSet_completeBipartiteGraph]; norm_num
  have hF_d : F.maxDegree ≤ 2 := maxDegree_le_of_forall_degree_le _ _ fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    rcases v with a | b
    · exact (Finset.card_le_card (t := Finset.univ.image Sum.inr) fun w hw ↦ by
        rw [mem_neighborFinset] at hw; cases hw' : w with
        | inl _ => simp [F, hw'] at hw
        | inr y => exact Finset.mem_image_of_mem _ (Finset.mem_univ y)).trans
        (Finset.card_image_le.trans (by simp))
    · exact (Finset.card_le_card (t := Finset.univ.image Sum.inl) fun w hw ↦ by
        rw [mem_neighborFinset] at hw; cases hw' : w with
        | inl x => exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
        | inr _ => simp [F, hw'] at hw).trans (Finset.card_image_le.trans (by simp))
  refine ⟨⟨⟨⟨Sum.map id Fin.val, fun {x y} hxy ↦ by
      dsimp only [F] at hxy; rcases x with a | b <;> rcases y with a' | b' <;> simp_all⟩,
    Function.injective_id.sumMap Fin.val_injective⟩⟩, ?_, ?_,
    fun u ↦ ((edgePlusBot 4).degree_le_maxDegree u).trans (maxDegree_edgePlusBot_le_one 4)⟩
  · intro ⟨f⟩
    have h := card_edgeFinset_le_maxDegree_add_of_copy_join_one
      ((Copy.ofLE _ _ (completeBipartiteGraph_le_join_top 1 (⊥ : SimpleGraph (Fin 4)))).comp f)
    have hbot : ∀ g : Fintype (⊥ : SimpleGraph (Fin 4)).edgeSet, (@edgeFinset _ _ g).card = 0 :=
      fun g ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        induction e using Sym2.ind; exact mem_edgeFinset.mp he)
    rw [hbot _] at h; omega
  · intro ⟨f⟩
    have h := card_edgeFinset_le_maxDegree_add_of_copy_join_one (X := edgePlusBot 4) f
    have hepb : (edgePlusBot 4).edgeFinset.card = 1 := card_edgeFinset_edgePlusBot_of_le (by decide)
    omega

end Papers.arxiv_2401_07266
