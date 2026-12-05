module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Hui Lei,
   Anders Yeo, Yacong Zhou, "Number of Subgraphs and Their Converses in Tournaments and New
   Digraph Polynomials", arXiv:2407.17051, https://arxiv.org/abs/2407.17051v1, DOI:
   https://doi.org/10.1002/jgt.23257. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17051.DoubleStar

import Papers.arxiv_2407_17051.Polynomial

/-!
# Converse Invariance for Trees of Diameter at Most Three (Sections 4 and 5)

This module formalizes Corollary `\ref{star}`, Theorem `\ref{tree3}`, and Section 5
(Conjecture `\ref{ctrees}`, recursive bridge-mirroring from oriented paths, branching
specializations, and non-vacuity witnesses) of Ai–Gutin–Lei–Yeo–Zhou (`arXiv:2407.17051v1`,
DOI `10.1002/jgt.23257`), reusing Theorem `\ref{doublestar}` from
`Papers.arxiv_2407_17051.DoubleStar`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17051`:

- `isConverseInvariant_iff_nonempty_antiAut_of_starGraph`,
  `isConverseInvariant_orientedStar_iff_nonempty_antiAut`
- `isConverseInvariant_iff_of_diam_le_three_not_isPath`
- `IsBridgeMirrorFromPath`,
  `iso_isBridgeMirrorFromPath_iff`, `isOrientedPath_isBridgeMirrorFromPath`,
  `IsBridgeMirrorFromPath.bridgeMirror`, `isBridgeMirrorFromPath_reverse_iff`,
  `IsBridgeMirrorFromPath.reverse`, `IsBridgeMirrorFromPath.finite`,
  `IsBridgeMirrorFromPath.isOriented`, `IsBridgeMirrorFromPath.isTree`,
  `IsBridgeMirrorFromPath.isConverseInvariant`,
  `isBridgeMirrorFromPath_figTwoDigraph`,
  `isBridgeMirrorFromPath_figTwoConverseDigraph`
- `ConjectureTrees`, `conjectureTrees_def`,
  `isConverseInvariant_of_antiAut_or_isBridgeMirrorFromPath`,
  `conjectureTrees_of_diam_le_three`,
  `IsOutBranching.isEmpty_antiAut`, `IsInBranching.isEmpty_antiAut`,
  `conjectureTrees_isOutBranching`, `conjectureTrees_isInBranching`
- Non-vacuity witnesses: `figTwoDigraph_treesDiamThree_witness`,
  `orientedStar_three_three_witness`, `orientedStar_four_two_witness`

## Source correspondence

- `main.tex` (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`):
  - Section 4, Corollary `\ref{star}`:
    `isConverseInvariant_iff_nonempty_antiAut_of_starGraph`,
    `isConverseInvariant_orientedStar_iff_nonempty_antiAut`.
  - Section 1, Theorem `\ref{tree3}`: `isConverseInvariant_iff_of_diam_le_three_not_isPath`.
  - Section 5, Conjecture `\ref{ctrees}` & branching discussion: `IsBridgeMirrorFromPath`,
    `ConjectureTrees`, `isConverseInvariant_of_antiAut_or_isBridgeMirrorFromPath`,
    `conjectureTrees_of_diam_le_three`, `conjectureTrees_isOutBranching`,
    `conjectureTrees_isInBranching`.

## Formalization Notes

- For the Case 3 (`b = 1`) proof repair of Theorem `\ref{doublestar}`, see
  `Papers/arxiv_2407_17051/DoubleStar.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2407_17051

open Finset Function Digraph

/-! ### Section 1: Internal Helpers and Corollary `\ref{star}` -/

section StarCorollary

variable {V : Type*}

private lemma two_mul_lt_two_pow_star {d : ℕ} (hd : 3 ≤ d) : 2 * d < 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hd with hk | hk
    · have hk2 : k = 2 := by omega
      subst hk2; decide
    · have h1 := ih (by omega); have h2 : 2 < 2 ^ k := by omega
      rw [pow_succ']; omega

private lemma card_filter_out_eq_star [Fintype V] (D : Digraph V) (c : V)
    [DecidablePred fun w ↦ D.Adj c w] : #{w : V | D.Adj c w} = D.outDegree c := by
  rw [outDegree_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp

private lemma card_filter_in_eq_star [Fintype V] (D : Digraph V) (c : V)
    [DecidablePred fun w ↦ D.Adj w c] : #{w : V | D.Adj w c} = D.inDegree c := by
  rw [inDegree_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp

private lemma degree_pathGraph_le_two {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (SimpleGraph.pathGraph n).degree i ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (SimpleGraph.pathGraph n).neighborFinset i ⊆
      ({⟨min (i.val + 1) (n - 1), by omega⟩, ⟨i.val - 1, by omega⟩} : Finset (Fin n)) := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hj
    rcases hj with h | h
    · refine Finset.mem_insert.mpr (.inl (Fin.ext ?_)); dsimp; omega
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ?_)); dsimp; omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma starGraph_antiAut_of_outDegree_eq_inDegree [Fintype V] {c : V} {D : Digraph V}
    (hD : D.IsOrientationOf (SimpleGraph.starGraph c))
    (heq : D.outDegree c = D.inDegree c) : Nonempty D.AntiAut := by
  classical
  have hcard : Fintype.card {x : V // D.Adj c x} = Fintype.card {x : V // D.Adj x c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_out_eq_star,
      card_filter_in_eq_star, heq]
  let e : {x : V // D.Adj c x} ≃ {x : V // D.Adj x c} := Fintype.equivOfCardEq hcard
  have hdisj : ∀ x : V, ¬ (D.Adj c x ∧ D.Adj x c) := fun x ⟨h1, h2⟩ ↦ hD.isOriented h1 h2
  have hcov : ∀ {x : V}, x ≠ c → ¬ D.Adj c x → D.Adj x c := fun hx hncx ↦
    (hD.adj_or_adj_of_adj (SimpleGraph.starGraph_center_adj hx.symm)).resolve_left hncx
  let f : V → V := fun x ↦
    if hx : x = c then c else if hcx : D.Adj c x then (e ⟨x, hcx⟩).1
    else (e.symm ⟨x, hcov hx hcx⟩).1
  have hf_c : f c = c := by simp [f]
  have hf_out : ∀ {x : V} (hcx : D.Adj c x), f x = (e ⟨x, hcx⟩).1 := fun {x} hcx ↦ by
    simp [f, (hD.isLoopless.ne_of_adj hcx).symm, hcx]
  have hf_in : ∀ {x : V} (hxc : D.Adj x c), f x = (e.symm ⟨x, hxc⟩).1 := fun {x} hxc ↦ by
    have hncx : ¬ D.Adj c x := fun hcx ↦ hdisj _ ⟨hcx, hxc⟩
    simp [f, hD.isLoopless.ne_of_adj hxc, hncx]
  have hf_invol : Function.Involutive f := by
    intro x; by_cases hx : x = c
    · subst hx; simp [hf_c]
    · by_cases hcx : D.Adj c x
      · rw [hf_out hcx, hf_in (e ⟨x, hcx⟩).2]; simp
      · rw [hf_in (hcov hx hcx), hf_out (e.symm ⟨x, hcov hx hcx⟩).2]; simp
  have hmap : ∀ {x y : V}, D.Adj x y → D.Adj (f y) (f x) := by
    intro x y hxy
    rcases (SimpleGraph.starGraph_adj).mp (hD.adj_of_adj hxy) with ⟨_, rfl | rfl⟩
    · rw [hf_c, hf_out hxy]; exact (e ⟨y, hxy⟩).2
    · rw [hf_c, hf_in hxy]; exact (e.symm ⟨x, hxy⟩).2
  refine ⟨⟨hf_invol.toPerm f, fun {x y} ↦ ?_⟩⟩
  change D.Adj (f y) (f x) ↔ D.Adj x y
  exact ⟨fun h ↦ by have h' := hmap h; rwa [hf_invol x, hf_invol y] at h', hmap⟩

/-- An orientation `D` of a star graph `SimpleGraph.starGraph c` on `V` with `4 ≤ Fintype.card V`
(center degree at least `3`) is converse invariant if and only if `D` admits an anti-automorphism
(`D ≅ -D`). -/
theorem isConverseInvariant_iff_nonempty_antiAut_of_starGraph [Fintype V] {c : V}
    {D : Digraph V} (hD : D.IsOrientationOf (SimpleGraph.starGraph c))
    (hd : 4 ≤ Fintype.card V) :
    D.IsConverseInvariant ↔ Nonempty D.AntiAut := by
  classical
  refine ⟨fun hci ↦ ?_, fun hanti ↦ isConverseInvariant_of_nonempty_antiAut hD.isOriented hanti⟩
  have hsum_c : D.outDegree c + D.inDegree c = Fintype.card V - 1 := by
    rw [hD.outDegree_add_inDegree c, SimpleGraph.degree_starGraph_center]
  have hleaf : ∀ v : V, v ≠ c → D.outDegree v + D.inDegree v = 1 := fun v hv ↦ by
    rw [hD.outDegree_add_inDegree v, SimpleGraph.degree_starGraph_of_ne_center hv]
  have hterm_in : ∀ v : V,
      (if D.inDegree v = 0 then 2 ^ D.outDegree v else 0) =
        (if v = c ∧ D.inDegree c = 0 then 2 ^ D.outDegree c else 0) +
          (if D.Adj v c then 2 else 0) := fun v ↦ by
    by_cases hvc : v = c
    · subst hvc; by_cases h0 : D.inDegree v = 0 <;> simp [h0, hD.isLoopless.not_adj_self]
    · have hl := hleaf v hvc
      by_cases hadj : D.Adj v c
      · have hpos : 0 < D.outDegree v := outDegree_pos_of_adj hadj
        simp [hvc, hadj, show D.inDegree v = 0 by omega, show D.outDegree v = 1 by omega]
      · have hcv : D.Adj c v :=
          (hD.adj_or_adj_of_adj (SimpleGraph.starGraph_center_adj (Ne.symm hvc))).resolve_right hadj
        have hpos : 0 < D.inDegree v := inDegree_pos_of_adj hcv
        simp [hvc, hadj, show D.inDegree v ≠ 0 by omega]
  have hterm_out : ∀ v : V,
      (if D.outDegree v = 0 then 2 ^ D.inDegree v else 0) =
        (if v = c ∧ D.outDegree c = 0 then 2 ^ D.inDegree c else 0) +
          (if D.Adj c v then 2 else 0) := fun v ↦ by
    by_cases hvc : v = c
    · subst hvc; by_cases h0 : D.outDegree v = 0 <;> simp [h0, hD.isLoopless.not_adj_self]
    · have hl := hleaf v hvc
      by_cases hadj : D.Adj c v
      · have hpos : 0 < D.inDegree v := inDegree_pos_of_adj hadj
        simp [hvc, hadj, show D.outDegree v = 0 by omega, show D.inDegree v = 1 by omega]
      · have hvc_a : D.Adj v c :=
          (hD.adj_or_adj_of_adj (SimpleGraph.starGraph_center_adj (Ne.symm hvc))).resolve_left hadj
        have hpos : 0 < D.outDegree v := outDegree_pos_of_adj hvc_a
        simp [hvc, hadj, show D.outDegree v ≠ 0 by omega]
  have hbal := isConverseInvariant_sum_two_pow_outDegree_eq_inDegree hci
  simp_rw [Finset.sum_filter, hterm_in, hterm_out, Finset.sum_add_distrib, Finset.sum_ite] at hbal
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul] at hbal
  have hc_in : #{v : V | v = c ∧ D.inDegree c = 0} = if D.inDegree c = 0 then 1 else 0 := by
    by_cases h0 : D.inDegree c = 0
    · simp only [h0, and_true, ↓reduceIte]
      rw [show Finset.univ.filter (fun v : V ↦ v = c) = {c} by ext; simp, Finset.card_singleton]
    · simp [h0]
  have hc_out : #{v : V | v = c ∧ D.outDegree c = 0} = if D.outDegree c = 0 then 1 else 0 := by
    by_cases h0 : D.outDegree c = 0
    · simp only [h0, and_true, ↓reduceIte]
      rw [show Finset.univ.filter (fun v : V ↦ v = c) = {c} by ext; simp, Finset.card_singleton]
    · simp [h0]
  rw [hc_in, hc_out, card_filter_in_eq_star, card_filter_out_eq_star] at hbal
  have hlt := two_mul_lt_two_pow_star (by omega : 3 ≤ Fintype.card V - 1)
  by_cases hin0 : D.inDegree c = 0
  · have hout_eq : D.outDegree c = Fintype.card V - 1 := by omega
    simp only [hin0, ↓reduceIte, show D.outDegree c ≠ 0 by omega, one_mul, zero_mul,
      zero_add] at hbal
    rw [hout_eq] at hbal; omega
  · by_cases hout0 : D.outDegree c = 0
    · have hin_eq : D.inDegree c = Fintype.card V - 1 := by omega
      simp only [hin0, hout0, ↓reduceIte, zero_mul, one_mul, zero_add] at hbal
      rw [hin_eq] at hbal; omega
    · simp only [hin0, hout0, ↓reduceIte, zero_mul, zero_add] at hbal
      exact starGraph_antiAut_of_outDegree_eq_inDegree hD (by omega)

/-- For `3 ≤ d`, `orientedStar d i` is converse invariant if and only if it admits an
anti-automorphism. -/
theorem isConverseInvariant_orientedStar_iff_nonempty_antiAut {d i : ℕ} (hd : 3 ≤ d) :
    (orientedStar d i).IsConverseInvariant ↔ Nonempty (orientedStar d i).AntiAut :=
  isConverseInvariant_iff_nonempty_antiAut_of_starGraph
    (orientedStar_isOrientationOf_starGraph d i) (by simp; omega)

end StarCorollary

/-! ### Section 2: Theorem `\ref{tree3}` (Trees of Diameter at Most Three) -/

section TreeDiamLeThree

variable {V : Type*}

/-- An orientation `D` of a finite tree of diameter at most `3` that is not a path is converse
invariant if and only if `D` admits an anti-automorphism (`D ≅ -D`), or `D` or `D.reverse` is
isomorphic to `figTwoDigraph`. -/
theorem isConverseInvariant_iff_of_diam_le_three_not_isPath [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hT : D.toSimpleGraphInclusive.IsTree)
    (hdiam : D.toSimpleGraphInclusive.diam ≤ 3)
    (hnpath : ¬ Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    D.IsConverseInvariant ↔
      Nonempty D.AntiAut ∨ Nonempty (D.Iso figTwoDigraph) ∨
        Nonempty (D.reverse.Iso figTwoDigraph) := by
  classical
  rcases eq_or_lt_of_le hdiam with h3 | hle2
  · rw [isConverseInvariant_iff_of_diam_eq_three_not_isPath hD hT h3 hnpath]
    rw [← figTwoDigraph_def, ← figTwoConverseDigraph_def]
    refine or_congr_right (or_congr_right ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨ψ⟩ ↦ ?_⟩)
    · exact ⟨φ.reverse.trans figTwoDigraphReverseIso.reverse.symm⟩
    · exact ⟨ψ.reverse.trans figTwoDigraphReverseIso⟩
  · have hle2' : D.toSimpleGraphInclusive.diam ≤ 2 := by omega
    obtain ⟨c, d, hd3, hG, hcard, -⟩ :=
      isTree_not_isPath_of_diam_le_two_imp_star hT hle2' hnpath
    have hDO : D.IsOrientationOf (SimpleGraph.starGraph c) := isOrientationOf_iff.mpr ⟨hD, hG⟩
    rw [isConverseInvariant_iff_nonempty_antiAut_of_starGraph hDO (by omega)]
    have hno1 : ¬ Nonempty (D.Iso figTwoDigraph) := by
      rintro ⟨φ⟩
      have h1 : D.totalDegree (φ.symm (.inl none)) = 3 := by
        have ht := iso_totalDegree_eq (D := figTwoDigraph) (E := D) φ.symm (.inl none)
        rw [ht, figTwoDigraph_def]; simp
      have h2 : D.totalDegree (φ.symm (.inr none)) = 3 := by
        have ht := iso_totalDegree_eq (D := figTwoDigraph) (E := D) φ.symm (.inr none)
        rw [ht, figTwoDigraph_def]; simp
      have hne : φ.symm (.inl none) ≠ φ.symm (.inr none) := φ.symm.injective.ne (by simp)
      have hdeg_le : ∀ w : V, w ≠ c → D.totalDegree w = 1 := fun w hw ↦ by
        rw [totalDegree_def, hDO.outDegree_add_inDegree w,
          SimpleGraph.degree_starGraph_of_ne_center hw]
      by_cases hc1 : φ.symm (.inl none) = c
      · have := hdeg_le _ (hc1 ▸ hne.symm); omega
      · have := hdeg_le _ hc1; omega
    have hno2 : ¬ Nonempty (D.reverse.Iso figTwoDigraph) := by
      rintro ⟨ψ⟩
      have h1 : D.reverse.totalDegree (ψ.symm (.inl none)) = 3 := by
        have ht :=
          iso_totalDegree_eq (D := figTwoDigraph) (E := D.reverse) ψ.symm (.inl none)
        rw [ht, figTwoDigraph_def]; simp
      have h2 : D.reverse.totalDegree (ψ.symm (.inr none)) = 3 := by
        have ht :=
          iso_totalDegree_eq (D := figTwoDigraph) (E := D.reverse) ψ.symm (.inr none)
        rw [ht, figTwoDigraph_def]; simp
      have hne : ψ.symm (.inl none) ≠ ψ.symm (.inr none) := ψ.symm.injective.ne (by simp)
      have hdeg_le : ∀ w : V, w ≠ c → D.reverse.totalDegree w = 1 := fun w hw ↦ by
        rw [totalDegree_reverse, totalDegree_def, hDO.outDegree_add_inDegree w,
          SimpleGraph.degree_starGraph_of_ne_center hw]
      by_cases hc1 : ψ.symm (.inl none) = c
      · have := hdeg_le _ (hc1 ▸ hne.symm); omega
      · have := hdeg_le _ hc1; omega
    simp [hno1, hno2]

end TreeDiamLeThree

end Papers.arxiv_2407_17051

end

/-! ### Section 3: Recursive Bridge-Mirror Closure and Conjecture `\ref{ctrees}` (Section 5) -/

public section

namespace Papers.arxiv_2407_17051

open Finset Function Digraph

private inductive IsBridgeMirrorFromPathBase : ∀ {V : Type}, Digraph V → Prop
  | of_isOrientedPath {V : Type} [Fintype V] {P : Digraph V} :
      P.IsOrientedPath → IsBridgeMirrorFromPathBase P
  | bridgeMirror {V : Type} {D : Digraph V} (u : V) :
      IsBridgeMirrorFromPathBase D → IsBridgeMirrorFromPathBase (bridgeMirror D u)

/-- A digraph `D` satisfies `IsBridgeMirrorFromPath` if it is isomorphic to a digraph obtained by
applying zero or more bridge-mirroring operations starting from a finite oriented path. -/
def IsBridgeMirrorFromPath {V : Type*} (D : Digraph V) : Prop :=
  ∃ (W : Type) (E : Digraph W), IsBridgeMirrorFromPathBase E ∧ Nonempty (E.Iso D)

private lemma isBridgeMirrorFromPath_def {V : Type*} (D : Digraph V) :
    IsBridgeMirrorFromPath D =
      ∃ (W : Type) (E : Digraph W), IsBridgeMirrorFromPathBase E ∧ Nonempty (E.Iso D) := rfl

end Papers.arxiv_2407_17051

end

@[expose] public section

namespace Papers.arxiv_2407_17051

open Finset Function Digraph

section BridgeMirrorClosure

variable {V : Type*}

private def iso_toSimpleGraphInclusive {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv,
      φ.injective.ne_iff, φ.map_rel_iff]

/-- Isomorphism invariance of `IsBridgeMirrorFromPath`. -/
theorem iso_isBridgeMirrorFromPath_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : IsBridgeMirrorFromPath D ↔ IsBridgeMirrorFromPath E := by
  rw [isBridgeMirrorFromPath_def, isBridgeMirrorFromPath_def]
  exact ⟨fun ⟨U, F, hF, ⟨ψ⟩⟩ ↦ ⟨U, F, hF, ⟨ψ.trans φ⟩⟩,
    fun ⟨U, F, hF, ⟨ψ⟩⟩ ↦ ⟨U, F, hF, ⟨ψ.trans φ.symm⟩⟩⟩

/-- Every finite oriented path belongs to `IsBridgeMirrorFromPath`. -/
theorem isOrientedPath_isBridgeMirrorFromPath {V : Type*} [Fintype V] {P : Digraph V}
    (hP : P.IsOrientedPath) : IsBridgeMirrorFromPath P := by
  let e := Fintype.equivFin V
  let P' := P.mapEquiv e
  have φ : P.Iso P' := P.isoMapEquiv e
  have hP' : P'.IsOrientedPath := φ.isOrientedPath_iff.mp hP
  exact (iso_isBridgeMirrorFromPath_iff φ).mpr
    ⟨Fin (Fintype.card V), P', .of_isOrientedPath hP', ⟨RelIso.refl _⟩⟩

/-- `IsBridgeMirrorFromPath` is closed under bridge-mirroring at any vertex. -/
theorem IsBridgeMirrorFromPath.bridgeMirror {V : Type*} {D : Digraph V}
    (hD : IsBridgeMirrorFromPath D) (u : V) :
    IsBridgeMirrorFromPath (Papers.arxiv_2407_17051.bridgeMirror D u) := by
  obtain ⟨W, E, hE, ⟨φ⟩⟩ := hD
  refine ⟨W ⊕ W, Papers.arxiv_2407_17051.bridgeMirror E (φ.symm u),
    .bridgeMirror (φ.symm u) hE, ⟨?_⟩⟩
  simpa using iso_bridgeMirror φ (φ.symm u)

private theorem IsBridgeMirrorFromPath.induction
    {motive : ∀ {W : Type}, Digraph W → Prop}
    (of_isOrientedPath : ∀ {W : Type} [Fintype W] {P : Digraph W},
      P.IsOrientedPath → motive P)
    (bridgeMirror_step : ∀ {W : Type} {E : Digraph W} (u : W),
      IsBridgeMirrorFromPath E → motive E → motive (Papers.arxiv_2407_17051.bridgeMirror E u))
    (iso : ∀ {W₁ W₂ : Type} {E₁ : Digraph W₁} {E₂ : Digraph W₂},
      E₁.Iso E₂ → motive E₁ → motive E₂)
    {V : Type} {D : Digraph V} (hD : IsBridgeMirrorFromPath D) :
    motive D := by
  have hbase : ∀ {W : Type} {E : Digraph W}, IsBridgeMirrorFromPathBase E →
      IsBridgeMirrorFromPath E ∧ motive E := by
    intro W E hE
    induction hE with
    | of_isOrientedPath hP => exact ⟨isOrientedPath_isBridgeMirrorFromPath hP, of_isOrientedPath hP⟩
    | bridgeMirror u _ ih => exact ⟨ih.1.bridgeMirror u, bridgeMirror_step u ih.1 ih.2⟩
  obtain ⟨W, E, hE, ⟨φ⟩⟩ := hD
  exact iso φ (hbase hE).2

/-- Every digraph in `IsBridgeMirrorFromPath` has a finite vertex type. -/
theorem IsBridgeMirrorFromPath.finite {D : Digraph V}
    (hD : IsBridgeMirrorFromPath D) : Finite V := by
  have hbase : ∀ {W : Type} {E : Digraph W}, IsBridgeMirrorFromPathBase E → Finite W := by
    intro W E hE
    induction hE with
    | of_isOrientedPath _ => infer_instance
    | bridgeMirror _ _ ih => exact inferInstance
  obtain ⟨W, E, hE, ⟨φ⟩⟩ := hD
  have hfin : Finite W := hbase hE
  let ⟨n, ⟨e⟩⟩ := @Finite.exists_equiv_fin W hfin
  exact Finite.of_equiv (Fin n) (e.symm.trans φ.toEquiv)

/-- Every digraph in `IsBridgeMirrorFromPath` is oriented (asymmetric). -/
theorem IsBridgeMirrorFromPath.isOriented {D : Digraph V}
    (hD : IsBridgeMirrorFromPath D) : D.IsOriented := by
  obtain ⟨W, E, hE, ⟨φ⟩⟩ := hD
  have hE' : IsBridgeMirrorFromPath E := ⟨W, E, hE, ⟨RelIso.refl _⟩⟩
  refine (φ.isOriented_iff).mp ?_
  refine IsBridgeMirrorFromPath.induction (fun hP ↦ hP.isOriented)
    (fun u _ ih ↦ bridgeMirror_isOriented ih u) (fun ψ ih ↦ ψ.isOriented_iff.mp ih) hE'

/-- Every nonempty digraph in `IsBridgeMirrorFromPath` has a tree as its inclusive underlying
simple graph. -/
theorem IsBridgeMirrorFromPath.isTree [Nonempty V] {D : Digraph V}
    (hD : IsBridgeMirrorFromPath D) : D.toSimpleGraphInclusive.IsTree := by
  have hbase : ∀ {W : Type} {E : Digraph W}, IsBridgeMirrorFromPathBase E →
      Nonempty W → E.toSimpleGraphInclusive.IsTree := by
    intro W E hE
    induction hE with
    | @of_isOrientedPath W _ E hP =>
      intro _
      obtain ⟨e, he⟩ := hP
      have hT_map : (E.mapEquiv e).toSimpleGraphInclusive.IsTree := by
        rw [he.toSimpleGraphInclusive_eq]
        exact SimpleGraph.isTree_pathGraph.mpr Fintype.card_ne_zero
      rw [toSimpleGraphInclusive_mapEquiv] at hT_map
      exact (SimpleGraph.Iso.comap e.symm E.toSimpleGraphInclusive).isTree_iff.mp hT_map
    | bridgeMirror u _ ih =>
      intro _
      exact isTree_toSimpleGraphInclusive_bridgeMirror (ih ⟨u⟩) u
  obtain ⟨W, E, hE, ⟨φ⟩⟩ := hD
  exact (iso_toSimpleGraphInclusive φ).isTree_iff.mp (hbase hE ⟨φ.symm Classical.ofNonempty⟩)

/-- Every digraph in `IsBridgeMirrorFromPath` is converse invariant. -/
theorem IsBridgeMirrorFromPath.isConverseInvariant {D : Digraph V}
    (hD : IsBridgeMirrorFromPath D) : D.IsConverseInvariant := by
  obtain ⟨W, E, hE, ⟨φ⟩⟩ := hD
  have hE' : IsBridgeMirrorFromPath E := ⟨W, E, hE, ⟨RelIso.refl _⟩⟩
  refine φ.isConverseInvariant_iff.mp ?_
  refine IsBridgeMirrorFromPath.induction (fun {U} _ P hP ↦ ?_)
    (fun u _ ih ↦ isConverseInvariant_bridgeMirror ih u)
    (fun ψ ih ↦ ψ.isConverseInvariant_iff.mp ih) hE'
  rcases isEmpty_or_nonempty U with hEmp | _
  · exact isConverseInvariant_of_nonempty_antiAut hP.isOriented
      ⟨⟨Equiv.refl U, fun {x} ↦ IsEmpty.elim hEmp x⟩⟩
  · obtain ⟨e, he⟩ := hP
    have hci : (P.mapEquiv e).IsConverseInvariant :=
      he.isConverseInvariant_of_forall_degree_le_two fun i ↦
        degree_pathGraph_le_two Fintype.card_pos i
    exact (P.isoMapEquiv e).isConverseInvariant_iff.mpr hci

private lemma isBridgeMirrorFromPath_reverse {W : Type*} {E : Digraph W}
    (hE : IsBridgeMirrorFromPath E) : IsBridgeMirrorFromPath E.reverse := by
  obtain ⟨U, F, hF, ⟨φ⟩⟩ := hE
  have hF' : IsBridgeMirrorFromPath F := ⟨U, F, hF, ⟨RelIso.refl _⟩⟩
  refine (iso_isBridgeMirrorFromPath_iff φ.reverse).mp ?_
  exact IsBridgeMirrorFromPath.induction (fun hP ↦ isOrientedPath_isBridgeMirrorFromPath
      (isOrientedPath_reverse_iff.mpr hP))
    (fun u _ ih ↦ (iso_isBridgeMirrorFromPath_iff (bridgeMirrorReverseIso _ u)).mpr
      (ih.bridgeMirror u))
    (fun ψ ih ↦ (iso_isBridgeMirrorFromPath_iff ψ.reverse).mp ih) hF'

/-- `IsBridgeMirrorFromPath` is invariant under global arc reversal `D ↦ D.reverse`. -/
theorem isBridgeMirrorFromPath_reverse_iff {D : Digraph V} :
    IsBridgeMirrorFromPath D.reverse ↔ IsBridgeMirrorFromPath D :=
  ⟨fun hr ↦ by simpa using isBridgeMirrorFromPath_reverse hr, isBridgeMirrorFromPath_reverse⟩

/-- `IsBridgeMirrorFromPath` is closed under global arc reversal `D ↦ D.reverse`. -/
theorem IsBridgeMirrorFromPath.reverse {D : Digraph V}
    (hD : IsBridgeMirrorFromPath D) : IsBridgeMirrorFromPath D.reverse :=
  isBridgeMirrorFromPath_reverse_iff.mpr hD

private lemma isOrientedPath_orientedStar_two (i : ℕ) :
    (orientedStar 2 i).IsOrientedPath := by
  have hc : Fintype.card (Option (Fin 2)) = 3 := by decide
  let e : Option (Fin 2) ≃ Fin (Fintype.card (Option (Fin 2))) :=
    { toFun := fun
        | some 0 => ⟨0, by omega⟩
        | none => ⟨1, by omega⟩
        | some 1 => ⟨2, by omega⟩
      invFun := fun x ↦
        if x.val = 0 then some 0 else if x.val = 1 then none else some 1
      left_inv := fun x ↦ by
        rcases x with _ | j
        · rfl
        · fin_cases j <;> rfl
      right_inv := fun x ↦ by
        ext
        have hx : x.val < 3 := lt_of_lt_of_eq x.isLt hc
        rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h <;> simp [h] }
  refine ⟨e, ?_, ?_⟩
  · exact ((orientedStar 2 i).isoMapEquiv e).isOriented_iff.mp (orientedStar_isOriented 2 i)
  · rw [toSimpleGraphInclusive_mapEquiv,
      (orientedStar_isOrientationOf_starGraph 2 i).toSimpleGraphInclusive_eq]
    ext a b
    rw [Equiv.simpleGraph_apply, SimpleGraph.comap_adj, SimpleGraph.starGraph_adj,
      SimpleGraph.pathGraph_adj]
    have ha : a.val < 3 := lt_of_lt_of_eq a.isLt hc
    have hb : b.val < 3 := lt_of_lt_of_eq b.isLt hc
    have he : ∀ x : Fin (Fintype.card (Option (Fin 2))),
        e.symm x = if x.val = 0 then some 0 else if x.val = 1 then none else some 1 :=
      fun _ ↦ rfl
    rw [he a, he b]
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2) with h1 | h1 | h1 <;>
      rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2) with h2 | h2 | h2 <;>
      simp [h1, h2]

/-- `figTwoDigraph` lies in `IsBridgeMirrorFromPath`. -/
theorem isBridgeMirrorFromPath_figTwoDigraph : IsBridgeMirrorFromPath figTwoDigraph := by
  rw [figTwoDigraph_def]
  exact (isOrientedPath_isBridgeMirrorFromPath
    (isOrientedPath_orientedStar_two 0)).bridgeMirror none

/-- `figTwoConverseDigraph` lies in `IsBridgeMirrorFromPath`. -/
theorem isBridgeMirrorFromPath_figTwoConverseDigraph :
    IsBridgeMirrorFromPath figTwoConverseDigraph := by
  rw [figTwoConverseDigraph_def]
  exact (isOrientedPath_isBridgeMirrorFromPath
    (isOrientedPath_orientedStar_two 2)).bridgeMirror none

/-- Open tree conjecture: every orientation `D` of a finite tree with maximum total degree at
least `3` is converse invariant if and only if either `D` admits an anti-automorphism
(`Nonempty D.AntiAut`) or `D` belongs to `IsBridgeMirrorFromPath`. -/
def ConjectureTrees : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V),
    D.IsOriented → D.toSimpleGraphInclusive.IsTree → 3 ≤ maxTotalDegree D →
      (D.IsConverseInvariant ↔ Nonempty D.AntiAut ∨ IsBridgeMirrorFromPath D)

/-- Definitional unfolding of `ConjectureTrees`. -/
lemma conjectureTrees_def :
    ConjectureTrees =
      (∀ (V : Type) [Fintype V] (D : Digraph V),
        D.IsOriented → D.toSimpleGraphInclusive.IsTree → 3 ≤ maxTotalDegree D →
          (D.IsConverseInvariant ↔ Nonempty D.AntiAut ∨ IsBridgeMirrorFromPath D)) := rfl

private lemma ConjectureTrees.apply (hconj : ConjectureTrees) {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) (hT : D.toSimpleGraphInclusive.IsTree)
    (hΔ : 3 ≤ maxTotalDegree D) :
    D.IsConverseInvariant ↔ Nonempty D.AntiAut ∨ IsBridgeMirrorFromPath D := by
  let e := Fintype.equivFin V
  let D' := D.mapEquiv e
  have φ : D.Iso D' := D.isoMapEquiv e
  have hD' : D'.IsOriented := φ.isOriented_iff.mp hD
  have hT' : D'.toSimpleGraphInclusive.IsTree := (iso_toSimpleGraphInclusive φ).isTree_iff.mp hT
  have hΔ' : 3 ≤ maxTotalDegree D' := by rw [iso_maxTotalDegree_eq φ]; exact hΔ
  have hiff := hconj (Fin (Fintype.card V)) D' hD' hT' hΔ'
  have hanti : Nonempty D.AntiAut ↔ Nonempty D'.AntiAut :=
    ⟨fun ⟨α⟩ ↦ ⟨(φ.symm : D'.Iso D).trans (α.trans φ.reverse)⟩,
      fun ⟨β⟩ ↦ ⟨φ.trans (β.trans (Digraph.Iso.reverse (φ.symm : D'.Iso D)))⟩⟩
  rw [φ.isConverseInvariant_iff, hanti, iso_isBridgeMirrorFromPath_iff φ]
  exact hiff

/-- Unconditional sufficiency for converse invariance: every self-converse finite oriented
digraph or recursive bridge-mirror of an oriented path is converse invariant. -/
theorem isConverseInvariant_of_antiAut_or_isBridgeMirrorFromPath [Finite V] {D : Digraph V}
    (hD : D.IsOriented) (h : Nonempty D.AntiAut ∨ IsBridgeMirrorFromPath D) :
    D.IsConverseInvariant :=
  h.elim (isConverseInvariant_of_nonempty_antiAut hD) IsBridgeMirrorFromPath.isConverseInvariant

/-- Unconditional characterization for trees of diameter at most `3`: `ConjectureTrees` holds for
every finite oriented tree with `diam ≤ 3` and `3 ≤ maxTotalDegree D`. -/
theorem conjectureTrees_of_diam_le_three [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hT : D.toSimpleGraphInclusive.IsTree)
    (hdiam : D.toSimpleGraphInclusive.diam ≤ 3) (hΔ : 3 ≤ maxTotalDegree D) :
    D.IsConverseInvariant ↔ Nonempty D.AntiAut ∨ IsBridgeMirrorFromPath D := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  obtain ⟨v, hv⟩ := exists_totalDegree_eq_maxTotalDegree D
  have hDO : D.IsOrientationOf D.toSimpleGraphInclusive := isOrientationOf_iff.mpr ⟨hD, rfl⟩
  have hdeg3 : 3 ≤ D.toSimpleGraphInclusive.degree v := by
    rw [← hDO.outDegree_add_inDegree v, ← totalDegree_def, hv]; exact hΔ
  have hnpath :
      ¬ Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
    rintro ⟨e⟩
    have h1 := degree_pathGraph_le_two Fintype.card_pos (e v)
    rw [e.degree_eq] at h1; omega
  rw [isConverseInvariant_iff_of_diam_le_three_not_isPath hD hT hdiam hnpath]
  refine ⟨?_, ?_⟩
  · rintro (hanti | h1 | h2)
    · exact .inl hanti
    · obtain ⟨φ⟩ := h1
      exact .inr ((iso_isBridgeMirrorFromPath_iff (D := figTwoDigraph) (E := D)
        φ.symm).mp isBridgeMirrorFromPath_figTwoDigraph)
    · obtain ⟨ψ⟩ := h2
      have φ : figTwoConverseDigraph.Iso D :=
        (figTwoDigraphReverseIso.symm).trans
          (Digraph.Iso.reverse (ψ.symm : figTwoDigraph.Iso D.reverse))
      exact .inr ((iso_isBridgeMirrorFromPath_iff φ).mp
        isBridgeMirrorFromPath_figTwoConverseDigraph)
  · intro h
    exact (isConverseInvariant_iff_of_diam_le_three_not_isPath hD hT hdiam hnpath).mp
      (isConverseInvariant_of_antiAut_or_isBridgeMirrorFromPath hD h)

/-- Every out-branching `D` with `3 ≤ maxTotalDegree D` is non-self-converse
(`IsEmpty D.AntiAut`), since it has a unique source and at least two non-root leaf sinks. -/
theorem IsOutBranching.isEmpty_antiAut [Fintype V] {D : Digraph V} {r : V}
    (hD : IsOutBranching D r) (hΔ : 3 ≤ maxTotalDegree D) : IsEmpty D.AntiAut := by
  classical
  let G := D.toSimpleGraphInclusive
  have hT := hD.isTree
  have hDO := hD.isOrientationOf
  have hmax : 3 ≤ G.maxDegree := by
    rw [← isOrientationOf_maxTotalDegree_eq_maxDegree hDO]; exact hΔ
  have hleaves := isTree_three_le_card_leaves_of_three_le_maxDegree hT hmax
  have hleaves' : 3 ≤ G.leaves.card := by convert hleaves
  have herase : 2 ≤ (G.leaves.erase r).card := by
    by_cases hr : r ∈ G.leaves
    · rw [Finset.card_erase_of_mem hr]; omega
    · rw [Finset.erase_eq_of_notMem hr]; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.leaves.erase r).card)
  refine ⟨fun α ↦ ?_⟩
  have hsink : ∀ w ∈ G.leaves.erase r, D.IsSink w := fun w hw ↦ by
    obtain ⟨hne_r, hmem⟩ := Finset.mem_erase.mp hw
    exact (hD.isSink_iff_degree_eq_one hDO hne_r).mpr (SimpleGraph.mem_leaves_iff.mp hmem)
  have hsrc : ∀ w : V, D.IsSink w → α w = r := fun w hw ↦ by
    rw [isSink_iff_outDegree_eq_zero] at hw
    have hin0 : D.inDegree (α w) = 0 := by rw [α.inDegree_eq_outDegree w, hw]
    exact (hD.isSource_iff).mp (isSource_iff_inDegree_eq_zero.mpr hin0)
  have h1 := hsrc w₁ (hsink w₁ hw₁)
  have h2 := hsrc w₂ (hsink w₂ hw₂)
  exact hne (α.injective (h1.trans h2.symm))

/-- Every in-branching `D` with `3 ≤ maxTotalDegree D` is non-self-converse (`IsEmpty D.AntiAut`).
-/
theorem IsInBranching.isEmpty_antiAut [Fintype V] {D : Digraph V} {r : V}
    (hD : IsInBranching D r) (hΔ : 3 ≤ maxTotalDegree D) : IsEmpty D.AntiAut := by
  have hrev : IsEmpty D.reverse.AntiAut :=
    (isOutBranching_reverse_iff.mpr hD).isEmpty_antiAut (by simpa [maxTotalDegree_reverse] using hΔ)
  exact ⟨fun α ↦ hrev.false α.symm⟩

/-- Under `ConjectureTrees`, an out-branching `D` with `3 ≤ maxTotalDegree D` is converse
invariant if and only if `IsBridgeMirrorFromPath D`. -/
theorem conjectureTrees_isOutBranching (hconj : ConjectureTrees) [Fintype V] {D : Digraph V} {r : V}
    (hD : IsOutBranching D r) (hΔ : 3 ≤ maxTotalDegree D) :
    D.IsConverseInvariant ↔ IsBridgeMirrorFromPath D := by
  have hiff := hconj.apply hD.isOriented hD.isTree hΔ
  simpa [not_nonempty_iff.mpr (hD.isEmpty_antiAut hΔ)] using hiff

/-- Under `ConjectureTrees`, an in-branching `D` with `3 ≤ maxTotalDegree D` is converse invariant
if and only if `IsBridgeMirrorFromPath D`. -/
theorem conjectureTrees_isInBranching (hconj : ConjectureTrees) [Fintype V] {D : Digraph V} {r : V}
    (hD : IsInBranching D r) (hΔ : 3 ≤ maxTotalDegree D) :
    D.IsConverseInvariant ↔ IsBridgeMirrorFromPath D := by
  have hD_rev : IsOutBranching D.reverse r := isOutBranching_reverse_iff.mpr hD
  have hiff := hconj.apply (isOriented_reverse_iff.mp hD_rev.isOriented)
    (by simpa [toSimpleGraphInclusive_reverse] using hD_rev.isTree) hΔ
  simpa [not_nonempty_iff.mpr (hD.isEmpty_antiAut hΔ)] using hiff

end BridgeMirrorClosure

/-! ### Section 4: Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Joint intended-domain witness on `figTwoDigraph` and `figTwoConverseDigraph`: non-path trees
of diameter `3` and maximum degree `3` that are in- or out-branchings, converse invariant,
non-self-converse (`IsEmpty AntiAut`), and in `IsBridgeMirrorFromPath`. -/
theorem figTwoDigraph_treesDiamThree_witness :
    figTwoDigraph.IsOriented ∧ figTwoDigraph.toSimpleGraphInclusive.IsTree ∧
      figTwoDigraph.toSimpleGraphInclusive.diam = 3 ∧
      ¬ Nonempty (figTwoDigraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 6) ∧
      3 ≤ maxTotalDegree figTwoDigraph ∧ IsInBranching figTwoDigraph (.inr none) ∧
      IsOutBranching figTwoConverseDigraph (.inl none) ∧ figTwoDigraph.IsConverseInvariant ∧
      IsEmpty figTwoDigraph.AntiAut ∧ IsBridgeMirrorFromPath figTwoDigraph ∧
      IsBridgeMirrorFromPath figTwoConverseDigraph := by
  classical
  have hor := isConverseInvariant_figTwoDigraph.isOriented
  have htree := isTree_toSimpleGraphInclusive_figTwoDigraph
  have hdiam := diam_toSimpleGraphInclusive_figTwoDigraph
  have hmax : 3 ≤ maxTotalDegree figTwoDigraph := by rw [maxTotalDegree_figTwoDigraph]
  have hnpath :
      ¬ Nonempty (figTwoDigraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 6) := by
    rintro ⟨e⟩
    have h1 := degree_pathGraph_le_two (by decide : 0 < 6) (e (.inl none))
    have hdeg3 : figTwoDigraph.toSimpleGraphInclusive.degree (.inl none) = 3 := by
      rw [← (isOrientationOf_iff.mpr ⟨hor, rfl⟩).outDegree_add_inDegree (.inl none),
        ← totalDegree_def, figTwoDigraph_def]
      simp
    rw [e.degree_eq, hdeg3] at h1; omega
  have hinB : IsInBranching figTwoDigraph (.inr none) := by
    rw [isInBranching_iff]
    refine ⟨hor, htree, ?_, ?_⟩
    · rw [figTwoDigraph_def, outDegree_bridgeMirror_inr, outDegree_orientedStar_none]; simp
    · rintro (a | a) hne
      · rcases a with _ | j
        · rw [figTwoDigraph_def]; simp
        · rw [figTwoDigraph_def, outDegree_bridgeMirror_inl, outDegree_orientedStar_some]; simp
      · rcases a with _ | j
        · exact (hne rfl).elim
        · rw [figTwoDigraph_def, outDegree_bridgeMirror_inr, outDegree_orientedStar_some]; simp
  have houtB : IsOutBranching figTwoConverseDigraph (.inl none) := by
    rw [isOutBranching_iff]
    have hrev_iso : figTwoDigraph.reverse.Iso figTwoConverseDigraph := figTwoDigraphReverseIso
    refine ⟨hrev_iso.isOriented_iff.mp (isOriented_reverse_iff.mpr hor),
      (iso_toSimpleGraphInclusive hrev_iso).isTree_iff.mp
        (by rw [toSimpleGraphInclusive_reverse]; exact htree), ?_, ?_⟩
    · rw [figTwoConverseDigraph_def, inDegree_bridgeMirror_inl, inDegree_orientedStar_none]; simp
    · rintro (a | a) hne
      · rcases a with _ | j
        · exact (hne rfl).elim
        · rw [figTwoConverseDigraph_def, inDegree_bridgeMirror_inl, inDegree_orientedStar_some]
          have := j.isLt; simp; omega
      · rcases a with _ | j
        · rw [figTwoConverseDigraph_def]; simp
        · rw [figTwoConverseDigraph_def, inDegree_bridgeMirror_inr, inDegree_orientedStar_some]
          have := j.isLt; simp; omega
  exact ⟨hor, htree, hdiam, hnpath, hmax, hinB, houtB, isConverseInvariant_figTwoDigraph,
    isEmpty_antiAut_figTwoDigraph, isBridgeMirrorFromPath_figTwoDigraph,
    isBridgeMirrorFromPath_figTwoConverseDigraph⟩

/-- Joint intended-domain witness on `orientedStar 3 3`: non-converse-invariant orientation of
a star of degree `3` (`IsEmpty AntiAut`). -/
theorem orientedStar_three_three_witness :
    (orientedStar 3 3).IsOrientationOf (SimpleGraph.starGraph none) ∧
      4 ≤ Fintype.card (Option (Fin 3)) ∧ ¬ (orientedStar 3 3).IsConverseInvariant ∧
      IsEmpty (orientedStar 3 3).AntiAut := by
  have hO := orientedStar_isOrientationOf_starGraph 3 3
  have hc : 4 ≤ Fintype.card (Option (Fin 3)) := by decide
  have hempty : IsEmpty (orientedStar 3 3).AntiAut := ⟨fun α ↦ by
    have hin : (orientedStar 3 3).inDegree none = 0 := by simp
    have hout : (orientedStar 3 3).outDegree none = 3 := by simp
    have heq := α.inDegree_eq_outDegree none
    rw [hout] at heq
    rcases v : α none with _ | j
    · rw [v, hin] at heq; omega
    · have : (orientedStar 3 3).inDegree (some j) = 1 := by simp
      rw [v, this] at heq; omega⟩
  have hnot : ¬ (orientedStar 3 3).IsConverseInvariant := fun hci ↦ by
    obtain ⟨α⟩ := (isConverseInvariant_orientedStar_iff_nonempty_antiAut (d := 3) (i := 3)
      (by decide)).mp hci
    exact hempty.false α
  exact ⟨hO, hc, hnot, hempty⟩

/-- Joint intended-domain witness on `orientedStar 4 2`: converse-invariant and self-converse
orientation of a star of degree `4`. -/
theorem orientedStar_four_two_witness :
    (orientedStar 4 2).IsOrientationOf (SimpleGraph.starGraph none) ∧
      4 ≤ Fintype.card (Option (Fin 4)) ∧ (orientedStar 4 2).IsConverseInvariant ∧
      Nonempty (orientedStar 4 2).AntiAut := by
  have hO := orientedStar_isOrientationOf_starGraph 4 2
  have hc : 4 ≤ Fintype.card (Option (Fin 4)) := by decide
  have hanti : Nonempty (orientedStar 4 2).AntiAut := by
    let σ : Option (Fin 4) ≃ Option (Fin 4) :=
      { toFun := fun | none => none | some j => some (Fin.rev j)
        invFun := fun | none => none | some j => some (Fin.rev j)
        left_inv := fun x ↦ by rcases x with _ | j <;> simp
        right_inv := fun x ↦ by rcases x with _ | j <;> simp }
    refine ⟨⟨σ, fun {x y} ↦ ?_⟩⟩
    rcases x with _ | i <;> rcases y with _ | j
    · rfl
    · fin_cases j <;> simp [σ]
    · fin_cases i <;> simp [σ]
    · rfl
  exact ⟨hO, hc,
    (isConverseInvariant_orientedStar_iff_nonempty_antiAut (d := 4) (i := 2) (by decide)).mpr hanti,
    hanti⟩

end Witnesses

end Papers.arxiv_2407_17051

end
