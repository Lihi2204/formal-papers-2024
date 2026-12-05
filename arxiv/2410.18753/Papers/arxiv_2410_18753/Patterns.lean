module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Evetts, Maarten Lathouwers, "Twisted
   conjugacy growth series of virtually abelian groups", arXiv:2410.18753,
   https://arxiv.org/abs/2410.18753, DOI: https://doi.org/10.1112/blms.70165. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18753.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Dedup

/-!
# Extended Generating Set, Patterns, and Patterned Geodesics

This module formalizes the first half of Section 3 of Evetts and Lathouwers, *Twisted conjugacy
growth series of virtually abelian groups* (`arXiv:2410.18753`), entirely under standard Lean
axioms:

- **Lemma 3.3 (`exists_subprod_mem_of_length_ge_index`)**: Pigeonhole subproduct lemma for a
  finite-index subgroup.
- **Definition 3.1 and Remark 3.2**: Computable extended generating set `extGenList`, exact weight
  `extGenWeight`, partition into `xGenList` and `yGenList`, and preservation of monoid generation
  and weighted element length (`submonoid_closure_extGenFinset_eq_top`,
  `elemWeight_extGenFinset_eq`).
- **Definition 3.4**: Computable list of patterns `allPatterns`, pattern dimension `patternDim`,
  patterned word lists `patternedWordList` (with injectivity `patternedWordList_injective`),
  evaluation `evalPatternedWord`, and word weight `weightPatternedWord`.
- **Proposition 3.5 (`exists_geodesic_patternedWord`)**: Every group element admits a geodesic
  patterned word for some pattern `π ∈ allPatterns`.
-/

public section

namespace Papers.arxiv_2410_18753

/-! ### Lemma 3.3: Pigeonhole Subproduct Lemma -/

section Pigeonhole

/-- The index of `st.subgroup` in `G` equals the transversal cardinality `D`. -/
theorem SubgroupTransversal.index_eq {G : Type*} [Group G] {n D : ℕ}
    (st : SubgroupTransversal G n D) : st.subgroup.index = D := by
  have hbij : Function.Bijective (fun j : Fin D ↦ (st.trans j : G ⧸ st.subgroup)) := by
    refine ⟨fun i j hij ↦ ?_, fun q ↦ ?_⟩
    · have hmem : (st.trans i)⁻¹ * st.trans j ∈ st.subgroup := QuotientGroup.eq.mp hij
      have hmem' : st.trans j * (st.trans i)⁻¹ ∈ st.subgroup := by
        simpa [mul_assoc] using st.normal.conj_mem _ hmem (st.trans i)
      have hidx := (st.transIdx_eq_iff (st.trans j) (st.trans i)).mpr hmem'
      simpa using hidx.symm
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨st.transIdx g, QuotientGroup.eq.mpr ?_⟩
      have hg := st.evalCoords_mul_transRep g
      have hmem : (st.transRep g)⁻¹ * g =
          (st.transRep g)⁻¹ * st.evalCoords (st.coords g) * st.transRep g := by
        calc (st.transRep g)⁻¹ * g =
              (st.transRep g)⁻¹ * (st.evalCoords (st.coords g) * st.transRep g) := by rw [hg]
          _ = _ := by group
      rw [← st.transRep_apply, hmem]
      exact st.normal.conj_mem' _ (st.evalCoords_mem _) (st.transRep g)
  rw [Subgroup.index, ← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- In any group with a finite-index subgroup `N`, every list of length at least `N.index`
contains a nonempty contiguous subproduct of length at most `N.index` whose product lies in `N`. -/
theorem exists_subprod_mem_of_length_ge_index {G : Type*} [Group G] (N : Subgroup G)
    [N.FiniteIndex] (l : List G) (hl : N.index ≤ l.length) :
    ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ j - i ≤ N.index ∧ ((l.drop i).take (j - i)).prod ∈ N := by
  have hfin : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  have hcard : Fintype.card (G ⧸ N) < Fintype.card (Fin (N.index + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact Nat.lt_succ_self N.index
  let f : Fin (N.index + 1) → G ⧸ N := fun k ↦ QuotientGroup.mk (l.take k.1).prod
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hsub : ∀ {p q : Fin (N.index + 1)}, p.1 < q.1 → f p = f q →
      ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ j - i ≤ N.index ∧
        ((l.drop i).take (j - i)).prod ∈ N := by
    intro p q hpq hfpq
    refine ⟨p.1, q.1, hpq, (Nat.le_of_lt_succ q.2).trans hl, by omega, ?_⟩
    have hmem : ((l.take p.1).prod)⁻¹ * (l.take q.1).prod ∈ N := QuotientGroup.eq.mp hfpq
    have hsplit : l.take q.1 = l.take p.1 ++ (l.drop p.1).take (q.1 - p.1) := by
      have h1 : (l.take q.1).take p.1 ++ (l.take q.1).drop p.1 = l.take q.1 :=
        List.take_append_drop p.1 (l.take q.1)
      rw [List.take_take, Nat.min_eq_left hpq.le, List.drop_take] at h1
      exact h1.symm
    rw [hsplit, List.prod_append, inv_mul_cancel_left] at hmem
    exact hmem
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact hsub hlt hfab
  · exact hsub hgt hfab.symm

end Pigeonhole

/-! ### Definition 3.1 and Remark 3.2: Computable Extended Generating Set -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Transparent identity transversal index `0 : Fin P.index`. -/
def zeroTrans : Fin P.index := ⟨0, P.indexPos⟩
/-- Unfolding identity for `zeroTrans`. -/
theorem zeroTrans_eq : P.zeroTrans = ⟨0, P.indexPos⟩ := by rfl
/-- Transparent identity normal form word `(0, 0)`. -/
def identityNF : NormalFormWord P.rank P.index := ⟨0, P.zeroTrans⟩
/-- Unfolding identity for `identityNF`. -/
theorem identityNF_eq : P.identityNF = ⟨0, P.zeroTrans⟩ := by rfl
/-- Normal form of the `i`-th input generator in `P`. -/
def genNF (i : Fin P.numGens) : NormalFormWord P.rank P.index := P.evalSymbolList (P.genWords i)
/-- Unfolding identity for `genNF`. -/
theorem genNF_apply (i : Fin P.numGens) : P.genNF i = P.evalSymbolList (P.genWords i) := by rfl
/-- Computable product of a list of normal forms. -/
def evalNFList (l : List (NormalFormWord P.rank P.index)) : NormalFormWord P.rank P.index :=
  l.foldl P.mulNormalForm P.identityNF
/-- Evaluation of the empty normal-form list is `P.identityNF`. -/
@[simp, grind =]
theorem evalNFList_nil : P.evalNFList [] = P.identityNF := by rfl
/-- Computable normal form of a word in generator indices. -/
def evalGenList (l : List (Fin P.numGens)) : NormalFormWord P.rank P.index :=
  P.evalNFList (l.map P.genNF)
/-- Evaluation of the empty generator-index word is `P.identityNF`. -/
@[simp, grind =]
theorem evalGenList_nil : P.evalGenList [] = P.identityNF := by rfl
/-- Total weight of a word in generator indices. -/
def weightGenList (l : List (Fin P.numGens)) : ℕ := (l.map fun i ↦ (P.genWeights i : ℕ)).sum
/-- Weight of the empty generator-index word is `0`. -/
@[simp, grind =]
theorem weightGenList_nil : P.weightGenList [] = 0 := by rfl
/-- Weight of a cons generator-index word. -/
@[simp, grind =]
theorem weightGenList_cons (i : Fin P.numGens) (l : List (Fin P.numGens)) :
    P.weightGenList (i :: l) = (P.genWeights i : ℕ) + P.weightGenList l := by simp [weightGenList]
/-- Weight of a concatenated generator-index word. -/
@[simp, grind =]
theorem weightGenList_append (l₁ l₂ : List (Fin P.numGens)) :
    P.weightGenList (l₁ ++ l₂) = P.weightGenList l₁ + P.weightGenList l₂ := by simp [weightGenList]
/-- Length of a generator-index word is at most its weight. -/
theorem length_le_weightGenList (l : List (Fin P.numGens)) : l.length ≤ P.weightGenList l := by
  induction l with
  | nil => simp
  | cons i _ ih =>
    simp only [List.length_cons, weightGenList_cons]; have := (P.genWeights i).pos; omega
/-- Maximum weight among the input generators of `P`. -/
def maxGenWeight : ℕ :=
  ((List.finRange P.numGens).map fun i ↦ (P.genWeights i : ℕ)).foldl max 0
/-- Upper bound `D * maxGenWeight` on the weight of every element of the extended generating set. -/
def weightBound : ℕ := P.index * P.maxGenWeight

private theorem le_foldl_max : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a := fun l ↦ by
  induction l with
  | nil => intro _ _ hx; cases hx
  | cons y ys ih =>
    intro a x hx; rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · have hbase : ∀ (m : List ℕ) (b : ℕ), b ≤ m.foldl max b := fun m ↦ by
        induction m with
        | nil => exact fun _ ↦ le_rfl
        | cons z zs ihz => exact fun b ↦ (le_max_left b z).trans (ihz _)
      exact (le_max_right a x).trans (hbase ys _)
    · exact ih _ x hys

/-- Every input generator weight is bounded by `P.maxGenWeight`. -/
theorem genWeight_le_maxGenWeight (i : Fin P.numGens) :
    (P.genWeights i : ℕ) ≤ P.maxGenWeight :=
  le_foldl_max _ 0 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- Weight of a generator-index word is bounded by `l.length * P.maxGenWeight`. -/
theorem weightGenList_le_mul_maxGenWeight (l : List (Fin P.numGens)) :
    P.weightGenList l ≤ l.length * P.maxGenWeight := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [weightGenList_cons, List.length_cons, Nat.succ_mul]
    have := P.genWeight_le_maxGenWeight i; omega

private def reachExact : ℕ → List (NormalFormWord P.rank P.index)
  | 0 => [P.identityNF]
  | k + 1 => ((reachExact k).flatMap fun u ↦
      (List.finRange P.numGens).map fun i ↦ P.mulNormalForm u (P.genNF i)).dedup

private theorem mem_reachExact_iff (k : ℕ) (u : NormalFormWord P.rank P.index) :
    u ∈ P.reachExact k ↔ ∃ l : List (Fin P.numGens), l.length = k ∧ P.evalGenList l = u := by
  induction k generalizing u with
  | zero =>
    simp only [reachExact, List.mem_singleton]
    exact ⟨fun h ↦ ⟨[], rfl, h.symm⟩,
      fun ⟨l, hl, h⟩ ↦ by rw [List.eq_nil_of_length_eq_zero hl] at h; exact h.symm⟩
  | succ k ih =>
    simp only [reachExact, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and]
    refine ⟨fun ⟨v, hv, i, h⟩ ↦ ?_, fun ⟨l, hl, h⟩ ↦ ?_⟩
    · obtain ⟨l, hl, rfl⟩ := (ih v).mp hv
      exact ⟨l ++ [i], by simp [hl], by subst h; simp [evalGenList, evalNFList]⟩
    · have hne : l ≠ [] := fun e ↦ by simp [e] at hl
      let l' := l.dropLast; let i := l.getLast hne
      have hsp : l = l' ++ [i] := (List.dropLast_append_getLast hne).symm
      have hlen' : l'.length = k := by have := congrArg List.length hsp; simp at this; omega
      refine ⟨P.evalGenList l', (ih _).mpr ⟨l', hlen', rfl⟩, i, ?_⟩
      rw [← h, hsp]; simp [evalGenList, evalNFList]

/-- Computable extended generating set `S \ {1}`, deduplicated. -/
def extGenList : List (NormalFormWord P.rank P.index) :=
  (((List.range P.index).flatMap fun k ↦ P.reachExact (k + 1)).filter
    fun u ↦ u != P.identityNF).dedup

/-- `P.extGenList` has no duplicate entries. -/
theorem nodup_extGenList : P.extGenList.Nodup := List.nodup_dedup _

/-- Membership characterization for `P.extGenList`. -/
theorem mem_extGenList_iff (u : NormalFormWord P.rank P.index) :
    u ∈ P.extGenList ↔
      u ≠ P.identityNF ∧ ∃ l : List (Fin P.numGens),
        1 ≤ l.length ∧ l.length ≤ P.index ∧ P.evalGenList l = u := by
  simp only [extGenList, List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_range,
    bne_iff_ne, ne_eq, mem_reachExact_iff]
  exact ⟨fun ⟨⟨k, hk, l, hl, hlu⟩, hne⟩ ↦ ⟨hne, l, by omega, by omega, hlu⟩,
    fun ⟨hne, l, h1, h2, hlu⟩ ↦ ⟨⟨l.length - 1, by omega, l, by omega, hlu⟩, hne⟩⟩

private def boundedPairsExact : ℕ → List (NormalFormWord P.rank P.index × ℕ)
  | 0 => [(P.identityNF, 0)]
  | k + 1 =>
    (((boundedPairsExact k).flatMap fun p ↦
      (List.finRange P.numGens).map fun i ↦
        (P.mulNormalForm p.1 (P.genNF i), p.2 + (P.genWeights i : ℕ))).filter
      fun p ↦ p.2 ≤ P.weightBound).dedup

private theorem mem_boundedPairsExact_iff (k : ℕ) (p : NormalFormWord P.rank P.index × ℕ) :
    p ∈ P.boundedPairsExact k ↔
      p.2 ≤ P.weightBound ∧
      ∃ l : List (Fin P.numGens), l.length = k ∧ P.evalGenList l = p.1 ∧
        P.weightGenList l = p.2 := by
  induction k generalizing p with
  | zero =>
    rcases p with ⟨u, w⟩; simp only [boundedPairsExact, List.mem_singleton, Prod.mk.injEq]
    refine ⟨by rintro ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, [], rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨_, l, hl, hu, hw⟩
    rw [List.eq_nil_of_length_eq_zero hl] at hu hw; exact ⟨hu.symm, hw.symm⟩
  | succ k ih =>
    simp only [boundedPairsExact, List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, hq, i, rfl⟩, hle⟩
      obtain ⟨_, l, hl, hlu, hlw⟩ := (ih q).mp hq
      exact ⟨hle, l ++ [i], by simp [hl], by rw [← hlu]; simp [evalGenList, evalNFList],
        by simp [hlw]⟩
    · rintro ⟨hle, l, hl, hu, hw⟩
      have hne : l ≠ [] := fun e ↦ by simp [e] at hl
      let l' := l.dropLast; let i := l.getLast hne
      have hsp : l = l' ++ [i] := (List.dropLast_append_getLast hne).symm
      have hlen' : l'.length = k := by have := congrArg List.length hsp; simp at this; omega
      have hw_eq : P.weightGenList l' + (P.genWeights i : ℕ) = p.2 := by rw [← hw, hsp]; simp
      refine ⟨⟨(P.evalGenList l', P.weightGenList l'),
        (ih _).mpr ⟨by omega, l', hlen', rfl, rfl⟩, i, ?_⟩, hle⟩
      rcases p with ⟨u, w⟩; simp only [Prod.mk.injEq]
      exact ⟨by change P.evalGenList l = u at hu; rw [← hu, hsp]; simp [evalGenList, evalNFList],
        hw_eq⟩

private def allBoundedPairs : List (NormalFormWord P.rank P.index × ℕ) :=
  (List.range (P.weightBound + 1)).flatMap P.boundedPairsExact

private theorem mem_allBoundedPairs_iff (p : NormalFormWord P.rank P.index × ℕ) :
    p ∈ P.allBoundedPairs ↔
      p.2 ≤ P.weightBound ∧
      ∃ l : List (Fin P.numGens), P.evalGenList l = p.1 ∧ P.weightGenList l = p.2 := by
  simp only [allBoundedPairs, List.mem_flatMap, List.mem_range, mem_boundedPairsExact_iff]
  exact ⟨fun ⟨_, _, hle, l, _, hu, hw⟩ ↦ ⟨hle, l, hu, hw⟩, fun ⟨hle, l, hu, hw⟩ ↦
    ⟨l.length, Nat.lt_succ_of_le ((P.length_le_weightGenList l).trans (hw ▸ hle)),
      hle, l, rfl, hu, hw⟩⟩

private def listMinPos : List ℕ → ℕ+
  | [] => 1
  | a :: as => let m := as.foldl min a; if h : 0 < m then ⟨m, h⟩ else 1

private theorem foldl_min_le_of_mem : ∀ (l : List ℕ) (a x : ℕ), x ∈ a :: l → l.foldl min a ≤ x :=
  fun l ↦ by
    induction l with
    | nil => intro a x hx; simp at hx; simp [hx]
    | cons y ys ih =>
      intro a x hx; rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (ih (min x y) _ (List.mem_cons_self ..)).trans (min_le_left x y)
      · rcases List.mem_cons.mp hmem with rfl | hys
        · exact (ih (min a x) _ (List.mem_cons_self ..)).trans (min_le_right a x)
        · exact ih (min a y) x (List.mem_cons_of_mem _ hys)

private theorem foldl_min_mem : ∀ (l : List ℕ) (a : ℕ), l.foldl min a ∈ a :: l := fun l ↦ by
  induction l with
  | nil => exact fun _ ↦ List.mem_cons_self ..
  | cons y ys ih =>
    intro a; rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (min a y)) with hhead | htail
    · rw [hhead]; rcases le_total a y with h | h
      · rw [min_eq_left h]; exact List.mem_cons_self ..
      · rw [min_eq_right h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)

private theorem listMinPos_eq_of_forall_pos {l : List ℕ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    ((listMinPos l : ℕ) ∈ l) ∧ ∀ x ∈ l, (listMinPos l : ℕ) ≤ x := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a as =>
    have hmem := foldl_min_mem as a
    simp only [listMinPos, hpos _ hmem, ↓reduceDIte, PNat.mk_coe]
    exact ⟨hmem, fun x hx ↦ foldl_min_le_of_mem as a x hx⟩

/-- Computable exact weight `ω_S(u) ∈ ℕ+` of an extended generator `u`. -/
def extGenWeight (u : NormalFormWord P.rank P.index) : ℕ+ :=
  listMinPos ((P.allBoundedPairs.filter fun p ↦ p.1 == u && 0 < p.2).map Prod.snd)

/-- Computable list `X = (S \ {1}) ∩ ℤ^n`. -/
def xGenList : List (NormalFormWord P.rank P.index) :=
  P.extGenList.filter fun u ↦ u.transIdx == P.zeroTrans

/-- Computable list `Y = (S \ {1}) \ X`. -/
def yGenList : List (NormalFormWord P.rank P.index) :=
  P.extGenList.filter fun u ↦ u.transIdx != P.zeroTrans

/-- `P.xGenList` has no duplicates. -/
theorem nodup_xGenList : P.xGenList.Nodup := P.nodup_extGenList.filter _

/-- `P.yGenList` has no duplicates. -/
theorem nodup_yGenList : P.yGenList.Nodup := P.nodup_extGenList.filter _

/-- Membership characterization for `P.xGenList`. -/
@[simp, grind =]
theorem mem_xGenList_iff (u : NormalFormWord P.rank P.index) :
    u ∈ P.xGenList ↔ u ∈ P.extGenList ∧ u.transIdx = P.zeroTrans := by simp [xGenList]

/-- Membership characterization for `P.yGenList`. -/
@[simp, grind =]
theorem mem_yGenList_iff (u : NormalFormWord P.rank P.index) :
    u ∈ P.yGenList ↔ u ∈ P.extGenList ∧ u.transIdx ≠ P.zeroTrans := by simp [yGenList]

/-- `i`-th generator `x_i ∈ X`. -/
def xGen (i : Fin P.xGenList.length) : NormalFormWord P.rank P.index := P.xGenList.get i
/-- `j`-th generator `y_j ∈ Y`. -/
def yGen (j : Fin P.yGenList.length) : NormalFormWord P.rank P.index := P.yGenList.get j
/-- Every `xGen i` lies in `P.xGenList`. -/
theorem xGen_mem (i : Fin P.xGenList.length) : P.xGen i ∈ P.xGenList := List.get_mem _ _
/-- Every `yGen j` lies in `P.yGenList`. -/
theorem yGen_mem (j : Fin P.yGenList.length) : P.yGen j ∈ P.yGenList := List.get_mem _ _
/-- Every `xGen i` has trivial transversal index `P.zeroTrans`. -/
@[simp, grind =]
theorem xGen_transIdx (i : Fin P.xGenList.length) : (P.xGen i).transIdx = P.zeroTrans :=
  ((P.mem_xGenList_iff _).mp (P.xGen_mem i)).2
/-- Every `yGen j` has nontrivial transversal index. -/
theorem yGen_transIdx_ne (j : Fin P.yGenList.length) : (P.yGen j).transIdx ≠ P.zeroTrans :=
  ((P.mem_yGenList_iff _).mp (P.yGen_mem j)).2
/-- `xGen` is injective. -/
theorem xGen_injective : Function.Injective P.xGen := fun _ _ h ↦ by
  dsimp [xGen] at h; exact P.nodup_xGenList.get_inj_iff.mp h
/-- `yGen` is injective. -/
theorem yGen_injective : Function.Injective P.yGen := fun _ _ h ↦ by
  dsimp [yGen] at h; exact P.nodup_yGenList.get_inj_iff.mp h

/-- Total weight of a list of normal forms with respect to `P.extGenWeight`. -/
def weightNFList (l : List (NormalFormWord P.rank P.index)) : ℕ :=
  (l.map fun u ↦ (P.extGenWeight u : ℕ)).sum
/-- Weight of the empty normal-form list is `0`. -/
@[simp, grind =]
theorem weightNFList_nil : P.weightNFList [] = 0 := by rfl
/-- Weight of a cons normal-form list. -/
@[simp, grind =]
theorem weightNFList_cons (u : NormalFormWord P.rank P.index)
    (l : List (NormalFormWord P.rank P.index)) :
    P.weightNFList (u :: l) = (P.extGenWeight u : ℕ) + P.weightNFList l := by simp [weightNFList]
/-- Weight of a concatenated normal-form list. -/
@[simp, grind =]
theorem weightNFList_append (l₁ l₂ : List (NormalFormWord P.rank P.index)) :
    P.weightNFList (l₁ ++ l₂) = P.weightNFList l₁ + P.weightNFList l₂ := by simp [weightNFList]

end VirtuallyAbelianPresentation

/-! ### Correctness of the Extended Generating Set under a Realization -/

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- `P.identityNF` evaluates to `1_G`. -/
@[simp]
theorem evalNF_identityNF (R : Realizes P G φ S ω) : R.decomp.evalNF P.identityNF = 1 := by
  rw [VirtuallyAbelianPresentation.identityNF_eq, VirtuallyAbelianPresentation.zeroTrans_eq,
    SubgroupTransversal.evalNF_apply]
  dsimp only
  rw [R.decomp.evalCoords_zero, one_mul, R.decomp.trans_zero]

/-- The opaque `P.idTrans` equals `P.zeroTrans` under any realization `R`. -/
theorem idTrans_eq_zeroTrans (R : Realizes P G φ S ω) : P.idTrans = P.zeroTrans := by
  have hmul : R.decomp.evalNF (P.mulNormalForm P.identityNF (P.invNormalForm P.identityNF)) =
      R.decomp.evalNF P.identityNF := by
    rw [R.evalNF_mulNormalForm, R.evalNF_invNormalForm, mul_inv_cancel, R.evalNF_identityNF]
  have hnf := R.decomp.evalNF_injective hmul
  have hti := congrArg NormalFormWord.transIdx hnf
  rw [P.mulNormalForm_apply, P.invNormalForm_apply] at hti
  dsimp only at hti
  rw [R.transIdx_transMul_invTransIdx, VirtuallyAbelianPresentation.identityNF_eq] at hti
  exact hti

/-- `R.decomp.trans P.zeroTrans = 1`. -/
@[simp]
theorem trans_zeroTrans (R : Realizes P G φ S ω) : R.decomp.trans P.zeroTrans = 1 :=
  R.decomp.trans_zero

/-- `R.decomp.idTrans = P.zeroTrans`. -/
theorem decomp_idTrans_eq_zeroTrans (R : Realizes P G φ S ω) :
    R.decomp.idTrans = P.zeroTrans := by
  have h1 := R.decomp.transIdx_one
  rw [← R.evalNF_identityNF, SubgroupTransversal.transIdx_apply, R.decomp.normalForm_evalNF,
    VirtuallyAbelianPresentation.identityNF_eq] at h1
  exact h1.symm

/-- Evaluating `⟨0, ⟨0, P.indexPos⟩⟩` gives `1_G`. -/
@[simp]
theorem evalNF_zero_zero (R : Realizes P G φ S ω) :
    R.decomp.evalNF ⟨0, ⟨0, P.indexPos⟩⟩ = 1 :=
  R.evalNF_identityNF

/-- Evaluating a normal-form list equals the product of its element evaluations. -/
theorem evalNF_evalNFList (R : Realizes P G φ S ω)
    (l : List (NormalFormWord P.rank P.index)) :
    R.decomp.evalNF (P.evalNFList l) = (l.map R.decomp.evalNF).prod := by
  have hfold : ∀ (m : List (NormalFormWord P.rank P.index))
      (acc : NormalFormWord P.rank P.index),
      R.decomp.evalNF (m.foldl P.mulNormalForm acc) =
        R.decomp.evalNF acc * (m.map R.decomp.evalNF).prod := fun m ↦ by
    induction m with
    | nil => intro acc; simp
    | cons u m ih =>
      intro acc
      rw [List.foldl_cons, ih, R.evalNF_mulNormalForm, List.map_cons, List.prod_cons, mul_assoc]
  rw [VirtuallyAbelianPresentation.evalNFList, hfold, R.evalNF_identityNF, one_mul]

/-- Evaluating a concatenated normal-form list multiplies evaluations. -/
theorem evalNF_evalNFList_append (R : Realizes P G φ S ω)
    (l₁ l₂ : List (NormalFormWord P.rank P.index)) :
    R.decomp.evalNF (P.evalNFList (l₁ ++ l₂)) =
      R.decomp.evalNF (P.evalNFList l₁) * R.decomp.evalNF (P.evalNFList l₂) := by
  rw [R.evalNF_evalNFList, R.evalNF_evalNFList, R.evalNF_evalNFList, List.map_append,
    List.prod_append]

/-- Every `P.genNF i` evaluates into `S`. -/
theorem evalNF_genNF_mem (R : Realizes P G φ S ω) (i : Fin P.numGens) :
    R.decomp.evalNF (P.genNF i) ∈ S := by
  rw [VirtuallyAbelianPresentation.genNF_apply, R.evalNF_evalSymbolList]
  exact R.genWords_mem i

/-- Lifting a generator-index word to a word over `S`. -/
def genListToWord (R : Realizes P G φ S ω) (l : List (Fin P.numGens)) : List S :=
  l.map fun i ↦ ⟨R.decomp.evalNF (P.genNF i), R.evalNF_genNF_mem i⟩

/-- `genListToWord` preserves word evaluation. -/
theorem wordEval_genListToWord (R : Realizes P G φ S ω) (l : List (Fin P.numGens)) :
    wordEval (R.genListToWord l) = R.decomp.evalNF (P.evalGenList l) := by
  simp only [VirtuallyAbelianPresentation.evalGenList, R.evalNF_evalNFList, wordEval_def,
    genListToWord, List.map_map]
  rfl

/-- `genListToWord` preserves word weight. -/
theorem wordWeight_genListToWord (R : Realizes P G φ S ω) (l : List (Fin P.numGens)) :
    wordWeight ω (R.genListToWord l) = P.weightGenList l := by
  simp only [wordWeight_def, genListToWord, VirtuallyAbelianPresentation.weightGenList,
    List.map_map]
  congr 1; apply List.map_congr_left
  intro i _
  have hwt := R.genWeights_eq i
  have heq : (⟨R.decomp.evalNF (P.genNF i), R.evalNF_genNF_mem i⟩ : S) =
      ⟨R.decomp.evalSymbolList (P.genWords i), R.genWords_mem i⟩ := by
    apply Subtype.ext; dsimp only
    rw [VirtuallyAbelianPresentation.genNF_apply, R.evalNF_evalSymbolList]
  rw [Function.comp_apply, heq, ← hwt]

/-- Every word `w : List S` lifts to a generator-index word of the same length, evaluation, and
weight. -/
theorem exists_genList_of_word (R : Realizes P G φ S ω) (w : List S) :
    ∃ l : List (Fin P.numGens),
      l.length = w.length ∧
      R.decomp.evalNF (P.evalGenList l) = wordEval w ∧
      P.weightGenList l = wordWeight ω w := by
  induction w with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons s w ih =>
    obtain ⟨l, hlen, heval, hwt⟩ := ih
    obtain ⟨i, hi⟩ := R.genWords_surj s
    refine ⟨i :: l, by simp [hlen], ?_, ?_⟩
    · have hi' : R.decomp.evalNF (P.genNF i) = s.1 := by
        rw [VirtuallyAbelianPresentation.genNF_apply, R.evalNF_evalSymbolList, hi]
      rw [← R.wordEval_genListToWord, genListToWord, List.map_cons, wordEval_cons,
        ← genListToWord, R.wordEval_genListToWord, heval, wordEval_cons]
      dsimp only; rw [hi']
    · have hwi : P.genWeights i = ω s := by
        rw [R.genWeights_eq i]; congr 1; exact Subtype.ext hi
      rw [P.weightGenList_cons, wordWeight_cons, hwi, hwt]

/-- `P.extGenList` faithfully realizes the extended generating set `S \ {1}`. -/
theorem mem_extGenList_iff_wordEval (R : Realizes P G φ S ω) (u : NormalFormWord P.rank P.index) :
    u ∈ P.extGenList ↔
      ∃ w : List S, 1 ≤ w.length ∧ w.length ≤ P.index ∧ wordEval w ≠ 1 ∧
        R.decomp.evalNF u = wordEval w := by
  rw [P.mem_extGenList_iff]
  constructor
  · rintro ⟨hne, l, h1, h2, rfl⟩
    refine ⟨R.genListToWord l, by simpa [genListToWord] using h1,
      by simpa [genListToWord] using h2, ?_, (R.wordEval_genListToWord l).symm⟩
    rw [R.wordEval_genListToWord]
    intro h1'
    exact hne (R.decomp.evalNF_injective (h1'.trans R.evalNF_identityNF.symm))
  · rintro ⟨w, h1, h2, hne, heval⟩
    obtain ⟨l, hlen, hleval, _⟩ := R.exists_genList_of_word w
    have hu : P.evalGenList l = u := R.decomp.evalNF_injective (hleval.trans heval.symm)
    refine ⟨fun h ↦ hne (by rw [← heval, h, R.evalNF_identityNF]), l, hlen ▸ h1, hlen ▸ h2, hu⟩

/-- Exactness of `P.extGenWeight`: for every `u ∈ P.extGenList`, `P.extGenWeight u` equals the
weighted length `elemWeight S ω (evalNF u)`. -/
theorem extGenWeight_eq (R : Realizes P G φ S ω) {u : NormalFormWord P.rank P.index}
    (hu : u ∈ P.extGenList) :
    (P.extGenWeight u : ℕ) = elemWeight S ω (R.decomp.evalNF u) := by
  obtain ⟨hne, l₀, h1, h2, rfl⟩ := (P.mem_extGenList_iff u).mp hu
  let L := (P.allBoundedPairs.filter fun p ↦ p.1 == P.evalGenList l₀ && 0 < p.2).map Prod.snd
  have hw0_pos : 0 < P.weightGenList l₀ := lt_of_lt_of_le (by omega) (P.length_le_weightGenList l₀)
  have hw0_le : P.weightGenList l₀ ≤ P.weightBound :=
    (P.weightGenList_le_mul_maxGenWeight l₀).trans (Nat.mul_le_mul_right _ h2)
  have hw0_mem : P.weightGenList l₀ ∈ L := List.mem_map.mpr ⟨(P.evalGenList l₀, P.weightGenList l₀),
    List.mem_filter.mpr ⟨(P.mem_allBoundedPairs_iff _).mpr ⟨hw0_le, l₀, rfl, rfl⟩,
      by simp [hw0_pos]⟩, rfl⟩
  have hL_ne : L ≠ [] := fun h ↦ by simp [h] at hw0_mem
  have hL_pos : ∀ x ∈ L, 0 < x := fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (by simpa using (List.mem_filter.mp hp).2 : p.1 = P.evalGenList l₀ ∧ 0 < p.2).2
  obtain ⟨hmin_mem, hmin_le⟩ :=
    VirtuallyAbelianPresentation.listMinPos_eq_of_forall_pos hL_ne hL_pos
  change (VirtuallyAbelianPresentation.listMinPos L : ℕ) = _
  apply le_antisymm
  · have hew_le : elemWeight S ω (R.decomp.evalNF (P.evalGenList l₀)) ≤ P.weightGenList l₀ := by
      rw [← R.wordEval_genListToWord l₀, ← R.wordWeight_genListToWord l₀]
      exact elemWeight_le_wordWeight ω rfl
    have hmem_sInf : elemWeight S ω (R.decomp.evalNF (P.evalGenList l₀)) ∈
        {n : ℕ | ∃ w : List S, wordEval w = R.decomp.evalNF (P.evalGenList l₀) ∧
          wordWeight ω w = n} := by
      rw [elemWeight_eq_sInf]
      exact Nat.sInf_mem ⟨P.weightGenList l₀, R.genListToWord l₀,
        R.wordEval_genListToWord l₀, R.wordWeight_genListToWord l₀⟩
    obtain ⟨w, hwe, hww⟩ := hmem_sInf
    obtain ⟨l, _, hleval, hlwt⟩ := R.exists_genList_of_word w
    have hl_eq : P.evalGenList l = P.evalGenList l₀ := R.decomp.evalNF_injective (hleval.trans hwe)
    have hl_pos : 0 < P.weightGenList l := by
      by_contra h0
      have h0' : P.weightGenList l = 0 := by omega
      have hnil : l = [] := List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero (h0' ▸ P.length_le_weightGenList l))
      rw [hnil, P.evalGenList_nil] at hl_eq; exact hne hl_eq.symm
    have hmem_L : P.weightGenList l ∈ L := List.mem_map.mpr ⟨(P.evalGenList l₀, P.weightGenList l),
      List.mem_filter.mpr ⟨(P.mem_allBoundedPairs_iff _).mpr
        ⟨(hlwt.trans hww) ▸ hew_le.trans hw0_le, l, hl_eq, rfl⟩, by simp [hl_pos]⟩, rfl⟩
    rw [← hww, ← hlwt]; exact hmin_le _ hmem_L
  · obtain ⟨p, hp, hpm⟩ := List.mem_map.mp hmin_mem
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    obtain ⟨_, l, hlu, hlw⟩ := (P.mem_allBoundedPairs_iff p).mp hp1
    have hp_eq : p.1 = P.evalGenList l₀ := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp2).1
    rw [← hpm, ← hlw, ← R.wordWeight_genListToWord l]
    exact elemWeight_le_wordWeight ω (by rw [R.wordEval_genListToWord, hlu, hp_eq])

/-- The finite extended generating set `S \ {1} ⊆ G` realized by `R`. -/
noncomputable def extGenFinset (R : Realizes P G φ S ω) : Finset G := by
  classical exact (P.extGenList.map R.decomp.evalNF).toFinset
/-- Membership in `R.extGenFinset`. -/
theorem mem_extGenFinset_iff (R : Realizes P G φ S ω) (g : G) :
    g ∈ R.extGenFinset ↔ ∃ u ∈ P.extGenList, R.decomp.evalNF u = g := by
  classical simp [extGenFinset]
/-- Weight function `ω_S : extGenFinset R → ℕ+`. -/
noncomputable def extGenWeightFn (R : Realizes P G φ S ω) (s : R.extGenFinset) : ℕ+ :=
  P.extGenWeight (R.decomp.normalForm s.1)
/-- For `u ∈ P.extGenList`, `extGenWeightFn` agrees with `P.extGenWeight u`. -/
theorem extGenWeightFn_evalNF (R : Realizes P G φ S ω) {u : NormalFormWord P.rank P.index}
    (hu : u ∈ P.extGenList) :
    R.extGenWeightFn ⟨R.decomp.evalNF u, (R.mem_extGenFinset_iff _).mpr ⟨u, hu, rfl⟩⟩ =
      P.extGenWeight u := by simp [extGenWeightFn, R.decomp.normalForm_evalNF]
/-- Every element `s ∈ extGenFinset R` has weight `elemWeight S ω s.1`. -/
theorem extGenWeightFn_eq_elemWeight (R : Realizes P G φ S ω) (s : R.extGenFinset) :
    (R.extGenWeightFn s : ℕ) = elemWeight S ω s.1 := by
  obtain ⟨u, hu, hsu⟩ := (R.mem_extGenFinset_iff s.1).mp s.2
  rw [extGenWeightFn, (R.decomp.normalForm_eq_iff s.1 u).mpr hsu.symm, R.extGenWeight_eq hu, hsu]

/-- If `S` generates `G` as a monoid, so does the extended generating set `S \ {1}`. -/
theorem submonoid_closure_extGenFinset_eq_top (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) :
    Submonoid.closure (R.extGenFinset : Set G) = ⊤ := by
  rw [eq_top_iff, ← hgen, Submonoid.closure_le]
  intro g hg
  by_cases hg1 : g = 1
  · subst hg1; exact Submonoid.one_mem _
  · refine Submonoid.subset_closure ((Finset.mem_coe).mpr ((R.mem_extGenFinset_iff g).mpr
      ⟨R.decomp.normalForm g, (R.mem_extGenList_iff_wordEval _).mpr
        ⟨[⟨g, hg⟩], by simp, P.indexPos, by simpa [wordEval_singleton] using hg1,
          by rw [R.decomp.evalNF_normalForm, wordEval_singleton]⟩, R.decomp.evalNF_normalForm g⟩))

/-- Passing to the extended generating set preserves every element weight. -/
theorem elemWeight_extGenFinset_eq (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) (g : G) :
    elemWeight R.extGenFinset R.extGenWeightFn g = elemWeight S ω g := by
  apply le_antisymm
  · obtain ⟨w, hwg, hww⟩ := exists_geodesic ω hgen g
    have hbuild : ∀ m : List S,
        elemWeight R.extGenFinset R.extGenWeightFn (wordEval m) ≤ wordWeight ω m := fun m ↦ by
      induction m with
      | nil => simp
      | cons s m ih =>
        rw [wordEval_cons, wordWeight_cons]
        by_cases hs1 : s.1 = 1
        · rw [hs1, one_mul]; exact ih.trans (Nat.le_add_left _ _)
        · have hs_mem : s.1 ∈ R.extGenFinset := (R.mem_extGenFinset_iff s.1).mpr
            ⟨R.decomp.normalForm s.1, (R.mem_extGenList_iff_wordEval _).mpr
              ⟨[s], by simp, P.indexPos, by simpa [wordEval_singleton] using hs1,
                by rw [R.decomp.evalNF_normalForm, wordEval_singleton]⟩,
              R.decomp.evalNF_normalForm s.1⟩
          have hwt_s : (R.extGenWeightFn ⟨s.1, hs_mem⟩ : ℕ) ≤ (ω s : ℕ) := by
            rw [R.extGenWeightFn_eq_elemWeight]
            simpa [wordWeight_singleton] using
              elemWeight_le_wordWeight ω (w := [s]) (wordEval_singleton s)
          have htri := elemWeight_mul_le R.extGenWeightFn
            (R.submonoid_closure_extGenFinset_eq_top hgen) s.1 (wordEval m)
          have hs_le : elemWeight R.extGenFinset R.extGenWeightFn s.1 ≤
              (R.extGenWeightFn ⟨s.1, hs_mem⟩ : ℕ) := by
            simpa [wordWeight_singleton] using elemWeight_le_wordWeight R.extGenWeightFn
              (w := [⟨s.1, hs_mem⟩]) (wordEval_singleton _)
          omega
    rw [← hww, ← hwg]; exact hbuild w
  · obtain ⟨w, hwg, hww⟩ := exists_geodesic R.extGenWeightFn
      (R.submonoid_closure_extGenFinset_eq_top hgen) g
    have hbuild : ∀ m : List R.extGenFinset,
        elemWeight S ω (wordEval m) ≤ wordWeight R.extGenWeightFn m := fun m ↦ by
      induction m with
      | nil => simp
      | cons s m ih =>
        rw [wordEval_cons, wordWeight_cons, R.extGenWeightFn_eq_elemWeight s]
        exact (elemWeight_mul_le ω hgen s.1 (wordEval m)).trans (Nat.add_le_add_left ih _)
    rw [← hww, ← hwg]; exact hbuild w

/-- Any list of `P.extGenList` elements has weight at least `elemWeight S ω` of its evaluation. -/
theorem elemWeight_le_weightNFList (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤)
    (l : List (NormalFormWord P.rank P.index)) (hl : ∀ u ∈ l, u ∈ P.extGenList) :
    elemWeight S ω (R.decomp.evalNF (P.evalNFList l)) ≤ P.weightNFList l := by
  rw [R.evalNF_evalNFList]
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons, P.weightNFList_cons,
      R.extGenWeight_eq (hl u (List.mem_cons_self ..))]
    exact (elemWeight_mul_le ω hgen _ _).trans
      (Nat.add_le_add_left (ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) _)

end Realizes

/-! ### Definition 3.4: Patterns and Patterned Words -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

private def listsOfLength {α : Type*} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => xs.flatMap fun a ↦ (listsOfLength xs k).map (a :: ·)

private theorem mem_listsOfLength_iff {α : Type*} (xs : List α) (k : ℕ) (l : List α) :
    l ∈ listsOfLength xs k ↔ l.length = k ∧ ∀ a ∈ l, a ∈ xs := by
  induction k generalizing l with
  | zero =>
    simp only [listsOfLength, List.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun ⟨h, _⟩ ↦ List.eq_nil_of_length_eq_zero h⟩
  | succ k ih =>
    simp only [listsOfLength, List.mem_flatMap, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, t, ht, rfl⟩; obtain ⟨hl, hm⟩ := (ih t).mp ht
      exact ⟨by simp [hl], fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hm x)⟩
    · rintro ⟨hl, hm⟩; cases l with
      | nil => simp at hl
      | cons a t =>
        exact ⟨a, hm a (List.mem_cons_self ..), t,
          (ih t).mpr ⟨by simpa using hl, fun x hx ↦ hm x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

private theorem nodup_listsOfLength {α : Type*} {xs : List α} (hxs : xs.Nodup) (k : ℕ) :
    (listsOfLength xs k).Nodup := by
  induction k with
  | zero => simp [listsOfLength]
  | succ k ih =>
    rw [listsOfLength, List.nodup_flatMap]
    refine ⟨fun _ _ ↦ ih.map (fun _ _ h ↦ (List.cons.inj h).2),
      hxs.imp_of_mem fun {a b} _ _ hab ↦ List.disjoint_left.mpr fun l h1 h2 ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, hc⟩ := List.mem_map.mp h2
    exact hab (List.cons.inj hc).1.symm

/-- Computable finite list `P` of all patterns `π ∈ Y^*` of length at most `P.index`. -/
def allPatterns : List (List (Fin P.yGenList.length)) :=
  (List.range (P.index + 1)).flatMap (listsOfLength (List.finRange P.yGenList.length))

/-- Membership characterization for `P.allPatterns`. -/
@[simp, grind =]
theorem mem_allPatterns_iff (π : List (Fin P.yGenList.length)) :
    π ∈ P.allPatterns ↔ π.length ≤ P.index := by
  simp only [allPatterns, List.mem_flatMap, List.mem_range, mem_listsOfLength_iff,
    List.mem_finRange, implies_true, and_true]
  exact ⟨fun ⟨k, hk, hlen⟩ ↦ by omega, fun hle ↦ ⟨π.length, Nat.lt_succ_of_le hle, rfl⟩⟩

/-- `P.allPatterns` has no duplicate patterns. -/
theorem nodup_allPatterns : P.allPatterns.Nodup := by
  rw [allPatterns, List.nodup_flatMap]
  refine ⟨fun k _ ↦ nodup_listsOfLength (List.nodup_finRange _) k,
    (List.nodup_range (n := P.index + 1)).imp_of_mem fun {a b} _ _ hab ↦
      List.disjoint_left.mpr fun π h1 h2 ↦
        hab (((mem_listsOfLength_iff _ _ _).mp h1).1.symm.trans
          ((mem_listsOfLength_iff _ _ _).mp h2).1)⟩

/-- Fixed computable strict total order on `P.allPatterns` given by list index. -/
def patternLt (μ π : List (Fin P.yGenList.length)) : Prop :=
  P.allPatterns.idxOf μ < P.allPatterns.idxOf π
/-- Decidability of `patternLt`. -/
instance instDecidablePatternLt (μ π : List (Fin P.yGenList.length)) :
    Decidable (P.patternLt μ π) :=
  inferInstanceAs (Decidable (P.allPatterns.idxOf μ < P.allPatterns.idxOf π))
/-- Unfolding characterization of `patternLt`. -/
@[simp, grind =]
theorem patternLt_iff (μ π : List (Fin P.yGenList.length)) :
    P.patternLt μ π ↔ P.allPatterns.idxOf μ < P.allPatterns.idxOf π := Iff.rfl
/-- `patternLt` is trichotomous on `P.allPatterns`. -/
theorem patternLt_trichotomy {μ π : List (Fin P.yGenList.length)} (hμ : μ ∈ P.allPatterns) :
    P.patternLt μ π ∨ μ = π ∨ P.patternLt π μ := by
  rcases lt_trichotomy (P.allPatterns.idxOf μ) (P.allPatterns.idxOf π) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((List.idxOf_inj hμ).mp h))
  · exact Or.inr (Or.inr h)

/-- Dimension `m_π = (|π| + 1) * |X|` of `π`-patterned words. -/
def patternDim (π : List (Fin P.yGenList.length)) : ℕ := (π.length + 1) * P.xGenList.length
/-- Unfolding identity for `patternDim`. -/
@[simp, grind =]
theorem patternDim_apply (π : List (Fin P.yGenList.length)) :
    P.patternDim π = (π.length + 1) * P.xGenList.length := by rfl
/-- Normal form `\overline{π}` of a pattern `π`. -/
def evalPattern (π : List (Fin P.yGenList.length)) : NormalFormWord P.rank P.index :=
  P.evalNFList (π.map P.yGen)
/-- Unfolding identity for `evalPattern`. -/
theorem evalPattern_apply (π : List (Fin P.yGenList.length)) :
    P.evalPattern π = P.evalNFList (π.map P.yGen) := by rfl
/-- Transversal index `t_π` of a pattern `π`. -/
def patternTrans (π : List (Fin P.yGenList.length)) : Fin P.index := (P.evalPattern π).transIdx
/-- Unfolding identity for `patternTrans`. -/
theorem patternTrans_apply (π : List (Fin P.yGenList.length)) :
    P.patternTrans π = (P.evalPattern π).transIdx := by rfl

/-- Canonical `X`-block word `x_1^{e_1} ⋯ x_r^{e_r}` for exponent vector `e`. -/
def xBlockList (e : Fin P.xGenList.length → ℕ) : List (NormalFormWord P.rank P.index) :=
  (List.finRange P.xGenList.length).flatMap fun i ↦ List.replicate (e i) (P.xGen i)
/-- Unfolding identity for `xBlockList`. -/
theorem xBlockList_apply (e : Fin P.xGenList.length → ℕ) :
    P.xBlockList e =
      (List.finRange P.xGenList.length).flatMap fun i ↦ List.replicate (e i) (P.xGen i) := by rfl

/-- Every element of `xBlockList e` belongs to `P.xGenList`. -/
theorem mem_xBlockList_mem_xGenList (e : Fin P.xGenList.length → ℕ)
    {u : NormalFormWord P.rank P.index} (hu : u ∈ P.xBlockList e) : u ∈ P.xGenList := by
  simp only [xBlockList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hu
  obtain ⟨i, _, rfl⟩ := hu; exact P.xGen_mem i

/-- Multiplicity of `P.xGen i` in `P.xBlockList e` equals `e i`. -/
theorem count_xBlockList (e : Fin P.xGenList.length → ℕ) (i : Fin P.xGenList.length) :
    (P.xBlockList e).count (P.xGen i) = e i := by
  have haux : ∀ l : List (Fin P.xGenList.length), l.Nodup →
      (l.flatMap fun j ↦ List.replicate (e j) (P.xGen j)).count (P.xGen i) =
        if i ∈ l then e i else 0 := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hnd; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.count_append, ih hnd.2]
      by_cases hia : i = a
      · subst hia; simp [hnd.1]
      · have hne : P.xGen a ≠ P.xGen i := fun h ↦ hia (P.xGen_injective h).symm
        simp only [List.count_replicate, beq_iff_eq, hne, ↓reduceIte, zero_add, List.mem_cons, hia,
          false_or]
  rw [xBlockList]; simpa using haux (List.finRange P.xGenList.length) (List.nodup_finRange _)

/-- `xBlockList` is injective on exponent vectors. -/
theorem xBlockList_injective : Function.Injective P.xBlockList := fun e₁ e₂ h ↦ by
  funext i; rw [← P.count_xBlockList e₁ i, h, P.count_xBlockList e₂ i]

/-- Weight of `xBlockList e` as a linear combination of generator weights. -/
theorem weightNFList_xBlockList (e : Fin P.xGenList.length → ℕ) :
    P.weightNFList (P.xBlockList e) =
      ∑ i : Fin P.xGenList.length, e i * (P.extGenWeight (P.xGen i) : ℕ) := by
  have haux : ∀ l : List (Fin P.xGenList.length),
      P.weightNFList (l.flatMap fun i ↦ List.replicate (e i) (P.xGen i)) =
        (l.map fun i ↦ e i * (P.extGenWeight (P.xGen i) : ℕ)).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, P.weightNFList_append, ih, List.map_cons, List.sum_cons]
      congr 1; simp [weightNFList, List.map_replicate, List.sum_replicate]
  rw [xBlockList, haux, Finset.sum_eq_multiset_sum]
  simp [Finset.univ, Fintype.elems, List.finRange]

/-- Leading `r`-coordinate slice of a `π`-exponent vector. -/
def headBlock {π : List (Fin P.yGenList.length)} (v : Fin (P.patternDim π) → ℕ) :
    Fin P.xGenList.length → ℕ :=
  fun i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
/-- Evaluation of `headBlock`. -/
@[simp, grind =]
theorem headBlock_apply {π : List (Fin P.yGenList.length)} (v : Fin (P.patternDim π) → ℕ)
    (i : Fin P.xGenList.length) :
    P.headBlock v i = v ⟨i.1, by
      rw [P.patternDim_apply]
      exact Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩ := by
  rfl

/-- Trailing exponent vector after dropping the first `r` coordinates of a `(j :: π)`-vector. -/
def tailBlock {j : Fin P.yGenList.length} {π : List (Fin P.yGenList.length)}
    (v : Fin (P.patternDim (j :: π)) → ℕ) : Fin (P.patternDim π) → ℕ :=
  fun m ↦ v ⟨m.1 + P.xGenList.length, by
    have hm : m.1 < (π.length + 1) * P.xGenList.length := m.2
    have hmul : (π.length + 1 + 1) * P.xGenList.length =
        (π.length + 1) * P.xGenList.length + P.xGenList.length :=
      Nat.succ_mul (π.length + 1) P.xGenList.length
    change m.1 + P.xGenList.length < (π.length + 1 + 1) * P.xGenList.length; omega⟩
/-- Evaluation of `tailBlock`. -/
@[simp, grind =]
theorem tailBlock_apply {j : Fin P.yGenList.length} {π : List (Fin P.yGenList.length)}
    (v : Fin (P.patternDim (j :: π)) → ℕ) (m : Fin (P.patternDim π)) :
    P.tailBlock v m = v ⟨m.1 + P.xGenList.length, by
      have hm := m.2
      have h1 := P.patternDim_apply (j :: π)
      have h2 := P.patternDim_apply π
      rw [List.length_cons, Nat.succ_mul] at h1; omega⟩ := by rfl

/-- Prepend a leading `X`-exponent block `e` onto a `π`-exponent vector `v`. -/
def consBlock {j : Fin P.yGenList.length} {π : List (Fin P.yGenList.length)}
    (e : Fin P.xGenList.length → ℕ) (v : Fin (P.patternDim π) → ℕ) :
    Fin (P.patternDim (j :: π)) → ℕ :=
  fun m ↦
    if h : m.1 < P.xGenList.length then e ⟨m.1, h⟩
    else v ⟨m.1 - P.xGenList.length, by
      have hm : m.1 < (π.length + 1 + 1) * P.xGenList.length := m.2
      have hmul : (π.length + 1 + 1) * P.xGenList.length =
          (π.length + 1) * P.xGenList.length + P.xGenList.length :=
        Nat.succ_mul (π.length + 1) P.xGenList.length
      change m.1 - P.xGenList.length < (π.length + 1) * P.xGenList.length
      omega⟩

/-- `headBlock (consBlock e v) = e`. -/
@[simp, grind =]
theorem headBlock_consBlock {j : Fin P.yGenList.length} {π : List (Fin P.yGenList.length)}
    (e : Fin P.xGenList.length → ℕ) (v : Fin (P.patternDim π) → ℕ) :
    P.headBlock (P.consBlock (j := j) e v) = e := by funext i; simp [headBlock, consBlock, i.2]
/-- `tailBlock (consBlock e v) = v`. -/
@[simp, grind =]
theorem tailBlock_consBlock {j : Fin P.yGenList.length} {π : List (Fin P.yGenList.length)}
    (e : Fin P.xGenList.length → ℕ) (v : Fin (P.patternDim π) → ℕ) :
    P.tailBlock (P.consBlock (j := j) e v) = v := by
  funext m; have hnot : ¬ (m.1 + P.xGenList.length < P.xGenList.length) := by omega
  simp [tailBlock, consBlock, hnot]
/-- `consBlock (headBlock v) (tailBlock v) = v`. -/
@[simp, grind =]
theorem consBlock_headBlock_tailBlock {j : Fin P.yGenList.length}
    {π : List (Fin P.yGenList.length)} (v : Fin (P.patternDim (j :: π)) → ℕ) :
    P.consBlock (j := j) (P.headBlock v) (P.tailBlock v) = v := by
  funext m; dsimp only [consBlock, headBlock, tailBlock]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp only; omega

/-- Computable `π`-patterned word in `S^*` corresponding to exponent vector `v`
(inverse of `φ_π`). -/
def patternedWordList : (π : List (Fin P.yGenList.length)) → (Fin (P.patternDim π) → ℕ) →
    List (NormalFormWord P.rank P.index)
  | [], v => P.xBlockList (P.headBlock v)
  | j :: π', v => P.xBlockList (P.headBlock v) ++ P.yGen j :: patternedWordList π' (P.tailBlock v)
/-- Unfolding of `patternedWordList` on the empty pattern. -/
@[simp, grind =]
theorem patternedWordList_nil (v : Fin (P.patternDim []) → ℕ) :
    P.patternedWordList [] v = P.xBlockList (P.headBlock v) := by rfl
/-- Unfolding of `patternedWordList` on a nonempty pattern. -/
@[simp, grind =]
theorem patternedWordList_cons (j : Fin P.yGenList.length) (π : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim (j :: π)) → ℕ) :
    P.patternedWordList (j :: π) v =
      P.xBlockList (P.headBlock v) ++ P.yGen j :: P.patternedWordList π (P.tailBlock v) := by rfl

/-- Every letter of a patterned word belongs to `P.extGenList`. -/
theorem mem_patternedWordList_mem_extGenList (π : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim π) → ℕ) {u : NormalFormWord P.rank P.index}
    (hu : u ∈ P.patternedWordList π v) : u ∈ P.extGenList := by
  induction π with
  | nil => exact ((P.mem_xGenList_iff u).mp (P.mem_xBlockList_mem_xGenList _ hu)).1
  | cons j π ih =>
    rw [patternedWordList_cons, List.mem_append, List.mem_cons] at hu
    rcases hu with hx | rfl | htail
    · exact ((P.mem_xGenList_iff u).mp (P.mem_xBlockList_mem_xGenList _ hx)).1
    · exact ((P.mem_yGenList_iff _).mp (P.yGen_mem j)).1
    · exact ih (P.tailBlock v) htail

/-- Injectivity of `P.patternedWordList π` (showing `φ_π : W^π ≃ ℕ^{m_π}` is a bijection). -/
theorem patternedWordList_injective (π : List (Fin P.yGenList.length)) :
    Function.Injective (P.patternedWordList π) := by
  induction π with
  | nil =>
    intro v₁ v₂ h; have hhb := P.xBlockList_injective h
    funext m; exact congrFun hhb ⟨m.1, by simpa [patternDim] using m.2⟩
  | cons j π ih =>
    intro v₁ v₂ h; simp only [patternedWordList_cons] at h
    have hsplit : ∀ (e : Fin P.xGenList.length → ℕ) (r : List (NormalFormWord P.rank P.index)),
        (P.xBlockList e ++ P.yGen j :: r).takeWhile (fun u ↦ u.transIdx == P.zeroTrans) =
          P.xBlockList e := fun e r ↦ by
      have hall : ∀ u ∈ P.xBlockList e, (u.transIdx == P.zeroTrans) = true := fun u hu ↦
        beq_iff_eq.mpr ((P.mem_xGenList_iff u).mp (P.mem_xBlockList_mem_xGenList e hu)).2
      have hy : ((P.yGen j).transIdx == P.zeroTrans) = false :=
        beq_eq_false_iff_ne.mpr (P.yGen_transIdx_ne j)
      have haux : ∀ l : List (NormalFormWord P.rank P.index),
          (∀ u ∈ l, (u.transIdx == P.zeroTrans) = true) →
          (l ++ P.yGen j :: r).takeWhile (fun u ↦ u.transIdx == P.zeroTrans) = l := fun l ↦ by
        induction l with
        | nil => intro _; rw [List.nil_append, List.takeWhile_cons, hy]; rfl
        | cons a l ihl =>
          intro ha; rw [List.cons_append, List.takeWhile_cons, ha a (List.mem_cons_self ..)]
          rw [ihl (fun u hu ↦ ha u (List.mem_cons_of_mem _ hu))]; rfl
      exact haux (P.xBlockList e) hall
    have hxEq : P.xBlockList (P.headBlock v₁) = P.xBlockList (P.headBlock v₂) := by
      have := congrArg (List.takeWhile fun u ↦ u.transIdx == P.zeroTrans) h
      rwa [hsplit, hsplit] at this
    have hhead := P.xBlockList_injective hxEq
    rw [hxEq] at h
    have htail := ih (List.cons.inj (List.append_cancel_left h)).2
    rw [← P.consBlock_headBlock_tailBlock (j := j) v₁,
      ← P.consBlock_headBlock_tailBlock (j := j) v₂, hhead, htail]

/-- Computable normal form of a `π`-patterned word. -/
def evalPatternedWord (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    NormalFormWord P.rank P.index := P.evalNFList (P.patternedWordList π v)
/-- Unfolding identity for `evalPatternedWord`. -/
theorem evalPatternedWord_apply (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    P.evalPatternedWord π v = P.evalNFList (P.patternedWordList π v) := by rfl
/-- Computable word weight `ω_S(w)` of a `π`-patterned word. -/
def weightPatternedWord (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) : ℕ :=
  P.weightNFList (P.patternedWordList π v)
/-- Unfolding identity for `weightPatternedWord`. -/
theorem weightPatternedWord_apply (π : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim π) → ℕ) :
    P.weightPatternedWord π v = P.weightNFList (P.patternedWordList π v) := by rfl

end VirtuallyAbelianPresentation

/-! ### Proposition 3.5: Existence of Geodesic Patterned Words -/

section PatternedGeodesic

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

private theorem exists_xBlockList_of_xGenList (R : Realizes P G φ S ω)
    (l : List (NormalFormWord P.rank P.index)) (hl : ∀ u ∈ l, u ∈ P.xGenList) :
    ∃ e : Fin P.xGenList.length → ℕ,
      R.decomp.evalNF (P.evalNFList (P.xBlockList e)) = R.decomp.evalNF (P.evalNFList l) ∧
      P.weightNFList (P.xBlockList e) = P.weightNFList l := by
  let e : Fin P.xGenList.length → ℕ := fun i ↦ l.count (P.xGen i)
  have hperm : List.Perm (P.xBlockList e) l := List.perm_iff_count.mpr fun u ↦ by
    by_cases hu : u ∈ P.xGenList
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu; exact P.count_xBlockList e i
    · rw [List.count_eq_zero.mpr (fun hm ↦ hu (P.mem_xBlockList_mem_xGenList e hm)),
        List.count_eq_zero.mpr (fun hm ↦ hu (hl u hm))]
  refine ⟨e, ?_, (hperm.map fun u ↦ (P.extGenWeight u : ℕ)).sum_eq⟩
  rw [R.evalNF_evalNFList, R.evalNF_evalNFList]
  have hmem : ∀ a ∈ l, R.decomp.evalNF a ∈ R.decomp.subgroup := fun a ha ↦ by
    rw [SubgroupTransversal.evalNF_apply, ((P.mem_xGenList_iff a).mp (hl a ha)).2,
      R.trans_zeroTrans, mul_one]; exact R.decomp.evalCoords_mem _
  have hcomm : ∀ l₁ l₂ : List (NormalFormWord P.rank P.index),
      List.Perm l₁ l₂ → (∀ a ∈ l₂, R.decomp.evalNF a ∈ R.decomp.subgroup) →
      (l₁.map R.decomp.evalNF).prod = (l₂.map R.decomp.evalNF).prod := fun l₁ l₂ hp ↦ by
    induction hp with
    | nil => exact fun _ ↦ rfl
    | cons x _ ih =>
      intro hm; simp only [List.map_cons, List.prod_cons]
      rw [ih (fun a ha ↦ hm a (List.mem_cons_of_mem _ ha))]
    | swap x y l =>
      intro hm; simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      have hx := hm x (List.mem_cons_self ..)
      have hy := hm y (List.mem_cons_of_mem x (List.mem_cons_self ..))
      have hxy : R.decomp.evalNF y * R.decomp.evalNF x = R.decomp.evalNF x * R.decomp.evalNF y :=
        congrArg Subtype.val
          (IsMulCommutative.is_comm.comm (⟨_, hy⟩ : R.decomp.subgroup) ⟨_, hx⟩)
      rw [hxy]
    | trans _ hp2 ih1 ih2 => intro hm; exact (ih1 fun a ha ↦ hm a (hp2.subset ha)).trans (ih2 hm)
  exact hcomm _ _ hperm hmem

private def blockItemEval (R : Realizes P G φ S ω)
    (p : List (Fin P.numGens) × List (NormalFormWord P.rank P.index)) : G :=
  R.decomp.evalNF (P.evalGenList p.1) * R.decomp.evalNF (P.evalNFList p.2)

private def blockItemWt (P : VirtuallyAbelianPresentation)
    (p : List (Fin P.numGens) × List (NormalFormWord P.rank P.index)) : ℕ :=
  P.weightGenList p.1 + P.weightNFList p.2

private def evalBlocks (R : Realizes P G φ S ω) (b₀ : List (NormalFormWord P.rank P.index))
    (bs : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index))) : G :=
  R.decomp.evalNF (P.evalNFList b₀) * (bs.map (blockItemEval R)).prod

private def weightBlocks (P : VirtuallyAbelianPresentation)
    (b₀ : List (NormalFormWord P.rank P.index))
    (bs : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index))) : ℕ :=
  P.weightNFList b₀ + (bs.map (blockItemWt P)).sum

private theorem evalBlocks_append (R : Realizes P G φ S ω)
    (b₀ : List (NormalFormWord P.rank P.index))
    (bs₁ bs₂ : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index))) :
    evalBlocks R b₀ (bs₁ ++ bs₂) = evalBlocks R b₀ bs₁ * (bs₂.map (blockItemEval R)).prod := by
  simp [evalBlocks, mul_assoc]

private theorem split_take_drop {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    l = l.take i ++ (l.drop i).take (j - i) ++ l.drop j := by
  have h1 := List.take_append_drop j l
  have h2 := List.take_append_drop i (l.take j)
  rw [List.take_take, Nat.min_eq_left hij, List.drop_take] at h2
  conv_lhs => rw [← h1, ← h2]

private theorem evalNF_evalNFList_mem_subgroup (R : Realizes P G φ S ω)
    (l : List (NormalFormWord P.rank P.index)) (hl : ∀ u ∈ l, u ∈ P.xGenList) :
    R.decomp.evalNF (P.evalNFList l) ∈ R.decomp.subgroup := by
  rw [R.evalNF_evalNFList]
  induction l with
  | nil => simp [R.decomp.subgroup.one_mem]
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons]
    have ht := ((P.mem_xGenList_iff u).mp (hl u (List.mem_cons_self ..))).2
    have hu : R.decomp.evalNF u ∈ R.decomp.subgroup := by
      rw [SubgroupTransversal.evalNF_apply, ht, R.trans_zeroTrans, mul_one]
      exact R.decomp.evalCoords_mem _
    exact R.decomp.subgroup.mul_mem hu (ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))

private theorem blockProd_mem_subgroup (R : Realizes P G φ S ω)
    (bs : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index)))
    (hb : ∀ p ∈ bs, ∀ x ∈ p.2, x ∈ P.xGenList)
    (hu : (bs.map fun p ↦ R.decomp.evalNF (P.evalGenList p.1)).prod ∈ R.decomp.subgroup) :
    (bs.map (blockItemEval R)).prod ∈ R.decomp.subgroup := by
  have := R.decomp.normal
  have hcoset : ∀ m : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index)),
      (∀ p ∈ m, ∀ x ∈ p.2, x ∈ P.xGenList) →
      QuotientGroup.mk (s := R.decomp.subgroup) (m.map (blockItemEval R)).prod =
      QuotientGroup.mk (s := R.decomp.subgroup)
        (m.map fun p ↦ R.decomp.evalNF (P.evalGenList p.1)).prod := fun m ↦ by
    induction m with
    | nil => exact fun _ ↦ rfl
    | cons p m ih =>
      intro hm
      have hp := evalNF_evalNFList_mem_subgroup R p.2 (hm p (List.mem_cons_self ..))
      have hq : QuotientGroup.mk (s := R.decomp.subgroup) (blockItemEval R p) =
          QuotientGroup.mk (s := R.decomp.subgroup) (R.decomp.evalNF (P.evalGenList p.1)) := by
        rw [QuotientGroup.eq]; simpa [blockItemEval, mul_assoc] using hp
      simp only [List.map_cons, List.prod_cons, QuotientGroup.mk_mul, hq,
        ih (fun q hq' ↦ hm q (List.mem_cons_of_mem _ hq'))]
  have hq : QuotientGroup.mk (s := R.decomp.subgroup) (bs.map (blockItemEval R)).prod =
      QuotientGroup.mk (s := R.decomp.subgroup) 1 := by
    rw [hcoset bs hb, QuotientGroup.eq]; simpa using R.decomp.subgroup.inv_mem hu
  simpa using R.decomp.subgroup.inv_mem (QuotientGroup.eq.mp hq)

private theorem blocks_to_patterned (R : Realizes P G φ S ω)
    (b₀ : List (NormalFormWord P.rank P.index))
    (bs : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index)))
    (hb₀ : ∀ x ∈ b₀, x ∈ P.xGenList)
    (hb : ∀ p ∈ bs, 1 ≤ p.1.length ∧ p.1.length ≤ P.index ∧ ∀ x ∈ p.2, x ∈ P.xGenList) :
    ∃ (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ),
      π.length ≤ bs.length ∧
      R.decomp.evalNF (P.evalPatternedWord π v) = evalBlocks R b₀ bs ∧
      P.weightPatternedWord π v ≤ weightBlocks P b₀ bs := by
  induction bs generalizing b₀ with
  | nil =>
    obtain ⟨e, heval, hwt⟩ := exists_xBlockList_of_xGenList R b₀ hb₀
    let v : Fin (P.patternDim []) → ℕ := fun m ↦
      e ⟨m.1, by simpa [VirtuallyAbelianPresentation.patternDim] using m.2⟩
    have hhb : P.headBlock v = e := by funext i; rfl
    exact ⟨[], v, le_rfl,
      by simp [VirtuallyAbelianPresentation.evalPatternedWord, hhb, heval, evalBlocks],
      by simp [VirtuallyAbelianPresentation.weightPatternedWord, hhb, hwt, weightBlocks]⟩
  | cons p bs ih =>
    obtain ⟨h1, h2, hp2⟩ := hb p (List.mem_cons_self ..)
    have hbs := fun q hq ↦ hb q (List.mem_cons_of_mem _ hq)
    let u := P.evalGenList p.1
    by_cases hu1 : u = P.identityNF
    · obtain ⟨π, v, hlen, heval, hwt⟩ := ih (b₀ ++ p.2)
        (fun x hx ↦ (List.mem_append.mp hx).elim (hb₀ x) (hp2 x)) hbs
      refine ⟨π, v, hlen.trans (Nat.le_succ _), ?_, ?_⟩
      · rw [heval]; simp only [evalBlocks, blockItemEval, List.map_cons, List.prod_cons,
          R.evalNF_evalNFList_append, show P.evalGenList p.1 = P.identityNF from hu1,
          R.evalNF_identityNF, one_mul, mul_assoc]
      · refine hwt.trans ?_
        simp only [weightBlocks, blockItemWt, P.weightNFList_append, List.map_cons, List.sum_cons]
        omega
    · have hu_ext : u ∈ P.extGenList := (P.mem_extGenList_iff u).mpr ⟨hu1, p.1, h1, h2, rfl⟩
      have hu_wt : (P.extGenWeight u : ℕ) ≤ P.weightGenList p.1 := by
        rw [R.extGenWeight_eq hu_ext, ← R.wordWeight_genListToWord p.1]
        exact elemWeight_le_wordWeight ω (R.wordEval_genListToWord p.1)
      by_cases hut : u.transIdx = P.zeroTrans
      · have hu_x : u ∈ P.xGenList := (P.mem_xGenList_iff u).mpr ⟨hu_ext, hut⟩
        obtain ⟨π, v, hlen, heval, hwt⟩ := ih (b₀ ++ u :: p.2) (fun x hx ↦ by
          rcases List.mem_append.mp hx with h | h
          · exact hb₀ x h
          · exact (List.mem_cons.mp h).elim (· ▸ hu_x) (hp2 x)) hbs
        refine ⟨π, v, hlen.trans (Nat.le_succ _), ?_, ?_⟩
        · rw [heval]
          simp only [evalBlocks, blockItemEval, List.map_cons, List.prod_cons,
            R.evalNF_evalNFList_append, R.evalNF_evalNFList, mul_assoc, u]
        · refine hwt.trans ?_
          simp only [weightBlocks, blockItemWt, P.weightNFList_append, P.weightNFList_cons,
            List.map_cons, List.sum_cons]; omega
      · obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((P.mem_yGenList_iff u).mpr ⟨hu_ext, hut⟩)
        obtain ⟨e, heval_e, hwt_e⟩ := exists_xBlockList_of_xGenList R b₀ hb₀
        obtain ⟨π, v, hlen, heval_tail, hwt_tail⟩ := ih p.2 hp2 hbs
        refine ⟨j :: π, P.consBlock (j := j) e v, Nat.succ_le_succ hlen, ?_, ?_⟩
        · rw [VirtuallyAbelianPresentation.evalPatternedWord, P.patternedWordList_cons,
            P.headBlock_consBlock, P.tailBlock_consBlock, R.evalNF_evalNFList_append, heval_e]
          have hcons : R.decomp.evalNF (P.evalNFList (P.yGen j :: P.patternedWordList π v)) =
              R.decomp.evalNF (P.yGen j) * R.decomp.evalNF (P.evalPatternedWord π v) := by
            rw [R.evalNF_evalNFList, List.map_cons, List.prod_cons, ← R.evalNF_evalNFList]; rfl
          rw [hcons, heval_tail]
          simp only [evalBlocks, blockItemEval, List.map_cons, List.prod_cons,
            VirtuallyAbelianPresentation.yGen, hj, u, mul_assoc]
        · rw [VirtuallyAbelianPresentation.weightPatternedWord, P.patternedWordList_cons,
            P.headBlock_consBlock, P.tailBlock_consBlock, P.weightNFList_append,
            P.weightNFList_cons, hwt_e, show P.yGen j = u from hj]
          change P.weightNFList b₀ + ((P.extGenWeight u : ℕ) + P.weightPatternedWord π v) ≤ _
          simp only [weightBlocks, blockItemWt, List.map_cons, List.sum_cons] at hwt_tail ⊢
          omega

private def appendTailX {P : VirtuallyAbelianPresentation}
    (b₀ : List (NormalFormWord P.rank P.index))
    (bs : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index)))
    (extra : List (NormalFormWord P.rank P.index)) :
    List (NormalFormWord P.rank P.index) ×
      List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index)) :=
  match bs.reverse with
  | [] => (b₀ ++ extra, [])
  | last :: revRest => (b₀, revRest.reverse ++ [(last.1, last.2 ++ extra)])

private theorem appendTailX_props (R : Realizes P G φ S ω)
    (b₀ : List (NormalFormWord P.rank P.index))
    (bs : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index)))
    (extra : List (NormalFormWord P.rank P.index))
    (hb₀ : ∀ x ∈ b₀, x ∈ P.xGenList)
    (hbs : ∀ p ∈ bs, 1 ≤ p.1.length ∧ ∀ x ∈ p.2, x ∈ P.xGenList)
    (hex : ∀ x ∈ extra, x ∈ P.xGenList) :
    let r := appendTailX b₀ bs extra
    r.2.length = bs.length ∧
    (r.2.map fun q ↦ q.1.length).sum = (bs.map fun q ↦ q.1.length).sum ∧
    (∀ x ∈ r.1, x ∈ P.xGenList) ∧
    (∀ q ∈ r.2, 1 ≤ q.1.length ∧ ∀ x ∈ q.2, x ∈ P.xGenList) ∧
    evalBlocks R r.1 r.2 = evalBlocks R b₀ bs * R.decomp.evalNF (P.evalNFList extra) ∧
    weightBlocks P r.1 r.2 = weightBlocks P b₀ bs + P.weightNFList extra := by
  dsimp only [appendTailX]
  cases hrev : bs.reverse with
  | nil =>
    have hbs0 : bs = [] := List.reverse_eq_nil_iff.mp hrev; subst hbs0
    exact ⟨rfl, rfl, fun x hx ↦ (List.mem_append.mp hx).elim (hb₀ x) (hex x), by simp,
      by simp [evalBlocks, R.evalNF_evalNFList_append],
      by simp [weightBlocks, P.weightNFList_append]⟩
  | cons last revRest =>
    have hbs1 : bs = revRest.reverse ++ [last] := by
      have := congrArg List.reverse hrev; simpa using this
    dsimp only
    refine ⟨by simp [hbs1], by simp [hbs1], hb₀, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hbs q (by rw [hbs1]; simp [h1])
      · rw [List.mem_singleton] at h2; subst h2
        have hl := hbs last (by rw [hbs1]; simp)
        exact ⟨hl.1, fun x hx ↦ (List.mem_append.mp hx).elim (hl.2 x) (hex x)⟩
    · conv_rhs => rw [hbs1]
      simp [evalBlocks, blockItemEval, R.evalNF_evalNFList_append, mul_assoc]
    · conv_rhs => rw [hbs1]
      simp only [weightBlocks, blockItemWt, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, List.map_nil, List.sum_nil, add_zero, P.weightNFList_append]; omega

private theorem reduce_blocks_to_patterned (R : Realizes P G φ S ω) :
    ∀ (M k : ℕ) (b₀ : List (NormalFormWord P.rank P.index))
      (bs : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index))),
      (bs.map fun p ↦ p.1.length).sum = M → bs.length = k →
      (∀ x ∈ b₀, x ∈ P.xGenList) →
      (∀ p ∈ bs, 1 ≤ p.1.length ∧ ∀ x ∈ p.2, x ∈ P.xGenList) →
      ∃ (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ),
        π ∈ P.allPatterns ∧
        R.decomp.evalNF (P.evalPatternedWord π v) = evalBlocks R b₀ bs ∧
        P.weightPatternedWord π v ≤ weightBlocks P b₀ bs := by
  have := R.decomp.finiteIndex
  intro M; induction M using Nat.strongRecOn with
  | ind M ihM =>
    intro k; induction k using Nat.strongRecOn with
    | ind k ihk =>
      intro b₀ bs hM hk hb₀ hbs
      by_cases hlong : ∃ p ∈ bs, P.index ≤ p.1.length
      · obtain ⟨p, hp_mem, hp_len⟩ := hlong
        obtain ⟨bs₁, bs₂, rfl⟩ := List.append_of_mem hp_mem
        have hlen_l : R.decomp.subgroup.index ≤
            (p.1.map fun i ↦ R.decomp.evalNF (P.genNF i)).length := by
          rw [List.length_map, R.decomp.index_eq]; exact hp_len
        obtain ⟨i, j, hij, hjle, hji_le, hsub_mem⟩ :=
          exists_subprod_mem_of_length_ge_index R.decomp.subgroup
            (p.1.map fun t ↦ R.decomp.evalNF (P.genNF t)) hlen_l
        rw [List.length_map] at hjle; rw [R.decomp.index_eq] at hji_le
        let uL := p.1.take i; let uM := (p.1.drop i).take (j - i); let uR := p.1.drop j
        have hp_split : p.1 = uL ++ uM ++ uR := split_take_drop p.1 hij.le
        have huM_len : uM.length = j - i := by
          simp [uM, List.length_take, List.length_drop]; omega
        have huM_pos : 1 ≤ uM.length := by omega
        have huM_le : uM.length ≤ P.index := by omega
        have huM_eval : R.decomp.evalNF (P.evalGenList uM) ∈ R.decomp.subgroup := by
          rw [VirtuallyAbelianPresentation.evalGenList, R.evalNF_evalNFList, List.map_map]
          have hmap : ((p.1.map fun t ↦ R.decomp.evalNF (P.genNF t)).drop i).take (j - i) =
              uM.map (R.decomp.evalNF ∘ P.genNF) := by
            simp [uM, List.map_take, List.map_drop, Function.comp_def]
          rwa [← hmap]
        let xM := P.evalGenList uM
        let midX : List (NormalFormWord P.rank P.index) := if xM = P.identityNF then [] else [xM]
        have hmidX_mem : ∀ x ∈ midX, x ∈ P.xGenList := by
          intro x hx; dsimp only [midX] at hx; split_ifs at hx with hx1
          · cases hx
          · rw [List.mem_singleton] at hx; subst hx
            have h1 := (R.decomp.transIdx_eq_iff (R.decomp.evalNF xM) 1).mpr
              (by simpa using huM_eval)
            rw [R.decomp.transIdx_one, R.decomp_idTrans_eq_zeroTrans,
              SubgroupTransversal.transIdx_apply, R.decomp.normalForm_evalNF] at h1
            exact (P.mem_xGenList_iff xM).mpr
              ⟨(P.mem_extGenList_iff xM).mpr ⟨hx1, uM, huM_pos, huM_le, rfl⟩, h1⟩
        have hmidX_eval : R.decomp.evalNF (P.evalNFList midX) = R.decomp.evalNF xM := by
          dsimp only [midX]; split_ifs with hx1
          · rw [hx1]; simp
          · simp [R.evalNF_evalNFList]
        have hmidX_wt : P.weightNFList midX ≤ P.weightGenList uM := by
          dsimp only [midX]; split_ifs with hx1
          · simp
          · rw [P.weightNFList_cons, P.weightNFList_nil, add_zero]
            have hxM_ext := (P.mem_extGenList_iff xM).mpr ⟨hx1, uM, huM_pos, huM_le, rfl⟩
            rw [R.extGenWeight_eq hxM_ext, ← R.wordWeight_genListToWord uM]
            exact elemWeight_le_wordWeight ω (R.wordEval_genListToWord uM)
        have hp_eval : R.decomp.evalNF (P.evalGenList p.1) =
            R.decomp.evalNF (P.evalGenList uL) * R.decomp.evalNF (P.evalNFList midX) *
              R.decomp.evalNF (P.evalGenList uR) := by
          rw [hmidX_eval, hp_split]
          simp only [VirtuallyAbelianPresentation.evalGenList, List.map_append,
            R.evalNF_evalNFList_append, xM]
        have hp_wt : P.weightGenList uL + P.weightNFList midX + P.weightGenList uR ≤
            P.weightGenList p.1 := by
          rw [hp_split, P.weightGenList_append, P.weightGenList_append]; omega
        have hp_len_eq : p.1.length = uL.length + uM.length + uR.length := by
          rw [hp_split, List.length_append, List.length_append]
        have hp_x : ∀ x ∈ p.2, x ∈ P.xGenList := (hbs p (by simp)).2
        have hmid_blocks : ∃ (b₀' : List (NormalFormWord P.rank P.index))
            (bs' : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index))),
            (bs'.map fun q ↦ q.1.length).sum < M ∧
            (∀ x ∈ b₀', x ∈ P.xGenList) ∧
            (∀ q ∈ bs', 1 ≤ q.1.length ∧ ∀ x ∈ q.2, x ∈ P.xGenList) ∧
            evalBlocks R b₀' bs' = evalBlocks R b₀ (bs₁ ++ p :: bs₂) ∧
            weightBlocks P b₀' bs' ≤ weightBlocks P b₀ (bs₁ ++ p :: bs₂) := by
          by_cases hL : uL = []
          · let tailRest := if uR = [] then bs₂ else (uR, p.2) :: bs₂
            let extraX := if uR = [] then midX ++ p.2 else midX
            have hex : ∀ x ∈ extraX, x ∈ P.xGenList := by
              dsimp only [extraX]; split_ifs
              · exact fun x hx ↦ (List.mem_append.mp hx).elim (hmidX_mem x) (hp_x x)
              · exact hmidX_mem
            obtain ⟨_, hsum_r, hb₀_r, hbs_r, heval_r, hwt_r⟩ :=
              appendTailX_props R b₀ bs₁ extraX hb₀ (fun q hq ↦ hbs q (by simp [hq])) hex
            let res := appendTailX b₀ bs₁ extraX
            refine ⟨res.1, res.2 ++ tailRest, ?_, hb₀_r, ?_, ?_, ?_⟩
            · have hst : (tailRest.map fun q ↦ q.1.length).sum =
                  uR.length + (bs₂.map fun q ↦ q.1.length).sum := by
                dsimp only [tailRest]; split_ifs with hR <;> simp [hR]
              rw [List.map_append, List.sum_append, hsum_r, hst]
              rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hM; omega
            · intro q hq
              rcases List.mem_append.mp hq with hq1 | hq2
              · exact hbs_r q hq1
              · dsimp only [tailRest] at hq2; split_ifs at hq2 with hR
                · exact hbs q (by simp [hq2])
                · rcases List.mem_cons.mp hq2 with rfl | hq2'
                  · exact ⟨Nat.pos_of_ne_zero (fun h ↦ hR (List.eq_nil_of_length_eq_zero h)), hp_x⟩
                  · exact hbs q (by simp [hq2'])
            · rw [evalBlocks_append, heval_r, evalBlocks_append]
              simp only [List.map_cons, List.prod_cons, blockItemEval, hp_eval, hL,
                P.evalGenList_nil, R.evalNF_identityNF, one_mul]
              dsimp only [tailRest, extraX]; split_ifs with hR
              · simp [hR, R.evalNF_evalNFList_append, mul_assoc]
              · simp [blockItemEval, mul_assoc]
            · have htw : (tailRest.map (blockItemWt P)).sum + P.weightNFList extraX =
                  P.weightNFList midX + P.weightGenList uR + P.weightNFList p.2 +
                    (bs₂.map (blockItemWt P)).sum := by
                dsimp only [tailRest, extraX]; split_ifs with hR
                · simp [hR, P.weightNFList_append]; omega
                · simp [blockItemWt]; omega
              have hwb1 : weightBlocks P res.1 (res.2 ++ tailRest) =
                  weightBlocks P res.1 res.2 + (tailRest.map (blockItemWt P)).sum := by
                simp [weightBlocks, add_assoc]
              have hwb2 : weightBlocks P b₀ (bs₁ ++ p :: bs₂) =
                  weightBlocks P b₀ bs₁ + blockItemWt P p + (bs₂.map (blockItemWt P)).sum := by
                simp only [weightBlocks, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons]; omega
              rw [hwb1, hwt_r, hwb2]; simp only [blockItemWt] at *; omega
          · let repl := if uR = [] then [(uL, midX ++ p.2)] else [(uL, midX), (uR, p.2)]
            refine ⟨b₀, bs₁ ++ repl ++ bs₂, ?_, hb₀, ?_, ?_, ?_⟩
            · have hrs : (repl.map fun q ↦ q.1.length).sum = uL.length + uR.length := by
                dsimp only [repl]; split_ifs with hR <;> simp [hR]
              simp only [List.map_append, List.sum_append, hrs]
              rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hM; omega
            · intro q hq
              rcases List.mem_append.mp hq with hq12 | hq3
              · rcases List.mem_append.mp hq12 with hq1 | hq2
                · exact hbs q (by simp [hq1])
                · dsimp only [repl] at hq2; split_ifs at hq2 with hR
                  · rw [List.mem_singleton] at hq2; subst hq2
                    exact ⟨Nat.pos_of_ne_zero (fun h ↦ hL (List.eq_nil_of_length_eq_zero h)),
                      fun x hx ↦ (List.mem_append.mp hx).elim (hmidX_mem x) (hp_x x)⟩
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                    rcases hq2 with rfl | rfl
                    · exact ⟨Nat.pos_of_ne_zero (fun h ↦ hL (List.eq_nil_of_length_eq_zero h)),
                        hmidX_mem⟩
                    · exact ⟨Nat.pos_of_ne_zero (fun h ↦ hR (List.eq_nil_of_length_eq_zero h)),
                        hp_x⟩
              · exact hbs q (by simp [hq3])
            · simp only [evalBlocks, List.map_append, List.prod_append, List.map_cons,
                List.prod_cons, blockItemEval, hp_eval]
              dsimp only [repl]; split_ifs with hR
              · simp [hR, blockItemEval, R.evalNF_evalNFList_append, mul_assoc]
              · simp [blockItemEval, mul_assoc]
            · have hrw : (repl.map (blockItemWt P)).sum = P.weightGenList uL +
                  P.weightNFList midX + P.weightGenList uR + P.weightNFList p.2 := by
                dsimp only [repl]; split_ifs with hR
                · simp [hR, blockItemWt, P.weightNFList_append]; omega
                · simp [blockItemWt]; omega
              simp only [weightBlocks, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, hrw, blockItemWt]; omega
        obtain ⟨b₀', bs', hM', hb₀', hbs', heval', hwt'⟩ := hmid_blocks
        obtain ⟨π, v, hπ, heval_p, hwt_p⟩ := ihM _ hM' bs'.length b₀' bs' rfl rfl hb₀' hbs'
        exact ⟨π, v, hπ, heval_p.trans heval', hwt_p.trans hwt'⟩
      · push Not at hlong
        by_cases hk_le : bs.length ≤ P.index
        · obtain ⟨π, v, hlen, heval, hwt⟩ := blocks_to_patterned R b₀ bs hb₀
            (fun p hp ↦ ⟨(hbs p hp).1, (hlong p hp).le, (hbs p hp).2⟩)
          exact ⟨π, v, (P.mem_allPatterns_iff π).mpr (hlen.trans hk_le), heval, hwt⟩
        · have hlen_init : R.decomp.subgroup.index ≤
              ((bs.take (bs.length - 1)).map fun p ↦
                R.decomp.evalNF (P.evalGenList p.1)).length := by
            rw [List.length_map, List.length_take, R.decomp.index_eq]; omega
          obtain ⟨i, j, hij, hjle, _, hsub_mem⟩ :=
            exists_subprod_mem_of_length_ge_index R.decomp.subgroup
              ((bs.take (bs.length - 1)).map fun p ↦ R.decomp.evalNF (P.evalGenList p.1)) hlen_init
          rw [List.length_map, List.length_take] at hjle
          have hjlt : j < bs.length := by omega
          let pre := bs.take i; let mid := (bs.drop i).take (j - i); let post := bs.drop j
          have hbs_split : bs = pre ++ mid ++ post := split_take_drop bs hij.le
          have hmid_ne : mid ≠ [] := fun h ↦ by
            have := congrArg List.length h
            simp [mid, List.length_take, List.length_drop] at this; omega
          have hpost_ne : post ≠ [] := fun h ↦ by
            have := congrArg List.length h; simp [post, List.length_drop] at this; omega
          let midInit := mid.dropLast; let midLast := mid.getLast hmid_ne
          have hmid_eq : mid = midInit ++ [midLast] := (List.dropLast_append_getLast hmid_ne).symm
          cases hpost_eq : post with
          | nil => exact absurd hpost_eq hpost_ne
          | cons q postTail =>
            have hmid_u_mem : (mid.map fun p ↦ R.decomp.evalNF (P.evalGenList p.1)).prod ∈
                R.decomp.subgroup := by
              have hm' : ((bs.take (bs.length - 1)).drop i).take (j - i) = mid := by
                rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
              have hmap : (((bs.take (bs.length - 1)).map
                  fun p ↦ R.decomp.evalNF (P.evalGenList p.1)).drop i).take (j - i) =
                  mid.map (fun p ↦ R.decomp.evalNF (P.evalGenList p.1)) := by
                rw [← List.map_drop, ← List.map_take, hm']
              rwa [← hmap]
            have hmid_prod_mem := blockProd_mem_subgroup R mid
              (fun p hp ↦ (hbs p (by rw [hbs_split]; simp [hp])).2) hmid_u_mem
            have hmidLast_x : ∀ x ∈ midLast.2, x ∈ P.xGenList :=
              (hbs midLast (by rw [hbs_split, hmid_eq]; simp)).2
            have hmidLast_mem := evalNF_evalNFList_mem_subgroup R midLast.2 hmidLast_x
            let core := (midInit.map (blockItemEval R)).prod *
              R.decomp.evalNF (P.evalGenList midLast.1)
            have hcore_mem : core ∈ R.decomp.subgroup := by
              have h1 : (mid.map (blockItemEval R)).prod =
                  core * R.decomp.evalNF (P.evalNFList midLast.2) := by
                rw [hmid_eq]; simp [core, blockItemEval, mul_assoc]
              have h2 := R.decomp.subgroup.mul_mem hmid_prod_mem
                (R.decomp.subgroup.inv_mem hmidLast_mem)
              rwa [h1, mul_inv_cancel_right] at h2
            have hcomm : core * R.decomp.evalNF (P.evalNFList midLast.2) =
                R.decomp.evalNF (P.evalNFList midLast.2) * core :=
              congrArg Subtype.val
                (IsMulCommutative.is_comm.comm
                  (⟨_, hcore_mem⟩ : R.decomp.subgroup) ⟨_, hmidLast_mem⟩)
            let merged := (midLast.1 ++ q.1, q.2)
            obtain ⟨hpre_len, hpre_sum, hb₀', hpre_bs, hpre_eval, hpre_wt⟩ :=
              appendTailX_props R b₀ pre midLast.2 hb₀
                (fun p hp ↦ hbs p (by rw [hbs_split]; simp [hp])) hmidLast_x
            let preRes := appendTailX b₀ pre midLast.2
            let bs' := preRes.2 ++ midInit ++ [merged] ++ postTail
            have hlen_lt : bs'.length < k := by
              rw [← hk, hbs_split, hmid_eq, hpost_eq]
              simp only [bs', preRes, List.length_append, hpre_len, List.length_cons,
                List.length_nil]; omega
            have hsum_eq : (bs'.map fun p ↦ p.1.length).sum = M := by
              rw [← hM, hbs_split, hmid_eq, hpost_eq]
              simp only [bs', preRes, merged, List.map_append, List.sum_append, hpre_sum,
                List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, List.length_append]; omega
            have hbs' : ∀ p ∈ bs', 1 ≤ p.1.length ∧ ∀ x ∈ p.2, x ∈ P.xGenList := by
              intro p hp; simp only [bs', List.mem_append, List.mem_singleton] at hp
              rcases hp with ((hp1 | hp2) | rfl) | hp4
              · exact hpre_bs p hp1
              · exact hbs p (by rw [hbs_split, hmid_eq]; simp [hp2])
              · have h1 := hbs midLast (by rw [hbs_split, hmid_eq]; simp)
                have h2 := hbs q (by rw [hbs_split, hpost_eq]; simp)
                exact ⟨by dsimp [merged]; simp; omega, h2.2⟩
              · exact hbs p (by rw [hbs_split, hpost_eq]; simp [hp4])
            have heval_eq : evalBlocks R preRes.1 bs' = evalBlocks R b₀ bs := by
              conv_rhs => rw [hbs_split, hmid_eq, hpost_eq]
              have hmg : R.decomp.evalNF (P.evalGenList merged.1) =
                  R.decomp.evalNF (P.evalGenList midLast.1) *
                    R.decomp.evalNF (P.evalGenList q.1) := by
                simp [merged, VirtuallyAbelianPresentation.evalGenList, R.evalNF_evalNFList_append]
              calc evalBlocks R preRes.1 bs'
                  = evalBlocks R preRes.1 preRes.2 * (midInit.map (blockItemEval R)).prod *
                      blockItemEval R merged * (postTail.map (blockItemEval R)).prod := by
                    simp only [bs', evalBlocks, List.map_append, List.prod_append, List.map_cons,
                      List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_assoc]
                _ = evalBlocks R b₀ pre * (R.decomp.evalNF (P.evalNFList midLast.2) * core) *
                      blockItemEval R q * (postTail.map (blockItemEval R)).prod := by
                    rw [hpre_eval]; simp only [blockItemEval, core, hmg, merged]; group
                _ = evalBlocks R b₀ pre * (core * R.decomp.evalNF (P.evalNFList midLast.2)) *
                      blockItemEval R q * (postTail.map (blockItemEval R)).prod := by rw [hcomm]
                _ = evalBlocks R b₀ (pre ++ (midInit ++ [midLast]) ++ (q :: postTail)) := by
                    simp only [evalBlocks, blockItemEval, core, List.map_append, List.prod_append,
                      List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one,
                      mul_assoc]
            have hwt_eq : weightBlocks P preRes.1 bs' = weightBlocks P b₀ bs := by
              conv_rhs => rw [hbs_split, hmid_eq, hpost_eq]
              have hwb' : weightBlocks P preRes.1 bs' = weightBlocks P preRes.1 preRes.2 +
                  (midInit.map (blockItemWt P)).sum + blockItemWt P merged +
                  (postTail.map (blockItemWt P)).sum := by
                simp only [bs', weightBlocks, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons, List.map_nil, List.sum_nil, add_zero]; omega
              rw [hwb', hpre_wt]
              simp only [merged, blockItemWt, P.weightGenList_append, weightBlocks,
                List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
                List.sum_nil, add_zero]; omega
            obtain ⟨π, v, hπ, heval_p, hwt_p⟩ :=
              ihk bs'.length hlen_lt preRes.1 bs' hsum_eq rfl hb₀' hbs'
            exact ⟨π, v, hπ, heval_p.trans heval_eq, hwt_p.trans hwt_eq.le⟩

/-- Every element `g : G` admits a geodesic patterned word for some pattern `π ∈ P.allPatterns`. -/
theorem exists_geodesic_patternedWord (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) (g : G) :
    ∃ (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ),
      π ∈ P.allPatterns ∧
      R.decomp.evalNF (P.evalPatternedWord π v) = g ∧
      P.weightPatternedWord π v = elemWeight S ω g := by
  obtain ⟨w, hwg, hww⟩ := exists_geodesic ω hgen g
  obtain ⟨l, _, hleval, hlwt⟩ := R.exists_genList_of_word w
  have hl_bs : ∃ (bs : List (List (Fin P.numGens) × List (NormalFormWord P.rank P.index))),
      (∀ p ∈ bs, 1 ≤ p.1.length ∧ ∀ x ∈ p.2, x ∈ P.xGenList) ∧
      evalBlocks R [] bs = g ∧ weightBlocks P [] bs = elemWeight S ω g := by
    by_cases hl : l = []
    · refine ⟨[], by simp, ?_, ?_⟩
      · simp only [evalBlocks, P.evalNFList_nil, R.evalNF_identityNF, List.map_nil, List.prod_nil,
          mul_one]
        rw [hl, P.evalGenList_nil, R.evalNF_identityNF] at hleval; exact hleval.trans hwg
      · simp only [weightBlocks, P.weightNFList_nil, List.map_nil, List.sum_nil, add_zero]
        rw [hl, P.weightGenList_nil] at hlwt; exact hlwt.trans hww
    · refine ⟨[(l, [])], fun p hp ↦ ?_, by simp [evalBlocks, blockItemEval, hleval, hwg],
        by simp [weightBlocks, blockItemWt, hlwt, hww]⟩
      rw [List.mem_singleton] at hp; subst hp
      exact ⟨Nat.pos_of_ne_zero (fun h ↦ hl (List.eq_nil_of_length_eq_zero h)), by simp⟩
  obtain ⟨bs, hbs, heval, hwt⟩ := hl_bs
  obtain ⟨π, v, hπ, heval_p, hwt_p⟩ :=
    reduce_blocks_to_patterned R _ bs.length [] bs rfl rfl (by simp) hbs
  refine ⟨π, v, hπ, heval_p.trans heval, le_antisymm (hwt_p.trans hwt.le) ?_⟩
  rw [← heval_p.trans heval]
  exact R.elemWeight_le_weightNFList hgen (P.patternedWordList π v)
    (fun u hu ↦ P.mem_patternedWordList_mem_extGenList π v hu)

end PatternedGeodesic

end Papers.arxiv_2410_18753
