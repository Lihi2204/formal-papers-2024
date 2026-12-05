module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01039.AbstractReverseSearch
public import Papers.arxiv_2405_01039.ReverseSearch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spanning-Tree Depth Bound (`≤ n^2`) and Bisubmodular Local Search System

This module proves unconditionally under standard Lean axioms that the local search function `g`
defined in Section 3 (eqs. `eq:local_f`, `eq:j^*`, `eq:i^*`) of Yasuko Matsui, Takeshi Naitoh,
and Ping Zhan, *"A first efficient algorithm for enumerating all the extreme points of a
bisubmodular polyhedron"* (`arXiv:2405.01039`) induces a directed spanning tree `T_R` rooted at
`x^*` of depth at most `n^2`, and packages it as a `LocalSearchSystem` instance for Algorithm 1.

## Main definitions

* `liftTop`, `singletonTop`, `contractTop`, `restrictTop`, `extendTop`, `extendZero`:
  Top-coordinate contraction operators reducing `P_*(f) ∩ {x | x(m) = f({m}, ∅)}` on `Fin (m + 1)`
  affinely and order-isomorphically to `P_*(contractTop f)` on `Fin m`.
* `topPotential`: Potential function `Ψ_top(x) ∈ [0, 2m + 1]` on the top coordinate `Fin.last m`,
  which strictly decreases along every `localSearchFn` step until `({m}, ∅) ∈ ℱ(x)`.
* `localSearchDepth`: Exact number of `localSearchFn` iterations from `x` to `optVertex f`.
* `bisubmodularLocalSearchSystem`: Instantiation of `LocalSearchSystem (Fin n → ℝ)` on the
  extreme points of `P_*(f)` with root `optVertex f`, reverse-arc adjacency lists `A_R^{\hat x}`,
  parent `localSearchFn f`, and certified `maxDepth = n^2`.

## Main results

* `topPotential_localSearchFn_lt`: Whenever `topPotential f x > 0`,
  `topPotential f (localSearchFn f x) < topPotential f x`.
* `exists_iter_localSearchFn_eq_optVertex`: Every extreme point `x ∈ P_*(f)` reaches `optVertex f`
  in at most `n^2` applications of `localSearchFn f`.
* `localSearchDepth_le_sq`, `localSearchDepth_localSearchFn_lt`: Exact depth properties of `T_R`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

/-! ### Top-coordinate contraction on `Fin (m + 1)` -/

section TopContraction

variable {m : ℕ}

/-- Singleton positive signed subset `({Fin.last m}, ∅)` on `Fin (m + 1)`. -/
def singletonTop (m : ℕ) : SignedSubset (Fin (m + 1)) where
  pos := {Fin.last m}
  neg := ∅
  disjoint := Finset.disjoint_empty_right _

/-- Lift a signed subset `S` on `Fin m` to `Fin (m + 1)` by inserting `Fin.last m` positively. -/
def liftTop (S : SignedSubset (Fin m)) : SignedSubset (Fin (m + 1)) where
  pos := insert (Fin.last m) (S.pos.map Fin.castSuccEmb)
  neg := S.neg.map Fin.castSuccEmb
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.1 hx2 with ⟨j, hj, rfl⟩
    rcases Finset.mem_insert.1 hx1 with hlast | hmap
    · exact Fin.castSucc_ne_last j hlast
    · rcases Finset.mem_map.1 hmap with ⟨i, hi, hij⟩
      have heq : i = j := Fin.castSuccEmb.injective hij
      exact Finset.disjoint_left.1 S.disjoint hi (heq ▸ hj)

/-- Restrict a signed subset `A` on `Fin (m + 1)` to `Fin m` by dropping `Fin.last m`. -/
def dropTop (A : SignedSubset (Fin (m + 1))) : SignedSubset (Fin m) where
  pos := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ A.pos)
  neg := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ A.neg)
  disjoint := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact Finset.disjoint_left.1 A.disjoint (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2

/-- Contract a bisubmodular function `f` on `Fin (m + 1)` along `({Fin.last m}, ∅)` to `Fin m`. -/
def contractTop (f : SignedSubset (Fin (m + 1)) → ℝ) (S : SignedSubset (Fin m)) : ℝ :=
  f (liftTop S) - f (singletonTop m)

/-- Restrict a vector `x : Fin (m + 1) → ℝ` to its first `m` coordinates. -/
def restrictTop (x : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun i => x i.castSucc

/-- Extend `y : Fin m → ℝ` by appending value `c` at `Fin.last m`. -/
def extendTop (c : ℝ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc y c

/-- Extend an integer arc vector `v : Fin m → ℤ` by `0` at `Fin.last m`. -/
def extendZero (v : Fin m → ℤ) : Fin (m + 1) → ℤ :=
  Fin.snoc v 0

private lemma mem_liftTop_pos_iff (S : SignedSubset (Fin m)) (x : Fin (m + 1)) :
    x ∈ (liftTop S).pos ↔ x = Fin.last m ∨ ∃ i ∈ S.pos, i.castSucc = x := by
  simp [liftTop]

private lemma mem_liftTop_neg_iff (S : SignedSubset (Fin m)) (x : Fin (m + 1)) :
    x ∈ (liftTop S).neg ↔ ∃ i ∈ S.neg, i.castSucc = x := by
  simp [liftTop]

private lemma liftTop_empty : liftTop (∅ : SignedSubset (Fin m)) = singletonTop m := by
  ext x
  · simp [liftTop, singletonTop, SignedSubset.pos_empty]
  · simp [liftTop, singletonTop, SignedSubset.neg_empty]

private lemma liftTop_reducedUnion (S₁ S₂ : SignedSubset (Fin m)) :
    liftTop (S₁.reducedUnion S₂) = (liftTop S₁).reducedUnion (liftTop S₂) := by
  ext x
  · refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [SignedSubset.mem_reducedUnion_pos, mem_liftTop_pos_iff, mem_liftTop_neg_iff,
        Fin.castSucc_ne_last]
    · simp only [SignedSubset.mem_reducedUnion_pos, mem_liftTop_pos_iff, mem_liftTop_neg_iff,
        Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right]
  · refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [SignedSubset.mem_reducedUnion_neg, mem_liftTop_pos_iff, mem_liftTop_neg_iff,
        Fin.castSucc_ne_last]
    · simp only [SignedSubset.mem_reducedUnion_neg, mem_liftTop_pos_iff, mem_liftTop_neg_iff,
        Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right]

private lemma liftTop_reducedInter (S₁ S₂ : SignedSubset (Fin m)) :
    liftTop (S₁.reducedInter S₂) = (liftTop S₁).reducedInter (liftTop S₂) := by
  ext x
  · refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [SignedSubset.mem_reducedInter_pos, mem_liftTop_pos_iff]
    · simp only [SignedSubset.mem_reducedInter_pos, mem_liftTop_pos_iff,
        Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right]
  · refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [SignedSubset.mem_reducedInter_neg, mem_liftTop_neg_iff, Fin.castSucc_ne_last]
    · simp only [SignedSubset.mem_reducedInter_neg, mem_liftTop_neg_iff,
        Fin.castSucc_inj, exists_eq_right]

theorem isBisubmodularSystem_contractTop {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) : IsBisubmodularSystem (contractTop f) := by
  rw [isBisubmodularSystem_iff]
  refine ⟨isBisubmodular_iff.2 ?_, ?_⟩
  · intro S₁ S₂
    simp only [contractTop, liftTop_reducedUnion, liftTop_reducedInter]
    linarith [hf.isBisubmodular.le (liftTop S₁) (liftTop S₂)]
  · simp [contractTop, liftTop_empty]

private lemma evalSigned_liftTop (x : Fin (m + 1) → ℝ) (S : SignedSubset (Fin m)) :
    evalSigned x (liftTop S) = evalSigned (restrictTop x) S + x (Fin.last m) := by
  rw [evalSigned_eq_sum_sub, evalSigned_eq_sum_sub]
  have hnot : Fin.last m ∉ S.pos.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  change (∑ i ∈ insert (Fin.last m) (S.pos.map Fin.castSuccEmb), x i) -
      (∑ i ∈ S.neg.map Fin.castSuccEmb, x i) =
    (∑ i ∈ S.pos, x i.castSucc - ∑ i ∈ S.neg, x i.castSucc) + x (Fin.last m)
  rw [Finset.sum_insert hnot, Finset.sum_map, Finset.sum_map]
  simp only [Fin.castSuccEmb_apply]
  ring

private lemma evalSigned_singletonTop (x : Fin (m + 1) → ℝ) :
    evalSigned x (singletonTop m) = x (Fin.last m) := by
  rw [evalSigned_eq_sum_sub]; simp [singletonTop]

private lemma evalSigned_dropTop_split (x : Fin (m + 1) → ℝ) (A : SignedSubset (Fin (m + 1))) :
    evalSigned x A = evalSigned (restrictTop x) (dropTop A) +
      (if Fin.last m ∈ A.pos then x (Fin.last m)
       else if Fin.last m ∈ A.neg then -x (Fin.last m) else 0) := by
  have hsum_set : ∀ s : Finset (Fin (m + 1)),
      ∑ i ∈ s, x i =
        (∑ i ∈ Finset.univ.filter (fun j : Fin m => j.castSucc ∈ s), x i.castSucc) +
          if Fin.last m ∈ s then x (Fin.last m) else 0 := by
    intro s
    have h1 : ∑ i ∈ s, x i = ∑ i : Fin (m + 1), if i ∈ s then x i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ i ∈ Finset.univ.filter (fun j : Fin m => j.castSucc ∈ s), x i.castSucc =
        ∑ j : Fin m, if j.castSucc ∈ s then x j.castSucc else 0 := by
      rw [Finset.sum_filter]
    rw [h1, h2, Fin.sum_univ_castSucc]
  rw [evalSigned_eq_sum_sub, evalSigned_eq_sum_sub]
  change (∑ i ∈ A.pos, x i) - (∑ i ∈ A.neg, x i) =
    ((∑ i ∈ Finset.univ.filter (fun j : Fin m => j.castSucc ∈ A.pos), x i.castSucc) -
      (∑ i ∈ Finset.univ.filter (fun j : Fin m => j.castSucc ∈ A.neg), x i.castSucc)) +
      (if Fin.last m ∈ A.pos then x (Fin.last m)
       else if Fin.last m ∈ A.neg then -x (Fin.last m) else 0)
  rw [hsum_set A.pos, hsum_set A.neg]
  by_cases hp : Fin.last m ∈ A.pos
  · have hn : Fin.last m ∉ A.neg := Finset.disjoint_left.1 A.disjoint hp
    simp [hp, hn]; ring
  · by_cases hn : Fin.last m ∈ A.neg
    · simp [hp, hn]; ring
    · simp [hp, hn]

private lemma restrictTop_extendTop (c : ℝ) (y : Fin m → ℝ) :
    restrictTop (extendTop c y) = y := by
  funext i; simp [restrictTop, extendTop]

private lemma extendTop_restrictTop (x : Fin (m + 1) → ℝ) :
    extendTop (x (Fin.last m)) (restrictTop x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendTop]
  · simp [extendTop, restrictTop]

private lemma liftTop_dropTop_of_mem_pos {A : SignedSubset (Fin (m + 1))}
    (hp : Fin.last m ∈ A.pos) : liftTop (dropTop A) = A := by
  ext x
  · refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [mem_liftTop_pos_iff, hp]
    · simp [mem_liftTop_pos_iff, dropTop, Fin.castSucc_ne_last]
  · refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [mem_liftTop_neg_iff, Fin.castSucc_ne_last, Finset.disjoint_left.1 A.disjoint hp]
    · simp [mem_liftTop_neg_iff, dropTop]

private lemma reducedUnion_singletonTop_of_notMem {A : SignedSubset (Fin (m + 1))}
    (hp : Fin.last m ∉ A.pos) (hn : Fin.last m ∉ A.neg) :
    A.reducedUnion (singletonTop m) = liftTop (dropTop A) ∧
      A.reducedInter (singletonTop m) = ∅ := by
  constructor
  · ext x
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [SignedSubset.mem_reducedUnion_pos, singletonTop, mem_liftTop_pos_iff, hn]
      · simp only [SignedSubset.mem_reducedUnion_pos, singletonTop, mem_liftTop_pos_iff, dropTop,
          Fin.castSucc_ne_last, Finset.mem_singleton, or_false, Finset.notMem_empty,
          not_false_eq_true, and_true, false_or, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSucc_inj, exists_eq_right]
        exact ⟨fun h => h.1, fun h => ⟨h, Finset.disjoint_left.1 A.disjoint h⟩⟩
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [SignedSubset.mem_reducedUnion_neg, singletonTop, mem_liftTop_neg_iff,
          Fin.castSucc_ne_last]
      · simp only [SignedSubset.mem_reducedUnion_neg, singletonTop, mem_liftTop_neg_iff, dropTop,
          Fin.castSucc_ne_last, Finset.notMem_empty, or_false, Finset.mem_singleton,
          not_false_eq_true, and_true, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSucc_inj, exists_eq_right]
        exact ⟨fun h => h.1, fun h => ⟨h, Finset.disjoint_right.1 A.disjoint h⟩⟩
  · ext x
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [SignedSubset.mem_reducedInter_pos, singletonTop, SignedSubset.pos_empty, hp]
      · simp [SignedSubset.mem_reducedInter_pos, singletonTop, SignedSubset.pos_empty,
          Fin.castSucc_ne_last]
    · simp [SignedSubset.mem_reducedInter_neg, singletonTop, SignedSubset.neg_empty]

private lemma reducedUnion_singletonTop_of_mem_neg {A : SignedSubset (Fin (m + 1))}
    (hn : Fin.last m ∈ A.neg) :
    A.reducedUnion (singletonTop m) = A.erase (Fin.last m) ∧
      A.reducedInter (singletonTop m) = ∅ := by
  have hp : Fin.last m ∉ A.pos := Finset.disjoint_right.1 A.disjoint hn
  constructor
  · ext x
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [SignedSubset.mem_reducedUnion_pos, singletonTop, SignedSubset.pos_erase, hn]
      · simp only [SignedSubset.mem_reducedUnion_pos, singletonTop, SignedSubset.pos_erase,
          Fin.castSucc_ne_last, Finset.mem_singleton, or_false, Finset.notMem_empty,
          not_false_eq_true, and_true, Finset.mem_erase]
        exact ⟨fun h => ⟨Fin.castSucc_ne_last i, h.1⟩,
          fun h => ⟨h.2, Finset.disjoint_left.1 A.disjoint h.2⟩⟩
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [SignedSubset.mem_reducedUnion_neg, singletonTop, SignedSubset.neg_erase]
      · simp only [SignedSubset.mem_reducedUnion_neg, singletonTop, SignedSubset.neg_erase,
          Fin.castSucc_ne_last, Finset.notMem_empty, or_false, Finset.mem_singleton,
          not_false_eq_true, and_true, Finset.mem_erase]
        exact ⟨fun h => ⟨Fin.castSucc_ne_last i, h.1⟩,
          fun h => ⟨h.2, Finset.disjoint_right.1 A.disjoint h.2⟩⟩
  · ext x
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [SignedSubset.mem_reducedInter_pos, singletonTop, SignedSubset.pos_empty, hp]
      · simp [SignedSubset.mem_reducedInter_pos, singletonTop, SignedSubset.pos_empty,
          Fin.castSucc_ne_last]
    · simp [SignedSubset.mem_reducedInter_neg, singletonTop, SignedSubset.neg_empty]

/-- Exact affine bijection between `P_*(contractTop f)` and the face
`{x ∈ P_*(f) | x(m) = f({m}, ∅)}`. -/
theorem extendTop_mem_polyhedron_iff {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) (y : Fin m → ℝ) :
    extendTop (f (singletonTop m)) y ∈ bisubmodularPolyhedron f ↔
      y ∈ bisubmodularPolyhedron (contractTop f) := by
  constructor
  · intro hy
    rw [mem_bisubmodularPolyhedron_iff]
    intro S
    have hle := mem_bisubmodularPolyhedron_iff.1 hy (liftTop S)
    rw [evalSigned_liftTop, restrictTop_extendTop] at hle
    have hlast : extendTop (f (singletonTop m)) y (Fin.last m) = f (singletonTop m) := by
      simp [extendTop]
    rw [hlast] at hle
    change evalSigned y S ≤ f (liftTop S) - f (singletonTop m)
    linarith
  · intro hy
    rw [mem_bisubmodularPolyhedron_iff]
    intro A
    have hlast : extendTop (f (singletonTop m)) y (Fin.last m) = f (singletonTop m) := by
      simp [extendTop]
    rw [evalSigned_dropTop_split, restrictTop_extendTop, hlast]
    have hsub := mem_bisubmodularPolyhedron_iff.1 hy (dropTop A)
    change evalSigned y (dropTop A) ≤ f (liftTop (dropTop A)) - f (singletonTop m) at hsub
    by_cases hp : Fin.last m ∈ A.pos
    · simp only [hp, ↓reduceIte]
      rw [liftTop_dropTop_of_mem_pos hp] at hsub
      linarith
    · by_cases hn : Fin.last m ∈ A.neg
      · simp only [hp, hn, ↓reduceIte]
        have ⟨hu1, hi1⟩ := reducedUnion_singletonTop_of_mem_neg hn
        have hb1 := hf.isBisubmodular.le A (singletonTop m)
        rw [hu1, hi1, hf.map_empty, add_zero] at hb1
        have hp_e : Fin.last m ∉ (A.erase (Fin.last m)).pos := by simp [SignedSubset.pos_erase]
        have hn_e : Fin.last m ∉ (A.erase (Fin.last m)).neg := by simp [SignedSubset.neg_erase]
        have ⟨hu2, hi2⟩ := reducedUnion_singletonTop_of_notMem hp_e hn_e
        have hb2 := hf.isBisubmodular.le (A.erase (Fin.last m)) (singletonTop m)
        have hdrop_e : dropTop (A.erase (Fin.last m)) = dropTop A := by
          ext i <;> simp [dropTop, SignedSubset.pos_erase, SignedSubset.neg_erase,
            Fin.castSucc_ne_last]
        rw [hu2, hi2, hdrop_e, hf.map_empty, add_zero] at hb2
        linarith
      · simp only [hp, hn, ↓reduceIte, add_zero]
        have ⟨hu, hi⟩ := reducedUnion_singletonTop_of_notMem hp hn
        have hb := hf.isBisubmodular.le A (singletonTop m)
        rw [hu, hi, hf.map_empty, add_zero] at hb
        linarith

theorem restrictTop_mem_extremePoints {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (htop : singletonTop m ∈ tightFamily f x) :
    restrictTop x ∈ extremePoints ℝ (bisubmodularPolyhedron (contractTop f)) := by
  have hxlast : x (Fin.last m) = f (singletonTop m) := by
    have := mem_tightFamily_iff.1 htop
    rwa [evalSigned_singletonTop] at this
  have hxext : extendTop (f (singletonTop m)) (restrictTop x) = x := by
    rw [← hxlast]; exact extendTop_restrictTop x
  refine ⟨(extendTop_mem_polyhedron_iff hf (restrictTop x)).1 (hxext.symm ▸ hx.1), ?_⟩
  intro y₁ hy₁ y₂ hy₂ hopen
  have h1 : extendTop (f (singletonTop m)) y₁ ∈ bisubmodularPolyhedron f :=
    (extendTop_mem_polyhedron_iff hf y₁).2 hy₁
  have h2 : extendTop (f (singletonTop m)) y₂ ∈ bisubmodularPolyhedron f :=
    (extendTop_mem_polyhedron_iff hf y₂).2 hy₂
  have hopen_ext : x ∈ openSegment ℝ (extendTop (f (singletonTop m)) y₁)
      (extendTop (f (singletonTop m)) y₂) := by
    rcases hopen with ⟨a, b, ha, hb, hab, heq⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, extendTop, Fin.snoc_last, hxlast]
      calc a * f (singletonTop m) + b * f (singletonTop m)
          = (a + b) * f (singletonTop m) := by ring
        _ = f (singletonTop m) := by rw [hab, one_mul]
    · have hj := congrFun heq j
      simpa [extendTop, restrictTop] using hj
  have hxeq := hx.2 h1 h2 hopen_ext
  funext j
  have hj := congrFun hxeq j.castSucc
  simpa [extendTop, restrictTop] using hj

private lemma dotInt_extendZero (v : Fin m → ℤ) (A : SignedSubset (Fin (m + 1))) :
    dotInt (extendZero v) A.charVec = dotInt v (dropTop A).charVec := by
  rw [dotInt_eq_sum, dotInt_eq_sum, Fin.sum_univ_castSucc]
  have hlast : extendZero v (Fin.last m) = 0 := by simp [extendZero]
  rw [hlast, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvi : extendZero v i.castSucc = v i := by simp [extendZero]
  have hchi : A.charVec i.castSucc = (dropTop A).charVec i := by
    by_cases hp : i.castSucc ∈ A.pos
    · have hp' : i ∈ (dropTop A).pos := Finset.mem_filter.2 ⟨Finset.mem_univ i, hp⟩
      rw [SignedSubset.charVec_of_mem_pos hp, SignedSubset.charVec_of_mem_pos hp']
    · by_cases hn : i.castSucc ∈ A.neg
      · have hn' : i ∈ (dropTop A).neg := Finset.mem_filter.2 ⟨Finset.mem_univ i, hn⟩
        rw [SignedSubset.charVec_of_mem_neg hn, SignedSubset.charVec_of_mem_neg hn']
      · have hp' : i ∉ (dropTop A).pos := by simp [dropTop, hp]
        have hn' : i ∉ (dropTop A).neg := by simp [dropTop, hn]
        rw [SignedSubset.charVec_eq_zero_iff.2 ⟨hp, hn⟩,
          SignedSubset.charVec_eq_zero_iff.2 ⟨hp', hn'⟩]
  rw [hvi, hchi]

private lemma extendZero_arcDiff {i j : Fin m} :
    extendZero (arcDiff i j) = arcDiff i.castSucc j.castSucc := by
  funext k
  refine Fin.lastCases ?_ (fun r => ?_) k
  · simp [extendZero, arcDiff_apply, (Fin.castSucc_ne_last _).symm]
  · simp [extendZero, arcDiff_apply]

private lemma extendZero_arcPos (i j : Fin m) :
    extendZero (arcPos i j) = arcPos i.castSucc j.castSucc := by
  funext k
  refine Fin.lastCases ?_ (fun r => ?_) k
  · simp [extendZero, arcPos_apply, (Fin.castSucc_ne_last _).symm]
  · simp [extendZero, arcPos_apply]

private lemma extendZero_arcNeg (i j : Fin m) :
    extendZero (arcNeg i j) = arcNeg i.castSucc j.castSucc := by
  funext k
  refine Fin.lastCases ?_ (fun r => ?_) k
  · simp [extendZero, arcNeg_apply, (Fin.castSucc_ne_last _).symm]
  · simp [extendZero, arcNeg_apply]

private lemma isBidirectedBoundary_extendZero_iff {v : Fin m → ℤ} :
    IsBidirectedBoundary (extendZero v) ↔ IsBidirectedBoundary v := by
  constructor
  · intro hv
    rcases isBidirectedBoundary_iff.1 hv with ⟨a, b, hab, heq⟩ | ⟨a, b, heq⟩ | ⟨a, b, heq⟩
    · have ha : a ≠ Fin.last m := by
        intro h; subst h
        have h1 := congrFun heq (Fin.last m)
        simp [extendZero, arcDiff_apply, hab] at h1
      have hb : b ≠ Fin.last m := by
        intro h; subst h
        have h1 := congrFun heq (Fin.last m)
        simp [extendZero, arcDiff_apply, hab.symm] at h1
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ha
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      have hij : i ≠ j := fun h => hab (h ▸ rfl)
      have hv_eq : v = arcDiff i j := by
        funext r; have := congrFun heq r.castSucc
        simpa [extendZero, arcDiff_apply] using this
      exact hv_eq ▸ isBidirectedBoundary_arcDiff hij
    · have ha : a ≠ Fin.last m := by
        intro h; subst h
        have h1 := congrFun heq (Fin.last m)
        simp only [extendZero, Fin.snoc_last, arcPos_apply, ↓reduceIte] at h1
        split_ifs at h1 <;> omega
      have hb : b ≠ Fin.last m := by
        intro h; subst h
        have h1 := congrFun heq (Fin.last m)
        simp only [extendZero, Fin.snoc_last, arcPos_apply, ↓reduceIte] at h1
        split_ifs at h1 <;> omega
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ha
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      have hv_eq : v = arcPos i j := by
        funext r; have := congrFun heq r.castSucc
        simpa [extendZero, arcPos_apply] using this
      exact hv_eq ▸ isBidirectedBoundary_arcPos i j
    · have ha : a ≠ Fin.last m := by
        intro h; subst h
        have h1 := congrFun heq (Fin.last m)
        simp only [extendZero, Fin.snoc_last, arcNeg_apply, ↓reduceIte] at h1
        split_ifs at h1 <;> omega
      have hb : b ≠ Fin.last m := by
        intro h; subst h
        have h1 := congrFun heq (Fin.last m)
        simp only [extendZero, Fin.snoc_last, arcNeg_apply, ↓reduceIte] at h1
        split_ifs at h1 <;> omega
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ha
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      have hv_eq : v = arcNeg i j := by
        funext r; have := congrFun heq r.castSucc
        simpa [extendZero, arcNeg_apply] using this
      exact hv_eq ▸ isBidirectedBoundary_arcNeg i j
  · intro hv
    rcases isBidirectedBoundary_iff.1 hv with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · rw [extendZero_arcDiff]
      exact isBidirectedBoundary_arcDiff (fun h => hij (Fin.castSucc_inj.1 h))
    · rw [extendZero_arcPos]; exact isBidirectedBoundary_arcPos _ _
    · rw [extendZero_arcNeg]; exact isBidirectedBoundary_arcNeg _ _

private lemma extendZero_mem_signedPoset_iff {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) (htop : singletonTop m ∈ tightFamily f x)
    (v : Fin m → ℤ) :
    extendZero v ∈ (vertexSignedPoset f x).arcs ↔
      v ∈ (vertexSignedPoset (contractTop f) (restrictTop x)).arcs := by
  have hxlast : x (Fin.last m) = f (singletonTop m) := by
    have := mem_tightFamily_iff.1 htop; rwa [evalSigned_singletonTop] at this
  rw [mem_vertexSignedPoset_iff, mem_vertexSignedPoset_iff, isBidirectedBoundary_extendZero_iff]
  refine and_congr_right fun _ => ⟨fun h S hS => ?_, fun h A hA => ?_⟩
  · have hlift : liftTop S ∈ tightFamily f x := by
      rw [mem_tightFamily_iff, evalSigned_liftTop, hxlast]
      have hS' := mem_tightFamily_iff.1 hS
      change evalSigned (restrictTop x) S = f (liftTop S) - f (singletonTop m) at hS'
      linarith
    have h1 := h (liftTop S) hlift
    rw [dotInt_extendZero] at h1
    have hdrop : dropTop (liftTop S) = S := by
      ext i <;> simp [dropTop, mem_liftTop_pos_iff, mem_liftTop_neg_iff, Fin.castSucc_ne_last]
    rwa [hdrop] at h1
  · rw [dotInt_extendZero]
    have hlift_tight : liftTop (dropTop A) ∈ tightFamily f x := by
      by_cases hp : Fin.last m ∈ A.pos
      · rwa [liftTop_dropTop_of_mem_pos hp]
      · by_cases hn : Fin.last m ∈ A.neg
        · have h1 : A.reducedUnion (singletonTop m) ∈ tightFamily f x :=
            (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx hA htop).1
          have ⟨hu1, _⟩ := reducedUnion_singletonTop_of_mem_neg hn
          rw [hu1] at h1
          have h2 : (A.erase (Fin.last m)).reducedUnion (singletonTop m) ∈ tightFamily f x :=
            (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx h1 htop).1
          have hp_e : Fin.last m ∉ (A.erase (Fin.last m)).pos := by simp [SignedSubset.pos_erase]
          have hn_e : Fin.last m ∉ (A.erase (Fin.last m)).neg := by simp [SignedSubset.neg_erase]
          have ⟨hu2, _⟩ := reducedUnion_singletonTop_of_notMem hp_e hn_e
          have hdrop_e : dropTop (A.erase (Fin.last m)) = dropTop A := by
            ext i <;> simp [dropTop, SignedSubset.pos_erase, SignedSubset.neg_erase,
              Fin.castSucc_ne_last]
          rwa [hu2, hdrop_e] at h2
        · have h1 : A.reducedUnion (singletonTop m) ∈ tightFamily f x :=
            (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx hA htop).1
          have ⟨hu, _⟩ := reducedUnion_singletonTop_of_notMem hp hn
          rwa [hu] at h1
    have hsub_tight : dropTop A ∈ tightFamily (contractTop f) (restrictTop x) := by
      rw [mem_tightFamily_iff]
      have h1 := mem_tightFamily_iff.1 hlift_tight
      rw [evalSigned_liftTop, hxlast] at h1
      change evalSigned (restrictTop x) (dropTop A) =
        f (liftTop (dropTop A)) - f (singletonTop m)
      linarith
    exact h (dropTop A) hsub_tight

private lemma extendZero_mem_hasse_iff {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (htop : singletonTop m ∈ tightFamily f x) (v : Fin m → ℤ) :
    extendZero v ∈ (vertexHasse f x).arcs ↔
      v ∈ (vertexHasse (contractTop f) (restrictTop x)).arcs := by
  have hx_sub := restrictTop_mem_extremePoints hf hx htop
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  have hT_sub := (isSignedPoset_vertexSignedPoset hx_sub).isTransitive
  rw [vertexHasse_eq_hasseDiagram, vertexHasse_eq_hasseDiagram,
    mem_hasseDiagram_iff_not_decomp hT, mem_hasseDiagram_iff_not_decomp hT_sub,
    extendZero_mem_signedPoset_iff hf hx.1 htop]
  have hlast_nonpos : ∀ w ∈ (vertexSignedPoset f x).arcs, w (Fin.last m) ≤ 0 := by
    intro w hw
    have hle := (mem_vertexSignedPoset_iff.1 hw).2 (singletonTop m) htop
    rw [dotInt_eq_sum] at hle
    have hchar : ∀ k : Fin (m + 1), (singletonTop m).charVec k =
        if k = Fin.last m then 1 else 0 := by
      intro k
      by_cases hk : k = Fin.last m
      · subst hk; simp [SignedSubset.charVec_of_mem_pos, singletonTop]
      · simp [hk, SignedSubset.charVec_eq_zero_iff, singletonTop]
    simp_rw [hchar] at hle
    simpa using hle
  have hlast0_eq : ∀ w : Fin (m + 1) → ℤ, w (Fin.last m) = 0 →
      extendZero (fun i : Fin m => w i.castSucc) = w := by
    intro w hw0
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [extendZero, hw0]
    · simp [extendZero]
  have hisSelfloop_ext : ∀ u : Fin m → ℤ, IsSelfloop (extendZero u) ↔ IsSelfloop u := by
    intro u
    rw [isSelfloop_iff, isSelfloop_iff]
    constructor
    · rintro ⟨a, ha | ha⟩
      · have hne : a ≠ Fin.last m := by
          intro h; subst h
          have := congrFun ha (Fin.last m); simp [extendZero, arcPos_apply] at this
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hne
        exact ⟨i, Or.inl (by
          funext r; have := congrFun ha r.castSucc; simpa [extendZero, arcPos_apply] using this)⟩
      · have hne : a ≠ Fin.last m := by
          intro h; subst h
          have := congrFun ha (Fin.last m); simp [extendZero, arcNeg_apply] at this
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hne
        exact ⟨i, Or.inr (by
          funext r; have := congrFun ha r.castSucc; simpa [extendZero, arcNeg_apply] using this)⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i.castSucc, Or.inl (extendZero_arcPos i i)⟩
      · exact ⟨i.castSucc, Or.inr (extendZero_arcNeg i i)⟩
  have hopp_ext : ∀ u₁ u₂ : Fin m → ℤ,
      OppositelyIncident (extendZero u₁) (extendZero u₂) ↔ OppositelyIncident u₁ u₂ := by
    intro u₁ u₂
    rw [oppositelyIncident_iff, oppositelyIncident_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine Fin.lastCases ?_ (fun i hi => ⟨i, by simpa [extendZero] using hi⟩) k hk
      simp [extendZero]
    · rintro ⟨i, hi⟩; exact ⟨i.castSucc, by simpa [extendZero] using hi⟩
  have hdiff_ext : ∀ u₁ u₂ : Fin m → ℤ,
      DiffVertexSelfloops (extendZero u₁) (extendZero u₂) ↔ DiffVertexSelfloops u₁ u₂ := by
    intro u₁ u₂
    rw [diffVertexSelfloops_iff, diffVertexSelfloops_iff]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have ha_ne : a ≠ Fin.last m := by
        intro h; subst h
        rcases ha with ha | ha <;>
          (have := congrFun ha (Fin.last m); simp [extendZero, arcPos_apply, arcNeg_apply] at this)
      have hb_ne : b ≠ Fin.last m := by
        intro h; subst h
        rcases hb with hb | hb <;>
          (have := congrFun hb (Fin.last m); simp [extendZero, arcPos_apply, arcNeg_apply] at this)
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ha_ne
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hb_ne
      refine ⟨i, j, fun h => hab (h ▸ rfl), ?_, ?_⟩
      · rcases ha with ha | ha
        · left; funext r
          have := congrFun ha r.castSucc; simpa [extendZero, arcPos_apply] using this
        · right; funext r
          have := congrFun ha r.castSucc; simpa [extendZero, arcNeg_apply] using this
      · rcases hb with hb | hb
        · left; funext r
          have := congrFun hb r.castSucc; simpa [extendZero, arcPos_apply] using this
        · right; funext r
          have := congrFun hb r.castSucc; simpa [extendZero, arcNeg_apply] using this
    · rintro ⟨i, j, hij, ha, hb⟩
      refine ⟨i.castSucc, j.castSucc, fun h => hij (Fin.castSucc_inj.1 h), ?_, ?_⟩
      · rcases ha with rfl | rfl
        · exact Or.inl (extendZero_arcPos i i)
        · exact Or.inr (extendZero_arcNeg i i)
      · rcases hb with rfl | rfl
        · exact Or.inl (extendZero_arcPos j j)
        · exact Or.inr (extendZero_arcNeg j j)
  refine and_congr_right fun _ => ⟨fun ⟨hadd, havg⟩ => ⟨?_, ?_⟩, fun ⟨hadd, havg⟩ => ⟨?_, ?_⟩⟩
  · intro u₁ hu₁ u₂ hu₂ hns hopp heq
    apply hadd (extendZero u₁) ((extendZero_mem_signedPoset_iff hf hx.1 htop u₁).2 hu₁)
      (extendZero u₂) ((extendZero_mem_signedPoset_iff hf hx.1 htop u₂).2 hu₂)
    · simpa [hisSelfloop_ext] using hns
    · exact (hopp_ext u₁ u₂).2 hopp
    · funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [extendZero]
      · simpa [extendZero] using congrFun heq i
  · intro u₁ hu₁ u₂ hu₂ hdiff heq
    apply havg (extendZero u₁) ((extendZero_mem_signedPoset_iff hf hx.1 htop u₁).2 hu₁)
      (extendZero u₂) ((extendZero_mem_signedPoset_iff hf hx.1 htop u₂).2 hu₂)
      ((hdiff_ext u₁ u₂).2 hdiff)
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [extendZero]
    · simpa [extendZero] using congrFun heq i
  · intro u₁ hu₁ u₂ hu₂ hns hopp heq
    have h1 := hlast_nonpos u₁ hu₁
    have h2 := hlast_nonpos u₂ hu₂
    have hsum0 : u₁ (Fin.last m) + u₂ (Fin.last m) = 0 := by
      have := congrFun heq (Fin.last m); simp [extendZero] at this; omega
    have hu1_0 : u₁ (Fin.last m) = 0 := by omega
    have hu2_0 : u₂ (Fin.last m) = 0 := by omega
    let r₁ : Fin m → ℤ := fun i => u₁ i.castSucc
    let r₂ : Fin m → ℤ := fun i => u₂ i.castSucc
    have er₁ : extendZero r₁ = u₁ := hlast0_eq u₁ hu1_0
    have er₂ : extendZero r₂ = u₂ := hlast0_eq u₂ hu2_0
    rw [← er₁] at hu₁ hns hopp heq
    rw [← er₂] at hu₂ hns hopp heq
    apply hadd r₁ ((extendZero_mem_signedPoset_iff hf hx.1 htop r₁).1 hu₁)
      r₂ ((extendZero_mem_signedPoset_iff hf hx.1 htop r₂).1 hu₂)
    · simpa [hisSelfloop_ext] using hns
    · exact (hopp_ext r₁ r₂).1 hopp
    · funext i; have := congrFun heq i.castSucc; simpa [extendZero] using this
  · intro u₁ hu₁ u₂ hu₂ hdiff heq
    have h1 := hlast_nonpos u₁ hu₁
    have h2 := hlast_nonpos u₂ hu₂
    have hsum0 : u₁ (Fin.last m) + u₂ (Fin.last m) = 0 := by
      have := congrFun heq (Fin.last m); simp [extendZero] at this; omega
    have hu1_0 : u₁ (Fin.last m) = 0 := by omega
    have hu2_0 : u₂ (Fin.last m) = 0 := by omega
    let r₁ : Fin m → ℤ := fun i => u₁ i.castSucc
    let r₂ : Fin m → ℤ := fun i => u₂ i.castSucc
    have er₁ : extendZero r₁ = u₁ := hlast0_eq u₁ hu1_0
    have er₂ : extendZero r₂ = u₂ := hlast0_eq u₂ hu2_0
    rw [← er₁] at hu₁ hdiff heq
    rw [← er₂] at hu₂ hdiff heq
    apply havg r₁ ((extendZero_mem_signedPoset_iff hf hx.1 htop r₁).1 hu₁)
      r₂ ((extendZero_mem_signedPoset_iff hf hx.1 htop r₂).1 hu₂)
      ((hdiff_ext r₁ r₂).1 hdiff)
    funext i; have := congrFun heq i.castSucc; simpa [extendZero] using this

theorem restrictTop_optVertex {f : SignedSubset (Fin (m + 1)) → ℝ} :
    restrictTop (optVertex f) = optVertex (contractTop f) := by
  funext i
  rw [restrictTop, optVertex_apply, optVertex_apply, contractTop, contractTop]
  have ht : liftTop (tailPos i) = tailPos i.castSucc := by
    ext x
    · refine Fin.lastCases ?_ (fun j => ?_) x
      · simp [mem_liftTop_pos_iff, mem_tailPos_pos, Fin.le_last]
      · simp [mem_liftTop_pos_iff, mem_tailPos_pos, Fin.castSucc_ne_last]
    · simp [mem_liftTop_neg_iff, tailPos_neg]
  have hs : liftTop (strictTailPos i) = strictTailPos i.castSucc := by
    ext x
    · refine Fin.lastCases ?_ (fun j => ?_) x
      · simp [mem_liftTop_pos_iff, mem_strictTailPos_pos, Fin.castSucc_lt_last]
      · simp [mem_liftTop_pos_iff, mem_strictTailPos_pos, Fin.castSucc_ne_last]
    · simp [mem_liftTop_neg_iff, strictTailPos_neg]
  rw [ht, hs]
  ring

/-- When `({Fin.last m}, ∅) ∈ ℱ(x)`, `localSearchFn f` preserves
`x(Fin.last m) = f({Fin.last m}, ∅)` and commutes with `restrictTop` and `contractTop f`. -/
theorem localSearchFn_comm_restrictTop {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (htop : singletonTop m ∈ tightFamily f x) :
    singletonTop m ∈ tightFamily f (localSearchFn f x) ∧
      restrictTop (localSearchFn f x) = localSearchFn (contractTop f) (restrictTop x) := by
  classical
  have hxlast : x (Fin.last m) = f (singletonTop m) := by
    have := mem_tightFamily_iff.1 htop; rwa [evalSigned_singletonTop] at this
  have hopt_last : optVertex f (Fin.last m) = f (singletonTop m) := optVertex_last hf
  have hxeq_iff : x = optVertex f ↔ restrictTop x = optVertex (contractTop f) := by
    constructor
    · rintro rfl; exact restrictTop_optVertex
    · intro h
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · rw [hxlast, hopt_last]
      · exact (congrFun h i).trans (congrFun restrictTop_optVertex i).symm
  by_cases hopt : x = optVertex f
  · subst hopt
    rw [localSearchFn_optVertex, restrictTop_optVertex, localSearchFn_optVertex]
    exact ⟨htop, rfl⟩
  · have hne_sub : restrictTop x ≠ optVertex (contractTop f) := fun h => hopt (hxeq_iff.2 h)
    have hno_top : Fin.last m ∉ upwardCoords (vertexHasse f x) := by
      intro hmem
      have hdot_le : ∀ v ∈ (vertexHasse f x).arcs, v (Fin.last m) ≤ 0 := by
        intro v hv
        have hid := ideals_vertexHasse_eq_tightFamily hf hx
        have hle := (BidirectedGraph.mem_ideals_iff.1 (hid.symm ▸ htop)) v hv
        rw [dotInt_eq_sum] at hle
        have hchar : ∀ k : Fin (m + 1), (singletonTop m).charVec k =
            if k = Fin.last m then 1 else 0 := by
          intro k
          by_cases hk : k = Fin.last m
          · subst hk; simp [SignedSubset.charVec_of_mem_pos, singletonTop]
          · simp [hk, SignedSubset.charVec_eq_zero_iff, singletonTop]
        simp_rw [hchar] at hle
        simpa using hle
      rcases mem_upwardCoords_iff.1 hmem with ⟨i, _, hm⟩ | ⟨i, hit, hm⟩
      · have := hdot_le _ hm
        rw [arcPos_apply] at this; split_ifs at this <;> omega
      · have := hdot_le _ hm
        rw [arcDiff_apply] at this; simp [(ne_of_lt hit).symm] at this
    have hcoords : upwardCoords (vertexHasse f x) =
        (upwardCoords (vertexHasse (contractTop f) (restrictTop x))).map Fin.castSuccEmb := by
      ext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [hno_top, Fin.castSucc_ne_last]
      · simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
          mem_upwardCoords_iff]
        constructor
        · rintro (⟨i, hij, hm⟩ | ⟨i, hij, hm⟩)
          · have hi_ne : i ≠ Fin.last m := fun h => by
              subst h; exact not_lt.2 hij (Fin.castSucc_lt_last j)
            obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi_ne
            rw [← extendZero_arcPos, extendZero_mem_hasse_iff hf hx htop] at hm
            exact Or.inl ⟨i', Fin.castSucc_le_castSucc_iff.1 hij, hm⟩
          · have hi_ne : i ≠ Fin.last m := fun h => by
              subst h; exact not_lt.2 (le_of_lt hij) (Fin.castSucc_lt_last j)
            obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi_ne
            rw [← extendZero_arcDiff, extendZero_mem_hasse_iff hf hx htop] at hm
            exact Or.inr ⟨i', Fin.castSucc_lt_castSucc_iff.1 hij, hm⟩
        · rintro (⟨i, hij, hm⟩ | ⟨i, hij, hm⟩)
          · rw [← extendZero_mem_hasse_iff hf hx htop, extendZero_arcPos] at hm
            exact Or.inl ⟨i.castSucc, Fin.castSucc_le_castSucc_iff.2 hij, hm⟩
          · rw [← extendZero_mem_hasse_iff hf hx htop, extendZero_arcDiff] at hm
            exact Or.inr ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 hij, hm⟩
    have harc_eq :
        localSearchArc f x = extendZero (localSearchArc (contractTop f) (restrictTop x)) := by
      have hx_sub := restrictTop_mem_extremePoints hf hx htop
      have hne2 : (upwardCoords (vertexHasse (contractTop f) (restrictTop x))).Nonempty :=
        (upwardCoords_hasse_nonempty_iff (isBisubmodularSystem_contractTop hf) hx_sub).2 hne_sub
      set jSub := (upwardCoords (vertexHasse (contractTop f) (restrictTop x))).max' hne2
      have hjSub_mem : jSub ∈ upwardCoords (vertexHasse (contractTop f) (restrictTop x)) :=
        Finset.max'_mem _ hne2
      have hj_mem : jSub.castSucc ∈ upwardCoords (vertexHasse f x) :=
        hcoords ▸ Finset.mem_map.2 ⟨jSub, hjSub_mem, rfl⟩
      have hj_max : ∀ k ∈ upwardCoords (vertexHasse f x), k ≤ jSub.castSucc := by
        intro k hk
        rw [hcoords] at hk
        rcases Finset.mem_map.1 hk with ⟨j, hj, rfl⟩
        exact Fin.castSucc_le_castSucc_iff.2 (Finset.le_max' _ j hj)
      set P := Finset.univ.filter (fun i : Fin m =>
        i ≤ jSub ∧ arcPos i jSub ∈ (vertexHasse (contractTop f) (restrictTop x)).arcs)
      by_cases hP : P.Nonempty
      · set iSub := P.max' hP
        have hiSub := (Finset.mem_filter.1 (Finset.max'_mem P hP)).2
        have hsub_eq : localSearchArc (contractTop f) (restrictTop x) = arcPos iSub jSub :=
          localSearchArc_eq_arcPos_of_max hjSub_mem (fun k hk => Finset.le_max' _ k hk)
            hiSub.1 hiSub.2 fun k hk1 hk2 =>
              Finset.le_max' P k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk1, hk2⟩)
        rw [hsub_eq, extendZero_arcPos]
        refine localSearchArc_eq_arcPos_of_max hj_mem hj_max
          (Fin.castSucc_le_castSucc_iff.2 hiSub.1)
          ((extendZero_arcPos iSub jSub) ▸
            (extendZero_mem_hasse_iff hf hx htop _).2 hiSub.2) fun k hk1 hk2 => ?_
        have hk_ne : k ≠ Fin.last m := fun h => by
          subst h; exact not_lt.2 hk1 (Fin.castSucc_lt_last jSub)
        obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hk_ne
        rw [← extendZero_arcPos, extendZero_mem_hasse_iff hf hx htop] at hk2
        exact Fin.castSucc_le_castSucc_iff.2 (Finset.le_max' P k'
          (Finset.mem_filter.2 ⟨Finset.mem_univ k', Fin.castSucc_le_castSucc_iff.1 hk1, hk2⟩))
      · have hno_sub : ∀ k : Fin m, k ≤ jSub →
            arcPos k jSub ∉ (vertexHasse (contractTop f) (restrictTop x)).arcs := by
          intro k hk1 hk2
          exact hP ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk1, hk2⟩⟩
        have hno_top_pos : ∀ k : Fin (m + 1), k ≤ jSub.castSucc →
            arcPos k jSub.castSucc ∉ (vertexHasse f x).arcs := by
          intro k hk1 hk2
          have hk_ne : k ≠ Fin.last m := fun h => by
            subst h; exact not_lt.2 hk1 (Fin.castSucc_lt_last jSub)
          obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hk_ne
          rw [← extendZero_arcPos, extendZero_mem_hasse_iff hf hx htop] at hk2
          exact hno_sub k' (Fin.castSucc_le_castSucc_iff.1 hk1) hk2
        set D := Finset.univ.filter (fun i : Fin m =>
          i < jSub ∧ arcDiff jSub i ∈ (vertexHasse (contractTop f) (restrictTop x)).arcs)
        have hD : D.Nonempty := by
          rcases mem_upwardCoords_iff.1 hjSub_mem with ⟨i, hij, hm⟩ | ⟨i, hij, hm⟩
          · exact absurd hm (hno_sub i hij)
          · exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hij, hm⟩⟩
        set iSub := D.max' hD
        have hiSub := (Finset.mem_filter.1 (Finset.max'_mem D hD)).2
        have hsub_eq : localSearchArc (contractTop f) (restrictTop x) = arcDiff jSub iSub :=
          localSearchArc_eq_arcDiff_of_max hjSub_mem (fun k hk => Finset.le_max' _ k hk)
            hno_sub hiSub.1 hiSub.2 fun k hk1 hk2 =>
              Finset.le_max' D k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk1, hk2⟩)
        rw [hsub_eq, extendZero_arcDiff]
        refine localSearchArc_eq_arcDiff_of_max hj_mem hj_max hno_top_pos
          (Fin.castSucc_lt_castSucc_iff.2 hiSub.1)
          ((extendZero_arcDiff (i := jSub) (j := iSub)) ▸
            (extendZero_mem_hasse_iff hf hx htop _).2 hiSub.2) fun k hk1 hk2 => ?_
        have hk_ne : k ≠ Fin.last m := fun h => by
          subst h; exact not_lt.2 (le_of_lt hk1) (Fin.castSucc_lt_last jSub)
        obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hk_ne
        rw [← extendZero_arcDiff, extendZero_mem_hasse_iff hf hx htop] at hk2
        exact Fin.castSucc_le_castSucc_iff.2 (Finset.le_max' D k'
          (Finset.mem_filter.2 ⟨Finset.mem_univ k', Fin.castSucc_lt_castSucc_iff.1 hk1, hk2⟩))
    have hcap_eq :
        arcCapacity f x (extendZero (localSearchArc (contractTop f) (restrictTop x))) =
          arcCapacity (contractTop f) (restrictTop x)
            (localSearchArc (contractTop f) (restrictTop x)) := by
      set v := localSearchArc (contractTop f) (restrictTop x)
      have hx_sub := restrictTop_mem_extremePoints hf hx htop
      have hv_hasse : v ∈ (vertexHasse (contractTop f) (restrictTop x)).arcs :=
        localSearchArc_mem_hasse (isBisubmodularSystem_contractTop hf) hx_sub hne_sub
      have hv_b : IsBidirectedBoundary v :=
        (vertexHasse (contractTop f) (restrictTop x)).valid v hv_hasse
      have hv_ne : (fun i => (v i : ℝ)) ≠ 0 := by
        have hfun : (fun i => (v i : ℝ)) = arcReal v := funext fun i => (arcReal_apply v i).symm
        rw [hfun]; exact arcReal_ne_zero hv_b.ne_zero
      have hev_ne : (fun k => (extendZero v k : ℝ)) ≠ 0 := by
        have hfun : (fun k => (extendZero v k : ℝ)) = arcReal (extendZero v) :=
          funext fun k => (arcReal_apply (extendZero v) k).symm
        rw [hfun]; exact arcReal_ne_zero (isBidirectedBoundary_extendZero_iff.2 hv_b).ne_zero
      have hgt1 := dirCapacity_isGreatest hx.1 hev_ne
      have hgt2 := dirCapacity_isGreatest hx_sub.1 hv_ne
      have hset :
          {α : ℝ | 0 ≤ α ∧ x + α • (fun k => (extendZero v k : ℝ)) ∈ bisubmodularPolyhedron f} =
          {α : ℝ | 0 ≤ α ∧
            restrictTop x + α • (fun i => (v i : ℝ)) ∈
              bisubmodularPolyhedron (contractTop f)} := by
        ext α
        refine and_congr_right fun _ => ?_
        have heq : x + α • (fun k => (extendZero v k : ℝ)) =
            extendTop (f (singletonTop m)) (restrictTop x + α • (fun i => (v i : ℝ))) := by
          funext k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · simp [extendZero, extendTop, hxlast]
          · simp [extendZero, extendTop, restrictTop]
        rw [heq]
        exact extendTop_mem_polyhedron_iff hf _
      rw [arcCapacity_eq_dirCapacity, arcCapacity_eq_dirCapacity]
      rw [hset] at hgt1
      exact hgt1.unique hgt2
    rw [localSearchFn_of_ne hopt, localSearchFn_of_ne hne_sub, harc_eq, hcap_eq]
    constructor
    · rw [mem_tightFamily_iff, evalSigned_singletonTop]
      simp [arcReal_apply, extendZero, hxlast]
    · funext i
      simp [restrictTop, arcReal_apply, extendZero]

end TopContraction

/-! ### Top-coordinate potential `Ψ_top` and exact `≤ n^2` spanning-tree depth bound -/

section DepthBound

variable {m : ℕ}

/-- Potential `Ψ_top(x) ∈ [0, 2m + 1]` on the top coordinate `Fin.last m`:
- if `Fin.last m ∈ sat^{(+)}(x)`, `Ψ_top(x) = |supp(dep(x, +m))| - 1 ∈ [0, m]`;
- otherwise `Fin.last m ∈ sat^{(-)}(x)`, and
  `Ψ_top(x) = 2(m + 1) - |supp(dep(x, -m))| ∈ [m + 1, 2m + 1]`. -/
noncomputable def topPotential (f : SignedSubset (Fin (m + 1)) → ℝ)
    (x : Fin (m + 1) → ℝ) : ℕ := by
  classical
  exact if Fin.last m ∈ satPos f x then
    (depPos f x (Fin.last m)).support.card - 1
  else
    2 * (m + 1) - (depNeg f x (Fin.last m)).support.card

private lemma mem_satPos_or_satNeg {N : Type*} [Finite N] [DecidableEq N]
    {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) (i : N) :
    i ∈ satPos f x ∨ i ∈ satNeg f x := by
  have := Fintype.ofFinite N
  obtain ⟨O, hO, hOtight⟩ := exists_orthant_mem_tightFamily_of_extreme hf hx
  rcases isOrthant_iff.1 hO i with hp | hn
  · exact Or.inl ((mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hp⟩)
  · exact Or.inr ((mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hn⟩)

private lemma support_erase_eq {N : Type*} [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.erase i).support = A.support.erase i := by
  ext k
  simp only [SignedSubset.mem_support, SignedSubset.pos_erase, SignedSubset.neg_erase,
    Finset.mem_erase]
  tauto

private lemma card_support_le_fin (A : SignedSubset (Fin (m + 1))) :
    A.support.card ≤ m + 1 := by
  calc A.support.card
      ≤ Fintype.card (Fin (m + 1)) := Finset.card_le_univ A.support
    _ = m + 1 := Fintype.card_fin (m + 1)

theorem topPotential_le (f : SignedSubset (Fin (m + 1)) → ℝ)
    (hf : IsBisubmodularSystem f) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    topPotential f x ≤ 2 * m + 1 := by
  classical
  unfold topPotential
  split_ifs with hpos
  · have hle := card_support_le_fin (depPos f x (Fin.last m))
    omega
  · have hneg : Fin.last m ∈ satNeg f x :=
      (mem_satPos_or_satNeg hf hx (Fin.last m)).resolve_left hpos
    have ⟨_, hmem, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hneg
    have hge : 1 ≤ (depNeg f x (Fin.last m)).support.card :=
      Finset.card_pos.2 ⟨Fin.last m, SignedSubset.mem_support.2 (Or.inr hmem)⟩
    omega

theorem topPotential_eq_zero_iff {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    topPotential f x = 0 ↔ singletonTop m ∈ tightFamily f x := by
  classical
  unfold topPotential
  constructor
  · split_ifs with hpos
    · intro h0
      have ⟨hD, hm, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hpos
      have hm_supp : Fin.last m ∈ (depPos f x (Fin.last m)).support :=
        SignedSubset.mem_support.2 (Or.inl hm)
      have hcard1 : (depPos f x (Fin.last m)).support.card = 1 := by
        have := Finset.card_pos.2 ⟨Fin.last m, hm_supp⟩; omega
      have hsupp_eq : (depPos f x (Fin.last m)).support = {Fin.last m} :=
        Finset.card_eq_one.1 hcard1 |>.elim fun a ha => by
          have : Fin.last m = a := Finset.mem_singleton.1 (ha ▸ hm_supp)
          exact this ▸ ha
      have hDeq : depPos f x (Fin.last m) = singletonTop m := by
        ext k
        · constructor
          · intro hk
            have := hsupp_eq ▸ SignedSubset.mem_support.2 (Or.inl hk)
            simpa [singletonTop] using this
          · intro hk
            have hk' : k = Fin.last m := by simpa [singletonTop] using hk
            exact hk' ▸ hm
        · constructor
          · intro hk
            have h1 : k = Fin.last m :=
              Finset.mem_singleton.1 (hsupp_eq ▸ SignedSubset.mem_support.2 (Or.inr hk))
            exact absurd (h1 ▸ hm) (Finset.disjoint_right.1 (depPos f x (Fin.last m)).disjoint hk)
          · simp [singletonTop]
      exact hDeq ▸ hD
    · intro h0
      exfalso
      have hle := card_support_le_fin (depNeg f x (Fin.last m))
      omega
  · intro htop
    have hpos : Fin.last m ∈ satPos f x :=
      (mem_satPos_iff_exists_mem_tightFamily hx.1).2
        ⟨singletonTop m, htop, by simp [singletonTop]⟩
    simp only [hpos, ↓reduceIte]
    have ⟨_, hm, hmin⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hpos
    have hle : depPos f x (Fin.last m) ≤ singletonTop m :=
      hmin (singletonTop m) htop (by simp [singletonTop])
    have hsub : (depPos f x (Fin.last m)).support ⊆ (singletonTop m).support :=
      SignedSubset.support_mono hle
    have hsupp_sing : (singletonTop m).support = {Fin.last m} := by
      ext k; simp [SignedSubset.mem_support, singletonTop]
    have hcard_le : (depPos f x (Fin.last m)).support.card ≤ 1 := by
      calc (depPos f x (Fin.last m)).support.card
          ≤ (singletonTop m).support.card := Finset.card_le_card hsub
        _ = 1 := by rw [hsupp_sing, Finset.card_singleton]
    omega

/-- Whenever `topPotential f x > 0`, a single step of `localSearchFn f` strictly decreases
`topPotential f`. -/
theorem topPotential_localSearchFn_lt {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hgt : 0 < topPotential f x) :
    topPotential f (localSearchFn f x) < topPotential f x := by
  classical
  have hnot_top : singletonTop m ∉ tightFamily f x := by
    intro htop; exact hgt.ne' ((topPotential_eq_zero_iff hf hx).2 htop)
  have hne_opt : x ≠ optVertex f := by
    rintro rfl
    apply hnot_top
    have ht := tailPos_mem_tightFamily_optVertex hf (Fin.last m)
    have heq : tailPos (Fin.last m) = singletonTop m := by
      ext k
      · simp only [mem_tailPos_pos, singletonTop, Finset.mem_singleton]
        exact ⟨fun h => le_antisymm (Fin.le_last k) h, fun h => h ▸ le_rfl⟩
      · simp [tailPos_neg, singletonTop]
    exact heq ▸ ht
  have hspec := localSearchArc_spec hf hx hne_opt
  set hne_c := (upwardCoords_hasse_nonempty_iff hf hx).2 hne_opt
  have hlast_up : Fin.last m ∈ upwardCoords (vertexHasse f x) := by
    by_contra hnot
    apply hnot_top
    rw [← ideals_vertexHasse_eq_tightFamily hf hx, BidirectedGraph.mem_ideals_iff]
    intro v hv
    rw [dotInt_eq_sum]
    have hchar : ∀ k : Fin (m + 1), (singletonTop m).charVec k =
        if k = Fin.last m then 1 else 0 := by
      intro k
      by_cases hk : k = Fin.last m
      · subst hk; simp [SignedSubset.charVec_of_mem_pos, singletonTop]
      · simp [hk, SignedSubset.charVec_eq_zero_iff, singletonTop]
    simp_rw [hchar]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases isBidirectedBoundary_iff.1 ((vertexHasse f x).valid v hv) with
      ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rw [arcDiff_apply]
      by_cases ha : Fin.last m = a
      · subst ha
        exfalso; apply hnot
        exact mem_upwardCoords_iff.2 (Or.inr ⟨b, lt_of_le_of_ne (Fin.le_last b) hab.symm, hv⟩)
      · split_ifs <;> omega
    · rw [arcPos_apply]
      by_cases ha : Fin.last m = a
      · subst ha; exfalso; apply hnot
        exact mem_upwardCoords_iff.2 (Or.inl ⟨b, Fin.le_last b, arcPos_comm _ b ▸ hv⟩)
      · by_cases hb : Fin.last m = b
        · subst hb; exfalso; apply hnot
          exact mem_upwardCoords_iff.2 (Or.inl ⟨a, Fin.le_last a, hv⟩)
        · simp [ha, hb]
    · rw [arcNeg_apply]; split_ifs <;> omega
  have hjStar : (upwardCoords (vertexHasse f x)).max' hne_c = Fin.last m :=
    le_antisymm (Fin.le_last _) (Finset.le_max' _ _ hlast_up)
  have hstep := step_along_vertexHasse hf hx hspec.1
  have hx' : localSearchFn f x ∈ extremePoints ℝ (bisubmodularPolyhedron f) :=
    localSearchFn_mem_extremePoints hf hx
  have hx'_eq : localSearchFn f x =
      x + arcCapacity f x (localSearchArc f x) • arcReal (localSearchArc f x) :=
    localSearchFn_of_ne hne_opt
  have hnegaH' : -localSearchArc f x ∈ (vertexHasse f (localSearchFn f x)).arcs := by
    rw [hx'_eq]; exact hstep.2.2.2.2.2.1
  have hrev_x : localSearchFn f x +
      arcCapacity f (localSearchFn f x) (-localSearchArc f x) •
        arcReal (-localSearchArc f x) = x := by
    rw [hx'_eq]; exact (step_neg_arc_eq_self hf hx hspec.1).2
  have harc_cases :
      (∃ i : Fin (m + 1), i ≤ Fin.last m ∧ localSearchArc f x = arcPos i (Fin.last m)) ∨
      (∃ i : Fin (m + 1), i < Fin.last m ∧ localSearchArc f x = arcDiff (Fin.last m) i) := by
    rcases hspec.2.2 with ⟨i, hij, heq⟩ | ⟨_, i, hij, heq⟩
    · exact Or.inl ⟨i, hjStar ▸ hij, hjStar ▸ heq⟩
    · exact Or.inr ⟨i, hjStar ▸ hij, hjStar ▸ heq⟩
  have hG_of_H : ∀ y ∈ extremePoints ℝ (bisubmodularPolyhedron f),
      ∀ v ∈ (vertexHasse f y).arcs, v ∈ (vertexSignedPoset f y).arcs := fun y hy v hv => by
    rw [← transitiveClosure_vertexHasse_eq hy]
    exact (vertexHasse f y).subset_transitiveClosure hv
  rcases harc_cases with ⟨i, _, harc⟩ | ⟨i, hit, harc⟩
  · -- Case 1: `a* = arcPos i (Fin.last m)`.
    by_cases him : i = Fin.last m
    · -- Subcase 1a: selfloop `a* = arcPos (Fin.last m) (Fin.last m)`.
      subst him
      have haH : arcPos (Fin.last m) (Fin.last m) ∈ (vertexHasse f x).arcs := harc ▸ hspec.1
      have ha'H : arcNeg (Fin.last m) (Fin.last m) ∈ (vertexHasse f (localSearchFn f x)).arcs := by
        simpa [harc, neg_arcPos] using hnegaH'
      have ht_notPos : Fin.last m ∉ satPos f x := by
        intro hpos
        have ⟨hD, hm, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hpos
        have hdot := (mem_vertexSignedPoset_iff.1 (hG_of_H x hx _ haH)).2 _ hD
        rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hm] at hdot
        omega
      have ht'_pos : Fin.last m ∈ satPos f (localSearchFn f x) := by
        refine (mem_satPos_or_satNeg hf hx' (Fin.last m)).resolve_right fun hneg => ?_
        have ⟨hD, hm, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx'.1 hneg
        have hdot := (mem_vertexSignedPoset_iff.1 (hG_of_H _ hx' _ ha'H)).2 _ hD
        rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hm] at hdot
        omega
      unfold topPotential
      simp only [ht_notPos, ht'_pos, ↓reduceIte]
      have h1 := card_support_le_fin (depPos f (localSearchFn f x) (Fin.last m))
      have h2 := card_support_le_fin (depNeg f x (Fin.last m))
      omega
    · -- Subcase 1b: `a* = arcPos i (Fin.last m)` with `i ≠ Fin.last m`.
      have haH : arcPos (Fin.last m) i ∈ (vertexHasse f x).arcs :=
        arcPos_comm i (Fin.last m) ▸ harc ▸ hspec.1
      have ha'H : arcNeg (Fin.last m) i ∈ (vertexHasse f (localSearchFn f x)).arcs := by
        have h1 : -arcPos i (Fin.last m) ∈ (vertexHasse f (localSearchFn f x)).arcs :=
          harc ▸ hnegaH'
        rw [neg_arcPos, arcNeg_comm] at h1; exact h1
      by_cases ht_pos : Fin.last m ∈ satPos f x
      · have ⟨hD, hm, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 ht_pos
        have hi_neg : i ∈ (depPos f x (Fin.last m)).neg := by
          have hdot := (mem_vertexSignedPoset_iff.1 (hG_of_H x hx _ haH)).2 _ hD
          rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hm] at hdot
          rcases SignedSubset.charVec_range (depPos f x (Fin.last m)) i with h | h | h
          · omega
          · exact SignedSubset.charVec_eq_neg_one_iff.1 h
          · omega
        have hc2 := claimII_posPos hf hx (Ne.symm him) haH ht_pos hi_neg
        have herase_tight :
            (depPos f x (Fin.last m)).erase i ∈ tightFamily f (localSearchFn f x) := by
          have h1 := hc2.2.2.2.1
          simpa only [hx'_eq, harc, arcPos_comm i (Fin.last m)] using h1
        have hm_erase : Fin.last m ∈ ((depPos f x (Fin.last m)).erase i).pos := by
          rw [SignedSubset.pos_erase]; exact Finset.mem_erase.2 ⟨Ne.symm him, hm⟩
        have ht'_pos : Fin.last m ∈ satPos f (localSearchFn f x) :=
          (mem_satPos_iff_exists_mem_tightFamily hx'.1).2
            ⟨_, herase_tight, hm_erase⟩
        have ⟨_, hm', hmin'⟩ := depPos_mem_tightFamily hf.isBisubmodular hx'.1 ht'_pos
        have hle_dep : depPos f (localSearchFn f x) (Fin.last m) ≤
            (depPos f x (Fin.last m)).erase i := hmin' _ herase_tight hm_erase
        have hcard_lt : (depPos f (localSearchFn f x) (Fin.last m)).support.card <
            (depPos f x (Fin.last m)).support.card := by
          have h1 := Finset.card_le_card (SignedSubset.support_mono hle_dep)
          have hi_supp : i ∈ (depPos f x (Fin.last m)).support :=
            SignedSubset.mem_support.2 (Or.inr hi_neg)
          have h2 : ((depPos f x (Fin.last m)).erase i).support.card =
              (depPos f x (Fin.last m)).support.card - 1 := by
            rw [support_erase_eq, Finset.card_erase_of_mem hi_supp]
          have hpos_c := Finset.card_pos.2 ⟨i, hi_supp⟩
          omega
        unfold topPotential
        simp only [ht_pos, ht'_pos, ↓reduceIte]
        have hpos_c' : 1 ≤ (depPos f (localSearchFn f x) (Fin.last m)).support.card :=
          Finset.card_pos.2 ⟨Fin.last m, SignedSubset.mem_support.2 (Or.inl hm')⟩
        omega
      · by_cases ht'_pos : Fin.last m ∈ satPos f (localSearchFn f x)
        · unfold topPotential
          simp only [ht_pos, ht'_pos, ↓reduceIte]
          have h1 := card_support_le_fin (depPos f (localSearchFn f x) (Fin.last m))
          have h2 := card_support_le_fin (depNeg f x (Fin.last m))
          omega
        · have ht_neg : Fin.last m ∈ satNeg f x :=
            (mem_satPos_or_satNeg hf hx (Fin.last m)).resolve_left ht_pos
          have ht'_neg : Fin.last m ∈ satNeg f (localSearchFn f x) :=
            (mem_satPos_or_satNeg hf hx' (Fin.last m)).resolve_left ht'_pos
          have ⟨hD', hm', _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx'.1 ht'_neg
          have hi'_pos : i ∈ (depNeg f (localSearchFn f x) (Fin.last m)).pos := by
            have hdot := (mem_vertexSignedPoset_iff.1 (hG_of_H _ hx' _ ha'H)).2 _ hD'
            rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hm'] at hdot
            rcases SignedSubset.charVec_range (depNeg f (localSearchFn f x) (Fin.last m)) i with
              h | h | h
            · exact SignedSubset.charVec_eq_one_iff.1 h
            · omega
            · omega
          have hc2 := claimII_negNeg hf hx' (Ne.symm him) ha'H ht'_neg hi'_pos
          have herase_tight : (depNeg f (localSearchFn f x) (Fin.last m)).erase i ∈
              tightFamily f x := by
            have h1 := hc2.2.2.2.1
            have hstep_eq :
                localSearchFn f x +
                  arcCapacity f (localSearchFn f x) (arcNeg (Fin.last m) i) •
                    arcReal (arcNeg (Fin.last m) i) = x := by
              simpa only [harc, neg_arcPos, arcNeg_comm] using hrev_x
            rwa [hstep_eq] at h1
          have hm_erase :
              Fin.last m ∈ ((depNeg f (localSearchFn f x) (Fin.last m)).erase i).neg := by
            rw [SignedSubset.neg_erase]; exact Finset.mem_erase.2 ⟨Ne.symm him, hm'⟩
          have ⟨_, _, hmin⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 ht_neg
          have hle_dep : depNeg f x (Fin.last m) ≤
              (depNeg f (localSearchFn f x) (Fin.last m)).erase i := hmin _ herase_tight hm_erase
          have hcard_lt : (depNeg f x (Fin.last m)).support.card <
              (depNeg f (localSearchFn f x) (Fin.last m)).support.card := by
            have h1 := Finset.card_le_card (SignedSubset.support_mono hle_dep)
            have hi_supp : i ∈ (depNeg f (localSearchFn f x) (Fin.last m)).support :=
              SignedSubset.mem_support.2 (Or.inl hi'_pos)
            have h2 : ((depNeg f (localSearchFn f x) (Fin.last m)).erase i).support.card =
                (depNeg f (localSearchFn f x) (Fin.last m)).support.card - 1 := by
              rw [support_erase_eq, Finset.card_erase_of_mem hi_supp]
            have hpos_c := Finset.card_pos.2 ⟨i, hi_supp⟩
            omega
          unfold topPotential
          simp only [ht_pos, ht'_pos, ↓reduceIte]
          have h2 := card_support_le_fin (depNeg f (localSearchFn f x) (Fin.last m))
          omega
  · -- Case 2: `a* = arcDiff (Fin.last m) i` with `i < Fin.last m`.
    have him : i ≠ Fin.last m := ne_of_lt hit
    have haH : arcDiff (Fin.last m) i ∈ (vertexHasse f x).arcs := harc ▸ hspec.1
    have ha'H : arcDiff i (Fin.last m) ∈ (vertexHasse f (localSearchFn f x)).arcs := by
      have h1 : -arcDiff (Fin.last m) i ∈ (vertexHasse f (localSearchFn f x)).arcs :=
        harc ▸ hnegaH'
      rwa [neg_arcDiff] at h1
    by_cases ht_pos : Fin.last m ∈ satPos f x
    · have ⟨hD, hm, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 ht_pos
      have hi_pos : i ∈ (depPos f x (Fin.last m)).pos := by
        have hdot := (mem_vertexSignedPoset_iff.1 (hG_of_H x hx _ haH)).2 _ hD
        rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos hm] at hdot
        rcases SignedSubset.charVec_range (depPos f x (Fin.last m)) i with h | h | h
        · exact SignedSubset.charVec_eq_one_iff.1 h
        · omega
        · omega
      have hc2 := claimII_posNeg_pos hf hx (Ne.symm him) haH ht_pos hi_pos
      have herase_tight :
          (depPos f x (Fin.last m)).erase i ∈ tightFamily f (localSearchFn f x) := by
        have h1 := hc2.2.2.2.1
        simpa only [hx'_eq, harc] using h1
      have hm_erase : Fin.last m ∈ ((depPos f x (Fin.last m)).erase i).pos := by
        rw [SignedSubset.pos_erase]; exact Finset.mem_erase.2 ⟨Ne.symm him, hm⟩
      have ht'_pos : Fin.last m ∈ satPos f (localSearchFn f x) :=
        (mem_satPos_iff_exists_mem_tightFamily hx'.1).2
          ⟨_, herase_tight, hm_erase⟩
      have ⟨_, hm', hmin'⟩ := depPos_mem_tightFamily hf.isBisubmodular hx'.1 ht'_pos
      have hle_dep : depPos f (localSearchFn f x) (Fin.last m) ≤
          (depPos f x (Fin.last m)).erase i := hmin' _ herase_tight hm_erase
      have hcard_lt : (depPos f (localSearchFn f x) (Fin.last m)).support.card <
          (depPos f x (Fin.last m)).support.card := by
        have h1 := Finset.card_le_card (SignedSubset.support_mono hle_dep)
        have hi_supp : i ∈ (depPos f x (Fin.last m)).support :=
          SignedSubset.mem_support.2 (Or.inl hi_pos)
        have h2 : ((depPos f x (Fin.last m)).erase i).support.card =
            (depPos f x (Fin.last m)).support.card - 1 := by
          rw [support_erase_eq, Finset.card_erase_of_mem hi_supp]
        have hpos_c := Finset.card_pos.2 ⟨i, hi_supp⟩
        omega
      unfold topPotential
      simp only [ht_pos, ht'_pos, ↓reduceIte]
      have hpos_c' : 1 ≤ (depPos f (localSearchFn f x) (Fin.last m)).support.card :=
        Finset.card_pos.2 ⟨Fin.last m, SignedSubset.mem_support.2 (Or.inl hm')⟩
      omega
    · by_cases ht'_pos : Fin.last m ∈ satPos f (localSearchFn f x)
      · unfold topPotential
        simp only [ht_pos, ht'_pos, ↓reduceIte]
        have h1 := card_support_le_fin (depPos f (localSearchFn f x) (Fin.last m))
        have h2 := card_support_le_fin (depNeg f x (Fin.last m))
        omega
      · have ht_neg : Fin.last m ∈ satNeg f x :=
          (mem_satPos_or_satNeg hf hx (Fin.last m)).resolve_left ht_pos
        have ht'_neg : Fin.last m ∈ satNeg f (localSearchFn f x) :=
          (mem_satPos_or_satNeg hf hx' (Fin.last m)).resolve_left ht'_pos
        have ⟨hD', hm', _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx'.1 ht'_neg
        have hi'_neg : i ∈ (depNeg f (localSearchFn f x) (Fin.last m)).neg := by
          have hdot := (mem_vertexSignedPoset_iff.1 (hG_of_H _ hx' _ ha'H)).2 _ hD'
          rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hm'] at hdot
          rcases SignedSubset.charVec_range (depNeg f (localSearchFn f x) (Fin.last m)) i with
            h | h | h
          · omega
          · exact SignedSubset.charVec_eq_neg_one_iff.1 h
          · omega
        have hc2 := claimII_posNeg_neg hf hx' him ha'H ht'_neg hi'_neg
        have herase_tight : (depNeg f (localSearchFn f x) (Fin.last m)).erase i ∈
            tightFamily f x := by
          have h1 := hc2.2.2.2.1
          have hstep_eq :
              localSearchFn f x +
                arcCapacity f (localSearchFn f x) (arcDiff i (Fin.last m)) •
                  arcReal (arcDiff i (Fin.last m)) = x := by
            simpa only [harc, neg_arcDiff] using hrev_x
          rwa [hstep_eq] at h1
        have hm_erase : Fin.last m ∈ ((depNeg f (localSearchFn f x) (Fin.last m)).erase i).neg := by
          rw [SignedSubset.neg_erase]; exact Finset.mem_erase.2 ⟨Ne.symm him, hm'⟩
        have ⟨_, _, hmin⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 ht_neg
        have hle_dep : depNeg f x (Fin.last m) ≤
            (depNeg f (localSearchFn f x) (Fin.last m)).erase i := hmin _ herase_tight hm_erase
        have hcard_lt : (depNeg f x (Fin.last m)).support.card <
            (depNeg f (localSearchFn f x) (Fin.last m)).support.card := by
          have h1 := Finset.card_le_card (SignedSubset.support_mono hle_dep)
          have hi_supp : i ∈ (depNeg f (localSearchFn f x) (Fin.last m)).support :=
            SignedSubset.mem_support.2 (Or.inr hi'_neg)
          have h2 : ((depNeg f (localSearchFn f x) (Fin.last m)).erase i).support.card =
              (depNeg f (localSearchFn f x) (Fin.last m)).support.card - 1 := by
            rw [support_erase_eq, Finset.card_erase_of_mem hi_supp]
          have hpos_c := Finset.card_pos.2 ⟨i, hi_supp⟩
          omega
        unfold topPotential
        simp only [ht_pos, ht'_pos, ↓reduceIte]
        have h2 := card_support_le_fin (depNeg f (localSearchFn f x) (Fin.last m))
        omega

/-- **Exact `≤ n^2` spanning-tree depth bound** (Section 3, Proposition `th:delay`):
For any bisubmodular system `f` on `Fin n` and any extreme point `x ∈ P_*(f)`, iterating the
local search function `g` reaches the root `x^*` in at most `n^2` steps. -/
theorem exists_iter_localSearchFn_eq_optVertex :
    ∀ {n : ℕ} {f : SignedSubset (Fin n) → ℝ} (_hf : IsBisubmodularSystem f)
      {x : Fin n → ℝ} (_hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)),
      ∃ k ≤ n ^ 2, (localSearchFn f)^[k] x = optVertex f
  | 0, f, _, x, _ => by
    refine ⟨0, le_rfl, ?_⟩
    funext i; exact Fin.elim0 i
  | m + 1, f, hf, x, hx => by
    -- Step 1: Reach `topPotential = 0` in at most `topPotential f x ≤ 2 * m + 1` steps.
    have hreach0 : ∀ p : ℕ, ∀ y ∈ extremePoints ℝ (bisubmodularPolyhedron f),
        topPotential f y ≤ p →
        ∃ k₁ ≤ p, singletonTop m ∈ tightFamily f ((localSearchFn f)^[k₁] y) := by
      intro p
      induction p with
      | zero =>
        intro y hy hp
        exact ⟨0, le_rfl, (topPotential_eq_zero_iff hf hy).1 (Nat.eq_zero_of_le_zero hp)⟩
      | succ p ih =>
        intro y hy hp
        by_cases h0 : topPotential f y = 0
        · exact ⟨0, Nat.zero_le _, (topPotential_eq_zero_iff hf hy).1 h0⟩
        · have hlt := topPotential_localSearchFn_lt hf hy (Nat.pos_of_ne_zero h0)
          obtain ⟨k₁, hk₁, htop⟩ := ih (localSearchFn f y) (localSearchFn_mem_extremePoints hf hy)
            (by omega)
          exact ⟨k₁ + 1, by omega, by simpa [Function.iterate_succ_apply] using htop⟩
    obtain ⟨k₁, hk₁, htop⟩ := hreach0 (2 * m + 1) x hx (topPotential_le f hf hx)
    have hy : (localSearchFn f)^[k₁] x ∈ extremePoints ℝ (bisubmodularPolyhedron f) := by
      clear htop hk₁ hreach0
      induction k₁ with
      | zero => exact hx
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact localSearchFn_mem_extremePoints hf ih
    set y := (localSearchFn f)^[k₁] x
    -- Step 2: Once `singletonTop m ∈ ℱ(y)`, contract to `Fin m` and apply IH (`≤ m^2` steps).
    have hcomm_iter : ∀ r : ℕ, ∀ z ∈ extremePoints ℝ (bisubmodularPolyhedron f),
        singletonTop m ∈ tightFamily f z →
        singletonTop m ∈ tightFamily f ((localSearchFn f)^[r] z) ∧
          restrictTop ((localSearchFn f)^[r] z) =
            (localSearchFn (contractTop f))^[r] (restrictTop z) := by
      intro r
      induction r with
      | zero => intro z _ hz; exact ⟨hz, rfl⟩
      | succ r ih =>
        intro z hz htz
        have ⟨ht1, hcomm1⟩ := localSearchFn_comm_restrictTop hf hz htz
        have ⟨htr, hcommr⟩ := ih (localSearchFn f z) (localSearchFn_mem_extremePoints hf hz) ht1
        constructor
        · simpa [Function.iterate_succ_apply] using htr
        · simpa [Function.iterate_succ_apply, hcomm1] using hcommr
    have hy_sub := restrictTop_mem_extremePoints hf hy htop
    obtain ⟨k₂, hk₂, hopt_sub⟩ :=
      exists_iter_localSearchFn_eq_optVertex (isBisubmodularSystem_contractTop hf) hy_sub
    have ⟨htop_end, hres_end⟩ := hcomm_iter k₂ y hy htop
    have hend_eq : (localSearchFn f)^[k₂] y = optVertex f := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · have h1 := mem_tightFamily_iff.1 htop_end
        rw [evalSigned_singletonTop] at h1
        rw [h1, optVertex_last hf]
        rfl
      · have h1 := congrFun (hres_end.trans hopt_sub) i
        have h2 := congrFun (restrictTop_optVertex (f := f)) i
        exact h1.trans h2.symm
    refine ⟨k₂ + k₁, ?_, ?_⟩
    · have : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      omega
    · rw [Function.iterate_add_apply]
      exact hend_eq

/-- Exact depth of `x` in the reverse-search spanning tree `T_R` (minimum `k` such that
`g^[k](x) = x^*`, or `0` if no such `k` exists). -/
noncomputable def localSearchDepth {n : ℕ} (f : SignedSubset (Fin n) → ℝ)
    (x : Fin n → ℝ) : ℕ := by
  classical
  exact if h : ∃ k, (localSearchFn f)^[k] x = optVertex f then Nat.find h else 0

theorem localSearchDepth_optVertex {n : ℕ} (f : SignedSubset (Fin n) → ℝ) :
    localSearchDepth f (optVertex f) = 0 := by
  classical
  have h : ∃ k, (localSearchFn f)^[k] (optVertex f) = optVertex f := ⟨0, rfl⟩
  unfold localSearchDepth
  simp only [h, ↓reduceDIte]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h rfl)

theorem localSearchDepth_le_sq {n : ℕ} {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin n → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    localSearchDepth f x ≤ n ^ 2 := by
  classical
  obtain ⟨k, hk, heq⟩ := exists_iter_localSearchFn_eq_optVertex hf hx
  have h : ∃ k, (localSearchFn f)^[k] x = optVertex f := ⟨k, heq⟩
  unfold localSearchDepth
  simp only [h, ↓reduceDIte]
  exact le_trans (Nat.find_min' h heq) hk

theorem localSearchDepth_localSearchFn_lt {n : ℕ} {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin n → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) (hne : x ≠ optVertex f) :
    localSearchDepth f (localSearchFn f x) < localSearchDepth f x := by
  classical
  obtain ⟨k, _, heq⟩ := exists_iter_localSearchFn_eq_optVertex hf hx
  have hx_ex : ∃ k, (localSearchFn f)^[k] x = optVertex f := ⟨k, heq⟩
  have hgx_ex : ∃ k, (localSearchFn f)^[k] (localSearchFn f x) = optVertex f := by
    obtain ⟨m, _, hm⟩ :=
      exists_iter_localSearchFn_eq_optVertex hf (localSearchFn_mem_extremePoints hf hx)
    exact ⟨m, hm⟩
  unfold localSearchDepth
  simp only [hx_ex, hgx_ex, ↓reduceDIte]
  set d := Nat.find hx_ex
  have hd_spec : (localSearchFn f)^[d] x = optVertex f := Nat.find_spec hx_ex
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Function.iterate_zero_apply] at hd_spec
    exact hne hd_spec
  have hpred : (localSearchFn f)^[d - 1] (localSearchFn f x) = optVertex f := by
    have : d = (d - 1) + 1 := by omega
    rw [this, Function.iterate_succ_apply] at hd_spec
    exact hd_spec
  have hle : Nat.find hgx_ex ≤ d - 1 := Nat.find_min' hgx_ex hpred
  omega

/-- Complete instantiation of Algorithm 1 (`LocalSearchSystem`) on the extreme points of `P_*(f)`
with root `optVertex f`, reverse-arc adjacency lists `A_R^{\hat x}`, local search function `g`,
and certified spanning-tree depth bound `maxDepth = n^2`. -/
noncomputable def bisubmodularLocalSearchSystem {n : ℕ} {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) :
    LocalSearchSystem (Fin n → ℝ) := by
  classical
  refine
    { verts := (finite_extremePoints_bisubmodularPolyhedron hf).toFinset
      root := optVertex f
      root_mem := (Set.Finite.mem_toFinset _).2 (optVertex_mem_extremePoints hf)
      adj := fun x => (reverseArcList f x).map (fun a => x + arcCapacity f x a • arcReal a)
      adj_nodup := ?_
      adj_subset := ?_
      adj_irrefl := ?_
      parent := localSearchFn f
      parent_root := localSearchFn_optVertex f
      parent_mem := ?_
      parent_adj := ?_
      depth := localSearchDepth f
      depth_root := localSearchDepth_optVertex f
      depth_parent_lt := ?_
      maxDepth := n ^ 2
      depth_le := ?_ }
  · intro x hx
    have hx_ext := (Set.Finite.mem_toFinset _).1 hx
    refine List.Nodup.map_on ?_ (nodup_reverseArcList f x)
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁H := (mem_reverseArcSet_iff.1 (mem_reverseArcList_iff.1 ha₁)).1
    have ha₂H := (mem_reverseArcSet_iff.1 (mem_reverseArcList_iff.1 ha₂)).1
    have hpos₁ := (step_along_vertexHasse hf hx_ext ha₁H).1
    have hpos₂ := (step_along_vertexHasse hf hx_ext ha₂H).1
    have hmul : arcCapacity f x a₁ • arcReal a₁ = arcCapacity f x a₂ • arcReal a₂ :=
      add_left_cancel heq
    have hsmul : arcReal a₁ = (arcCapacity f x a₂ / arcCapacity f x a₁) • arcReal a₂ := by
      have hinv := congrArg (fun z => (arcCapacity f x a₁)⁻¹ • z) hmul
      simp only [inv_smul_smul₀ hpos₁.ne', smul_smul] at hinv
      simpa [div_eq_inv_mul] using hinv
    exact eq_of_isBidirectedBoundary_smul_eq ((vertexHasse f x).valid _ ha₁H)
      ((vertexHasse f x).valid _ ha₂H) (div_pos hpos₂ hpos₁) hsmul
  · intro x hx u hu
    have hx_ext := (Set.Finite.mem_toFinset _).1 hx
    rcases List.mem_map.1 hu with ⟨a, ha, rfl⟩
    have haH := (mem_reverseArcSet_iff.1 (mem_reverseArcList_iff.1 ha)).1
    exact (Set.Finite.mem_toFinset _).2 (step_along_vertexHasse hf hx_ext haH).2.1
  · intro x hx hself
    have hx_ext := (Set.Finite.mem_toFinset _).1 hx
    rcases List.mem_map.1 hself with ⟨a, ha, heq⟩
    have haH := (mem_reverseArcSet_iff.1 (mem_reverseArcList_iff.1 ha)).1
    have hpos := (step_along_vertexHasse hf hx_ext haH).1
    have h0 : arcCapacity f x a • arcReal a = 0 := by
      have := congrArg (fun z => z - x) heq; simpa using this
    rcases smul_eq_zero.1 h0 with hc | hv
    · exact hpos.ne' hc
    · exact arcReal_ne_zero ((vertexHasse f x).valid _ haH).ne_zero hv
  · intro x hx _
    exact (Set.Finite.mem_toFinset _).2
      (localSearchFn_mem_extremePoints hf ((Set.Finite.mem_toFinset _).1 hx))
  · intro x hx hne
    have hx_ext := (Set.Finite.mem_toFinset _).1 hx
    refine List.mem_map.2 ⟨-localSearchArc f x,
      mem_reverseArcList_iff.2 (neg_localSearchArc_mem_reverseArcSet hf hx_ext hne), ?_⟩
    have hrev := step_neg_arc_eq_self hf hx_ext (localSearchArc_mem_hasse hf hx_ext hne)
    have hgx : localSearchFn f x =
        x + arcCapacity f x (localSearchArc f x) • arcReal (localSearchArc f x) :=
      localSearchFn_of_ne hne
    rw [hgx]
    exact hrev.2
  · intro x hx hne
    exact localSearchDepth_localSearchFn_lt hf ((Set.Finite.mem_toFinset _).1 hx) hne
  · intro x hx
    exact localSearchDepth_le_sq hf ((Set.Finite.mem_toFinset _).1 hx)

theorem bisubmodularLocalSearchSystem_verts {n : ℕ} {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) :
    (bisubmodularLocalSearchSystem hf).verts =
      (finite_extremePoints_bisubmodularPolyhedron hf).toFinset := by rfl

theorem bisubmodularLocalSearchSystem_root {n : ℕ} {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) :
    (bisubmodularLocalSearchSystem hf).root = optVertex f := by rfl

theorem bisubmodularLocalSearchSystem_adj {n : ℕ} {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) (x : Fin n → ℝ) :
    (bisubmodularLocalSearchSystem hf).adj x =
      (reverseArcList f x).map (fun a => x + arcCapacity f x a • arcReal a) := by rfl

theorem bisubmodularLocalSearchSystem_parent {n : ℕ} {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) (x : Fin n → ℝ) :
    (bisubmodularLocalSearchSystem hf).parent x = localSearchFn f x := by rfl

theorem bisubmodularLocalSearchSystem_maxDepth {n : ℕ} {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) :
    (bisubmodularLocalSearchSystem hf).maxDepth = n ^ 2 := by rfl

end DepthBound

end Papers.arxiv_2405_01039
