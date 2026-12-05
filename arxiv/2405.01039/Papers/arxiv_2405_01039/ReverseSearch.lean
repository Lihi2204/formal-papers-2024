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

public import Papers.arxiv_2405_01039.BasePolyhedra
public import Papers.arxiv_2405_01039.CapacitySigned

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Search Function, Optimal Root Vertex, and Proposition `th:valif2`

This module formalizes the mathematical core of Section 3 (*A polynomial enumeration algorithm*)
of Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for enumerating
all the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`):

## Main definitions

* `tailPos`, `strictTailPos`, `optVertex` (eqs. `eq:x^*_1`, `eq:x^*_2`):
  The unique lexicographic optimal root vertex `x^*` of `max_{x ∈ P_*(f)} ∑ w(i) x(i)`
  (eq. `eq:max_g`).
* `IsUpwardArc`, `IsDownwardArc`, `upwardCoords`: Classification of Hasse/signed-poset arcs into
  upward (`j ± i`, `i ≤ j`) and reverse/downward (`∓ i - j`, `i ≤ j`) directions.
* `localSearchArc`, `localSearchFn` (eqs. `eq:local_f`, `eq:j^*`, `eq:i^*`):
  The lexical-maximum local search arc `a^* ∈ ℋ(x)` and local search function `g(x)`.
* `reverseArcSet`, `reverseArcKey`, `reverseArcLt`, `allDownwardArcsDesc`, `reverseArcList`
  (eq. `eq:A_R`, `≺_{\hat x}`): The reverse arc set `A_R^{\hat x}` and its canonical signed
  lexicographic ordering (iterated in descending `≺_{\hat x}` order, matching Example 1 / Table 1).

## Main results

* `mem_hasseDiagram_iff_not_decomp`: One-step irreducibility criterion for a transitive bidirected
  graph `G`.
* `no_arcPos_hasse_iff_signedPoset` (Claim 1): No arc `i + j` lies in `ℋ(x)` iff none lies in
  `G(x)`.
* `no_arcPos_hasse_iff_mem_posBasePolyhedron` (Claim 2): No arc `i + j` lies in `ℋ(x)` iff
  `x ∈ B_{(N, ∅)}(f)`.
* `optVertex_mem_extremePoints`, `optVertex_isUniqueMax_linear` (eqs. `eq:max_g`, `eq:x^*_1`,
  `eq:x^*_2`): `x^*` is an extreme point of `P_*(f)` and uniquely maximizes `∑ w(i) x(i)` for
  every strictly increasing positive weight vector `w`.
* `no_upward_hasse_iff_eq_optVertex` (Proposition `th:valif2`): `ℋ(x)` has no upward arc iff
  `x = x^*`.
* `jStar_hasse_eq_signedPoset`: For `x ≠ x^*`, the maximum upward coordinate `j^*` of `ℋ(x)`
  equals the maximum upward coordinate `j^*` of `G(x)`.
* `card_reverseArcSet_le`, `length_reverseArcList_le`: `|A_R^{\hat x}| ≤ n^2`.
* `neg_localSearchArc_mem_reverseArcSet`, `step_neg_arc_eq_self`, `localSearchFn_eq_iff`:
  Exact reversibility of `g` along `A_R^{\hat x}`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

/-! ### One-step Hasse criterion, Claim 1, and Claim 2 -/

section ClaimsAndHasse

variable {N : Type*} [DecidableEq N]

/-- One-step irreducibility criterion for a transitive bidirected graph `G`: an arc `w` belongs
to `G.hasseDiagram` iff `w ∈ G.arcs` and `w` is neither a rule-(ii) sum `u + v` nor a rule-(iii)
midpoint `2 • w = u + v` of arcs in `G`. -/
theorem mem_hasseDiagram_iff_not_decomp {G : BidirectedGraph N} (hT : G.IsTransitive)
    {w : N → ℤ} :
    w ∈ G.hasseDiagram.arcs ↔
      w ∈ G.arcs ∧
      (∀ u ∈ G.arcs, ∀ v ∈ G.arcs,
        ¬ (IsSelfloop u ∧ IsSelfloop v) → OppositelyIncident u v → w ≠ u + v) ∧
      (∀ u ∈ G.arcs, ∀ v ∈ G.arcs, DiffVertexSelfloops u v → 2 • w ≠ u + v) := by
  rw [BidirectedGraph.mem_hasseDiagram_iff, G.transitiveClosure_eq_self hT,
    BidirectedGraph.isReducibleArc_iff]
  push Not
  rfl

variable [Fintype N]

private lemma sum_arcPos (i j : N) : ∑ k : N, arcPos i j k = 2 := by
  have h : ∀ k : N, arcPos i j k = (if k = i then (1 : ℤ) else 0) + (if k = j then 1 else 0) :=
    fun k => by rw [arcPos_apply]
  simp_rw [h, Finset.sum_add_distrib]
  simp

private lemma sum_arcNeg (i j : N) : ∑ k : N, arcNeg i j k = -2 := by
  have h : ∀ k : N, arcNeg i j k = -(if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0) :=
    fun k => by rw [arcNeg_apply]; ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp

private lemma sum_arcDiff {i j : N} (_hij : i ≠ j) : ∑ k : N, arcDiff i j k = 0 := by
  have h : ∀ k : N, arcDiff i j k = (if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0) :=
    fun k => by rw [arcDiff_apply]
  simp_rw [h, Finset.sum_sub_distrib]
  simp

private lemma sum_nonpos_of_transitiveClosureMem {A : Set (N → ℤ)}
    (hA : ∀ v ∈ A, ∑ k : N, v k ≤ 0) {v : N → ℤ} (hv : TransitiveClosureMem A v) :
    ∑ k : N, v k ≤ 0 := by
  induction hv with
  | base h => exact hA _ h
  | add _ _ _ _ _ ihu ihw =>
    simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
  | @half_selfloops u w y _ _ _ h2 _ _ =>
    have hsum : ∑ k : N, (2 : ℕ) • y k = ∑ k : N, (u + w) k := by
      refine Finset.sum_congr rfl fun k _ => congrFun h2 k
    simp only [nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, Pi.add_apply,
      Finset.sum_add_distrib] at hsum
    omega

theorem transitiveClosure_vertexHasse_eq {f : SignedSubset N → ℝ}
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (vertexHasse f x).transitiveClosure = vertexSignedPoset f x := by
  have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  have h1 := (BidirectedGraph.isHasseDiagramOf_iff.1 (isHasseDiagramOf_hasseDiagram hG)).1
  rw [vertexHasse_eq_hasseDiagram, h1,
    (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive]

theorem ideals_vertexHasse_eq_tightFamily {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (vertexHasse f x).ideals = tightFamily f x := by
  rw [← ideals_transitiveClosure, transitiveClosure_vertexHasse_eq hx,
    ideals_vertexSignedPoset_eq_tightFamily hf hx.1]

/-- **Claim 1** (Section 3, proof of Proposition `th:valif2`): For an extreme point `x ∈ P_*(f)`,
there is no positive arc `i + j` in `ℋ(x)` iff there is no positive arc `i + j` in `G(x)`. -/
theorem no_arcPos_hasse_iff_signedPoset {f : SignedSubset N → ℝ}
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (∀ i j : N, arcPos i j ∉ (vertexHasse f x).arcs) ↔
      (∀ i j : N, arcPos i j ∉ (vertexSignedPoset f x).arcs) := by
  have htc_H := transitiveClosure_vertexHasse_eq hx
  constructor
  · intro hno i j hij
    have hH_nonpos : ∀ v ∈ (vertexHasse f x).arcs, ∑ k : N, v k ≤ 0 := by
      intro v hv
      rcases isBidirectedBoundary_iff.1 ((vertexHasse f x).valid v hv) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [sum_arcDiff hab]
      · exact absurd hv (hno a b)
      · rw [sum_arcNeg]; omega
    have hv_tc : TransitiveClosureMem (vertexHasse f x).arcs (arcPos i j) := by
      have : arcPos i j ∈ (vertexHasse f x).transitiveClosure.arcs := htc_H.symm ▸ hij
      exact BidirectedGraph.mem_transitiveClosure_iff.1 this
    have hle := sum_nonpos_of_transitiveClosureMem hH_nonpos hv_tc
    rw [sum_arcPos] at hle; omega
  · intro hno i j hij
    apply hno i j
    rw [← htc_H]
    exact (vertexHasse f x).subset_transitiveClosure hij

/-- **Claim 2** (Section 3, proof of Proposition `th:valif2`): For an extreme point `x ∈ P_*(f)`,
there is no positive arc `i + j` in `ℋ(x)` iff `x ∈ B_{(N, ∅)}(f)`. -/
theorem no_arcPos_hasse_iff_mem_posBasePolyhedron {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (∀ i j : N, arcPos i j ∉ (vertexHasse f x).arcs) ↔
      x ∈ basePolyhedron f (orthantOfFinset (Finset.univ : Finset N)) := by
  rw [no_arcPos_hasse_iff_signedPoset hx]
  have hchar : (orthantOfFinset (Finset.univ : Finset N)).charVec = fun _ => 1 := by
    funext k
    exact SignedSubset.charVec_of_mem_pos (by rw [pos_orthantOfFinset]; exact Finset.mem_univ k)
  have hmem_base :
      x ∈ basePolyhedron f (orthantOfFinset (Finset.univ : Finset N)) ↔
        orthantOfFinset (Finset.univ : Finset N) ∈ tightFamily f x := by
    rw [mem_basePolyhedron_iff, mem_tightFamily_iff]
    exact ⟨fun h => h.2, fun h => ⟨hx.1, h⟩⟩
  rw [hmem_base, ← ideals_vertexSignedPoset_eq_tightFamily hf hx.1, BidirectedGraph.mem_ideals_iff]
  constructor
  · intro hno v hv
    rw [dotInt_eq_sum, hchar]
    simp only [mul_one]
    rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x).valid v hv) with
      ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rw [sum_arcDiff hab]
    · exact absurd hv (hno a b)
    · rw [sum_arcNeg]; omega
  · intro hideal i j hij
    have hle := hideal (arcPos i j) hij
    rw [dotInt_eq_sum, hchar] at hle
    simp only [mul_one, sum_arcPos] at hle
    omega

end ClaimsAndHasse

/-! ### Optimal root vertex `x^*` and Proposition `th:valif2` -/

section OptimalVertexAndLocalSearch

variable {n : ℕ}

/-- Upper tail signed subset `({j | i ≤ j}, ∅)` on `Fin n`. -/
def tailPos (i : Fin n) : SignedSubset (Fin n) where
  pos := Finset.univ.filter (fun j : Fin n => i ≤ j)
  neg := ∅
  disjoint := Finset.disjoint_empty_right _

/-- Strict upper tail signed subset `({j | i < j}, ∅)` on `Fin n`. -/
def strictTailPos (i : Fin n) : SignedSubset (Fin n) where
  pos := Finset.univ.filter (fun j : Fin n => i < j)
  neg := ∅
  disjoint := Finset.disjoint_empty_right _

theorem mem_tailPos_pos {i j : Fin n} : j ∈ (tailPos i).pos ↔ i ≤ j := by
  simp [tailPos]

theorem tailPos_neg (i : Fin n) : (tailPos i).neg = ∅ := by rfl

theorem mem_strictTailPos_pos {i j : Fin n} : j ∈ (strictTailPos i).pos ↔ i < j := by
  simp [strictTailPos]

theorem strictTailPos_neg (i : Fin n) : (strictTailPos i).neg = ∅ := by rfl

theorem tailPos_eq_insertPos (i : Fin n) :
    tailPos i = (strictTailPos i).insertPos i := by
  ext j
  · simp only [SignedSubset.pos_insertPos, mem_tailPos_pos, Finset.mem_insert,
      mem_strictTailPos_pos]
    exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id,
      fun h => h.elim (fun e => e ▸ le_rfl) le_of_lt⟩
  · simp [tailPos, strictTailPos, SignedSubset.neg_insertPos]

/-- The optimal root vertex `x^*` of `max_{x ∈ P_*(f)} ∑ w(i) x(i)` (eqs. `eq:x^*_1` and
`eq:x^*_2`), given by `x^*(i) = f({n, ..., i}, ∅) - f({n, ..., i+1}, ∅)`. -/
def optVertex (f : SignedSubset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  f (tailPos i) - f (strictTailPos i)

theorem optVertex_apply (f : SignedSubset (Fin n) → ℝ) (i : Fin n) :
    optVertex f i = f (tailPos i) - f (strictTailPos i) := by rfl

/-- Eq. `eq:x^*_1`: on `Fin (m + 1)`, `x^*(m) = f({m}, ∅)`. -/
theorem optVertex_last {m : ℕ} {f : SignedSubset (Fin (m + 1)) → ℝ}
    (hf : IsBisubmodularSystem f) :
    optVertex f (Fin.last m) =
      f ⟨{Fin.last m}, ∅, Finset.disjoint_empty_right _⟩ := by
  have htail : tailPos (Fin.last m) = ⟨{Fin.last m}, ∅, Finset.disjoint_empty_right _⟩ := by
    ext j
    · simp only [mem_tailPos_pos, Finset.mem_singleton]
      exact ⟨fun h => le_antisymm (Fin.le_last j) h, fun h => h ▸ le_rfl⟩
    · simp [tailPos_neg]
  have hstrict : strictTailPos (Fin.last m) = ∅ := by
    ext j
    · simp only [mem_strictTailPos_pos, SignedSubset.pos_empty, Finset.notMem_empty, iff_false]
      exact not_lt.2 (Fin.le_last j)
    · simp [strictTailPos_neg, SignedSubset.neg_empty]
  rw [optVertex, htail, hstrict, hf.map_empty, sub_zero]

/-- The reverse positive maximal signed chain `c_k = ({j | n - k ≤ j}, ∅)` on `Fin n` whose
chain vector is `optVertex f`. -/
def optChain (n : ℕ) : Fin (Fintype.card (Fin n) + 1) → SignedSubset (Fin n) := fun k =>
  ⟨Finset.univ.filter (fun j : Fin n => n - k.val ≤ j.val), ∅, Finset.disjoint_empty_right _⟩

theorem isMaximalSignedChain_optChain (n : ℕ) : IsMaximalSignedChain (optChain n) := by
  refine isMaximalSignedChain_iff.2 ⟨?_, ?_⟩
  · ext j
    · simp only [SignedSubset.pos_empty, Finset.notMem_empty, iff_false]
      intro hj_mem
      have h1 := (Finset.mem_filter.1 hj_mem).2
      simp only [Fin.val_zero, Nat.sub_zero] at h1
      have hj := j.isLt
      omega
    · simp [optChain, SignedSubset.neg_empty]
  · intro a b hab
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    refine SignedSubset.lt_iff_le_and_support_ssubset.2 ⟨⟨?_, Finset.Subset.refl _⟩, ?_⟩
    · intro j hj
      simp only [optChain, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have : a.val < b.val := Fin.lt_def.1 hab
      omega
    · refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩
      · intro j hj
        simp only [optChain, SignedSubset.mem_support, Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, or_false, true_and] at hj ⊢
        have : a.val < b.val := Fin.lt_def.1 hab
        omega
      · have hab_val : a.val < b.val := Fin.lt_def.1 hab
        have hb_le : b.val ≤ n := by have := b.isLt; omega
        let j₀ : Fin n := ⟨n - b.val, by omega⟩
        have hj_in : j₀ ∈ (optChain n b).support := by
          simp only [optChain, SignedSubset.mem_support, Finset.mem_filter, Finset.mem_univ,
            Finset.notMem_empty, or_false, true_and, j₀]
          omega
        have hj_not : j₀ ∉ (optChain n a).support := by
          simp only [optChain, SignedSubset.mem_support, Finset.mem_filter, Finset.mem_univ,
            Finset.notMem_empty, or_false, true_and, j₀]
          omega
        exact hj_not (heq ▸ hj_in)

theorem optChain_eq_tailPos (i : Fin n) :
    optChain n ⟨n - i.val, by rw [Fintype.card_fin]; omega⟩ = tailPos i := by
  ext j
  · simp only [optChain, Finset.mem_filter, Finset.mem_univ, true_and, mem_tailPos_pos,
      Fin.le_iff_val_le_val]
    omega
  · simp [optChain, tailPos_neg]

theorem optChain_eq_strictTailPos (i : Fin n) :
    optChain n ⟨n - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ = strictTailPos i := by
  ext j
  · simp only [optChain, Finset.mem_filter, Finset.mem_univ, true_and, mem_strictTailPos_pos,
      Fin.lt_def]
    omega
  · simp [optChain, strictTailPos_neg]

/-- Evaluation identity: for any `x : Fin n → ℝ`, `x i = evalSigned x (tailPos i) -
evalSigned x (strictTailPos i)`. -/
theorem coord_eq_evalSigned_tailPos_sub (x : Fin n → ℝ) (i : Fin n) :
    x i = evalSigned x (tailPos i) - evalSigned x (strictTailPos i) := by
  have hi : i ∉ (strictTailPos i).support := by
    simp [SignedSubset.mem_support, strictTailPos]
  rw [tailPos_eq_insertPos i, evalSigned_insertPos_of_notMem x hi]
  ring

/-- `optVertex f` evaluates to `f (tailPos i)` on every upper tail `tailPos i`. -/
theorem evalSigned_optVertex_tailPos {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) (i : Fin n) :
    evalSigned (optVertex f) (tailPos i) = f (tailPos i) := by
  -- Induction on `n - 1 - i.val` (from `n - 1` downward to `0`).
  suffices ∀ d, ∀ j : Fin n, n - 1 - j.val = d →
      evalSigned (optVertex f) (tailPos j) = f (tailPos j) from
    this (n - 1 - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have hstrict : strictTailPos j = ∅ := by
      ext r
      · simp only [mem_strictTailPos_pos, SignedSubset.pos_empty, Finset.notMem_empty, iff_false,
          Fin.lt_def]
        omega
      · simp [strictTailPos_neg, SignedSubset.neg_empty]
    have hcoord := coord_eq_evalSigned_tailPos_sub (optVertex f) j
    rw [hstrict, evalSigned_empty, sub_zero] at hcoord
    rw [← hcoord, optVertex, hstrict, hf.map_empty, sub_zero]
  | succ d ih =>
    intro j hj
    have hj_lt : j.val + 1 < n := by omega
    let j' : Fin n := ⟨j.val + 1, hj_lt⟩
    have hstrict : strictTailPos j = tailPos j' := by
      ext r
      · simp only [mem_strictTailPos_pos, mem_tailPos_pos, Fin.lt_def, Fin.le_iff_val_le_val, j']
        omega
      · simp [strictTailPos_neg, tailPos_neg]
    have ihj := ih j' (by simp [j']; omega)
    have hcoord := coord_eq_evalSigned_tailPos_sub (optVertex f) j
    rw [hstrict, ihj] at hcoord
    rw [optVertex, hstrict] at hcoord
    linarith

/-- `optVertex f` matches the maximal signed chain `optChain n`. -/
theorem matchesChain_optVertex {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) :
    MatchesChain f (optVertex f) (optChain n) := by
  rw [matchesChain_iff_forall_evalSigned_eq hf.map_empty (isMaximalSignedChain_optChain n)]
  intro k
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    rw [hk, (isMaximalSignedChain_iff.1 (isMaximalSignedChain_optChain n)).1,
      evalSigned_empty, hf.map_empty]
  · have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hk_le : k.val ≤ n := by have := k.isLt; omega
    let i : Fin n := ⟨n - k.val, by omega⟩
    have hk_eq : k = ⟨n - i.val, by rw [hcard]; omega⟩ := by
      ext; simp [i]; omega
    rw [hk_eq, optChain_eq_tailPos i]
    exact evalSigned_optVertex_tailPos hf i

/-- `optVertex f` is an extreme point of `P_*(f)` (Section 3, eqs. `eq:x^*_1` and `eq:x^*_2`). -/
theorem optVertex_mem_extremePoints {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) :
    optVertex f ∈ extremePoints ℝ (bisubmodularPolyhedron f) := by
  rw [mem_extremePoints_bisubmodularPolyhedron_iff hf]
  exact ⟨optChain n, isMaximalSignedChain_optChain n, matchesChain_optVertex hf⟩

/-- Every upper tail `tailPos k` is tight at `optVertex f`. -/
theorem tailPos_mem_tightFamily_optVertex {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) (k : Fin n) :
    tailPos k ∈ tightFamily f (optVertex f) :=
  mem_tightFamily_iff.2 (evalSigned_optVertex_tailPos hf k)

/-- **Eq. `eq:max_g`**: For every strictly increasing positive weight vector `w : Fin n → ℝ`,
`optVertex f` is the unique maximizer of `∑ i, w i * x i` over `P_*(f)`. -/
theorem optVertex_isUniqueMax_linear {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) {w : Fin n → ℝ}
    (hw_pos : ∀ i : Fin n, 0 < w i) (hw_mono : StrictMono w)
    {x : Fin n → ℝ} (hx : x ∈ bisubmodularPolyhedron f) :
    ∑ i : Fin n, w i * x i ≤ ∑ i : Fin n, w i * optVertex f i ∧
      (∑ i : Fin n, w i * x i = ∑ i : Fin n, w i * optVertex f i ↔ x = optVertex f) := by
  cases n with
  | zero =>
    constructor
    · simp
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, true_iff]
      funext i; exact Fin.elim0 i
  | succ m =>
    have habel : ∀ y : Fin (m + 1) → ℝ,
        ∑ i : Fin (m + 1), w i * y i =
          w 0 * evalSigned y (tailPos 0) +
            ∑ k : Fin m, (w k.succ - w k.castSucc) * evalSigned y (tailPos k.succ) := by
      intro y
      have hstrict : ∀ k : Fin m, strictTailPos k.castSucc = tailPos k.succ := by
        intro k; ext j
        · simp only [mem_strictTailPos_pos, mem_tailPos_pos, Fin.lt_def,
            Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
          omega
        · simp [strictTailPos_neg, tailPos_neg]
      have hlast_s : strictTailPos (Fin.last m) = ∅ := by
        ext j
        · simp [mem_strictTailPos_pos, not_lt.2 (Fin.le_last j)]
        · simp [strictTailPos_neg, SignedSubset.neg_empty]
      have hsum_cast :
          ∑ i : Fin (m + 1), w i * y i =
            ∑ i : Fin (m + 1), w i * evalSigned y (tailPos i) -
              ∑ i : Fin (m + 1), w i * evalSigned y (strictTailPos i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [coord_eq_evalSigned_tailPos_sub y i]; ring
      rw [hsum_cast, Fin.sum_univ_succ (f := fun i => w i * evalSigned y (tailPos i)),
        Fin.sum_univ_castSucc (f := fun i => w i * evalSigned y (strictTailPos i))]
      have hlast0 : evalSigned y (strictTailPos (Fin.last m)) = 0 := by
        rw [hlast_s]; exact evalSigned_empty y
      rw [hlast0, mul_zero, add_zero]
      have hsub_eq :
          ∑ k : Fin m, w k.succ * evalSigned y (tailPos k.succ) -
            ∑ k : Fin m, w k.castSucc * evalSigned y (strictTailPos k.castSucc) =
            ∑ k : Fin m, (w k.succ - w k.castSucc) * evalSigned y (tailPos k.succ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hstrict k]; ring
      linarith
    have hle_tail : ∀ i : Fin (m + 1),
        evalSigned x (tailPos i) ≤ evalSigned (optVertex f) (tailPos i) := by
      intro i
      rw [mem_tightFamily_iff.1 (tailPos_mem_tightFamily_optVertex hf i)]
      exact mem_bisubmodularPolyhedron_iff.1 hx (tailPos i)
    have hdiff_pos : ∀ k : Fin m, 0 < w k.succ - w k.castSucc := fun k =>
      sub_pos.2 (hw_mono (Fin.castSucc_lt_succ (i := k)))
    have hterm0_le : w 0 * evalSigned x (tailPos 0) ≤
        w 0 * evalSigned (optVertex f) (tailPos 0) :=
      mul_le_mul_of_nonneg_left (hle_tail 0) (hw_pos 0).le
    have hsum_le :
        ∑ k : Fin m, (w k.succ - w k.castSucc) * evalSigned x (tailPos k.succ) ≤
          ∑ k : Fin m, (w k.succ - w k.castSucc) * evalSigned (optVertex f) (tailPos k.succ) :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hle_tail k.succ) (hdiff_pos k).le
    rw [habel x, habel (optVertex f)]
    refine ⟨by linarith, ⟨fun heq => ?_, fun h => by rw [h]⟩⟩
    have h0_eq : w 0 * evalSigned x (tailPos 0) =
        w 0 * evalSigned (optVertex f) (tailPos 0) := by linarith
    have hs_eq :
        ∑ k : Fin m, (w k.succ - w k.castSucc) * evalSigned x (tailPos k.succ) =
          ∑ k : Fin m, (w k.succ - w k.castSucc) * evalSigned (optVertex f) (tailPos k.succ) := by
      linarith
    have heval_eq : ∀ i : Fin (m + 1),
        evalSigned x (tailPos i) = evalSigned (optVertex f) (tailPos i) := by
      intro i
      refine Fin.cases ?_ ?_ i
      · exact mul_left_cancel₀ (hw_pos 0).ne' h0_eq
      · intro k
        have hterm_eq :
            (w k.succ - w k.castSucc) * evalSigned x (tailPos k.succ) =
              (w k.succ - w k.castSucc) * evalSigned (optVertex f) (tailPos k.succ) := by
          by_contra hne
          have hlt :
              (w k.succ - w k.castSucc) * evalSigned x (tailPos k.succ) <
                (w k.succ - w k.castSucc) * evalSigned (optVertex f) (tailPos k.succ) :=
            lt_of_le_of_ne (mul_le_mul_of_nonneg_left (hle_tail k.succ) (hdiff_pos k).le) hne
          have hsum_lt := Finset.sum_lt_sum
            (f := fun r : Fin m => (w r.succ - w r.castSucc) * evalSigned x (tailPos r.succ))
            (g := fun r : Fin m =>
              (w r.succ - w r.castSucc) * evalSigned (optVertex f) (tailPos r.succ))
            (fun r _ => mul_le_mul_of_nonneg_left (hle_tail r.succ) (hdiff_pos r).le)
            ⟨k, Finset.mem_univ k, hlt⟩
          linarith
        exact mul_left_cancel₀ (hdiff_pos k).ne' hterm_eq
    funext i
    rw [coord_eq_evalSigned_tailPos_sub x i, coord_eq_evalSigned_tailPos_sub (optVertex f) i,
      heval_eq i]
    have hstrict_eq : evalSigned x (strictTailPos i) =
        evalSigned (optVertex f) (strictTailPos i) := by
      by_cases hil : i.val + 1 < m + 1
      · set j : Fin (m + 1) := ⟨i.val + 1, hil⟩
        have hs : strictTailPos i = tailPos j := by
          ext r
          · simp only [mem_strictTailPos_pos, mem_tailPos_pos, Fin.lt_def,
              Fin.le_iff_val_le_val, j]
            omega
          · simp [strictTailPos_neg, tailPos_neg]
        rw [hs, heval_eq j]
      · have hs : strictTailPos i = ∅ := by
          ext r
          · simp only [mem_strictTailPos_pos, SignedSubset.pos_empty, Finset.notMem_empty,
              iff_false, Fin.lt_def]
            omega
          · simp [strictTailPos_neg, SignedSubset.neg_empty]
        rw [hs, evalSigned_empty, evalSigned_empty]
    rw [hstrict_eq]

/-- An arc `v : Fin n → ℤ` is an *upward arc* (Section 3, eq. `eq:j^*` / Proposition `th:valif2`)
if `v = e_i + e_j` (`i ≤ j`, including selfloop `2 e_j`) or `v = e_j - e_i` (`i < j`). -/
def IsUpwardArc (v : Fin n → ℤ) : Prop :=
  (∃ i j : Fin n, i ≤ j ∧ v = arcPos i j) ∨ (∃ i j : Fin n, i < j ∧ v = arcDiff j i)

/-- An arc `v : Fin n → ℤ` is a *reverse/downward arc* (Section 3, eq. `eq:A_R`) if
`v = -e_i - e_j` (`i ≤ j`, including selfloop `-2 e_j`) or `v = e_i - e_j` (`i < j`). -/
def IsDownwardArc (v : Fin n → ℤ) : Prop :=
  (∃ i j : Fin n, i ≤ j ∧ v = arcNeg i j) ∨ (∃ i j : Fin n, i < j ∧ v = arcDiff i j)

theorem isDownwardArc_neg_iff {v : Fin n → ℤ} :
    IsDownwardArc (-v) ↔ IsUpwardArc v := by
  constructor
  · rintro (⟨i, j, hij, h⟩ | ⟨i, j, hij, h⟩)
    · left; refine ⟨i, j, hij, ?_⟩
      have h' := congrArg Neg.neg h; simpa [neg_arcNeg] using h'
    · right; refine ⟨i, j, hij, ?_⟩
      have h' := congrArg Neg.neg h; simpa [neg_arcDiff] using h'
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact Or.inl ⟨i, j, hij, neg_arcPos i j⟩
    · exact Or.inr ⟨i, j, hij, neg_arcDiff j i⟩

theorem isUpwardArc_neg_iff {v : Fin n → ℤ} :
    IsUpwardArc (-v) ↔ IsDownwardArc v := by
  rw [← isDownwardArc_neg_iff, neg_neg]

theorem isUpwardArc_or_isDownwardArc {v : Fin n → ℤ} (hv : IsBidirectedBoundary v) :
    IsUpwardArc v ∨ IsDownwardArc v := by
  rcases isBidirectedBoundary_iff.1 hv with ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Or.inr (Or.inr ⟨a, b, hlt, rfl⟩)
    · exact Or.inl (Or.inr ⟨b, a, hgt, rfl⟩)
  · rcases le_total a b with hle | hle
    · exact Or.inl (Or.inl ⟨a, b, hle, rfl⟩)
    · exact Or.inl (Or.inl ⟨b, a, hle, arcPos_comm a b⟩)
  · rcases le_total a b with hle | hle
    · exact Or.inr (Or.inl ⟨a, b, hle, rfl⟩)
    · exact Or.inr (Or.inl ⟨b, a, hle, arcNeg_comm a b⟩)

private lemma dotInt_tailPos_nonpos_of_not_upward {v : Fin n → ℤ}
    (hv : IsBidirectedBoundary v) (hnot : ¬ IsUpwardArc v) (k : Fin n) :
    dotInt v (tailPos k).charVec ≤ 0 := by
  rcases isBidirectedBoundary_iff.1 hv with ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [dotInt_arcDiff]
      by_cases ha : a ∈ (tailPos k).pos
      · have hb : b ∈ (tailPos k).pos := mem_tailPos_pos.2 (le_trans (mem_tailPos_pos.1 ha) hlt.le)
        rw [SignedSubset.charVec_of_mem_pos ha, SignedSubset.charVec_of_mem_pos hb]; omega
      · have ha0 : (tailPos k).charVec a = 0 :=
          SignedSubset.charVec_eq_zero_iff.2 ⟨ha, by simp [tailPos_neg]⟩
        rcases SignedSubset.charVec_range (tailPos k) b with hb | hb | hb
        · omega
        · exfalso; exact Finset.notMem_empty b (SignedSubset.charVec_eq_neg_one_iff.1 hb)
        · omega
    · exact absurd (Or.inr ⟨b, a, hgt, rfl⟩) hnot
  · rcases le_total a b with hle | hle
    · exact absurd (Or.inl ⟨a, b, hle, rfl⟩) hnot
    · exact absurd (Or.inl ⟨b, a, hle, arcPos_comm a b⟩) hnot
  · rw [dotInt_arcNeg]
    have hnonneg : ∀ r : Fin n, 0 ≤ (tailPos k).charVec r := fun r => by
      rcases SignedSubset.charVec_range (tailPos k) r with h | h | h
      · omega
      · exfalso; exact Finset.notMem_empty r (SignedSubset.charVec_eq_neg_one_iff.1 h)
      · omega
    have := hnonneg a; have := hnonneg b; omega

/-- **Proposition `th:valif2`** (Section 3): For an extreme point `x ∈ P_*(f)`, there is no upward
arc `i + j` (`i ≤ j`) or `j - i` (`i < j`) in `ℋ(x)` iff `x = x^*`. -/
theorem no_upward_hasse_iff_eq_optVertex {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (∀ v ∈ (vertexHasse f x).arcs, ¬ IsUpwardArc v) ↔ x = optVertex f := by
  have hideals := ideals_vertexHasse_eq_tightFamily hf hx
  constructor
  · intro hno
    have htail : ∀ k : Fin n, tailPos k ∈ tightFamily f x := by
      intro k
      rw [← hideals, BidirectedGraph.mem_ideals_iff]
      intro v hv
      exact dotInt_tailPos_nonpos_of_not_upward ((vertexHasse f x).valid v hv) (hno v hv) k
    funext i
    rw [coord_eq_evalSigned_tailPos_sub x i, optVertex, mem_tightFamily_iff.1 (htail i)]
    by_cases hil : i.val + 1 < n
    · set j : Fin n := ⟨i.val + 1, hil⟩
      have hs : strictTailPos i = tailPos j := by
        ext r
        · simp only [mem_strictTailPos_pos, mem_tailPos_pos, Fin.lt_def,
            Fin.le_iff_val_le_val, j]
          omega
        · simp [strictTailPos_neg, tailPos_neg]
      rw [hs, mem_tightFamily_iff.1 (htail j)]
    · have hs : strictTailPos i = ∅ := by
        ext r
        · simp only [mem_strictTailPos_pos, SignedSubset.pos_empty, Finset.notMem_empty,
            iff_false, Fin.lt_def]
          omega
        · simp [strictTailPos_neg, SignedSubset.neg_empty]
      rw [hs, evalSigned_empty, hf.map_empty]
  · rintro rfl v hv hup
    have htail_id : ∀ k : Fin n, tailPos k ∈ (vertexHasse f (optVertex f)).ideals := by
      intro k; rw [hideals]; exact tailPos_mem_tightFamily_optVertex hf k
    rcases hup with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · have hle := (BidirectedGraph.mem_ideals_iff.1 (htail_id j)) _ hv
      rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos (mem_tailPos_pos.2 le_rfl)] at hle
      rcases SignedSubset.charVec_range (tailPos j) i with h | h | h
      · omega
      · exact Finset.notMem_empty i (SignedSubset.charVec_eq_neg_one_iff.1 h)
      · omega
    · have hle := (BidirectedGraph.mem_ideals_iff.1 (htail_id j)) _ hv
      have hi0 : (tailPos j).charVec i = 0 :=
        SignedSubset.charVec_eq_zero_iff.2
          ⟨by simp [mem_tailPos_pos, not_le.2 hij], by simp [tailPos_neg]⟩
      rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos (mem_tailPos_pos.2 le_rfl), hi0] at hle
      omega

/-- The set of coordinates `j : Fin n` admitting an upward arc `j ± i` (`i ≤ j`) in `G`. -/
noncomputable def upwardCoords (G : BidirectedGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j =>
    (∃ i : Fin n, i ≤ j ∧ arcPos i j ∈ G.arcs) ∨ (∃ i : Fin n, i < j ∧ arcDiff j i ∈ G.arcs)

theorem mem_upwardCoords_iff {G : BidirectedGraph (Fin n)} {j : Fin n} :
    j ∈ upwardCoords G ↔
      (∃ i : Fin n, i ≤ j ∧ arcPos i j ∈ G.arcs) ∨
        (∃ i : Fin n, i < j ∧ arcDiff j i ∈ G.arcs) := by
  classical simp [upwardCoords]

theorem upwardCoords_nonempty_iff_exists_upward {G : BidirectedGraph (Fin n)} :
    (upwardCoords G).Nonempty ↔ ∃ v ∈ G.arcs, IsUpwardArc v := by
  constructor
  · rintro ⟨j, hj⟩
    rcases mem_upwardCoords_iff.1 hj with ⟨i, hij, hmem⟩ | ⟨i, hij, hmem⟩
    · exact ⟨arcPos i j, hmem, Or.inl ⟨i, j, hij, rfl⟩⟩
    · exact ⟨arcDiff j i, hmem, Or.inr ⟨i, j, hij, rfl⟩⟩
  · rintro ⟨v, hv, (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)⟩
    · exact ⟨j, mem_upwardCoords_iff.2 (Or.inl ⟨i, hij, hv⟩)⟩
    · exact ⟨j, mem_upwardCoords_iff.2 (Or.inr ⟨i, hij, hv⟩)⟩

theorem upwardCoords_hasse_nonempty_iff {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (upwardCoords (vertexHasse f x)).Nonempty ↔ x ≠ optVertex f := by
  rw [upwardCoords_nonempty_iff_exists_upward, ← not_iff_not, not_not,
    ← no_upward_hasse_iff_eq_optVertex hf hx]
  push Not
  rfl

/-- For any `x ≠ x^*`, the maximum upward coordinate `j^*` of `ℋ(x)` equals the maximum upward
coordinate `j^*` of `G(x)`. This allows computing `g(x)` from `G(x)` in `O(n^2)` operations
without constructing the entire Hasse diagram `ℋ(x)`. -/
theorem jStar_hasse_eq_signedPoset {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hH : (upwardCoords (vertexHasse f x)).Nonempty)
    (hG : (upwardCoords (vertexSignedPoset f x)).Nonempty) :
    (upwardCoords (vertexHasse f x)).max' hH =
      (upwardCoords (vertexSignedPoset f x)).max' hG := by
  have hSP : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  have hsub_arcs : (vertexHasse f x).arcs ⊆ (vertexSignedPoset f x).arcs := by
    rw [vertexHasse_eq_hasseDiagram]
    intro v hv
    have h1 := (BidirectedGraph.mem_hasseDiagram_iff.1 hv).1
    rwa [(vertexSignedPoset f x).transitiveClosure_eq_self hSP.isTransitive] at h1
  have hsub_coords : upwardCoords (vertexHasse f x) ⊆ upwardCoords (vertexSignedPoset f x) := by
    intro j hj
    rw [mem_upwardCoords_iff] at hj ⊢
    rcases hj with ⟨i, hij, hm⟩ | ⟨i, hij, hm⟩
    · exact Or.inl ⟨i, hij, hsub_arcs hm⟩
    · exact Or.inr ⟨i, hij, hsub_arcs hm⟩
  set jH := (upwardCoords (vertexHasse f x)).max' hH
  set jG := (upwardCoords (vertexSignedPoset f x)).max' hG
  have hle : jH ≤ jG :=
    Finset.max'_le _ _ _ fun j hj => Finset.le_max' _ j (hsub_coords hj)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have htail_id : tailPos jG ∈ (vertexHasse f x).ideals := by
    rw [BidirectedGraph.mem_ideals_iff]
    intro v hv
    rcases isBidirectedBoundary_iff.1 ((vertexHasse f x).valid v hv) with
      ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
      · rw [dotInt_arcDiff]
        by_cases ha : a ∈ (tailPos jG).pos
        · have hb : b ∈ (tailPos jG).pos :=
            mem_tailPos_pos.2 (le_trans (mem_tailPos_pos.1 ha) hlt_ab.le)
          rw [SignedSubset.charVec_of_mem_pos ha, SignedSubset.charVec_of_mem_pos hb]; omega
        · have ha0 : (tailPos jG).charVec a = 0 :=
            SignedSubset.charVec_eq_zero_iff.2 ⟨ha, by simp [tailPos_neg]⟩
          rcases SignedSubset.charVec_range (tailPos jG) b with hb | hb | hb
          · omega
          · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 hb) (by simp [tailPos_neg])
          · omega
      · have ha_le : a ≤ jH :=
          Finset.le_max' _ a (mem_upwardCoords_iff.2 (Or.inr ⟨b, hgt_ab, hv⟩))
        have ha0 : (tailPos jG).charVec a = 0 :=
          SignedSubset.charVec_eq_zero_iff.2
            ⟨by simp [mem_tailPos_pos, not_le.2 (lt_of_le_of_lt ha_le hlt)],
             by simp [tailPos_neg]⟩
        rw [dotInt_arcDiff, ha0]
        rcases SignedSubset.charVec_range (tailPos jG) b with hb | hb | hb
        · omega
        · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 hb) (by simp [tailPos_neg])
        · omega
    · rcases le_total a b with hle_ab | hle_ab
      · have hb_le : b ≤ jH :=
          Finset.le_max' _ b (mem_upwardCoords_iff.2 (Or.inl ⟨a, hle_ab, hv⟩))
        have ha0 : (tailPos jG).charVec a = 0 :=
          SignedSubset.charVec_eq_zero_iff.2
            ⟨by simp [mem_tailPos_pos, not_le.2 (lt_of_le_of_lt (le_trans hle_ab hb_le) hlt)],
             by simp [tailPos_neg]⟩
        have hb0 : (tailPos jG).charVec b = 0 :=
          SignedSubset.charVec_eq_zero_iff.2
            ⟨by simp [mem_tailPos_pos, not_le.2 (lt_of_le_of_lt hb_le hlt)],
             by simp [tailPos_neg]⟩
        rw [dotInt_arcPos, ha0, hb0]; omega
      · have ha_le : a ≤ jH :=
          Finset.le_max' _ a (mem_upwardCoords_iff.2
            (Or.inl ⟨b, hle_ab, arcPos_comm a b ▸ hv⟩))
        have ha0 : (tailPos jG).charVec a = 0 :=
          SignedSubset.charVec_eq_zero_iff.2
            ⟨by simp [mem_tailPos_pos, not_le.2 (lt_of_le_of_lt ha_le hlt)],
             by simp [tailPos_neg]⟩
        have hb0 : (tailPos jG).charVec b = 0 :=
          SignedSubset.charVec_eq_zero_iff.2
            ⟨by simp [mem_tailPos_pos, not_le.2 (lt_of_le_of_lt (le_trans hle_ab ha_le) hlt)],
             by simp [tailPos_neg]⟩
        rw [dotInt_arcPos, ha0, hb0]; omega
    · rw [dotInt_arcNeg]
      have hnonneg : ∀ r : Fin n, 0 ≤ (tailPos jG).charVec r := fun r => by
        rcases SignedSubset.charVec_range (tailPos jG) r with h | h | h
        · omega
        · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h) (by simp [tailPos_neg])
        · omega
      have := hnonneg a; have := hnonneg b; omega
  have htail_G : tailPos jG ∈ (vertexSignedPoset f x).ideals := by
    rw [ideals_vertexSignedPoset_eq_tightFamily hf hx.1, ← ideals_vertexHasse_eq_tightFamily hf hx]
    exact htail_id
  have hjG_mem : jG ∈ upwardCoords (vertexSignedPoset f x) := Finset.max'_mem _ hG
  rcases mem_upwardCoords_iff.1 hjG_mem with ⟨i, hij, harc⟩ | ⟨i, hij, harc⟩
  · have hdot := (BidirectedGraph.mem_ideals_iff.1 htail_G) _ harc
    rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos (mem_tailPos_pos.2 le_rfl)] at hdot
    rcases SignedSubset.charVec_range (tailPos jG) i with hi | hi | hi
    · omega
    · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 hi) (by simp [tailPos_neg])
    · omega
  · have hdot := (BidirectedGraph.mem_ideals_iff.1 htail_G) _ harc
    have hi0 : (tailPos jG).charVec i = 0 :=
      SignedSubset.charVec_eq_zero_iff.2
        ⟨by simp [mem_tailPos_pos, not_le.2 hij], by simp [tailPos_neg]⟩
    rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos (mem_tailPos_pos.2 le_rfl), hi0] at hdot
    omega

/-- The local search arc `a^* ∈ ℋ(x)` selected by eqs. `eq:j^*` and `eq:i^*` (returns `0` when
`ℋ(x)` has no upward arc, i.e., when `x = x^*`). -/
noncomputable def localSearchArc (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) : Fin n → ℤ := by
  classical
  exact if h : (upwardCoords (vertexHasse f x)).Nonempty then
    let jStar := (upwardCoords (vertexHasse f x)).max' h
    let posI := Finset.univ.filter (fun i : Fin n =>
      i ≤ jStar ∧ arcPos i jStar ∈ (vertexHasse f x).arcs)
    if hp : posI.Nonempty then
      arcPos (posI.max' hp) jStar
    else
      let diffI := Finset.univ.filter (fun i : Fin n =>
        i < jStar ∧ arcDiff jStar i ∈ (vertexHasse f x).arcs)
      if hd : diffI.Nonempty then
        arcDiff jStar (diffI.max' hd)
      else 0
  else 0

/-- The local search function `g : V → V` of Section 3 (eq. `eq:local_f`), fixing `x^*`. -/
noncomputable def localSearchFn (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if x = optVertex f then x
  else x + arcCapacity f x (localSearchArc f x) • arcReal (localSearchArc f x)

theorem localSearchFn_optVertex (f : SignedSubset (Fin n) → ℝ) :
    localSearchFn f (optVertex f) = optVertex f := by
  classical simp [localSearchFn]

theorem localSearchFn_of_ne {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    (hne : x ≠ optVertex f) :
    localSearchFn f x =
      x + arcCapacity f x (localSearchArc f x) • arcReal (localSearchArc f x) := by
  classical simp [localSearchFn, hne]

theorem localSearchArc_eq_arcPos_of_max {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {j i : Fin n} (hj_mem : j ∈ upwardCoords (vertexHasse f x))
    (hj_max : ∀ k ∈ upwardCoords (vertexHasse f x), k ≤ j)
    (hi_le : i ≤ j) (hi_mem : arcPos i j ∈ (vertexHasse f x).arcs)
    (hi_max : ∀ k : Fin n, k ≤ j → arcPos k j ∈ (vertexHasse f x).arcs → k ≤ i) :
    localSearchArc f x = arcPos i j := by
  classical
  have hne : (upwardCoords (vertexHasse f x)).Nonempty := ⟨j, hj_mem⟩
  have hjeq : (upwardCoords (vertexHasse f x)).max' hne = j :=
    le_antisymm (Finset.max'_le _ _ _ hj_max) (Finset.le_max' _ _ hj_mem)
  unfold localSearchArc
  simp only [hne, ↓reduceDIte, hjeq]
  split_ifs with hp
  · congr 1
    exact le_antisymm
      (Finset.max'_le _ _ _ fun k hk => let h := (Finset.mem_filter.1 hk).2; hi_max k h.1 h.2)
      (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_le, hi_mem⟩))
  · exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_le, hi_mem⟩⟩ hp
  · exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_le, hi_mem⟩⟩ hp

theorem localSearchArc_eq_arcDiff_of_max {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {j i : Fin n} (hj_mem : j ∈ upwardCoords (vertexHasse f x))
    (hj_max : ∀ k ∈ upwardCoords (vertexHasse f x), k ≤ j)
    (hno_pos : ∀ k : Fin n, k ≤ j → arcPos k j ∉ (vertexHasse f x).arcs)
    (hi_lt : i < j) (hi_mem : arcDiff j i ∈ (vertexHasse f x).arcs)
    (hi_max : ∀ k : Fin n, k < j → arcDiff j k ∈ (vertexHasse f x).arcs → k ≤ i) :
    localSearchArc f x = arcDiff j i := by
  classical
  have hne : (upwardCoords (vertexHasse f x)).Nonempty := ⟨j, hj_mem⟩
  have hjeq : (upwardCoords (vertexHasse f x)).max' hne = j :=
    le_antisymm (Finset.max'_le _ _ _ hj_max) (Finset.le_max' _ _ hj_mem)
  unfold localSearchArc
  simp only [hne, ↓reduceDIte, hjeq]
  split_ifs with hp hd
  · rcases hp with ⟨k, hk⟩
    have h := (Finset.mem_filter.1 hk).2
    exact absurd h.2 (hno_pos k h.1)
  · congr 1
    exact le_antisymm
      (Finset.max'_le _ _ _ fun k hk => let h := (Finset.mem_filter.1 hk).2; hi_max k h.1 h.2)
      (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_lt, hi_mem⟩))
  · exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_lt, hi_mem⟩⟩ hd

/-- Characterization of `localSearchArc f x` for `x ≠ x^*`: it lies in `ℋ(x)`, is an upward arc
at `j^* = max' (upwardCoords (ℋ(x)))`, and matches eqs. `eq:j^*` and `eq:i^*`. -/
theorem localSearchArc_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hne : x ≠ optVertex f) :
    let hne_c : (upwardCoords (vertexHasse f x)).Nonempty :=
      (upwardCoords_hasse_nonempty_iff hf hx).2 hne
    let jStar := (upwardCoords (vertexHasse f x)).max' hne_c
    localSearchArc f x ∈ (vertexHasse f x).arcs ∧
    IsUpwardArc (localSearchArc f x) ∧
    ((∃ i : Fin n, i ≤ jStar ∧ localSearchArc f x = arcPos i jStar) ∨
      ((∀ i : Fin n, i ≤ jStar → arcPos i jStar ∉ (vertexHasse f x).arcs) ∧
        ∃ i : Fin n, i < jStar ∧ localSearchArc f x = arcDiff jStar i)) := by
  classical
  intro hne_c jStar
  have hj_mem : jStar ∈ upwardCoords (vertexHasse f x) := Finset.max'_mem _ hne_c
  unfold localSearchArc
  simp only [hne_c, ↓reduceDIte]
  set posI := Finset.univ.filter (fun i : Fin n =>
    i ≤ jStar ∧ arcPos i jStar ∈ (vertexHasse f x).arcs)
  by_cases hp : posI.Nonempty
  · simp only [hp, ↓reduceDIte]
    have hmem := Finset.mem_filter.1 (Finset.max'_mem posI hp)
    exact ⟨hmem.2.2, Or.inl ⟨posI.max' hp, jStar, hmem.2.1, rfl⟩,
      Or.inl ⟨posI.max' hp, hmem.2.1, rfl⟩⟩
  · simp only [hp, ↓reduceDIte]
    have hno_pos : ∀ i : Fin n, i ≤ jStar → arcPos i jStar ∉ (vertexHasse f x).arcs := by
      intro i hij hm
      exact hp ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hij, hm⟩⟩
    set diffI := Finset.univ.filter (fun i : Fin n =>
      i < jStar ∧ arcDiff jStar i ∈ (vertexHasse f x).arcs)
    have hd : diffI.Nonempty := by
      rcases mem_upwardCoords_iff.1 hj_mem with ⟨i, hij, hm⟩ | ⟨i, hij, hm⟩
      · exact absurd hm (hno_pos i hij)
      · exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hij, hm⟩⟩
    simp only [hd, ↓reduceDIte]
    have hmem := Finset.mem_filter.1 (Finset.max'_mem diffI hd)
    exact ⟨hmem.2.2, Or.inr ⟨diffI.max' hd, jStar, hmem.2.1, rfl⟩,
      Or.inr ⟨hno_pos, diffI.max' hd, hmem.2.1, rfl⟩⟩

theorem localSearchArc_mem_hasse {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hne : x ≠ optVertex f) :
    localSearchArc f x ∈ (vertexHasse f x).arcs :=
  (localSearchArc_spec hf hx hne).1

theorem localSearchFn_mem_extremePoints {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    localSearchFn f x ∈ extremePoints ℝ (bisubmodularPolyhedron f) := by
  classical
  unfold localSearchFn
  split_ifs with h
  · exact hx
  · exact (step_along_vertexHasse hf hx (localSearchArc_mem_hasse hf hx h)).2.1

theorem adjacentVertices_localSearchFn {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hne : x ≠ optVertex f) :
    AdjacentVertices f x (localSearchFn f x) := by
  classical
  unfold localSearchFn
  simp only [hne, ↓reduceIte]
  exact (step_along_vertexHasse hf hx (localSearchArc_mem_hasse hf hx hne)).2.2.1

/-! ### Reverse arc set `A_R^{\hat x}` and signed lexicographic order `≺_{\hat x}` -/

/-- The reverse arc set `A_R^{\hat x} = {a ∈ ℋ(\hat x) | ∂a = ∓ i - j for i ≤ j}`
(Section 3, eq. `eq:A_R`). -/
noncomputable def reverseArcSet (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    Finset (Fin n → ℤ) := by
  classical
  exact (vertexHasse f x).arcFinset.filter IsDownwardArc

theorem mem_reverseArcSet_iff {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ} {a : Fin n → ℤ} :
    a ∈ reverseArcSet f x ↔ a ∈ (vertexHasse f x).arcs ∧ IsDownwardArc a := by
  classical
  simp [reverseArcSet, BidirectedGraph.mem_arcFinset_iff]

/-- The reverse arc set `A_R^{\hat x}` has cardinality at most `n^2`. -/
theorem card_reverseArcSet_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    (reverseArcSet f x).card ≤ n ^ 2 := by
  classical
  let φ : Fin n × Fin n → (Fin n → ℤ) := fun p =>
    if p.1 ≤ p.2 then arcNeg p.1 p.2 else arcDiff p.2 p.1
  have hsub : reverseArcSet f x ⊆ Finset.univ.image φ := by
    intro a ha
    rcases (mem_reverseArcSet_iff.1 ha).2 with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, by simp [φ, hij]⟩
    · exact Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, by simp [φ, not_le.2 hij]⟩
  calc (reverseArcSet f x).card
      ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
    _ = n ^ 2 := by simp [sq]

/-- Sort key `(j, i, isNeg)` encoding the signed lexicographic order `≺_{\hat x}` of Section 3:
for `i - j` (`i < j`) the key is `(j, i, false)`; for `-i - j` (`i ≤ j`) the key is
`(j, i, true)`, so `j < j'` dominates, then `i < i'`, then `i - j ≺ -i - j`. -/
noncomputable def reverseArcKey (a : Fin n → ℤ) : ℕ × ℕ × Bool := by
  classical
  exact if h : ∃ i j : Fin n, i ≤ j ∧ a = arcNeg i j then
    let i := h.choose
    let j := h.choose_spec.choose
    (j.val, i.val, true)
  else if h' : ∃ i j : Fin n, i < j ∧ a = arcDiff i j then
    let i := h'.choose
    let j := h'.choose_spec.choose
    (j.val, i.val, false)
  else (0, 0, false)

theorem reverseArcKey_arcNeg {i j : Fin n} (hij : i ≤ j) :
    reverseArcKey (arcNeg i j) = (j.val, i.val, true) := by
  classical
  have hex : ∃ a b : Fin n, a ≤ b ∧ arcNeg i j = arcNeg a b := ⟨i, j, hij, rfl⟩
  unfold reverseArcKey
  simp only [hex, ↓reduceDIte]
  set a := hex.choose
  set b := hex.choose_spec.choose
  have hab : a ≤ b := hex.choose_spec.choose_spec.1
  have heq : arcNeg i j = arcNeg a b := hex.choose_spec.choose_spec.2
  have h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
    have hci := congrFun heq i
    have hcj := congrFun heq j
    simp only [arcNeg_apply] at hci hcj
    by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;> by_cases hjb : j = b
    all_goals simp_all
    split_ifs at hci hcj <;> omega
  rcases h1 with ⟨hia, hjb⟩ | ⟨hib, hja⟩
  · exact Prod.ext (congrArg Fin.val hjb.symm) (Prod.ext (congrArg Fin.val hia.symm) rfl)
  · have hba : b = a := le_antisymm (hib ▸ hja ▸ hij) hab
    exact Prod.ext (congrArg Fin.val (hba.trans hja.symm))
      (Prod.ext (congrArg Fin.val (hba.symm.trans hib.symm)) rfl)

theorem reverseArcKey_arcDiff {i j : Fin n} (hij : i < j) :
    reverseArcKey (arcDiff i j) = (j.val, i.val, false) := by
  classical
  have hnot_neg : ¬ ∃ a b : Fin n, a ≤ b ∧ arcDiff i j = arcNeg a b := by
    rintro ⟨a, b, _, heq⟩
    have h1 := congrFun heq i
    simp only [arcDiff_apply, arcNeg_apply, ne_of_lt hij, ↓reduceIte] at h1
    split_ifs at h1 <;> omega
  have hex : ∃ a b : Fin n, a < b ∧ arcDiff i j = arcDiff a b := ⟨i, j, hij, rfl⟩
  unfold reverseArcKey
  simp only [hnot_neg, hex, ↓reduceDIte]
  set a := hex.choose
  set b := hex.choose_spec.choose
  have heq : arcDiff i j = arcDiff a b := hex.choose_spec.choose_spec.2
  have hia : i = a := by
    have h1 := congrFun heq i
    simp only [arcDiff_apply, ne_of_lt hij, ↓reduceIte] at h1
    by_contra h; split_ifs at h1 <;> omega
  have hjb : j = b := by
    have h1 := congrFun heq j
    simp only [arcDiff_apply, (ne_of_lt hij).symm, ↓reduceIte] at h1
    by_contra h; split_ifs at h1 <;> omega
  exact Prod.ext (congrArg Fin.val hjb.symm) (Prod.ext (congrArg Fin.val hia.symm) rfl)

/-- The signed lexicographic order `≺_{\hat x}` on reverse arcs (Section 3):
`a ≺ b` iff `reverseArcKey a < reverseArcKey b` lexicographically on `(j, i, isNeg)`. -/
def reverseArcLt (a b : Fin n → ℤ) : Prop :=
  let ka := reverseArcKey a
  let kb := reverseArcKey b
  ka.1 < kb.1 ∨ (ka.1 = kb.1 ∧ (ka.2.1 < kb.2.1 ∨
    (ka.2.1 = kb.2.1 ∧ ka.2.2 = false ∧ kb.2.2 = true)))

/-- All `n^2` downward arcs on `Fin n` enumerated canonically in strictly descending `≺_{\hat x}`
order: for `j = n-1, ..., 0`, first `-2 e_j`, then for `i = j-1, ..., 0`, `-e_i - e_j` followed by
`e_i - e_j`. Matches the order used in Example 1 and Table 1. -/
def allDownwardArcsDesc (n : ℕ) : List (Fin n → ℤ) :=
  (List.finRange n).reverse.flatMap fun j =>
    (List.finRange n).reverse.flatMap fun i =>
      if i = j then [arcNeg j j]
      else if i < j then [arcNeg i j, arcDiff i j]
      else []

private lemma mem_pairBlock_iff {i j : Fin n} {a : Fin n → ℤ} :
    a ∈ (if i = j then [arcNeg j j]
          else if i < j then [arcNeg i j, arcDiff i j] else []) ↔
      (i = j ∧ a = arcNeg j j) ∨ (i < j ∧ (a = arcNeg i j ∨ a = arcDiff i j)) := by
  split_ifs with heq hlt
  · subst heq; simp
  · simp [hlt, ne_of_lt hlt]
  · simp [heq, hlt]

theorem mem_allDownwardArcsDesc_iff {a : Fin n → ℤ} :
    a ∈ allDownwardArcsDesc n ↔ IsDownwardArc a := by
  simp only [allDownwardArcsDesc, List.mem_flatMap, List.mem_reverse, List.mem_finRange, true_and,
    mem_pairBlock_iff]
  constructor
  · rintro ⟨j, i, ⟨rfl, rfl⟩ | ⟨hlt, rfl | rfl⟩⟩
    · exact Or.inl ⟨i, i, le_rfl, rfl⟩
    · exact Or.inl ⟨i, j, le_of_lt hlt, rfl⟩
    · exact Or.inr ⟨i, j, hlt, rfl⟩
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact ⟨i, i, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, i, Or.inr ⟨hlt, Or.inl rfl⟩⟩
    · exact ⟨j, i, Or.inr ⟨hij, Or.inr rfl⟩⟩

private lemma reverseArcKey_of_mem_pairBlock {i j : Fin n} {a : Fin n → ℤ}
    (ha : a ∈ (if i = j then [arcNeg j j]
               else if i < j then [arcNeg i j, arcDiff i j] else [])) :
    (reverseArcKey a).1 = j.val ∧ (reverseArcKey a).2.1 = i.val := by
  rcases mem_pairBlock_iff.1 ha with ⟨rfl, rfl⟩ | ⟨hlt, rfl | rfl⟩
  · simp [reverseArcKey_arcNeg le_rfl]
  · simp [reverseArcKey_arcNeg (le_of_lt hlt)]
  · simp [reverseArcKey_arcDiff hlt]

theorem pairwise_reverseArcLt_allDownwardArcsDesc (n : ℕ) :
    (allDownwardArcsDesc n).Pairwise (fun a b => reverseArcLt b a) := by
  have hrev_pw : (List.finRange n).reverse.Pairwise (fun a b => b < a) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_finRange n
  unfold allDownwardArcsDesc
  refine List.pairwise_flatMap.2 ⟨fun j _ => ?_, ?_⟩
  · refine List.pairwise_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · split_ifs with heq hlt
      · exact List.pairwise_singleton _ _
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, List.pairwise_singleton _ _⟩
        simp only [List.mem_singleton] at hb; subst hb
        unfold reverseArcLt
        rw [reverseArcKey_arcNeg (le_of_lt hlt), reverseArcKey_arcDiff hlt]
        exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
      · exact List.Pairwise.nil
    · refine hrev_pw.imp fun {i₁ i₂} hi => ?_
      intro a ha b hb
      have ha_k := reverseArcKey_of_mem_pairBlock ha
      have hb_k := reverseArcKey_of_mem_pairBlock hb
      dsimp only [reverseArcLt]
      rw [ha_k.1, ha_k.2, hb_k.1, hb_k.2]
      exact Or.inr ⟨rfl, Or.inl (Fin.lt_def.1 hi)⟩
  · refine hrev_pw.imp fun {j₁ j₂} hj => ?_
    intro a ha b hb
    simp only [List.mem_flatMap, List.mem_reverse, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨i₁, ha⟩
    rcases hb with ⟨i₂, hb⟩
    have ha_k := (reverseArcKey_of_mem_pairBlock ha).1
    have hb_k := (reverseArcKey_of_mem_pairBlock hb).1
    dsimp only [reverseArcLt]
    rw [ha_k, hb_k]
    exact Or.inl (Fin.lt_def.1 hj)

private lemma reverseArcLt_irrefl (a : Fin n → ℤ) : ¬ reverseArcLt a a := by
  simp only [reverseArcLt, lt_irrefl, false_or, true_and, not_and]
  intro h; simp [h]

theorem nodup_allDownwardArcsDesc (n : ℕ) : (allDownwardArcsDesc n).Nodup :=
  (pairwise_reverseArcLt_allDownwardArcsDesc n).imp fun {a b} h (hab : a = b) =>
    reverseArcLt_irrefl a (hab ▸ h)

theorem length_allDownwardArcsDesc (n : ℕ) : (allDownwardArcsDesc n).length = n ^ 2 := by
  have h1 : ∀ j : Fin n,
      ((List.finRange n).reverse.flatMap fun i : Fin n =>
        if i = j then [arcNeg j j] else if i < j then [arcNeg i j, arcDiff i j] else []).length =
        2 * j.val + 1 := by
    intro j
    rw [List.length_flatMap, List.map_reverse, List.sum_reverse]
    have hsum : (List.finRange n).map (fun i : Fin n =>
        (if i = j then [arcNeg j j] else if i < j then [arcNeg i j, arcDiff i j] else []).length) =
        (List.finRange n).map (fun i : Fin n => if i = j then 1 else if i < j then 2 else 0) := by
      congr 1; funext i; split_ifs <;> rfl
    rw [hsum]
    have hfin : ((List.finRange n).map fun i : Fin n =>
        if i = j then 1 else if i < j then 2 else 0).sum =
        ∑ i : Fin n, (if i = j then 1 else if i < j then 2 else 0) := by
      rw [← Fin.sum_univ_def]
    rw [hfin]
    have hsplit : ∀ i : Fin n,
        (if i = j then (1 : ℕ) else if i < j then 2 else 0) =
          (if i = j then 1 else 0) + (if i < j then 2 else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1j : ∑ i : Fin n, (if i = j then (1 : ℕ) else 0) = 1 := by simp
    have h2j : ∑ i : Fin n, (if i < j then (2 : ℕ) else 0) = 2 * j.val := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin n => i < j)).card = j.val := by
        have hbij : Finset.univ.filter (fun i : Fin n => i < j) =
            (Finset.range j.val).attach.map
              ⟨fun k => ⟨k.1, lt_trans (Finset.mem_range.1 k.2) j.isLt⟩, fun a b hab => by
                ext; simpa using congrArg Fin.val hab⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Fin.lt_def]
          constructor
          · intro hi; exact ⟨⟨i.val, Finset.mem_range.2 hi⟩, rfl⟩
          · rintro ⟨⟨k, hk⟩, hki⟩; rw [← hki]; exact Finset.mem_range.1 hk
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [hcard]; ring
    omega
  rw [allDownwardArcsDesc, List.length_flatMap, List.map_reverse, List.sum_reverse]
  have hmap : (List.finRange n).map (fun j : Fin n =>
      ((List.finRange n).reverse.flatMap fun i : Fin n =>
        if i = j then [arcNeg j j] else if i < j then [arcNeg i j, arcDiff i j] else []).length) =
      (List.finRange n).map (fun j : Fin n => 2 * j.val + 1) := by
    congr 1; funext j; exact h1 j
  rw [hmap]
  have hfin : ((List.finRange n).map (fun j : Fin n => 2 * j.val + 1)).sum =
      ∑ j : Fin n, (2 * j.val + 1) := by rw [← Fin.sum_univ_def]
  rw [hfin]
  clear h1 hmap hfin
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

/-- The ordered reverse arc list `A_R^{\hat x}` in descending `≺_{\hat x}` order (so Algorithm 2
selects the largest arc in `≺_{\hat x}` first, matching Example 1 and Table 1). -/
noncomputable def reverseArcList (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    List (Fin n → ℤ) := by
  classical
  exact (allDownwardArcsDesc n).filter fun a => decide (a ∈ (vertexHasse f x).arcs)

theorem reverseArcList_eq_filter (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (p : (Fin n → ℤ) → Bool) (hp : ∀ a, p a = true ↔ a ∈ (vertexHasse f x).arcs) :
    reverseArcList f x =
      ((List.finRange n).reverse.flatMap fun j =>
        (List.finRange n).reverse.flatMap fun i =>
          if i = j then [arcNeg j j]
          else if i < j then [arcNeg i j, arcDiff i j]
          else []).filter p := by
  classical
  simp only [reverseArcList, allDownwardArcsDesc]
  congr 1
  funext a
  exact Bool.eq_iff_iff.2 (by simp [hp])

theorem nodup_reverseArcList (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    (reverseArcList f x).Nodup := by
  classical
  exact (nodup_allDownwardArcsDesc n).filter _

theorem pairwise_reverseArcLt_reverseArcList (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    (reverseArcList f x).Pairwise (fun a b => reverseArcLt b a) := by
  classical
  exact (pairwise_reverseArcLt_allDownwardArcsDesc n).filter _

theorem mem_reverseArcList_iff {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ} {a : Fin n → ℤ} :
    a ∈ reverseArcList f x ↔ a ∈ reverseArcSet f x := by
  classical
  simp only [reverseArcList, List.mem_filter, mem_allDownwardArcsDesc_iff, decide_eq_true_eq,
    mem_reverseArcSet_iff, and_comm]

theorem length_reverseArcList_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    (reverseArcList f x).length ≤ n ^ 2 := by
  classical
  calc (reverseArcList f x).length
      ≤ (allDownwardArcsDesc n).length := List.length_filter_le _ _
    _ = n ^ 2 := length_allDownwardArcsDesc n

/-- For any `x ≠ x^*`, the negated local search arc `-localSearchArc f x` belongs to the reverse
arc list `A_R^{g(x)}`. -/
theorem neg_localSearchArc_mem_reverseArcSet {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hne : x ≠ optVertex f) :
    -localSearchArc f x ∈ reverseArcSet f (localSearchFn f x) := by
  classical
  have hspec := localSearchArc_spec hf hx hne
  have hstep := step_along_vertexHasse hf hx hspec.1
  rw [mem_reverseArcSet_iff]
  refine ⟨?_, isDownwardArc_neg_iff.2 hspec.2.1⟩
  unfold localSearchFn
  simp only [hne, ↓reduceIte]
  exact hstep.2.2.2.2.2.1

/-- Stepping backward from `x' = x + c(x, a) a` along `-a` returns exactly to `x`. -/
theorem step_neg_arc_eq_self {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {a : Fin n → ℤ} (ha : a ∈ (vertexHasse f x).arcs) :
    let x' := x + arcCapacity f x a • arcReal a
    arcCapacity f x' (-a) = arcCapacity f x a ∧
      x' + arcCapacity f x' (-a) • arcReal (-a) = x := by
  intro x'
  have hstep := step_along_vertexHasse hf hx ha
  have hx' : x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) := hstep.2.1
  have hnega : -a ∈ (vertexHasse f x').arcs := hstep.2.2.2.2.2.1
  have hstep' := step_along_vertexHasse hf hx' hnega
  have hface_eq :
      bisubmodularPolyhedron f ∩
        {z | {A ∈ tightFamily f x | dotInt a A.charVec = 0} ⊆ tightFamily f z} =
      bisubmodularPolyhedron f ∩
        {z | {A ∈ tightFamily f x' | dotInt (-a) A.charVec = 0} ⊆ tightFamily f z} := by
    have hinter_x := hstep.2.2.2.2.1
    have hset : {A ∈ tightFamily f x | dotInt a A.charVec = 0} =
        {A ∈ tightFamily f x' | dotInt (-a) A.charVec = 0} := by
      have h1 : {A ∈ tightFamily f x | dotInt a A.charVec = 0} =
          tightFamily f x ∩ tightFamily f x' := hinter_x.symm
      ext A
      rw [h1]
      constructor
      · rintro ⟨hAx, hAx'⟩
        refine ⟨hAx', ?_⟩
        have h0 : dotInt a A.charVec = 0 := ((Set.ext_iff.1 h1 A).2 ⟨hAx, hAx'⟩).2
        rw [dotInt_neg_left, h0, neg_zero]
      · rintro ⟨hAx', hdot0⟩
        have hdot0' : dotInt a A.charVec = 0 := by rw [dotInt_neg_left] at hdot0; omega
        have heval : evalSigned x A = evalSigned x' A := by
          have : evalSigned x' A =
              evalSigned x A + arcCapacity f x a * (dotInt a A.charVec : ℝ) := by
            simp only [x', evalSigned_add, evalSigned_smul, evalSigned_arcReal]
          rw [hdot0'] at this; simp at this; linarith
        refine ⟨mem_tightFamily_iff.2 (heval.trans (mem_tightFamily_iff.1 hAx')), hAx'⟩
    rw [hset]
  have hseg : segment ℝ x x' = segment ℝ x' (x' + arcCapacity f x' (-a) • arcReal (-a)) := by
    rw [← hstep.2.2.2.1, hface_eq, hstep'.2.2.2.1]
  have hx_ext_seg : x' + arcCapacity f x' (-a) • arcReal (-a) = x := by
    have hx''_mem : x' + arcCapacity f x' (-a) • arcReal (-a) ∈ segment ℝ x x' := by
      rw [hseg]; exact right_mem_segment ℝ x' _
    have hx''_ext : x' + arcCapacity f x' (-a) • arcReal (-a) ∈
        extremePoints ℝ (bisubmodularPolyhedron f) := hstep'.2.1
    have hne : x' + arcCapacity f x' (-a) • arcReal (-a) ≠ x' := by
      intro heq
      have h0 : arcCapacity f x' (-a) • arcReal (-a) = 0 := by
        have := congrArg (fun z => z - x') heq; simpa using this
      rcases smul_eq_zero.1 h0 with hc0 | hv0
      · exact hstep'.1.ne' hc0
      · exact arcReal_ne_zero ((vertexHasse f x').valid _ hnega).ne_zero hv0
    have hseg_eq : x' + arcCapacity f x' (-a) • arcReal (-a) ∈ openSegment ℝ x x' ∨
        x' + arcCapacity f x' (-a) • arcReal (-a) = x ∨
        x' + arcCapacity f x' (-a) • arcReal (-a) = x' := by
      rcases hx''_mem with ⟨s, t, hs, ht, hst, heq⟩
      by_cases hs0 : s = 0
      · subst hs0; right; right
        have ht1 : t = 1 := by linarith
        subst ht1; simpa using heq.symm
      · by_cases ht0 : t = 0
        · subst ht0; right; left
          have hs1 : s = 1 := by linarith
          subst hs1; simpa using heq.symm
        · left; exact ⟨s, t, lt_of_le_of_ne hs (Ne.symm hs0), lt_of_le_of_ne ht (Ne.symm ht0),
            hst, heq⟩
    rcases hseg_eq with hopen | heq | heq
    · exfalso
      have hopen' : x' + arcCapacity f x' (-a) • arcReal (-a) ∈ openSegment ℝ x' x :=
        openSegment_symm ℝ x x' ▸ hopen
      exact hne (hx''_ext.2 hx'.1 hx.1 hopen').symm
    · exact heq
    · exact absurd heq hne
  refine ⟨?_, hx_ext_seg⟩
  have hvec : (arcCapacity f x a - arcCapacity f x' (-a)) • arcReal a = 0 := by
    have hsub := congrArg (fun z => z - x) hx_ext_seg
    simp only [x', sub_self, arcReal_neg, smul_neg] at hsub
    have : x + arcCapacity f x a • arcReal a + -(arcCapacity f x' (-a) • arcReal a) - x =
        (arcCapacity f x a - arcCapacity f x' (-a)) • arcReal a := by
      rw [sub_smul]; abel
    rwa [← this]
  rcases smul_eq_zero.1 hvec with hc | hv
  · linarith
  · exact absurd hv (arcReal_ne_zero ((vertexHasse f x).valid _ ha).ne_zero)

/-- For a reverse arc `a ∈ A_R^{\hat x}` giving neighbor `x = \hat x + c(\hat x, a) a`,
`g(x) = \hat x` holds iff `localSearchArc f x = -a`. -/
theorem localSearchFn_eq_iff {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {xhat : Fin n → ℝ} (hxhat : xhat ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {a : Fin n → ℤ} (ha : a ∈ reverseArcSet f xhat) :
    let x := xhat + arcCapacity f xhat a • arcReal a
    localSearchFn f x = xhat ↔ localSearchArc f x = -a := by
  classical
  intro x
  have haH : a ∈ (vertexHasse f xhat).arcs := (mem_reverseArcSet_iff.1 ha).1
  have hstep := step_along_vertexHasse hf hxhat haH
  have hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f) := hstep.2.1
  have hnegaH : -a ∈ (vertexHasse f x).arcs := hstep.2.2.2.2.2.1
  have hne_opt : x ≠ optVertex f := by
    intro hopt
    have hno := (no_upward_hasse_iff_eq_optVertex hf hx).2 hopt
    exact hno (-a) hnegaH (isUpwardArc_neg_iff.2 (mem_reverseArcSet_iff.1 ha).2)
  have hrev := step_neg_arc_eq_self hf hxhat haH
  constructor
  · intro hg
    unfold localSearchFn at hg
    simp only [hne_opt, ↓reduceIte] at hg
    have h1 : x + arcCapacity f x (localSearchArc f x) • arcReal (localSearchArc f x) =
        x + arcCapacity f x (-a) • arcReal (-a) := hg.trans hrev.2.symm
    have h2 : arcCapacity f x (localSearchArc f x) • arcReal (localSearchArc f x) =
        arcCapacity f x (-a) • arcReal (-a) := add_left_cancel h1
    have hpos1 : 0 < arcCapacity f x (localSearchArc f x) :=
      (step_along_vertexHasse hf hx (localSearchArc_mem_hasse hf hx hne_opt)).1
    have hpos2 : 0 < arcCapacity f x (-a) := hrev.1.symm ▸ hstep.1
    have hsmul : arcReal (localSearchArc f x) =
        (arcCapacity f x (-a) / arcCapacity f x (localSearchArc f x)) • arcReal (-a) := by
      have hinv := congrArg (fun z => (arcCapacity f x (localSearchArc f x))⁻¹ • z) h2
      simp only [inv_smul_smul₀ hpos1.ne', smul_smul] at hinv
      simpa [div_eq_inv_mul] using hinv
    exact eq_of_isBidirectedBoundary_smul_eq
      ((vertexHasse f x).valid _ (localSearchArc_mem_hasse hf hx hne_opt))
      ((vertexHasse f x).valid _ hnegaH) (div_pos hpos2 hpos1) hsmul
  · intro harc
    unfold localSearchFn
    simp only [hne_opt, ↓reduceIte, harc]
    exact hrev.2

end OptimalVertexAndLocalSearch

end Papers.arxiv_2405_01039
