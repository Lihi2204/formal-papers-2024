module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.FrechetSegment
public import Papers.arxiv_2407_19304.LankySeparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straight Path Queries via Hierarchical Balanced Separators (Section 3)

This module formalizes Section 3 (`sec:sp`, `main.tex:305-558`) and the arbitrary-segment
3-approximation (`main.tex:581-588`) of `arXiv:2407.19304`:

* `SeparatorTree V`: concrete hierarchical balanced-separator binary tree with structural
  `transitPairs` (space / preprocessing call count) and `querySteps` counts.
* `SeparatorTree.exists_mem_relevantSeps_of_walk` (unnumbered Lemma, `main.tex:527-547`): every
  walk between `u` and `v` visits at least one transit vertex on the path from `LCA(u, v)` to the
  root.
* `three_approx_of_transit_vertex` (unnumbered Lemma, `main.tex:468-511`) and its arbitrary-segment
  generalization `three_approx_of_transit_vertex_segment` (`main.tex:581-588`).
* `StraightPathDS` and `theorem_straight_path_queries` (**Theorem `thm:sp`**, `main.tex:551-557`):
  3-approximate straight-path and arbitrary-segment queries with `O(τ n √n)` space, `O(τ √n)`
  query steps, and `O(τ n^{3/2})` single-segment Fréchet preprocessing calls (`O(τ n^{5/2} log n)`
  total preprocessing time).
-/

public section

namespace Papers.arxiv_2407_19304

/-! ### Hierarchical balanced separator tree -/

/-- Concrete binary tree of hierarchical balanced separators (`main.tex:367-395`). -/
inductive SeparatorTree (V : Type*) where
  /-- Leaf storing a subgraph of size at most `1` (where `S_i = V_i`). -/
  | leaf (verts : Finset V)
  /-- Internal node splitting `verts` into separator `sep` and subtrees `left`, `right`. -/
  | node (verts : Finset V) (sep : Finset V) (left right : SeparatorTree V)

namespace SeparatorTree

variable {V : Type*}

/-- Vertex subset represented by a separator tree node. -/
def verts : SeparatorTree V → Finset V
  | leaf vs => vs
  | node vs _ _ _ => vs

/-- Transit vertices (`S_i`) stored at the root of this subtree. -/
def sep : SeparatorTree V → Finset V
  | leaf vs => vs
  | node _ s _ _ => s

/-- Exact count of transit pairs `(u, s) ∈ V_i × S_i` across all nodes of the tree
(`main.tex:383-387, 452-456`). -/
def transitPairs : SeparatorTree V → ℕ
  | leaf vs => vs.card * vs.card
  | node vs s l r => vs.card * s.card + l.transitPairs + r.transitPairs

/-- Union of all separators `S_{a'}` on the path from the lowest common ancestor of `u` and `v`
to the root (`main.tex:410-414`). -/
def relevantSeps [DecidableEq V] : SeparatorTree V → V → V → Finset V
  | leaf vs, u, v => if u ∈ vs ∧ v ∈ vs then vs else ∅
  | node _ s l r, u, v =>
    if u ∈ l.verts ∧ v ∈ l.verts then s ∪ l.relevantSeps u v
    else if u ∈ r.verts ∧ v ∈ r.verts then s ∪ r.relevantSeps u v
    else s

/-- Exact query step count: tree nodes descended to `LCA(u, v)` plus separator vertices scanned
along the path from `LCA(u, v)` to the root. -/
def querySteps [DecidableEq V] : SeparatorTree V → V → V → ℕ
  | leaf vs, _, _ => vs.card + 1
  | node _ s l r, u, v =>
    s.card + 1 +
      if u ∈ l.verts ∧ v ∈ l.verts then l.querySteps u v
      else if u ∈ r.verts ∧ v ∈ r.verts then r.querySteps u v
      else 0

/-- Structural validity invariant of a `τ`-lanky separator tree with respect to `P`. -/
def IsValid [DecidableEq V] (P : GeometricGraph V) (tau : ℕ) : SeparatorTree V → Prop
  | leaf vs => vs.card ≤ 1
  | node vs s l r =>
    2 ≤ vs.card ∧
    Disjoint s l.verts ∧ Disjoint s r.verts ∧ Disjoint l.verts r.verts ∧
    s ∪ l.verts ∪ r.verts = vs ∧
    (∀ u ∈ l.verts, ∀ v ∈ r.verts, ¬ P.graph.Adj u v) ∧
    (l.verts.card : ℝ) ≤ 2 * (vs.card : ℝ) / 3 ∧
    (r.verts.card : ℝ) ≤ 2 * (vs.card : ℝ) / 3 ∧
    (s.card : ℝ) ≤ 168000 * (tau : ℝ) * Real.sqrt vs.card ∧
    l.IsValid P tau ∧ r.IsValid P tau

theorem relevantSeps_card_le_querySteps [DecidableEq V] (T : SeparatorTree V) (u v : V) :
    (T.relevantSeps u v).card ≤ T.querySteps u v := by
  induction T with
  | leaf vs =>
    simp only [relevantSeps, querySteps]
    split_ifs
    · omega
    · simp
  | node vs s l r ihl ihr =>
    simp only [relevantSeps, querySteps]
    split_ifs
    · exact le_trans (Finset.card_union_le _ _) (by omega)
    · exact le_trans (Finset.card_union_le _ _) (by omega)
    · omega

/-- Every transit vertex in `T.relevantSeps u v` is paired with both `u` and `v` at its node
(so `(u, s)` and `(v, s)` are stored transit pairs). -/
theorem mem_relevantSeps_subset_verts [DecidableEq V] (T : SeparatorTree V) {P : GeometricGraph V}
    {tau : ℕ} (hval : T.IsValid P tau) {u v s : V} (hs : s ∈ T.relevantSeps u v) :
    s ∈ T.verts := by
  induction T with
  | leaf vs =>
    simp only [relevantSeps] at hs
    split_ifs at hs
    · exact hs
    · exact absurd hs (Finset.notMem_empty _)
  | node vs sp l r ihl ihr =>
    rcases hval with ⟨_, _, _, _, hcov, _, _, _, _, hl, hr⟩
    simp only [relevantSeps] at hs
    have hsp : sp ⊆ vs := by
      rw [← hcov]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hl_sub : l.verts ⊆ vs := by
      rw [← hcov]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hr_sub : r.verts ⊆ vs := by rw [← hcov]; exact Finset.subset_union_right
    split_ifs at hs
    · rcases Finset.mem_union.mp hs with h | h
      · exact hsp h
      · exact hl_sub (ihl hl h)
    · rcases Finset.mem_union.mp hs with h | h
      · exact hsp h
      · exact hr_sub (ihr hr h)
    · exact hsp hs

/-- Construct a valid hierarchical balanced separator tree on any vertex subset `U` of a `τ`-lanky
geometric graph (`main.tex:366-398`). -/
theorem exists_valid [DecidableEq V] (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (U : Finset V) :
    ∃ T : SeparatorTree V, T.verts = U ∧ T.IsValid P tau := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    by_cases hsmall : k ≤ 1
    · exact ⟨leaf U, rfl, by simp [IsValid, hcard, hsmall]⟩
    · have hUcard : Fintype.card (U : Set V) = k := by
        rw [← hcard]; convert Fintype.card_ofFinset U (fun _ ↦ Finset.mem_coe)
      have hk2 : 2 ≤ Fintype.card (U : Set V) := by omega
      obtain ⟨Ssub, Asub, Bsub, hSA, hSB, hAB, hcov, hno, hA, hB, hS⟩ :=
        exists_balanced_partition_of_isLanky (P.induce (U : Set V))
          (isLanky_induce P hlanky (U : Set V)) hk2
      let S : Finset V := Ssub.image Subtype.val
      let A : Finset V := Asub.image Subtype.val
      let B : Finset V := Bsub.image Subtype.val
      have hScard : S.card = Ssub.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hAcard : A.card = Asub.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hBcard : B.card = Bsub.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hA_lt : A.card < k := by
        have h1 : (A.card : ℝ) ≤ 2 * (k : ℝ) / 3 := by
          rw [hAcard, ← hUcard]; exact hA
        have h2 : (A.card : ℝ) < (k : ℝ) := by
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
          linarith
        exact_mod_cast h2
      have hB_lt : B.card < k := by
        have h1 : (B.card : ℝ) ≤ 2 * (k : ℝ) / 3 := by
          rw [hBcard, ← hUcard]; exact hB
        have h2 : (B.card : ℝ) < (k : ℝ) := by
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
          linarith
        exact_mod_cast h2
      have hdisj_img : ∀ {X Y : Finset (U : Set V)}, Disjoint X Y →
          Disjoint (X.image Subtype.val) (Y.image Subtype.val) := by
        intro X Y hXY
        refine Finset.disjoint_left.mpr fun x hxX hxY ↦ ?_
        rcases Finset.mem_image.mp hxX with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hxY with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp hXY ha (Subtype.val_injective hab ▸ hb)
      obtain ⟨Tl, hTl_v, hTl_val⟩ := ih A.card hA_lt A rfl
      obtain ⟨Tr, hTr_v, hTr_val⟩ := ih B.card hB_lt B rfl
      refine ⟨node U S Tl Tr, rfl, ?_⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTl_val, hTr_val⟩
      · rw [hTl_v]
        exact hdisj_img hSA
      · rw [hTr_v]
        exact hdisj_img hSB
      · rw [hTl_v, hTr_v]
        exact hdisj_img hAB
      · rw [hTl_v, hTr_v]
        ext v
        simp only [Finset.mem_union, S, A, B, Finset.mem_image, Subtype.exists]
        constructor
        · rintro ((⟨w, hw, _, rfl⟩ | ⟨w, hw, _, rfl⟩) | ⟨w, hw, _, rfl⟩) <;> exact hw
        · intro hv
          have hmem : (⟨v, hv⟩ : (U : Set V)) ∈ Ssub ∪ Asub ∪ Bsub := by
            rw [hcov]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_union.mp h1 with hS' | hA'
            · exact Or.inl (Or.inl ⟨v, hv, hS', rfl⟩)
            · exact Or.inl (Or.inr ⟨v, hv, hA', rfl⟩)
          · exact Or.inr ⟨v, hv, h2, rfl⟩
      · intro u hu v hv hadj
        rw [hTl_v] at hu; rw [hTr_v] at hv
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        exact hno u' hu' v' hv' hadj
      · rw [hTl_v, hAcard]; simpa [Fintype.card_coe] using hA
      · rw [hTr_v, hBcard]; simpa [Fintype.card_coe] using hB
      · rw [hScard]; simpa [Fintype.card_coe] using hS

/-- Space recurrence (`main.tex:451-456`): total transit pairs across a valid separator tree on
`k` vertices is `≤ 1680000 * τ * k * √k` (`1 ≤ τ`). -/
theorem transitPairs_le [DecidableEq V] (T : SeparatorTree V) {P : GeometricGraph V} {tau : ℕ}
    (hval : T.IsValid P tau) (htau : 1 ≤ tau) :
    (T.transitPairs : ℝ) ≤ 1680000 * (tau : ℝ) * (T.verts.card : ℝ) * Real.sqrt T.verts.card := by
  induction T with
  | leaf vs =>
    simp only [transitPairs, verts]
    have hcard : vs.card ≤ 1 := hval
    have htauR : (1 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast htau
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · simp [h0]
    · simp [h1]; linarith
  | node vs s l r ihl ihr =>
    rcases hval with ⟨h2, _, _, hdisjLR, hcov, _, hl_le, hr_le, hs_le, hl_val, hr_val⟩
    simp only [transitPairs, verts]
    have hihl := ihl hl_val
    have hihr := ihr hr_val
    have hsqrt_le : Real.sqrt (2 / 3 : ℝ) ≤ 9 / 10 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hsum_le : l.verts.card + r.verts.card ≤ vs.card := by
      rw [← Finset.card_union_of_disjoint hdisjLR, ← hcov]
      refine Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    have hsumR : (l.verts.card : ℝ) + (r.verts.card : ℝ) ≤ (vs.card : ℝ) := by
      exact_mod_cast hsum_le
    have hsqrt_l : Real.sqrt l.verts.card ≤ (9 / 10 : ℝ) * Real.sqrt vs.card := by
      calc Real.sqrt l.verts.card
          ≤ Real.sqrt (2 / 3 * (vs.card : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (2 / 3) * Real.sqrt vs.card := Real.sqrt_mul (by norm_num) _
        _ ≤ (9 / 10 : ℝ) * Real.sqrt vs.card := by gcongr
    have hsqrt_r : Real.sqrt r.verts.card ≤ (9 / 10 : ℝ) * Real.sqrt vs.card := by
      calc Real.sqrt r.verts.card
          ≤ Real.sqrt (2 / 3 * (vs.card : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (2 / 3) * Real.sqrt vs.card := Real.sqrt_mul (by norm_num) _
        _ ≤ (9 / 10 : ℝ) * Real.sqrt vs.card := by gcongr
    have hchild : (l.verts.card : ℝ) * Real.sqrt l.verts.card +
        (r.verts.card : ℝ) * Real.sqrt r.verts.card ≤
        (9 / 10 : ℝ) * (vs.card : ℝ) * Real.sqrt vs.card := by
      have h1 : (l.verts.card : ℝ) * Real.sqrt l.verts.card ≤
          (l.verts.card : ℝ) * ((9 / 10 : ℝ) * Real.sqrt vs.card) := by gcongr
      have h2' : (r.verts.card : ℝ) * Real.sqrt r.verts.card ≤
          (r.verts.card : ℝ) * ((9 / 10 : ℝ) * Real.sqrt vs.card) := by gcongr
      have h3 : ((l.verts.card : ℝ) + (r.verts.card : ℝ)) * ((9 / 10 : ℝ) * Real.sqrt vs.card) ≤
          (vs.card : ℝ) * ((9 / 10 : ℝ) * Real.sqrt vs.card) := by
        exact mul_le_mul_of_nonneg_right hsumR (by positivity)
      linarith
    have htop : (vs.card : ℝ) * (s.card : ℝ) ≤
        168000 * (tau : ℝ) * (vs.card : ℝ) * Real.sqrt vs.card := by
      have h1 := mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg vs.card)
      linarith
    have htau_nn : (0 : ℝ) ≤ (tau : ℝ) := Nat.cast_nonneg tau
    have hch_mul : 1680000 * (tau : ℝ) * ((l.verts.card : ℝ) * Real.sqrt l.verts.card +
        (r.verts.card : ℝ) * Real.sqrt r.verts.card) ≤
        1680000 * (tau : ℝ) * ((9 / 10 : ℝ) * (vs.card : ℝ) * Real.sqrt vs.card) :=
      mul_le_mul_of_nonneg_left hchild (by positivity)
    push_cast
    linarith

/-- Query step recurrence (`main.tex:426-435`): `T.querySteps u v ≤ 1680010 * τ * √|V_T|`
for `1 ≤ τ` and `1 ≤ |V_T|`. -/
theorem querySteps_le [DecidableEq V] (T : SeparatorTree V) {P : GeometricGraph V} {tau : ℕ}
    (hval : T.IsValid P tau) (htau : 1 ≤ tau) (hne : 1 ≤ T.verts.card) (u v : V) :
    (T.querySteps u v : ℝ) ≤ 1680010 * (tau : ℝ) * Real.sqrt T.verts.card := by
  induction T with
  | leaf vs =>
    simp only [querySteps, verts] at hne ⊢
    have hcard : vs.card ≤ 1 := hval
    have h1 : vs.card = 1 := by omega
    have htauR : (1 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast htau
    simp [h1]; linarith
  | node vs s l r ihl ihr =>
    rcases hval with ⟨h2, _, _, _, _, _, hl_le, hr_le, hs_le, hl_val, hr_val⟩
    change ((s.card + 1 +
      (if u ∈ l.verts ∧ v ∈ l.verts then l.querySteps u v
       else if u ∈ r.verts ∧ v ∈ r.verts then r.querySteps u v else 0) : ℕ) : ℝ) ≤
      1680010 * (tau : ℝ) * Real.sqrt vs.card
    have hsqrt_ge1 : 1 ≤ Real.sqrt vs.card := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      have : (2 : ℝ) ≤ (vs.card : ℝ) := by exact_mod_cast h2
      linarith
    have htauR : (1 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast htau
    have hsqrt_const : Real.sqrt (2 / 3 : ℝ) ≤ 9 / 10 := by
      rw [Real.sqrt_le_iff]; norm_num
    have htop : (s.card : ℝ) + 1 ≤ 168001 * (tau : ℝ) * Real.sqrt vs.card := by
      nlinarith
    split_ifs with hL hR
    · have hl_ne : 1 ≤ l.verts.card := Finset.card_pos.mpr ⟨u, hL.1⟩
      have hrec := ihl hl_val hl_ne
      have hsqrt_l : Real.sqrt l.verts.card ≤ (9 / 10 : ℝ) * Real.sqrt vs.card := by
        calc Real.sqrt l.verts.card
            ≤ Real.sqrt (2 / 3 * (vs.card : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt (2 / 3) * Real.sqrt vs.card := Real.sqrt_mul (by norm_num) _
          _ ≤ (9 / 10 : ℝ) * Real.sqrt vs.card := by gcongr
      push_cast
      nlinarith
    · have hr_ne : 1 ≤ r.verts.card := Finset.card_pos.mpr ⟨u, hR.1⟩
      have hrec := ihr hr_val hr_ne
      have hsqrt_r : Real.sqrt r.verts.card ≤ (9 / 10 : ℝ) * Real.sqrt vs.card := by
        calc Real.sqrt r.verts.card
            ≤ Real.sqrt (2 / 3 * (vs.card : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt (2 / 3) * Real.sqrt vs.card := Real.sqrt_mul (by norm_num) _
          _ ≤ (9 / 10 : ℝ) * Real.sqrt vs.card := by gcongr
      push_cast
      nlinarith
    · push_cast; linarith

/-- Helper: any walk starting inside `A` and ending outside `A` crosses an edge `(w', w)` with
`w' ∈ A` and `w ∉ A`. -/
private theorem exists_exit_edge {G : SimpleGraph V} {u v : V} (π : G.Walk u v)
    (A : Finset V) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ w' w : V, w' ∈ A ∧ w ∉ A ∧ G.Adj w' w ∧ w ∈ π.support := by
  induction π with
  | nil => exact absurd hu hv
  | @cons a b c hab π' ih =>
    by_cases hb : b ∈ A
    · obtain ⟨w', w, hw'A, hwNotA, hadj, hwmem⟩ := ih hb hv
      exact ⟨w', w, hw'A, hwNotA, hadj, by simp [hwmem]⟩
    · exact ⟨a, b, hu, hb, hab, by simp⟩

private theorem exists_mem_relevantSeps_or_exit [DecidableEq V] (T : SeparatorTree V)
    {P : GeometricGraph V} {tau : ℕ} (hval : T.IsValid P tau)
    {u v : V} (hu : u ∈ T.verts) (hv : v ∈ T.verts) (π : P.graph.Walk u v) :
    (∃ s ∈ T.relevantSeps u v, s ∈ π.support) ∨ (∃ w ∈ π.support, w ∉ T.verts) := by
  induction T with
  | leaf vs =>
    simp only [verts] at hu hv
    left
    refine ⟨u, ?_, SimpleGraph.Walk.start_mem_support π⟩
    simp only [relevantSeps, hu, hv, and_self, ↓reduceIte]
  | node vs sp l r ihl ihr =>
    rcases hval with ⟨_, _, _, _, hcov, hno, _, _, _, hl_val, hr_val⟩
    simp only [verts] at hu hv ⊢
    simp only [relevantSeps]
    by_cases hL : u ∈ l.verts ∧ v ∈ l.verts
    · simp only [hL]
      rcases ihl hl_val hL.1 hL.2 with ⟨s, hs, hsupp⟩ | ⟨w, hw_supp, hw_notL⟩
      · exact Or.inl ⟨s, Finset.mem_union_right sp hs, hsupp⟩
      · obtain ⟨w', w₁, hw'L, hw₁_notL, hadj, hw₁_supp⟩ :=
          exists_exit_edge (π.takeUntil w hw_supp) l.verts hL.1 hw_notL
        have hw₁_in_π : w₁ ∈ π.support :=
          SimpleGraph.Walk.support_takeUntil_subset_support π hw_supp hw₁_supp
        by_cases hw₁_vs : w₁ ∈ vs
        · rw [← hcov] at hw₁_vs
          rcases Finset.mem_union.mp hw₁_vs with hSA | hR
          · rcases Finset.mem_union.mp hSA with hS | hL'
            · exact Or.inl ⟨w₁, Finset.mem_union_left _ hS, hw₁_in_π⟩
            · exact absurd hL' hw₁_notL
          · exact absurd hadj (hno w' hw'L w₁ hR)
        · exact Or.inr ⟨w₁, hw₁_in_π, hw₁_vs⟩
    · by_cases hR : u ∈ r.verts ∧ v ∈ r.verts
      · simp only [hL, hR, ↓reduceIte]
        rcases ihr hr_val hR.1 hR.2 with ⟨s, hs, hsupp⟩ | ⟨w, hw_supp, hw_notR⟩
        · exact Or.inl ⟨s, Finset.mem_union_right sp hs, hsupp⟩
        · obtain ⟨w', w₁, hw'R, hw₁_notR, hadj, hw₁_supp⟩ :=
            exists_exit_edge (π.takeUntil w hw_supp) r.verts hR.1 hw_notR
          have hw₁_in_π : w₁ ∈ π.support :=
            SimpleGraph.Walk.support_takeUntil_subset_support π hw_supp hw₁_supp
          by_cases hw₁_vs : w₁ ∈ vs
          · rw [← hcov] at hw₁_vs
            rcases Finset.mem_union.mp hw₁_vs with hSA | hR'
            · rcases Finset.mem_union.mp hSA with hS | hL'
              · exact Or.inl ⟨w₁, Finset.mem_union_left _ hS, hw₁_in_π⟩
              · exact absurd hadj.symm (hno w₁ hL' w' hw'R)
            · exact absurd hR' hw₁_notR
          · exact Or.inr ⟨w₁, hw₁_in_π, hw₁_vs⟩
      · simp only [hL, hR, ↓reduceIte]
        by_cases huS : u ∈ sp
        · exact Or.inl ⟨u, huS, SimpleGraph.Walk.start_mem_support π⟩
        · by_cases hvS : v ∈ sp
          · exact Or.inl ⟨v, hvS, SimpleGraph.Walk.end_mem_support π⟩
          · rw [← hcov] at hu hv
            rcases Finset.mem_union.mp hu with huSA | huR
            · rcases Finset.mem_union.mp huSA with huS' | huL
              · exact absurd huS' huS
              · have hv_notL : v ∉ l.verts := fun hvL ↦ hL ⟨huL, hvL⟩
                obtain ⟨w', w₁, hw'L, hw₁_notL, hadj, hw₁_supp⟩ :=
                  exists_exit_edge π l.verts huL hv_notL
                by_cases hw₁_vs : w₁ ∈ vs
                · rw [← hcov] at hw₁_vs
                  rcases Finset.mem_union.mp hw₁_vs with hSA | hR'
                  · rcases Finset.mem_union.mp hSA with hS | hL'
                    · exact Or.inl ⟨w₁, hS, hw₁_supp⟩
                    · exact absurd hL' hw₁_notL
                  · exact absurd hadj (hno w' hw'L w₁ hR')
                · exact Or.inr ⟨w₁, hw₁_supp, hw₁_vs⟩
            · have hv_notR : v ∉ r.verts := fun hvR ↦ hR ⟨huR, hvR⟩
              obtain ⟨w', w₁, hw'R, hw₁_notR, hadj, hw₁_supp⟩ :=
                exists_exit_edge π r.verts huR hv_notR
              by_cases hw₁_vs : w₁ ∈ vs
              · rw [← hcov] at hw₁_vs
                rcases Finset.mem_union.mp hw₁_vs with hSA | hR'
                · rcases Finset.mem_union.mp hSA with hS | hL'
                  · exact Or.inl ⟨w₁, hS, hw₁_supp⟩
                  · exact absurd hadj.symm (hno w₁ hL' w' hw'R)
                · exact absurd hR' hw₁_notR
              · exact Or.inr ⟨w₁, hw₁_supp, hw₁_vs⟩

/-- **Unnumbered Lemma (`main.tex:527-547`)**: For any query `(u, v)` and any walk `π : u ↝ v`
in `P`, the relevant separator union `T.relevantSeps u v` (all separators on the path from
`LCA(u, v)` to the root) contains at least one vertex `s` lying on `π`. -/
theorem exists_mem_relevantSeps_of_walk [Fintype V] [DecidableEq V] (T : SeparatorTree V)
    {P : GeometricGraph V} {tau : ℕ} (hval : T.IsValid P tau) (hroot : T.verts = Finset.univ)
    {u v : V} (π : P.graph.Walk u v) :
    ∃ s ∈ T.relevantSeps u v, s ∈ π.support := by
  have hu : u ∈ T.verts := by rw [hroot]; exact Finset.mem_univ u
  have hv : v ∈ T.verts := by rw [hroot]; exact Finset.mem_univ v
  rcases exists_mem_relevantSeps_or_exit T hval hu hv π with h | ⟨w, -, hw_not⟩
  · exact h
  · rw [hroot] at hw_not; exact absurd (Finset.mem_univ w) hw_not

end SeparatorTree

/-! ### 3-Approximation via transit vertices (`main.tex:468-511, 581-588`) -/

/-- Candidate 3-approximation value for transit vertex `s` on an arbitrary query segment `p q`
with path endpoints `(u, v)` (`main.tex:422, 586`):
`max(D_{us}, D_{sv}) + max(max ‖u - p‖ ‖v - q‖, d(s, pq))`. -/
noncomputable def segTransitCand {V : Type*} (P : GeometricGraph V) (u v : V)
    (p q : Point2) (s : V) : WithTop ℝ :=
  max (minWalkFrechet P u s (segmentCurve (P.pos u) (P.pos s)))
      (minWalkFrechet P s v (segmentCurve (P.pos s) (P.pos v))) +
    ((max (max (dist (P.pos u) p) (dist (P.pos v) q)) (distPointToSegment (P.pos s) p q) : ℝ) :
      WithTop ℝ)

/-- Specialization of `segTransitCand` to vertex-to-vertex straight-path queries (`p = u, q = v`):
recovers `max(D_{us}, D_{sv}) + D'_s` verbatim (`main.tex:422, 473`). -/
theorem segTransitCand_vertices {V : Type*} (P : GeometricGraph V) (u v s : V) :
    segTransitCand P u v (P.pos u) (P.pos v) s =
      max (minWalkFrechet P u s (segmentCurve (P.pos u) (P.pos s)))
          (minWalkFrechet P s v (segmentCurve (P.pos s) (P.pos v))) +
        ((distPointToSegment (P.pos s) (P.pos u) (P.pos v) : ℝ) : WithTop ℝ) := by
  simp only [segTransitCand, dist_self, max_self,
    max_eq_right (distPointToSegment_nonneg (P.pos s) (P.pos u) (P.pos v))]

/-- Lower bound: for every transit vertex `s`, `minWalkFrechet P u v (pq) ≤ segTransitCand`. -/
theorem minWalkFrechet_le_segTransitCand {V : Type*} [Finite V] (P : GeometricGraph V)
    (u v : V) (p q : Point2) (s : V) :
    minWalkFrechet P u v (segmentCurve p q) ≤ segTransitCand P u v p q s := by
  by_cases h1 : P.graph.Reachable u s
  · by_cases h2 : P.graph.Reachable s v
    · obtain ⟨π₁, -, hπ₁⟩ := exists_optimal_isPath_segment P h1 (P.pos u) (P.pos s)
      obtain ⟨π₂, -, hπ₂⟩ := exists_optimal_isPath_segment P h2 (P.pos s) (P.pos v)
      obtain ⟨t, ht_mem, ht_dist⟩ := exists_mem_segment_dist_eq (P.pos s) p q
      have hcat := frechetDist_ofWalk_append_segment_le P π₁ π₂ p q ht_mem
      have hleft : frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve p t) ≤
          frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve (P.pos u) (P.pos s)) +
            max (dist (P.pos u) p) (dist (P.pos s) t) := by
        have htri := frechetDist_triangle
          (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π₁))
          (continuous_segmentCurve (P.pos u) (P.pos s)) (continuous_segmentCurve p t)
        rwa [frechetDist_segmentCurve] at htri
      have hright : frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve t q) ≤
          frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve (P.pos s) (P.pos v)) +
            max (dist (P.pos s) t) (dist (P.pos v) q) := by
        have htri := frechetDist_triangle
          (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π₂))
          (continuous_segmentCurve (P.pos s) (P.pos v)) (continuous_segmentCurve t q)
        rwa [frechetDist_segmentCurve] at htri
      set D' := max (max (dist (P.pos u) p) (dist (P.pos v) q)) (distPointToSegment (P.pos s) p q)
      have hD'1 : max (dist (P.pos u) p) (dist (P.pos s) t) ≤ D' := by
        dsimp only [D']; rw [← ht_dist]
        exact max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
      have hD'2 : max (dist (P.pos s) t) (dist (P.pos v) q) ≤ D' := by
        dsimp only [D']; rw [← ht_dist]
        exact max_le (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hcomb : frechetDist (PolygonalCurve.ofWalk P (π₁.append π₂)).eval (segmentCurve p q) ≤
          max (frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve (P.pos u) (P.pos s)))
              (frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve (P.pos s) (P.pos v))) +
            D' := by
        refine le_trans hcat (max_le ?_ ?_)
        · linarith [le_max_left
            (frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve (P.pos u) (P.pos s)))
            (frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve (P.pos s) (P.pos v)))]
        · linarith [le_max_right
            (frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve (P.pos u) (P.pos s)))
            (frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve (P.pos s) (P.pos v)))]
      calc minWalkFrechet P u v (segmentCurve p q)
          ≤ (frechetDist (PolygonalCurve.ofWalk P (π₁.append π₂)).eval (segmentCurve p q) :
              WithTop ℝ) := minWalkFrechet_le P (π₁.append π₂) (segmentCurve p q)
        _ ≤ ((max (frechetDist (PolygonalCurve.ofWalk P π₁).eval
                (segmentCurve (P.pos u) (P.pos s)))
              (frechetDist (PolygonalCurve.ofWalk P π₂).eval
                (segmentCurve (P.pos s) (P.pos v))) + D' : ℝ) : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr hcomb
        _ = segTransitCand P u v p q s := by
            simp only [segTransitCand, hπ₁, hπ₂, D', WithTop.coe_add, WithTop.coe_max]
    · simp [segTransitCand, minWalkFrechet_of_not_reachable P h2]
  · simp [segTransitCand, minWalkFrechet_of_not_reachable P h1]

/-- Upper bound: if `s` lies on a walk `π : u ↝ v` with `d_F(π, pq) ≤ opt`, then
`segTransitCand P u v p q s ≤ 3 * opt`. -/
theorem segTransitCand_le_three_mul {V : Type*} (P : GeometricGraph V) {u v s : V}
    (p q : Point2) (π : P.graph.Walk u v) (hs : s ∈ π.support) :
    segTransitCand P u v p q s ≤
      ((3 * frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) : ℝ) : WithTop ℝ) := by
  classical
  set opt := frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q)
  have hopt_nn : 0 ≤ opt := frechetDist_nonneg _ _
  let π₁ : P.graph.Walk u s := π.takeUntil s hs
  let π₂ : P.graph.Walk s v := π.dropUntil s hs
  have happ : π₁.append π₂ = π := SimpleGraph.Walk.take_spec π hs
  have h1 : minWalkFrechet P u s (segmentCurve (P.pos u) (P.pos s)) ≤ ((2 * opt : ℝ) : WithTop ℝ) ∧
      minWalkFrechet P s v (segmentCurve (P.pos s) (P.pos v)) ≤ ((2 * opt : ℝ) : WithTop ℝ) ∧
      max (max (dist (P.pos u) p) (dist (P.pos v) q)) (distPointToSegment (P.pos s) p q) ≤ opt := by
    have hup : dist (P.pos u) p ≤ opt := by
      have h0 := frechetDist_endpoints_le_left
        (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π)) (continuous_segmentCurve p q)
      rwa [ofWalk_eval_zero, segmentCurve_zero] at h0
    have hvq : dist (P.pos v) q ≤ opt := by
      have h0 := frechetDist_endpoints_le_right
        (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π)) (continuous_segmentCurve p q)
      rwa [ofWalk_eval_one, segmentCurve_one] at h0
    have hfor_eps : ∀ ε > 0,
        minWalkFrechet P u s (segmentCurve (P.pos u) (P.pos s)) ≤
          ((2 * (opt + ε) : ℝ) : WithTop ℝ) ∧
        minWalkFrechet P s v (segmentCurve (P.pos s) (P.pos v)) ≤
          ((2 * (opt + ε) : ℝ) : WithTop ℝ) ∧
        distPointToSegment (P.pos s) p q ≤ opt + ε := by
      intro ε hε
      have hlt : frechetDist (PolygonalCurve.ofWalk P (π₁.append π₂)).eval (segmentCurve p q) <
          opt + ε := by rw [happ]; linarith
      obtain ⟨r, hrs, hfr1, hfr2⟩ := exists_split_of_frechetDist_append_segment_lt P π₁ π₂ p q hlt
      refine ⟨?_, ?_, ?_⟩
      · refine le_trans (minWalkFrechet_le P π₁ _) (WithTop.coe_le_coe.mpr ?_)
        have htri := frechetDist_triangle
          (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π₁))
          (continuous_segmentCurve p (segmentCurve p q r))
          (continuous_segmentCurve (P.pos u) (P.pos s))
        rw [frechetDist_segmentCurve, dist_comm p (P.pos u),
          dist_comm (segmentCurve p q r) (P.pos s)] at htri
        have hmax : max (dist (P.pos u) p) (dist (P.pos s) (segmentCurve p q r)) ≤ opt + ε :=
          max_le (by linarith) hrs
        linarith
      · refine le_trans (minWalkFrechet_le P π₂ _) (WithTop.coe_le_coe.mpr ?_)
        have htri := frechetDist_triangle
          (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π₂))
          (continuous_segmentCurve (segmentCurve p q r) q)
          (continuous_segmentCurve (P.pos s) (P.pos v))
        rw [frechetDist_segmentCurve, dist_comm (segmentCurve p q r) (P.pos s),
          dist_comm q (P.pos v)] at htri
        have hmax : max (dist (P.pos s) (segmentCurve p q r)) (dist (P.pos v) q) ≤ opt + ε :=
          max_le hrs (by linarith)
        linarith
      · exact le_trans (distPointToSegment_le (segmentCurve_mem_segment p q r)) hrs
    refine ⟨?_, ?_,
      max_le (max_le hup hvq) (le_of_forall_pos_le_add fun ε hε ↦ (hfor_eps ε hε).2.2)⟩
    · rw [minWalkFrechet_of_reachable P ⟨π₁⟩, WithTop.coe_le_coe]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := (hfor_eps (ε / 2) (half_pos hε)).1
      rw [minWalkFrechet_of_reachable P ⟨π₁⟩, WithTop.coe_le_coe] at h
      linarith
    · rw [minWalkFrechet_of_reachable P ⟨π₂⟩, WithTop.coe_le_coe]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := (hfor_eps (ε / 2) (half_pos hε)).2.1
      rw [minWalkFrechet_of_reachable P ⟨π₂⟩, WithTop.coe_le_coe] at h
      linarith
  have hmax_le : max (minWalkFrechet P u s (segmentCurve (P.pos u) (P.pos s)))
      (minWalkFrechet P s v (segmentCurve (P.pos s) (P.pos v))) ≤ ((2 * opt : ℝ) : WithTop ℝ) :=
    max_le h1.1 h1.2.1
  calc segTransitCand P u v p q s
      ≤ ((2 * opt : ℝ) : WithTop ℝ) + ((opt : ℝ) : WithTop ℝ) :=
        add_le_add hmax_le (WithTop.coe_le_coe.mpr h1.2.2)
    _ = ((3 * opt : ℝ) : WithTop ℝ) := by rw [← WithTop.coe_add]; congr 1; ring

/-- Minimum of `f` over a finite candidate set `C` in `WithTop ℝ`. -/
noncomputable def minOverFinset {α : Type*} (C : Finset α) (f : α → WithTop ℝ) : WithTop ℝ :=
  C.fold min ⊤ f

theorem le_minOverFinset {α : Type*} {C : Finset α} {f : α → WithTop ℝ} {x : WithTop ℝ}
    (h : ∀ a ∈ C, x ≤ f a) : x ≤ minOverFinset C f := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [minOverFinset]
  | @insert a s ha ih =>
    rw [minOverFinset, Finset.fold_insert ha]
    exact le_min (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

theorem minOverFinset_le {α : Type*} {C : Finset α} {f : α → WithTop ℝ} {a : α} (ha : a ∈ C) :
    minOverFinset C f ≤ f a := by
  classical
  induction C using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty _)
  | @insert b s hb ih =>
    rw [minOverFinset, Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih has)

theorem exists_eq_of_minOverFinset_eq_coe {α : Type*} {C : Finset α} {f : α → WithTop ℝ} {b : ℝ}
    (h : minOverFinset C f = (b : WithTop ℝ)) : ∃ a ∈ C, f a = (b : WithTop ℝ) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [minOverFinset] at h
  | @insert a s ha ih =>
    rw [minOverFinset, Finset.fold_insert ha] at h
    rcases min_cases (f a) (minOverFinset s f) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact ⟨a, Finset.mem_insert_self a s, heq.symm.trans h⟩
    · obtain ⟨a', ha', ha'eq⟩ := ih (heq.symm.trans h)
      exact ⟨a', Finset.mem_insert_of_mem ha', ha'eq⟩

/-- **Unnumbered Lemma (`main.tex:468-511`) & arbitrary-segment generalization
(`main.tex:581-588`)**:
If the candidate transit set `C` contains a vertex `s` on an optimal path `π : u ↝ v` for segment
`p q`, then `D = min_{s' ∈ C} segTransitCand P u v p q s'` satisfies `opt ≤ D ≤ 3 * opt`. -/
theorem three_approx_of_transit_vertex_segment {V : Type*} [Finite V] (P : GeometricGraph V)
    {u v : V} (p q : Point2) (C : Finset V) (π : P.graph.Walk u v)
    {s : V} (hsC : s ∈ C) (hsπ : s ∈ π.support) :
    minWalkFrechet P u v (segmentCurve p q) ≤ minOverFinset C (segTransitCand P u v p q) ∧
    minOverFinset C (segTransitCand P u v p q) ≤
      ((3 * frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) : ℝ) : WithTop ℝ) :=
  ⟨le_minOverFinset fun s' _ ↦ minWalkFrechet_le_segTransitCand P u v p q s',
    le_trans (minOverFinset_le hsC) (segTransitCand_le_three_mul P p q π hsπ)⟩

/-- Exact specialization of the unnumbered Lemma at `main.tex:468-511` to straight-path queries
`p = P.pos u, q = P.pos v`. -/
theorem three_approx_of_transit_vertex {V : Type*} [Finite V] (P : GeometricGraph V)
    {u v : V} (C : Finset V) (π : P.graph.Walk u v)
    {s : V} (hsC : s ∈ C) (hsπ : s ∈ π.support) :
    let D := minOverFinset C fun s' ↦
      max (minWalkFrechet P u s' (segmentCurve (P.pos u) (P.pos s')))
          (minWalkFrechet P s' v (segmentCurve (P.pos s') (P.pos v))) +
        ((distPointToSegment (P.pos s') (P.pos u) (P.pos v) : ℝ) : WithTop ℝ)
    minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v)) ≤ D ∧
    D ≤ ((3 * frechetDist (PolygonalCurve.ofWalk P π).eval
      (segmentCurve (P.pos u) (P.pos v)) : ℝ) : WithTop ℝ) := by
  have h := three_approx_of_transit_vertex_segment P (P.pos u) (P.pos v) C π hsC hsπ
  have hfun : segTransitCand P u v (P.pos u) (P.pos v) = fun s' ↦
      max (minWalkFrechet P u s' (segmentCurve (P.pos u) (P.pos s')))
          (minWalkFrechet P s' v (segmentCurve (P.pos s') (P.pos v))) +
        ((distPointToSegment (P.pos s') (P.pos u) (P.pos v) : ℝ) : WithTop ℝ) :=
    funext fun s' ↦ segTransitCand_vertices P u v s'
  rwa [hfun] at h

/-! ### Straight-path data structure (`thm:sp`, `main.tex:551-557`) -/

/-- Concrete data structure for Section 3 (`prob:sp`, `thm:sp`, `main.tex:366-457`).
Stores a valid hierarchical balanced separator tree `tree` covering all vertices and the exact
precomputed single-segment Fréchet distance `storedDist u s = D_{us}` for every transit pair. -/
structure StraightPathDS {V : Type*} [Fintype V] [DecidableEq V] (P : GeometricGraph V) where
  /-- Hierarchical balanced separator tree with `tree.verts = Finset.univ`. -/
  tree : SeparatorTree V
  /-- Exact root coverage invariant `tree.verts = Finset.univ`. -/
  root_eq : tree.verts = Finset.univ
  /-- Every walk `π : u ↝ v` visits at least one relevant transit vertex in `tree.relevantSeps u v`.
  -/
  exists_transit : ∀ {u v : V} (π : P.graph.Walk u v), ∃ s ∈ tree.relevantSeps u v, s ∈ π.support
  /-- Precomputed straight-path distance table `D_{us}` for transit pairs `(u, s)`. -/
  storedDist : V → V → WithTop ℝ
  /-- Faithfulness of the stored transit-pair table. -/
  storedDist_eq : ∀ u s : V,
    storedDist u s = minWalkFrechet P u s (segmentCurve (P.pos u) (P.pos s))

namespace StraightPathDS

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V}

/-- Total space used: `|V|` node pointers plus one constant-size entry per transit pair
(`main.tex:451-456`). -/
def space (ds : StraightPathDS P) : ℕ :=
  Fintype.card V + ds.tree.transitPairs

/-- Number of single-segment graph-walk Fréchet calls (`segFrechetDecide` / Lemma 4.3) made
during preprocessing (`main.tex:399-402, 439-448`). -/
def segFrechetCalls (ds : StraightPathDS P) : ℕ :=
  ds.tree.transitPairs

theorem space_eq (ds : StraightPathDS P) :
    ds.space = Fintype.card V + ds.tree.transitPairs := by
  rfl

theorem segFrechetCalls_eq (ds : StraightPathDS P) :
    ds.segFrechetCalls = ds.tree.transitPairs := by
  rfl

/-- Distance query for an arbitrary query segment `p q` and fixed endpoints `u, v ∈ V`
(`main.tex:581-588`). -/
noncomputable def querySegment (ds : StraightPathDS P) (u v : V) (p q : Point2) : WithTop ℝ :=
  minOverFinset (ds.tree.relevantSeps u v) fun s ↦
    max (ds.storedDist u s) (ds.storedDist v s) +
      ((max (max (dist (P.pos u) p) (dist (P.pos v) q)) (distPointToSegment (P.pos s) p q) : ℝ) :
        WithTop ℝ)

/-- Straight-path distance query for vertex pair `(u, v)` (`prob:sp`, `main.tex:406-423`). -/
noncomputable def query (ds : StraightPathDS P) (u v : V) : WithTop ℝ :=
  ds.querySegment u v (P.pos u) (P.pos v)

/-- Query step count: tree lookup plus one `O(1)` evaluation per relevant transit vertex
(`main.tex:426-435`). -/
def querySteps (ds : StraightPathDS P) (u v : V) : ℕ :=
  ds.tree.querySteps u v

theorem querySegment_eq_minOverFinset (ds : StraightPathDS P) (u v : V) (p q : Point2) :
    ds.querySegment u v p q =
      minOverFinset (ds.tree.relevantSeps u v) (segTransitCand P u v p q) := by
  simp only [querySegment]
  congr 1
  funext s
  rw [ds.storedDist_eq u s, ds.storedDist_eq v s,
    minWalkFrechet_segment_reverse P s v (P.pos s) (P.pos v)]
  rfl

theorem query_eq_minOverFinset (ds : StraightPathDS P) (u v : V) :
    ds.query u v = minOverFinset (ds.tree.relevantSeps u v) fun s ↦
      max (minWalkFrechet P u s (segmentCurve (P.pos u) (P.pos s)))
          (minWalkFrechet P s v (segmentCurve (P.pos s) (P.pos v))) +
        ((distPointToSegment (P.pos s) (P.pos u) (P.pos v) : ℝ) : WithTop ℝ) := by
  rw [query, querySegment_eq_minOverFinset]
  congr 1
  funext s
  exact segTransitCand_vertices P u v s

end StraightPathDS

/-- **Theorem 8 (`thm:sp`, `main.tex:551-557`)** together with the arbitrary-segment
3-approximation (`main.tex:581-588`):
Given a `τ`-lanky geometric graph `P` of complexity `n` (`1 ≤ τ`, `2 ≤ |V|`), we construct a
concrete `StraightPathDS P` using `O(τ n √n)` space and `O(τ n^{3/2})` single-segment Fréchet
preprocessing calls (hence `O(τ n^{5/2} log n)` preprocessing time) that answers both straight-path
and arbitrary-segment fixed-endpoint 3-approximation queries in `O(τ √n)` steps. -/
theorem theorem_straight_path_queries {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (htau : 1 ≤ tau) (hn : 2 ≤ Fintype.card V) :
    ∃ ds : StraightPathDS P,
      (∀ u v : V, ∀ p q : Point2,
        minWalkFrechet P u v (segmentCurve p q) ≤ ds.querySegment u v p q ∧
        (∀ d : ℝ, minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
          ds.querySegment u v p q ≤ ((3 * d : ℝ) : WithTop ℝ)) ∧
        (¬ P.graph.Reachable u v → ds.querySegment u v p q = ⊤)) ∧
      (∀ u v : V,
        minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v)) ≤ ds.query u v ∧
        (∀ d : ℝ, minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v)) = (d : WithTop ℝ) →
          ds.query u v ≤ ((3 * d : ℝ) : WithTop ℝ))) ∧
      (ds.space : ℝ) ≤ 1680001 * (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity ∧
      (ds.segFrechetCalls : ℝ) ≤
        1680000 * (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity ∧
      (∀ u v : V, (ds.querySteps u v : ℝ) ≤ 1680010 * (tau : ℝ) * Real.sqrt P.complexity) := by
  obtain ⟨T, hT_root, hT_val⟩ := SeparatorTree.exists_valid P hlanky Finset.univ
  let ds : StraightPathDS P :=
    { tree := T
      root_eq := hT_root
      exists_transit := fun π ↦ T.exists_mem_relevantSeps_of_walk hT_val hT_root π
      storedDist := fun u s ↦ minWalkFrechet P u s (segmentCurve (P.pos u) (P.pos s))
      storedDist_eq := fun _ _ ↦ rfl }
  have hcard_le_comp : Fintype.card V ≤ P.complexity := by
    rw [GeometricGraph.complexity_eq]; omega
  have hcard_le_compR : (Fintype.card V : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast hcard_le_comp
  have hsqrt_le : Real.sqrt (Fintype.card V) ≤ Real.sqrt P.complexity :=
    Real.sqrt_le_sqrt hcard_le_compR
  have hsqrt_ge1 : 1 ≤ Real.sqrt P.complexity := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (2 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast (le_trans hn hcard_le_comp)
    linarith
  have htauR : (1 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast htau
  have hTpairs : (T.transitPairs : ℝ) ≤
      1680000 * (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity := by
    have h1 := T.transitPairs_le hT_val htau
    rw [hT_root, Finset.card_univ] at h1
    have hmul : (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ≤
        (P.complexity : ℝ) * Real.sqrt P.complexity :=
      mul_le_mul hcard_le_compR hsqrt_le (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    calc (T.transitPairs : ℝ)
        ≤ 1680000 * (tau : ℝ) * ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) := by
          linarith
      _ ≤ 1680000 * (tau : ℝ) * ((P.complexity : ℝ) * Real.sqrt P.complexity) := by gcongr
      _ = 1680000 * (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity := by ring
  have hseg : ∀ u v : V, ∀ p q : Point2,
      minWalkFrechet P u v (segmentCurve p q) ≤ ds.querySegment u v p q ∧
      (∀ d : ℝ, minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
        ds.querySegment u v p q ≤ ((3 * d : ℝ) : WithTop ℝ)) ∧
      (¬ P.graph.Reachable u v → ds.querySegment u v p q = ⊤) := by
    intro u v p q
    rw [ds.querySegment_eq_minOverFinset]
    have hlo : minWalkFrechet P u v (segmentCurve p q) ≤
        minOverFinset (T.relevantSeps u v) (segTransitCand P u v p q) :=
      le_minOverFinset fun s' _ ↦ minWalkFrechet_le_segTransitCand P u v p q s'
    refine ⟨hlo, ?_, ?_⟩
    · intro d hd
      have hr : P.graph.Reachable u v := by
        by_contra hnr
        rw [minWalkFrechet_of_not_reachable P hnr] at hd
        exact WithTop.top_ne_coe hd
      obtain ⟨π, -, hπ⟩ := exists_optimal_isPath_segment P hr p q
      obtain ⟨s, hsC, hsπ⟩ := T.exists_mem_relevantSeps_of_walk hT_val hT_root π
      have hup := (three_approx_of_transit_vertex_segment P p q (T.relevantSeps u v) π hsC hsπ).2
      have hdeq : frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) = d :=
        WithTop.coe_injective (hπ.symm.trans hd)
      rwa [hdeq] at hup
    · intro hnr
      rw [minWalkFrechet_of_not_reachable P hnr] at hlo
      exact top_unique hlo
  refine ⟨ds, hseg,
    fun u v ↦ ⟨(hseg u v (P.pos u) (P.pos v)).1, (hseg u v (P.pos u) (P.pos v)).2.1⟩,
    ?_, hTpairs, ?_⟩
  · change ((Fintype.card V + T.transitPairs : ℕ) : ℝ) ≤ _
    push_cast
    have hV : (Fintype.card V : ℝ) ≤ (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity := by
      have hts : (1 : ℝ) ≤ (tau : ℝ) * Real.sqrt P.complexity :=
        one_le_mul_of_one_le_of_one_le htauR hsqrt_ge1
      have h1 : (P.complexity : ℝ) ≤ (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity := by
        calc (P.complexity : ℝ) = (P.complexity : ℝ) * 1 := (mul_one _).symm
          _ ≤ (P.complexity : ℝ) * ((tau : ℝ) * Real.sqrt P.complexity) :=
            mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg _)
          _ = (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity := by ring
      linarith
    linarith
  · intro u v
    have h1 := T.querySteps_le hT_val htau (by rw [hT_root, Finset.card_univ]; omega) u v
    rw [hT_root, Finset.card_univ] at h1
    calc (ds.querySteps u v : ℝ)
        ≤ 1680010 * (tau : ℝ) * Real.sqrt (Fintype.card V) := h1
      _ ≤ 1680010 * (tau : ℝ) * Real.sqrt P.complexity := by gcongr

end Papers.arxiv_2407_19304
