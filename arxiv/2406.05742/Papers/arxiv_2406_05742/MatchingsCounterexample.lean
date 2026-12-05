module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.MatchingsBase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Refutation of Section 4.1 Theorem, Part (b)

This module proves that **Section 4.1 Theorem, Part (b)** of *A Little Aggression Goes a Long Way*
(`arXiv:2406.05742`, `main.tex:620-626`) is false: on `matchingGraph 6` (a disjoint union of `N = 6`
edges) with Raj having `T_R = 12 = N + 6` troops and Lata having `T_L = 11 < T_R` troops, Raj does
*not* have a strongly winning strategy (`¬ HasStrongWinningStrategy (matchingGraph 6) 11 12 .raj`).

The proof constructs an explicit finite-state defense for Lata maintaining at most one half-filled
edge on Raj's turn (classified into four tags `L1`, `L2`, `R2`, `R3`) and verifies a 5-layer
upper-bound certificate by pure kernel reduction (`decide`, zero `native_decide`) showing that Lata
always keeps `territories g₂ - territories g₁ ≤ 1`, independent of tie-breaking.

## Main results

* `Papers.arxiv_2406_05742.lata_guard_strongWin_six_edges_eleven_twelve`: Lata has a strategy on
  `matchingGraph 6` with budgets `(11, 12)` preventing a strong win by Raj.
* `Papers.arxiv_2406_05742.not_raj_strongWinningStrategy_six_edges_eleven_twelve`: Case-2
  refutation of Section 4.1 Theorem, Part (b) on `matchingGraph 6` with `T_L = 11, T_R = 12`.
* `Papers.arxiv_2406_05742.not_raj_strongWinningStrategy_of_isPerfectMatching_six_edges`:
  transfer to any finite perfect matching on 12 vertices.

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

/-! ### Finite-state defense certificate for `(N = 6, T_L = 11, T_R = 12)` -/

private inductive HalfTag where
  | l1
  | l2
  | r2
  | r3
  deriving DecidableEq, Repr

private def rajEndUB (e : ℕ) (tag : HalfTag) (tr : ℕ) : Int :=
  match tag with
  | .l1 =>
      let b0 : Int := -1 + (min tr (2 * e) : Int)
      let b1 : Int := if 1 ≤ tr then (min (tr - 1) (2 * e) : Int) else b0
      let b2 : Int := if 2 ≤ tr then 1 + (min (tr - 2) (2 * e) : Int) else b1
      max b0 (max b1 b2)
  | .l2 =>
      let b0 : Int := -1 + (min tr (2 * e) : Int)
      let b1 : Int := if 2 ≤ tr then (min (tr - 2) (2 * e) : Int) else b0
      let b2 : Int := if 3 ≤ tr then 1 + (min (tr - 3) (2 * e) : Int) else b1
      max b0 (max b1 b2)
  | .r2 | .r3 => 1 + (min tr (2 * e + 1) : Int)

private def lataEndUB (e : ℕ) (tag : HalfTag) (tl : ℕ) : Int :=
  match tag with
  | .l1 | .l2 => -((1 + min tl (2 * e + 1) : ℕ) : Int)
  | .r2 =>
      let fill := min tl (2 * e)
      let rem := tl - fill
      if 3 ≤ rem then -(fill : Int) - 1
      else if 2 ≤ rem then -(fill : Int)
      else 1 - (fill : Int)
  | .r3 => 1 - (min tl (2 * e) : Int)

private def closeDelta (tag : HalfTag) (kv : ℕ) : Int :=
  match tag with
  | .l1 => if kv = 1 then 0 else 1
  | .l2 => if kv = 1 then -1 else if kv = 2 then 0 else 1
  | .r2 | .r3 => 2

private def lataReplyEmpty (e tl tr : ℕ) : HalfTag × ℕ :=
  if 2 ≤ tl ∧ e < tl ∧ 2 * e < tl + tr then (.l2, 2) else (.l1, 1)

private def lataReplyTwo (e1 : ℕ) (tag : HalfTag) (kv tl tr1 : ℕ) : Int × HalfTag × ℕ × Bool :=
  if kv = 1 then
    if 2 ≤ tl ∧ (e1 = 0 ∨ (2 * e1 + 2 < tl + tr1 ∧
        (2 < tl ∨ tr1 ≤ 1 ∨ tag = .r2 ∨ tag = .r3))) then
      (-1, tag, 2, true)
    else
      (0, tag, 1, true)
  else if e1 = 0 ∧ kv = 2 ∧ 2 ≤ tl then
    (0, tag, 2, true)
  else if tag = .l1 ∨ tag = .l2 then
    (-2, if kv = 2 then .r2 else .r3, 1, false)
  else if tag = .r2 ∧ 2 ≤ tl then
    (0, if kv = 2 then .r2 else .r3, 2, false)
  else if kv = 2 ∧ 2 ≤ tl then
    (0, tag, 2, true)
  else
    (1, tag, 1, true)

private def boundRow (e : ℕ) (tag : HalfTag) (tl : ℕ) : List Int :=
  match e, tag, tl with
  | 0, .l2, 1 => [-1, 0, 1, 1, 1]
  | 0, .l2, 2 => [-1]
  | 0, .r2, 1 => [2, 2, 2, 2, 2]
  | 0, .r2, 2 => [2, 2]
  | 0, .r3, 1 => [2, 2, 2, 2]
  | 0, .r3, 2 => [2, 2, 2]
  | 1, .l1, 2 => [-2]
  | 1, .l2, 1 => [-1, -1, 0, 1, 2, 2, 2, 2]
  | 1, .l2, 2 => [-2, -1, -1, 0, 1, 2, 2]
  | 1, .l2, 3 => [-3, -2, -1, 0, 1, 1]
  | 1, .l2, 4 => [-3, -2]
  | 1, .r2, 2 => [0, 1, 2, 3, 3, 3, 3]
  | 1, .r2, 3 => [0, 1, 2, 2, 3, 3]
  | 1, .r2, 4 => [0, 1, 2]
  | 1, .r3, 2 => [0, 1, 2, 3, 3, 3]
  | 1, .r3, 3 => [0, 1, 2, 3, 3]
  | 1, .r3, 4 => [0, 1, 2]
  | 2, .l1, 4 => [-4]
  | 2, .l2, 3 => [-3, -2, -2, -1, 0, 1, 2, 3, 3]
  | 2, .l2, 4 => [-4, -3, -2, -1, 0, 0, 1, 2]
  | 2, .l2, 5 => [-5, -4, -2, -1, 0]
  | 2, .r2, 4 => [-1, 0, 1, 1, 2, 3, 4, 4]
  | 2, .r2, 5 => [-2, -1, 0, 1, 2, 3, 3]
  | 2, .r3, 4 => [-1, 0, 1, 1, 2, 3, 4]
  | 2, .r3, 5 => [-2, -1, 0, 1, 2, 3]
  | 2, .r3, 6 => [-2, -1, 0]
  | 3, .l1, 6 => [-6]
  | 3, .l2, 5 => [-5, -4, -3, -2, -1, -1, 0, 1, 2, 3]
  | 3, .l2, 6 => [-6, -5, -4, -3, -2, -1, 0, 1, 1]
  | 3, .r2, 6 => [-3, -2, -1, 0, 1, 2, 2, 3, 4]
  | 3, .r3, 6 => [-3, -2, -1, 0, 1, 2, 2, 3]
  | 3, .r3, 7 => [-4, -3, -2, 0, 1, 2]
  | 4, .l1, 8 => [-8]
  | 4, .l2, 7 => [-7, -6, -5, -4, -3, -2, -1, 0, 0, 1, 2]
  | 4, .l2, 8 => [-8]
  | 4, .r2, 8 => [-5, -4, -3, -2, -1, 0, 1, 2, 3, 3]
  | 4, .r3, 8 => [-5, -4, -3, -2, -1, 0, 1, 2, 3]
  | 5, .l2, 9 => [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 1]
  | _, _, _ => []

private def bound (e : ℕ) (tag : HalfTag) (tl tr : ℕ) : Int :=
  if tl = 0 then rajEndUB e tag tr
  else if tr = 0 then lataEndUB e tag tl
  else (boundRow e tag tl).getD (tr - 1) 100

private def checkClose (e : ℕ) (tag : HalfTag) (tl tr kv : ℕ) (b : Int) : Bool :=
  if tr < kv then true
  else
    let d := closeDelta tag kv
    let tr1 := tr - kv
    if e = 0 then decide (d ≤ b)
    else if tr1 = 0 then decide (d - (min tl (2 * e) : Int) ≤ b)
    else if e = 1 ∧ tr1 ≤ tl then decide (d + (if tl = tr1 then 0 else -1) ≤ b)
    else
      let (nt, lkv) := lataReplyEmpty e tl tr1
      decide (lkv ≤ tl ∧ d + bound (e - 1) nt (tl - lkv) tr1 ≤ b)

private def checkEmpty (e : ℕ) (tag : HalfTag) (tl tr kv : ℕ) (b : Int) : Bool :=
  if e = 0 ∨ tr < kv then true
  else
    let tr1 := tr - kv
    let e1 := e - 1
    let (d, nt, lkv, _) := lataReplyTwo e1 tag kv tl tr1
    decide (lkv ≤ tl ∧ d + bound e1 nt (tl - lkv) tr1 ≤ b)

private def checkState (e : ℕ) (tag : HalfTag) (tl tr : ℕ) : Bool :=
  if tl = 0 ∨ tr = 0 then true
  else
    let b := bound e tag tl tr
    if 50 ≤ b then true
    else
      decide (bound e tag tl (tr - 1) ≤ b) &&
      checkClose e tag tl tr 1 b &&
      checkClose e tag tl tr 2 b &&
      checkClose e tag tl tr 3 b &&
      checkEmpty e tag tl tr 1 b &&
      checkEmpty e tag tl tr 2 b &&
      checkEmpty e tag tl tr 3 b

private def checkAll : Bool :=
  (List.range 6).all fun e =>
    ([HalfTag.l1, .l2, .r2, .r3]).all fun tag =>
      (List.range 12).all fun tl =>
        (List.range 13).all fun tr =>
          checkState e tag tl tr

private theorem checkAll_true : checkAll = true := by decide

private theorem checkState_valid {e : ℕ} {tag : HalfTag} {tl tr : ℕ}
    (he : e < 6) (htl : tl < 12) (htr : tr < 13) :
    checkState e tag tl tr = true := by
  have h1 := List.all_eq_true.mp checkAll_true e (List.mem_range.mpr he)
  have htag : tag ∈ ([HalfTag.l1, .l2, .r2, .r3] : List HalfTag) := by cases tag <;> simp
  have h2 := List.all_eq_true.mp h1 tag htag
  have h3 := List.all_eq_true.mp h2 tl (List.mem_range.mpr htl)
  exact List.all_eq_true.mp h3 tr (List.mem_range.mpr htr)

private theorem bound_mono_tr {e : ℕ} {tag : HalfTag} {tl : ℕ}
    (he : e < 6) (htl : tl < 12) (htl_pos : 0 < tl) :
    ∀ {r₁ r₂ : ℕ}, r₂ < 13 → r₁ ≤ r₂ → bound e tag tl r₂ < 50 →
      bound e tag tl r₁ ≤ bound e tag tl r₂ ∧ bound e tag tl r₁ < 50 := by
  intro r₁ r₂ hr₂ hle hb
  induction r₂ with
  | zero =>
      have hr1 : r₁ = 0 := by omega
      subst hr1; exact ⟨le_rfl, hb⟩
  | succ r₂' ih =>
      by_cases heq : r₁ = r₂' + 1
      · subst heq; exact ⟨le_rfl, hb⟩
      · have hst := checkState_valid (tag := tag) he htl hr₂
        simp only [checkState, show tl ≠ 0 by omega, Nat.add_one_ne_zero, or_self, ↓reduceIte,
          show ¬ 50 ≤ bound e tag tl (r₂' + 1) by omega, Bool.and_eq_true, decide_eq_true_eq,
          Nat.add_sub_cancel] at hst
        have hstep : bound e tag tl r₂' ≤ bound e tag tl (r₂' + 1) := hst.1.1.1.1.1.1
        have hprev := ih (by omega) (by omega) (by omega)
        exact ⟨le_trans hprev.1 hstep, hprev.2⟩

private theorem bound_start : bound 5 .l2 9 12 = 1 := rfl

private theorem closeDelta_ge_neg_one (tag : HalfTag) (kv : ℕ) : -1 ≤ closeDelta tag kv := by
  cases tag <;> simp only [closeDelta] <;> omega

private theorem lataReplyTwo_delta_ge (e1 : ℕ) (tag : HalfTag) (kv tl tr1 : ℕ) :
    -2 ≤ (lataReplyTwo e1 tag kv tl tr1).1 := by
  unfold lataReplyTwo
  split_ifs <;> omega

private theorem lataReplyTwo_closeNew_true {e1 : ℕ} {tag : HalfTag} {kv tl tr1 : ℕ}
    (hkv : 1 ≤ kv) (hcn : (lataReplyTwo e1 tag kv tl tr1).2.2.2 = true) :
    let r2 := lataReplyTwo e1 tag kv tl tr1
    (kv = 1 ∧ r2.2.1 = tag ∧ ((r2.2.2.1 = 2 ∧ r2.1 = -1) ∨ (r2.2.2.1 = 1 ∧ r2.1 = 0))) ∨
    (kv = 2 ∧ r2.2.1 = tag ∧ r2.2.2.1 = 2 ∧ r2.1 = 0) ∨
    (2 ≤ kv ∧ r2.2.1 = tag ∧ r2.2.2.1 = 1 ∧ r2.1 = 1) := by
  dsimp only [lataReplyTwo] at hcn ⊢
  split_ifs at hcn ⊢ <;> simp_all; omega

private theorem lataReplyTwo_closeNew_false {e1 : ℕ} {tag : HalfTag} {kv tl tr1 : ℕ}
    (hkv : 1 ≤ kv) (hcn : ¬ (lataReplyTwo e1 tag kv tl tr1).2.2.2 = true) :
    let r2 := lataReplyTwo e1 tag kv tl tr1
    2 ≤ kv ∧ r2.2.1 = (if kv = 2 then .r2 else .r3) ∧
      (((tag = .l1 ∨ tag = .l2) ∧ r2.2.2.1 = 1 ∧ r2.1 = -2) ∨
        (tag = .r2 ∧ r2.2.2.1 = 2 ∧ r2.1 = 0)) := by
  dsimp only [lataReplyTwo] at hcn ⊢
  split_ifs at hcn ⊢ <;> simp_all <;> omega

/-! ### Board representation and edge-difference algebra -/

private def edgeDiff {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (i : Fin m) : Int :=
  (edgeSurvR f₁ f₂ i : Int) - (edgeSurvL f₁ f₂ i : Int)

private def totalDiff {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) : Int :=
  (matchingSurvR f₁ f₂ : Int) - (matchingSurvL f₁ f₂ : Int)

private def baseDiff {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (h₀ : Fin m) : Int :=
  ∑ j ∈ Finset.univ.erase h₀, edgeDiff f₁ f₂ j

private theorem nat_cast_sum_int {α : Type*} (s : Finset α) (g : α → ℕ) :
    ((∑ x ∈ s, g x : ℕ) : Int) = ∑ x ∈ s, (g x : Int) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem totalDiff_eq_sum {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) :
    totalDiff f₁ f₂ = ∑ j : Fin m, edgeDiff f₁ f₂ j := by
  unfold totalDiff edgeDiff; simp only [matchingSurvR_eq_sum, matchingSurvL_eq_sum]
  rw [nat_cast_sum_int, nat_cast_sum_int, Finset.sum_sub_distrib]

private theorem totalDiff_eq_baseDiff_add {m : ℕ} (f₁ f₂ : Fin m × Bool → ℕ) (h₀ : Fin m) :
    totalDiff f₁ f₂ = baseDiff f₁ f₂ h₀ + edgeDiff f₁ f₂ h₀ := by
  rw [totalDiff_eq_sum, baseDiff, add_comm]
  exact (Finset.add_sum_erase Finset.univ (edgeDiff f₁ f₂) (Finset.mem_univ h₀)).symm

private theorem edgeDiff_zero_of_empty {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {i : Fin m}
    (he : IsEmptyEdge f₁ f₂ i) : edgeDiff f₁ f₂ i = 0 := by
  simp [edgeDiff, edgeSurvL_zero_of_empty he, edgeSurvR_zero_of_empty he]

private def HalfEdgeMatches {m : ℕ} (tag : HalfTag) (h₀ : Fin m) (b₀ : Bool)
    (f₁ f₂ : Fin m × Bool → ℕ) : Prop :=
  IsEmptyVertex f₁ f₂ (h₀, !b₀) ∧
  match tag with
  | .l1 => f₁ (h₀, b₀) = 1 ∧ f₂ (h₀, b₀) = 0
  | .l2 => f₁ (h₀, b₀) = 2 ∧ f₂ (h₀, b₀) = 0
  | .r2 => f₁ (h₀, b₀) = 0 ∧ f₂ (h₀, b₀) = 2
  | .r3 => f₁ (h₀, b₀) = 0 ∧ 3 ≤ f₂ (h₀, b₀)

private def ValidHalfBoard {m : ℕ} (e : ℕ) (tag : HalfTag) (h₀ : Fin m) (b₀ : Bool)
    (f₁ f₂ : Fin m × Bool → ℕ) : Prop :=
  (emptyEdges f₁ f₂).card = e ∧
  HalfEdgeMatches tag h₀ b₀ f₁ f₂ ∧
  ∀ j : Fin m, j ≠ h₀ →
    IsEmptyEdge f₁ f₂ j ∨ (¬ IsEmptyVertex f₁ f₂ (j, false) ∧ ¬ IsEmptyVertex f₁ f₂ (j, true))

private theorem halfEdge_not_mem_emptyEdges {m : ℕ} {e : ℕ} {tag : HalfTag} {h₀ : Fin m}
    {b₀ : Bool} {f₁ f₂ : Fin m × Bool → ℕ} (hv : ValidHalfBoard e tag h₀ b₀ f₁ f₂) :
    h₀ ∉ emptyEdges f₁ f₂ := by
  rw [mem_emptyEdges_iff]
  intro he
  rcases hv.2.1 with ⟨_, htag⟩
  cases tag <;> cases b₀ <;> simp only [isEmptyEdge_iff, isEmptyVertex_iff] at he <;> omega

private theorem empty_vertex_cases {m : ℕ} {e : ℕ} {tag : HalfTag} {h₀ : Fin m} {b₀ : Bool}
    {f₁ f₂ : Fin m × Bool → ℕ} (hv : ValidHalfBoard e tag h₀ b₀ f₁ f₂)
    {v : Fin m × Bool} (he : IsEmptyVertex f₁ f₂ v) :
    v = (h₀, !b₀) ∨ (v.1 ∈ emptyEdges f₁ f₂ ∧ v.1 ≠ h₀) := by
  rcases v with ⟨j, c⟩
  by_cases hj : j = h₀
  · subst j
    left
    by_cases hc : c = !b₀
    · rw [hc]
    · have hcb : c = b₀ := by cases b₀ <;> cases c <;> simp_all
      subst c
      rcases hv.2.1 with ⟨_, htag⟩
      cases tag <;> simp only [isEmptyVertex_iff] at he <;> omega
  · right
    rcases hv.2.2 j hj with h | ⟨h1, h2⟩
    · exact ⟨mem_emptyEdges_iff.mpr h, hj⟩
    · cases c
      · exact (h1 he).elim
      · exact (h2 he).elim

private theorem emptyVerts_eq_insert {m : ℕ} {e : ℕ} {tag : HalfTag} {h₀ : Fin m} {b₀ : Bool}
    {f₁ f₂ : Fin m × Bool → ℕ} (hv : ValidHalfBoard e tag h₀ b₀ f₁ f₂) :
    (Finset.univ.filter fun v : Fin m × Bool => f₁ v = 0 ∧ f₂ v = 0) =
      insert (h₀, !b₀) (emptyEdges f₁ f₂ ×ˢ (Finset.univ : Finset Bool)) := by
  ext ⟨j, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_product, and_true, mem_emptyEdges_iff]
  constructor
  · intro he
    rcases empty_vertex_cases hv he with h | ⟨hj, _⟩
    · exact Or.inl h
    · exact Or.inr (mem_emptyEdges_iff.mp hj)
  · rintro (h | hj)
    · rw [h]; exact hv.2.1.1
    · cases c
      · exact hj.1
      · exact hj.2

private theorem emptyVerts_outside_eq_prod {m : ℕ} {e : ℕ} {tag : HalfTag} {h₀ : Fin m} {b₀ : Bool}
    {f₁ f₂ : Fin m × Bool → ℕ} (hv : ValidHalfBoard e tag h₀ b₀ f₁ f₂) :
    (Finset.univ.filter fun v : Fin m × Bool => v.1 ≠ h₀ ∧ f₁ v = 0 ∧ f₂ v = 0) =
      emptyEdges f₁ f₂ ×ˢ (Finset.univ : Finset Bool) := by
  ext ⟨j, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
    mem_emptyEdges_iff]
  constructor
  · rintro ⟨hj, h1, h2⟩
    rcases empty_vertex_cases hv ⟨h1, h2⟩ with h | ⟨hmem, _⟩
    · exact (hj (congrArg Prod.fst h)).elim
    · exact mem_emptyEdges_iff.mp hmem
  · intro hje
    refine ⟨fun h => halfEdge_not_mem_emptyEdges hv (h ▸ mem_emptyEdges_iff.mpr hje), ?_⟩
    cases c
    · exact hje.1
    · exact hje.2

private theorem edgeDiff_close_half {m : ℕ} {tag : HalfTag} {h₀ : Fin m} {b₀ : Bool}
    {f₁ f₂ : Fin m × Bool → ℕ} (hm : HalfEdgeMatches tag h₀ b₀ f₁ f₂) {kv : ℕ} (hkv : 0 < kv) :
    edgeDiff f₁ (placeAt f₂ (h₀, !b₀) kv) h₀ = closeDelta tag (min kv 3) := by
  rcases hm with ⟨⟨h1, _⟩, htag⟩
  unfold edgeDiff closeDelta; simp only [edgeSurvR_eq, edgeSurvL_eq]
  cases tag <;> cases b₀ <;>
    simp only [Bool.not_false, Bool.not_true] at h1 ⊢ <;>
    simp [placeAt_apply, h1, htag.1, htag.2, hkv] <;>
    split_ifs <;> omega

private theorem pairedBoard_after_close_half {m : ℕ} {e : ℕ} {tag : HalfTag} {h₀ : Fin m}
    {b₀ : Bool} {f₁ f₂ : Fin m × Bool → ℕ} (hv : ValidHalfBoard e tag h₀ b₀ f₁ f₂)
    {kv : ℕ} (hkv : 0 < kv) :
    let f₂' := placeAt f₂ (h₀, !b₀) kv
    PairedBoard f₁ f₂' ∧ (emptyEdges f₁ f₂').card = e ∧
    totalDiff f₁ f₂' = baseDiff f₁ f₂ h₀ + closeDelta tag (min kv 3) := by
  intro f₂'
  have hne : ∀ j, j ≠ h₀ →
      edgeDiff f₁ f₂' j = edgeDiff f₁ f₂ j ∧
      (IsEmptyEdge f₁ f₂' j ↔ IsEmptyEdge f₁ f₂ j) ∧
      (IsEmptyVertex f₁ f₂' (j, false) ↔ IsEmptyVertex f₁ f₂ (j, false)) ∧
      (IsEmptyVertex f₁ f₂' (j, true) ↔ IsEmptyVertex f₁ f₂ (j, true)) := by
    intro j hj
    have h1 : (j, false) ≠ (h₀, !b₀) := fun h => hj (congrArg Prod.fst h)
    have h2 : (j, true) ≠ (h₀, !b₀) := fun h => hj (congrArg Prod.fst h)
    simp [f₂', edgeDiff, edgeSurvL_eq, edgeSurvR_eq, isEmptyEdge_iff, isEmptyVertex_iff,
      placeAt_of_ne _ h1, placeAt_of_ne _ h2]
  have hbase : baseDiff f₁ f₂' h₀ = baseDiff f₁ f₂ h₀ :=
    Finset.sum_congr rfl fun j hj => (hne j (Finset.ne_of_mem_erase hj)).1
  have hfull : ¬ IsEmptyVertex f₁ f₂' (h₀, false) ∧ ¬ IsEmptyVertex f₁ f₂' (h₀, true) := by
    rcases hv.2.1 with ⟨_, htag⟩
    cases tag <;> cases b₀ <;> simp [f₂', isEmptyVertex_iff, placeAt_apply] <;> omega
  refine ⟨fun j => ?_, ?_, ?_⟩
  · by_cases hj : j = h₀
    · subst j; exact Or.inr hfull
    · rcases hv.2.2 j hj with h | ⟨ha, hb⟩
      · exact Or.inl ((hne j hj).2.1.mpr h)
      · exact Or.inr ⟨fun h => ha ((hne j hj).2.2.1.mp h), fun h => hb ((hne j hj).2.2.2.mp h)⟩
  · have heq : emptyEdges f₁ f₂' = emptyEdges f₁ f₂ := by
      ext j
      simp only [mem_emptyEdges_iff]
      by_cases hj : j = h₀
      · subst j
        constructor
        · intro he; exact (hfull.1 he.1).elim
        · intro he; exact (halfEdge_not_mem_emptyEdges hv (mem_emptyEdges_iff.mpr he)).elim
      · exact (hne j hj).2.1
    rw [heq, hv.1]
  · rw [totalDiff_eq_baseDiff_add f₁ f₂' h₀, hbase, edgeDiff_close_half hv.2.1 hkv]

/-! ### Closed-form endgame lemmas (`tl = 0` and `tr = 0`) -/

private theorem raj_endgame_bound {m : ℕ} {e : ℕ} {tag : HalfTag} {h₀ : Fin m} {b₀ : Bool}
    {f₁ f₂ : Fin m × Bool → ℕ} {tr : ℕ} {fp : Option Player} {pp : Bool}
    (hv : ValidHalfBoard e tag h₀ b₀ f₁ f₂)
    (hpp : pp = true → ¬ CanPlace f₁ f₂ (budgetOf .lata 0 tr)) :
    PlacementGoal (matchingGraph m) false
      (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
        baseDiff f₁ f₂ h₀ + rajEndUB e tag tr)
      .lata .raj fp pp f₁ f₂ 0 tr := by
  let Inv : Player → (Fin m × Bool → ℕ) → (Fin m × Bool → ℕ) → ℕ → ℕ → Prop :=
    fun _ a b tl r =>
      tl = 0 ∧ a = f₁ ∧
      (∀ v, ¬ IsEmptyVertex f₁ f₂ v → b v = f₂ v) ∧
      (∑ v ∈ Finset.univ.filter (fun v => f₁ v = 0 ∧ f₂ v = 0), b v) + r ≤ tr
  have hinit : Inv .raj f₁ f₂ 0 tr := by
    refine ⟨rfl, rfl, fun _ _ => rfl, ?_⟩
    have h0 : ∑ v ∈ Finset.univ.filter (fun v => f₁ v = 0 ∧ f₂ v = 0), f₂ v = 0 :=
      Finset.sum_eq_zero fun v hv' => (Finset.mem_filter.mp hv').2.2
    omega
  refine placementGoal_of_closed_inv (mover := .lata) Inv ?_ ?_ ?_ ?_ hinit hpp
  · intro a b tl r _ _ _ ⟨_, ha, hfix, hsum⟩ fa
    subst a
    refine attackGoal_matchingGraph_of_edgeSum
      (Q := fun sL sR _ _ => (sR : Int) - (sL : Int) ≤ baseDiff f₁ f₂ h₀ + rajEndUB e tag tr) ?_
    change totalDiff f₁ b ≤ baseDiff f₁ f₂ h₀ + rajEndUB e tag tr
    rw [totalDiff_eq_baseDiff_add f₁ b h₀]
    have hsub : emptyEdges f₁ f₂ ⊆ Finset.univ.erase h₀ := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => halfEdge_not_mem_emptyEdges hv (h ▸ hj), Finset.mem_univ _⟩
    have hbase_split : baseDiff f₁ b h₀ - baseDiff f₁ f₂ h₀ =
        ∑ j ∈ emptyEdges f₁ f₂, edgeDiff f₁ b j := by
      unfold baseDiff
      rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
      have hclosed : ∑ j ∈ (Finset.univ.erase h₀) \ emptyEdges f₁ f₂, edgeDiff f₁ b j =
          ∑ j ∈ (Finset.univ.erase h₀) \ emptyEdges f₁ f₂, edgeDiff f₁ f₂ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ h₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
        have hjnot : ¬ IsEmptyEdge f₁ f₂ j :=
          fun h => (Finset.mem_sdiff.mp hj).2 (mem_emptyEdges_iff.mpr h)
        rcases hv.2.2 j hjne with h | ⟨h1, h2⟩
        · exact (hjnot h).elim
        · simp [edgeDiff, edgeSurvL_eq, edgeSurvR_eq, hfix (j, false) h1, hfix (j, true) h2]
      have hempty : ∑ j ∈ emptyEdges f₁ f₂, edgeDiff f₁ f₂ j = 0 :=
        Finset.sum_eq_zero fun j hj => edgeDiff_zero_of_empty (mem_emptyEdges_iff.mp hj)
      omega
    have hE_le_two : ∑ j ∈ emptyEdges f₁ f₂, edgeDiff f₁ b j ≤ (2 * e : Int) := by
      calc ∑ j ∈ emptyEdges f₁ f₂, edgeDiff f₁ b j
          ≤ ∑ _j ∈ emptyEdges f₁ f₂, (2 : Int) := by
            refine Finset.sum_le_sum fun j _ => ?_
            unfold edgeDiff; simp only [edgeSurvR_eq, edgeSurvL_eq]; split_ifs <;> omega
        _ = (2 * e : Int) := by
            rw [Finset.sum_const, hv.1, nsmul_eq_mul]; omega
    have hE_le_troops : ∑ j ∈ emptyEdges f₁ f₂, edgeDiff f₁ b j ≤
        ∑ j ∈ emptyEdges f₁ f₂, ((b (j, false) : Int) + (b (j, true) : Int)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hje := mem_emptyEdges_iff.mp hj
      unfold edgeDiff; simp only [edgeSurvR_eq, edgeSurvL_eq]
      simp [hje.1.1, hje.2.1]; split_ifs <;> omega
    have htroops_split :
        b (h₀, !b₀) + ∑ j ∈ emptyEdges f₁ f₂, (b (j, false) + b (j, true)) ≤ tr := by
      have hnotmem : (h₀, !b₀) ∉ emptyEdges f₁ f₂ ×ˢ (Finset.univ : Finset Bool) := by
        simp [halfEdge_not_mem_emptyEdges hv]
      have hprod : ∑ v ∈ emptyEdges f₁ f₂ ×ˢ (Finset.univ : Finset Bool), b v =
          ∑ j ∈ emptyEdges f₁ f₂, (b (j, false) + b (j, true)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ => by rw [Fintype.sum_bool, add_comm]
      rw [emptyVerts_eq_insert hv, Finset.sum_insert hnotmem, hprod] at hsum
      omega
    have htroops_int : (b (h₀, !b₀) : Int) +
        ∑ j ∈ emptyEdges f₁ f₂, ((b (j, false) : Int) + (b (j, true) : Int)) ≤ (tr : Int) := by
      have hnat := Nat.cast_le (α := Int).mpr htroops_split
      rw [Nat.cast_add, nat_cast_sum_int] at hnat
      have heq : ∑ j ∈ emptyEdges f₁ f₂, ((b (j, false) + b (j, true) : ℕ) : Int) =
          ∑ j ∈ emptyEdges f₁ f₂, ((b (j, false) : Int) + (b (j, true) : Int)) :=
        Finset.sum_congr rfl fun _ _ => Nat.cast_add _ _
      rw [heq] at hnat
      exact hnat
    have hfix_b0 : b (h₀, b₀) = f₂ (h₀, b₀) := by
      apply hfix
      rcases hv.2.1 with ⟨_, htag⟩
      cases tag <;> simp only [isEmptyVertex_iff] <;> omega
    set S_E : Int := ∑ j ∈ emptyEdges f₁ f₂, edgeDiff f₁ b j
    set R_E : Int := ∑ j ∈ emptyEdges f₁ f₂, ((b (j, false) : Int) + (b (j, true) : Int))
    rcases hv.2.1 with ⟨⟨h1, h2⟩, htag⟩
    cases tag
    · have hloc : (b (h₀, !b₀) = 0 ∧ edgeDiff f₁ b h₀ = -1) ∨
          (b (h₀, !b₀) = 1 ∧ edgeDiff f₁ b h₀ = 0) ∨
          (2 ≤ b (h₀, !b₀) ∧ edgeDiff f₁ b h₀ = 1) := by
        unfold edgeDiff; simp only [edgeSurvR_eq, edgeSurvL_eq]
        cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 hfix_b0 ⊢ <;>
          simp [h1, htag.1, htag.2, hfix_b0] <;> split_ifs <;> omega
      simp only [rajEndUB]
      rcases hloc with ⟨h0, hd⟩ | ⟨h1', hd⟩ | ⟨h2', hd⟩ <;> omega
    · have hloc : (b (h₀, !b₀) ≤ 1 ∧ edgeDiff f₁ b h₀ = -1) ∨
          (b (h₀, !b₀) = 2 ∧ edgeDiff f₁ b h₀ = 0) ∨
          (3 ≤ b (h₀, !b₀) ∧ edgeDiff f₁ b h₀ = 1) := by
        unfold edgeDiff; simp only [edgeSurvR_eq, edgeSurvL_eq]
        cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 hfix_b0 ⊢ <;>
          simp [h1, htag.1, htag.2, hfix_b0] <;> split_ifs <;> omega
      simp only [rajEndUB]
      rcases hloc with ⟨h0, hd⟩ | ⟨h1', hd⟩ | ⟨h2', hd⟩ <;> omega
    · have hloc : (b (h₀, !b₀) = 0 ∧ edgeDiff f₁ b h₀ = 1) ∨
          (1 ≤ b (h₀, !b₀) ∧ edgeDiff f₁ b h₀ = 2) := by
        unfold edgeDiff; simp only [edgeSurvR_eq, edgeSurvL_eq]
        cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 hfix_b0 ⊢ <;>
          simp [h1, htag.1, hfix_b0] <;> split_ifs <;> omega
      simp only [rajEndUB]
      rcases hloc with ⟨h0, hd⟩ | ⟨h1', hd⟩ <;> omega
    · have hloc : (b (h₀, !b₀) = 0 ∧ edgeDiff f₁ b h₀ = 1) ∨
          (1 ≤ b (h₀, !b₀) ∧ edgeDiff f₁ b h₀ = 2) := by
        unfold edgeDiff; simp only [edgeSurvR_eq, edgeSurvL_eq]
        cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 hfix_b0 ⊢ <;>
          simp [h1, htag.1, hfix_b0] <;> split_ifs <;> omega
      simp only [rajEndUB]
      rcases hloc with ⟨h0, hd⟩ | ⟨h1', hd⟩ <;> omega
  · intro _ a b tl r _ _ hI; exact hI
  · intro a b tl r hcan ⟨htl, _, _, _⟩
    simp only [budgetOf_lata] at hcan; have := hcan.1; omega
  · intro a b tl r _ ⟨htl, ha, hfix, hsum⟩ v kv hve hkv
    simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hkv
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    subst a
    have hv_orig : IsEmptyVertex f₁ f₂ v := by
      by_contra hnot
      have := hfix v hnot
      rcases hve with ⟨h1, h2⟩
      exact hnot ⟨h1, by omega⟩
    refine ⟨htl, rfl, fun u hu => ?_, ?_⟩
    · have hne : u ≠ v := fun h => hu (h ▸ hv_orig)
      rw [placeAt_of_ne _ hne]; exact hfix u hu
    · have hmem : v ∈ Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_orig.1, hv_orig.2⟩
      have h1 := Finset.add_sum_erase _ (placeAt b v kv) hmem
      have h2 := Finset.add_sum_erase _ b hmem
      have hcongr : ∑ u ∈ (Finset.univ.filter fun u => f₁ u = 0 ∧ f₂ u = 0).erase v,
            placeAt b v kv u =
          ∑ u ∈ (Finset.univ.filter fun u => f₁ u = 0 ∧ f₂ u = 0).erase v, b u :=
        Finset.sum_congr rfl fun u hu => placeAt_of_ne b (Finset.ne_of_mem_erase hu) kv
      have hself : placeAt b v kv v = kv := by simp
      have hbv0 : b v = 0 := hve.2
      omega

private theorem lata_solo_safe {m : ℕ} {f₁ f₂ : Fin m × Bool → ℕ} {tl : ℕ} {turn : Player}
    {fp : Option Player} {pp : Bool}
    (hsafe : ∀ v : Fin m × Bool, IsEmptyVertex f₁ f₂ v → f₂ (v.1, !v.2) = 0)
    (hpp : pp = true → ¬ CanPlace f₁ f₂ (budgetOf turn.other tl 0)) :
    PlacementGoal (matchingGraph m) false
      (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
        totalDiff f₁ f₂ - (min tl (emptyVertexCount f₁ f₂) : Int))
      .lata turn fp pp f₁ f₂ tl 0 := by
  let Inv : Player → (Fin m × Bool → ℕ) → (Fin m × Bool → ℕ) → ℕ → ℕ → Prop :=
    fun _ a b l r =>
      r = 0 ∧ (∀ v, IsEmptyVertex a b v → b (v.1, !v.2) = 0) ∧
      totalDiff a b - ((min l (emptyVertexCount a b) : ℕ) : Int) ≤
        totalDiff f₁ f₂ - ((min tl (emptyVertexCount f₁ f₂) : ℕ) : Int)
  refine placementGoal_of_closed_inv (mover := .lata) Inv ?_ ?_ ?_ ?_ ⟨rfl, hsafe, le_rfl⟩ hpp
  · intro a b l r _ hnoL _ ⟨_, _, hq⟩ fa
    have hmin : min l (emptyVertexCount a b) = 0 := by
      by_cases hl : l = 0
      · simp [hl]
      · have hempty : emptyVertexCount a b = 0 := by
          simp only [emptyVertexCount_eq_card_filter]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hv
          exact hnoL ⟨by omega, v, hv⟩
        simp [hempty]
    rw [hmin] at hq
    refine attackGoal_matchingGraph_of_edgeSum
      (Q := fun sL sR _ _ => (sR : Int) - (sL : Int) ≤
        totalDiff f₁ f₂ - (min tl (emptyVertexCount f₁ f₂) : Int)) ?_
    change totalDiff a b ≤ _
    omega
  · intro _ a b l r _ _ hI; exact hI
  · intro a b l r hcan ⟨hr0, hsf, hq⟩
    simp only [budgetOf_lata] at hcan ⊢
    obtain ⟨hlpos, v, hv⟩ := hcan
    refine ⟨v, 1, hv, by simp [legalTroops_false_iff]; omega, ?_⟩
    simp only [applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata, applyBudgetRaj_lata]
    refine ⟨hr0, ?_, ?_⟩
    · intro u hu
      apply hsf u
      by_cases huv : u = v
      · subst huv; simp [isEmptyVertex_iff] at hu
      · simpa [isEmptyVertex_iff, placeAt_of_ne _ huv] using hu
    · rcases v with ⟨i₀, b₀⟩
      have hne : ∀ j, j ≠ i₀ → edgeDiff (placeAt a (i₀, b₀) 1) b j = edgeDiff a b j := by
        intro j hj
        have h1 : (j, false) ≠ (i₀, b₀) := fun h => hj (congrArg Prod.fst h)
        have h2 : (j, true) ≠ (i₀, b₀) := fun h => hj (congrArg Prod.fst h)
        simp [edgeDiff, edgeSurvL_eq, edgeSurvR_eq, placeAt_of_ne _ h1, placeAt_of_ne _ h2]
      have hmate := hsf (i₀, b₀) hv
      have hv1 := hv.1; have hv2 := hv.2
      have hloc : edgeDiff (placeAt a (i₀, b₀) 1) b i₀ = edgeDiff a b i₀ - 1 := by
        unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
        cases b₀
        · simp only [Bool.not_false] at hmate
          simp [placeAt_apply, hv1, hv2, hmate]; split_ifs <;> omega
        · simp only [Bool.not_true] at hmate
          simp [placeAt_apply, hv1, hv2, hmate]; split_ifs <;> omega
      have hdiff : totalDiff (placeAt a (i₀, b₀) 1) b = totalDiff a b - 1 := by
        rw [totalDiff_eq_baseDiff_add _ _ i₀, totalDiff_eq_baseDiff_add a b i₀]
        have hb : baseDiff (placeAt a (i₀, b₀) 1) b i₀ = baseDiff a b i₀ :=
          Finset.sum_congr rfl fun j hj => hne j (Finset.ne_of_mem_erase hj)
        omega
      have hcnt : emptyVertexCount (placeAt a (i₀, b₀) 1) b + 1 = emptyVertexCount a b := by
        simp only [emptyVertexCount_eq_card_filter]
        have heq : (Finset.univ.filter fun u : Fin m × Bool =>
              placeAt a (i₀, b₀) 1 u = 0 ∧ b u = 0) =
            (Finset.univ.filter fun u : Fin m × Bool => a u = 0 ∧ b u = 0).erase (i₀, b₀) := by
          ext u
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hu : u = (i₀, b₀)
          · subst hu; simp
          · simp [hu, placeAt_of_ne _ hu]
        rw [heq, Finset.card_erase_of_mem (by simp [hv1, hv2])]
        have hpos : 0 < (Finset.univ.filter fun u : Fin m × Bool => a u = 0 ∧ b u = 0).card :=
          Finset.card_pos.mpr ⟨(i₀, b₀), by simp [hv1, hv2]⟩
        omega
      omega
  · intro a b l r hcan ⟨hr0, _, _⟩
    simp only [Player.other_lata, budgetOf_raj] at hcan
    obtain ⟨hpos, _⟩ := hcan; omega

private theorem lata_fill_r23 {m : ℕ} {e : ℕ} {tag : HalfTag} (htag_r : tag = .r2 ∨ tag = .r3)
    {h₀ : Fin m} {b₀ : Bool} {f₁ f₂ : Fin m × Bool → ℕ} {tl : ℕ} {fp : Option Player} {pp : Bool}
    (hv : ValidHalfBoard e tag h₀ b₀ f₁ f₂)
    (hpp : pp = true → ¬ CanPlace f₁ f₂ (budgetOf .lata tl 0)) :
    PlacementGoal (matchingGraph m) false
      (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
        baseDiff f₁ f₂ h₀ + lataEndUB e tag tl)
      .lata .raj fp pp f₁ f₂ tl 0 := by
  have hterm_edge : ∀ (a : Fin m × Bool → ℕ), HalfEdgeMatches tag h₀ b₀ a f₂ →
      edgeDiff a f₂ h₀ = 1 := by
    intro a hm
    rcases htag_r with rfl | rfl
    · rcases hm with ⟨⟨h1, h2⟩, ht1, ht2⟩
      unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
      cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 <;>
        simp [h1, h2, ht1, ht2]
    · rcases hm with ⟨⟨h1, h2⟩, ht1, ht2⟩
      unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
      cases b₀
      · simp only [Bool.not_false] at h1 h2
        simp [h1, h2, ht1, show 0 < f₂ (h₀, false) by omega, show f₂ (h₀, false) ≠ 0 by omega]
      · simp only [Bool.not_true] at h1 h2
        simp [h1, h2, ht1, show 0 < f₂ (h₀, true) by omega, show f₂ (h₀, true) ≠ 0 by omega]
  have hplace_edge : ∀ (a : Fin m × Bool → ℕ) (l : ℕ), 0 < l → HalfEdgeMatches tag h₀ b₀ a f₂ →
      edgeDiff (placeAt a (h₀, !b₀) l) f₂ h₀ ≤
        if tag = .r2 then (if 3 ≤ l then -1 else if 2 ≤ l then 0 else 1) else 1 := by
    intro a l hl hm
    rcases htag_r with rfl | rfl
    · rcases hm with ⟨⟨_, h2⟩, ht1, ht2⟩
      unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
      cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at h2 ⊢ <;>
        simp [placeAt_apply, h2, ht1, ht2, hl] <;> split_ifs <;> omega
    · rcases hm with ⟨⟨_, h2⟩, ht1, ht2⟩
      unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
      cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at h2 ⊢ <;>
        simp [placeAt_apply, h2, ht1, hl] <;> split_ifs <;> omega
  have hub_zero : ∀ (bd : Int), bd ≤ baseDiff f₁ f₂ h₀ - (min tl (2 * e) : Int) →
      tl - min tl (2 * e) = 0 → bd + 1 ≤ baseDiff f₁ f₂ h₀ + lataEndUB e tag tl := by
    intro bd hbd hrem
    rcases htag_r with rfl | rfl
    · simp only [lataEndUB]; split_ifs <;> omega
    · simp only [lataEndUB]; omega
  have hub_pos : ∀ (bd : Int) (l : ℕ), bd ≤ baseDiff f₁ f₂ h₀ - (min tl (2 * e) : Int) →
      l = tl - min tl (2 * e) →
      bd + (if tag = .r2 then (if 3 ≤ l then -1 else if 2 ≤ l then 0 else 1) else 1) ≤
        baseDiff f₁ f₂ h₀ + lataEndUB e tag tl := by
    intro bd l hbd hrem
    rcases htag_r with rfl | rfl
    · simp only [lataEndUB, ↓reduceIte]; split_ifs <;> omega
    · simp only [lataEndUB, reduceCtorEq, ↓reduceIte]; omega
  suffices ∀ k : ℕ, ∀ (a : Fin m × Bool → ℕ) (l : ℕ) (turn : Player) (fp : Option Player)
      (pp : Bool),
      (Finset.univ.filter fun v : Fin m × Bool => v.1 ≠ h₀ ∧ a v = 0 ∧ f₂ v = 0).card = k →
      (∀ v, v.1 ≠ h₀ → IsEmptyVertex a f₂ v → f₂ (v.1, !v.2) = 0) →
      HalfEdgeMatches tag h₀ b₀ a f₂ →
      baseDiff a f₂ h₀ - ((min l k : ℕ) : Int) ≤ baseDiff f₁ f₂ h₀ - (min tl (2 * e) : Int) ∧
      l - min l k = tl - min tl (2 * e) →
      (pp = true → ¬ CanPlace a f₂ (budgetOf turn.other l 0)) →
      PlacementGoal (matchingGraph m) false
        (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
          baseDiff f₁ f₂ h₀ + lataEndUB e tag tl)
        .lata turn fp pp a f₂ l 0 by
    have hk : (Finset.univ.filter fun v : Fin m × Bool =>
        v.1 ≠ h₀ ∧ f₁ v = 0 ∧ f₂ v = 0).card = 2 * e := by
      rw [emptyVerts_outside_eq_prod hv, Finset.card_product, hv.1, Finset.card_univ,
        Fintype.card_bool]; omega
    have hsf : ∀ v : Fin m × Bool, v.1 ≠ h₀ → IsEmptyVertex f₁ f₂ v → f₂ (v.1, !v.2) = 0 := by
      intro v hne he
      rcases empty_vertex_cases hv he with h | ⟨hj, _⟩
      · exact (hne (congrArg Prod.fst h)).elim
      · have hje := mem_emptyEdges_iff.mp hj
        cases v.2 <;> simp [hje.1.2, hje.2.2]
    exact this (2 * e) f₁ tl .raj fp pp hk hsf hv.2.1 ⟨by omega, rfl⟩ hpp
  intro k
  induction k with
  | zero =>
      intro a l turn fp pp hk0 _ hm ⟨hbd, hrem⟩ hpp'
      have hfin0 : l = 0 → ∀ fa, AttackGoal (matchingGraph m)
          (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
            baseDiff f₁ f₂ h₀ + lataEndUB e tag tl) .lata fa a f₂ := fun hl0 fa => by
        subst hl0
        refine attackGoal_matchingGraph_of_edgeSum
          (Q := fun sL sR _ _ => (sR : Int) - (sL : Int) ≤
            baseDiff f₁ f₂ h₀ + lataEndUB e tag tl) ?_
        change totalDiff a f₂ ≤ _
        rw [totalDiff_eq_baseDiff_add a f₂ h₀, hterm_edge a hm]
        exact hub_zero (baseDiff a f₂ h₀) (by simp at hbd; omega) (by simp at hrem; omega)
      have hstep_lata : ∀ (fp' : Option Player) (pp' : Bool),
          PlacementGoal (matchingGraph m) false
            (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
              baseDiff f₁ f₂ h₀ + lataEndUB e tag tl)
            .lata .lata fp' pp' a f₂ l 0 := by
        intro fp' pp'
        by_cases hl0 : l = 0
        · have hnoL : ¬ CanPlace a f₂ (budgetOf .lata l 0) :=
            fun ⟨h, _⟩ => by simp at h; omega
          have hnoR : ¬ CanPlace a f₂ (budgetOf .raj l 0) := fun ⟨h, _⟩ => by simp at h
          cases pp'
          · exact .pass hnoL (.toAttack hnoR (hfin0 hl0 _))
          · exact .toAttack hnoL (hfin0 hl0 _)
        · refine .moveOwn (h₀, !b₀) l hm.1 (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
          refine .pass (fun ⟨h, _⟩ => by simp at h)
            (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
          refine attackGoal_matchingGraph_of_edgeSum
            (Q := fun sL sR _ _ => (sR : Int) - (sL : Int) ≤
              baseDiff f₁ f₂ h₀ + lataEndUB e tag tl) ?_
          change totalDiff (placeAt a (h₀, !b₀) l) f₂ ≤ _
          rw [totalDiff_eq_baseDiff_add _ _ h₀]
          have hbase_eq : baseDiff (placeAt a (h₀, !b₀) l) f₂ h₀ = baseDiff a f₂ h₀ := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjne := Finset.ne_of_mem_erase hj
            have h1 : (j, false) ≠ (h₀, !b₀) := fun h => hjne (congrArg Prod.fst h)
            have h2 : (j, true) ≠ (h₀, !b₀) := fun h => hjne (congrArg Prod.fst h)
            simp [edgeDiff, edgeSurvL_eq, edgeSurvR_eq, placeAt_of_ne _ h1, placeAt_of_ne _ h2]
          have hpe := hplace_edge a l (by omega) hm
          have hup := hub_pos (baseDiff a f₂ h₀) l (by simp at hbd; omega) (by simp at hrem; omega)
          omega
      cases turn
      · exact hstep_lata fp pp
      · have hnoR : ¬ CanPlace a f₂ (budgetOf .raj l 0) := fun ⟨h, _⟩ => by simp at h
        cases pp
        · exact .pass hnoR (hstep_lata _ true)
        · have hnoL := hpp' rfl
          simp only [Player.other_raj, budgetOf_lata] at hnoL
          have hl0 : l = 0 := by
            by_contra hpos
            exact hnoL ⟨Nat.pos_of_ne_zero hpos, (h₀, !b₀), hm.1⟩
          exact .toAttack hnoR (hfin0 hl0 _)
  | succ k' ih =>
      intro a l turn fp pp hk hsf hm ⟨hbd, hrem⟩ hpp'
      have hfin0 : l = 0 → ∀ fa, AttackGoal (matchingGraph m)
          (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
            baseDiff f₁ f₂ h₀ + lataEndUB e tag tl) .lata fa a f₂ := fun hl0 fa => by
        subst hl0
        refine attackGoal_matchingGraph_of_edgeSum
          (Q := fun sL sR _ _ => (sR : Int) - (sL : Int) ≤
            baseDiff f₁ f₂ h₀ + lataEndUB e tag tl) ?_
        change totalDiff a f₂ ≤ _
        rw [totalDiff_eq_baseDiff_add a f₂ h₀, hterm_edge a hm]
        exact hub_zero (baseDiff a f₂ h₀) (by simp at hbd; omega) (by simp at hrem; omega)
      have hstep_lata : ∀ (fp' : Option Player) (pp' : Bool),
          PlacementGoal (matchingGraph m) false
            (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
              baseDiff f₁ f₂ h₀ + lataEndUB e tag tl)
            .lata .lata fp' pp' a f₂ l 0 := by
        intro fp' pp'
        by_cases hl0 : l = 0
        · have hnoL : ¬ CanPlace a f₂ (budgetOf .lata l 0) :=
            fun ⟨h, _⟩ => by simp at h; omega
          have hnoR : ¬ CanPlace a f₂ (budgetOf .raj l 0) := fun ⟨h, _⟩ => by simp at h
          cases pp'
          · exact .pass hnoL (.toAttack hnoR (hfin0 hl0 _))
          · exact .toAttack hnoL (hfin0 hl0 _)
        · obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp
            (by omega : 0 < (Finset.univ.filter fun u : Fin m × Bool =>
              u.1 ≠ h₀ ∧ a u = 0 ∧ f₂ u = 0).card)
          rcases Finset.mem_filter.mp hv_mem with ⟨_, hvne, hv1, hv2⟩
          refine .moveOwn v 1 ⟨hv1, hv2⟩ (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata]
          rcases v with ⟨i₀, c₀⟩
          have hsf' : ∀ u : Fin m × Bool, u.1 ≠ h₀ →
              IsEmptyVertex (placeAt a (i₀, c₀) 1) f₂ u → f₂ (u.1, !u.2) = 0 := by
            intro u hune hu
            apply hsf u hune
            by_cases huv : u = (i₀, c₀)
            · subst huv; simp [isEmptyVertex_iff] at hu
            · simpa [isEmptyVertex_iff, placeAt_of_ne _ huv] using hu
          have hm' : HalfEdgeMatches tag h₀ b₀ (placeAt a (i₀, c₀) 1) f₂ := by
            have hne1 : (h₀, !b₀) ≠ (i₀, c₀) := fun h => hvne (congrArg Prod.fst h).symm
            have hne2 : (h₀, b₀) ≠ (i₀, c₀) := fun h => hvne (congrArg Prod.fst h).symm
            refine ⟨⟨by rw [placeAt_of_ne _ hne1]; exact hm.1.1, hm.1.2⟩, ?_⟩
            rcases htag_r with rfl | rfl <;>
              exact ⟨by rw [placeAt_of_ne _ hne2]; exact hm.2.1, hm.2.2⟩
          have hk' : (Finset.univ.filter fun u : Fin m × Bool =>
              u.1 ≠ h₀ ∧ placeAt a (i₀, c₀) 1 u = 0 ∧ f₂ u = 0).card = k' := by
            have heq : (Finset.univ.filter fun u : Fin m × Bool =>
                u.1 ≠ h₀ ∧ placeAt a (i₀, c₀) 1 u = 0 ∧ f₂ u = 0) =
                (Finset.univ.filter fun u : Fin m × Bool =>
                  u.1 ≠ h₀ ∧ a u = 0 ∧ f₂ u = 0).erase (i₀, c₀) := by
              ext u
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hu : u = (i₀, c₀)
              · subst hu; simp
              · simp [hu, placeAt_of_ne _ hu]
            rw [heq, Finset.card_erase_of_mem hv_mem]; omega
          have hbase' : baseDiff (placeAt a (i₀, c₀) 1) f₂ h₀ = baseDiff a f₂ h₀ - 1 := by
            have hmem_e : i₀ ∈ Finset.univ.erase h₀ :=
              Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ _⟩
            unfold baseDiff
            have s1 := Finset.add_sum_erase _ (edgeDiff (placeAt a (i₀, c₀) 1) f₂) hmem_e
            have s2 := Finset.add_sum_erase _ (edgeDiff a f₂) hmem_e
            have hcongr : ∑ j ∈ (Finset.univ.erase h₀).erase i₀,
                  edgeDiff (placeAt a (i₀, c₀) 1) f₂ j =
                ∑ j ∈ (Finset.univ.erase h₀).erase i₀, edgeDiff a f₂ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hji := Finset.ne_of_mem_erase hj
              have h1 : (j, false) ≠ (i₀, c₀) := fun h => hji (congrArg Prod.fst h)
              have h2 : (j, true) ≠ (i₀, c₀) := fun h => hji (congrArg Prod.fst h)
              simp [edgeDiff, edgeSurvL_eq, edgeSurvR_eq, placeAt_of_ne _ h1, placeAt_of_ne _ h2]
            have hmate := hsf (i₀, c₀) hvne ⟨hv1, hv2⟩
            have hloc : edgeDiff (placeAt a (i₀, c₀) 1) f₂ i₀ = edgeDiff a f₂ i₀ - 1 := by
              unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
              cases c₀
              · simp only [Bool.not_false] at hmate
                simp [placeAt_apply, hv1, hv2, hmate]; split_ifs <;> omega
              · simp only [Bool.not_true] at hmate
                simp [placeAt_apply, hv1, hv2, hmate]; split_ifs <;> omega
            omega
          exact ih (placeAt a (i₀, c₀) 1) (l - 1) .raj fp' false hk' hsf' hm'
            ⟨by omega, by omega⟩ (by simp)
      cases turn
      · exact hstep_lata fp pp
      · have hnoR : ¬ CanPlace a f₂ (budgetOf .raj l 0) := fun ⟨h, _⟩ => by simp at h
        cases pp
        · exact .pass hnoR (hstep_lata _ true)
        · have hnoL := hpp' rfl
          simp only [Player.other_raj, budgetOf_lata] at hnoL
          have hl0 : l = 0 := by
            by_contra hpos
            exact hnoL ⟨Nat.pos_of_ne_zero hpos, (h₀, !b₀), hm.1⟩
          exact .toAttack hnoR (hfin0 hl0 _)

private theorem lata_fill_emptyEdges_then_half {m : ℕ} {e : ℕ} {tag : HalfTag} {h₀ : Fin m}
    {b₀ : Bool} {f₁ f₂ : Fin m × Bool → ℕ} {tl : ℕ} {fp : Option Player} {pp : Bool}
    (hv : ValidHalfBoard e tag h₀ b₀ f₁ f₂)
    (hpp : pp = true → ¬ CanPlace f₁ f₂ (budgetOf .lata tl 0)) :
    PlacementGoal (matchingGraph m) false
      (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
        baseDiff f₁ f₂ h₀ + lataEndUB e tag tl)
      .lata .raj fp pp f₁ f₂ tl 0 := by
  cases tag with
  | r2 => exact lata_fill_r23 (Or.inl rfl) hv hpp
  | r3 => exact lata_fill_r23 (Or.inr rfl) hv hpp
  | l1 | l2 =>
    have hsafe : ∀ v : Fin m × Bool, IsEmptyVertex f₁ f₂ v → f₂ (v.1, !v.2) = 0 := by
      intro v he
      rcases empty_vertex_cases hv he with rfl | ⟨hj, _⟩
      · simp [hv.2.1.2.2]
      · have hje := mem_emptyEdges_iff.mp hj
        cases v.2 <;> simp [hje.1.2, hje.2.2]
    have hcnt : emptyVertexCount f₁ f₂ = 2 * e + 1 := by
      have hnotmem : (h₀, !b₀) ∉ emptyEdges f₁ f₂ ×ˢ (Finset.univ : Finset Bool) := by
        simp [halfEdge_not_mem_emptyEdges hv]
      simp only [emptyVertexCount_eq_card_filter]
      rw [emptyVerts_eq_insert hv, Finset.card_insert_of_notMem hnotmem, Finset.card_product, hv.1,
        Finset.card_univ, Fintype.card_bool]
      omega
    have hdiff : totalDiff f₁ f₂ = baseDiff f₁ f₂ h₀ - 1 := by
      rw [totalDiff_eq_baseDiff_add f₁ f₂ h₀]
      rcases hv.2.1 with ⟨⟨h1, h2⟩, ht1, ht2⟩
      have hd : edgeDiff f₁ f₂ h₀ = -1 := by
        unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
        cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 <;>
          simp [h1, h2, ht1, ht2]
      omega
    refine (lata_solo_safe hsafe hpp).mono fun g₁ g₂ hg => ?_
    simp only [lataEndUB]; omega

/-! ### Main 5-layer DP soundness induction -/

private theorem lata_guard_of_bound :
    ∀ e : ℕ, e < 6 →
    ∀ (tag : HalfTag) (tl tr : ℕ), tl < 12 → tr < 13 → bound e tag tl tr + 2 * (e : Int) < 50 →
    ∀ (h₀ : Fin 6) (b₀ : Bool) (f₁ f₂ : Fin 6 × Bool → ℕ),
    ValidHalfBoard e tag h₀ b₀ f₁ f₂ →
    ∀ (fp : Option Player) (pp : Bool),
    (pp = true → ¬ CanPlace f₁ f₂ (budgetOf .lata tl tr)) →
    PlacementGoal (matchingGraph 6) false
      (fun g₁ g₂ => (territories g₂ : Int) - (territories g₁ : Int) ≤
        baseDiff f₁ f₂ h₀ + bound e tag tl tr)
      .lata .raj fp pp f₁ f₂ tl tr := by
  intro e
  induction e with
  | zero =>
      intro he tag tl tr htl htr hb h₀ b₀ f₁ f₂ hv fp pp hpp
      by_cases htl0 : tl = 0
      · subst htl0
        have heq : bound 0 tag 0 tr = rajEndUB 0 tag tr := rfl
        rw [heq]; exact raj_endgame_bound hv hpp
      · by_cases htr0 : tr = 0
        · subst htr0
          have heq : bound 0 tag tl 0 = lataEndUB 0 tag tl := by simp [bound, htl0]
          rw [heq]; exact lata_fill_emptyEdges_then_half hv hpp
        · refine .moveOpp ⟨by simp; omega, (h₀, !b₀), hv.2.1.1⟩
            fun v kv hve hkv => ?_
          simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hkv
          have hv_eq : v = (h₀, !b₀) := by
            rcases empty_vertex_cases hv hve with h | ⟨hj, _⟩
            · exact h
            · have := Finset.card_pos.mpr ⟨v.1, hj⟩; have := hv.1; omega
          subst hv_eq
          simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj]
          have hpair := pairedBoard_after_close_half hv hkv.1
          have hnoE : ∀ u : Fin 6 × Bool, ¬ IsEmptyVertex f₁ (placeAt f₂ (h₀, !b₀) kv) u := by
            intro ⟨j, c⟩ hu
            rcases hpair.1 j with hj | ⟨h1, h2⟩
            · have := Finset.card_pos.mpr ⟨j, mem_emptyEdges_iff.mpr hj⟩; omega
            · cases c
              · exact h1 hu
              · exact h2 hu
          refine .pass (fun ⟨_, u, hu⟩ => hnoE u hu)
            (.toAttack (fun ⟨_, u, hu⟩ => hnoE u hu) ?_)
          refine attackGoal_matchingGraph_of_edgeSum
            (Q := fun sL sR _ _ => (sR : Int) - (sL : Int) ≤
              baseDiff f₁ f₂ h₀ + bound 0 tag tl tr) ?_
          change totalDiff f₁ (placeAt f₂ (h₀, !b₀) kv) ≤ _
          rw [hpair.2.2]
          set kv' := min kv 3 with ← hkv'_def
          have hst := checkState_valid (tag := tag) he htl htr
          simp only [checkState, htl0, htr0, or_self, ↓reduceIte,
            show ¬ 50 ≤ bound 0 tag tl tr by omega, Bool.and_eq_true, decide_eq_true_eq] at hst
          have hcl : closeDelta tag kv' ≤ bound 0 tag tl tr := by
            have hkvc : kv' = 1 ∨ kv' = 2 ∨ kv' = 3 := by omega
            rcases hkvc with hk1 | hk2 | hk3
            · rw [hk1]; exact by simpa [checkClose, show ¬ tr < 1 by omega] using hst.1.1.1.1.1.2
            · rw [hk2]; exact by simpa [checkClose, show ¬ tr < 2 by omega] using hst.1.1.1.1.2
            · rw [hk3]; exact by simpa [checkClose, show ¬ tr < 3 by omega] using hst.1.1.1.2
          omega
  | succ e' ih =>
      intro he tag tl tr htl htr hb h₀ b₀ f₁ f₂ hv fp pp hpp
      by_cases htl0 : tl = 0
      · subst htl0
        have heq : bound (e' + 1) tag 0 tr = rajEndUB (e' + 1) tag tr := rfl
        rw [heq]; exact raj_endgame_bound hv hpp
      · by_cases htr0 : tr = 0
        · subst htr0
          have heq : bound (e' + 1) tag tl 0 = lataEndUB (e' + 1) tag tl := by simp [bound, htl0]
          rw [heq]; exact lata_fill_emptyEdges_then_half hv hpp
        · refine .moveOpp ⟨by simp; omega, (h₀, !b₀), hv.2.1.1⟩
            fun v kv hve hkv => ?_
          simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hkv
          simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj]
          set kv' := min kv 3 with ← hkv'_def
          set tr_eff := tr - kv + kv'
          have htr_eff_le : tr_eff ≤ tr := by omega
          have hmono := bound_mono_tr (tag := tag) he htl (by omega) htr htr_eff_le (by omega)
          have hst := checkState_valid (tag := tag) he htl (by omega : tr_eff < 13)
          simp only [checkState, htl0, show tr_eff ≠ 0 by omega, or_self, ↓reduceIte,
            show ¬ 50 ≤ bound (e' + 1) tag tl tr_eff by omega,
            Bool.and_eq_true, decide_eq_true_eq] at hst
          rcases empty_vertex_cases hv hve with rfl | ⟨hj_mem, hj_ne⟩
          · -- Option A: Raj closed half-edge (h₀, !b₀) with kv
            have hcl_check : checkClose (e' + 1) tag tl tr_eff kv'
                (bound (e' + 1) tag tl tr_eff) = true := by
              have hkvc : kv' = 1 ∨ kv' = 2 ∨ kv' = 3 := by omega
              rcases hkvc with hk1 | hk2 | hk3
              · rw [hk1]; exact hst.1.1.1.1.1.2
              · rw [hk2]; exact hst.1.1.1.1.2
              · rw [hk3]; exact hst.1.1.1.2
            have hpair := pairedBoard_after_close_half hv hkv.1
            rw [hkv'_def] at hpair
            set f₂' := placeAt f₂ (h₀, !b₀) kv
            have htr1_eq : tr_eff - kv' = tr - kv := by omega
            by_cases htr1_0 : tr - kv = 0
            · rw [htr1_0]
              have hsafe : ∀ u : Fin 6 × Bool, IsEmptyVertex f₁ f₂' u → f₂' (u.1, !u.2) = 0 := by
                intro ⟨j, c⟩ hu
                rcases hpair.1 j with hj | ⟨h1, h2⟩
                · cases c <;> simp [hj.1.2, hj.2.2]
                · cases c
                  · exact (h1 hu).elim
                  · exact (h2 hu).elim
              have hcnt := emptyVertexCount_eq_two_mul_emptyEdges hpair.1
              simp only [checkClose, show ¬ tr_eff < kv' by omega, Nat.add_one_ne_zero, ↓reduceIte,
                htr1_eq, htr1_0, decide_eq_true_eq] at hcl_check
              refine (lata_solo_safe hsafe (by simp)).mono fun g₁ g₂ hg => ?_
              omega
            · by_cases he1 : e' = 0 ∧ tr - kv ≤ tl
              · rcases he1 with ⟨he'0, htl_ge⟩
                obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < (emptyEdges f₁ f₂').card)
                have hi₁_e := mem_emptyEdges_iff.mp hi₁
                refine .moveOwn (i₁, false) tl hi₁_e.1 (by simp [legalTroops_false_iff]; omega) ?_
                simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
                  applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
                have hnb : IsEmptyVertex (placeAt f₁ (i₁, false) tl) f₂' (i₁, true) := by
                  have hne : (i₁, true) ≠ (i₁, false) := fun h => by cases h
                  exact ⟨by rw [placeAt_of_ne _ hne]; exact hi₁_e.2.1, hi₁_e.2.2⟩
                refine .moveOpp ⟨by simp; omega, (i₁, true), hnb⟩
                  fun w r hwe hr => ?_
                simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr
                have hw_eq : w = (i₁, true) := by
                  rcases w with ⟨j, c⟩
                  by_cases hj : j = i₁
                  · subst j; cases c
                    · simp [isEmptyVertex_iff] at hwe; omega
                    · rfl
                  · have hne : (j, c) ≠ (i₁, false) := fun h => hj (congrArg Prod.fst h)
                    have hju : IsEmptyVertex f₁ f₂' (j, c) := by
                      simpa [isEmptyVertex_iff, placeAt_of_ne _ hne] using hwe
                    rcases hpair.1 j with hje | ⟨h1, h2⟩
                    · have hmemj : j ∈ emptyEdges f₁ f₂' := mem_emptyEdges_iff.mpr hje
                      have hcard2 : 2 ≤ (emptyEdges f₁ f₂').card := by
                        have := Finset.card_le_card (Finset.insert_subset_iff.mpr
                          ⟨hmemj, Finset.singleton_subset_iff.mpr hi₁⟩)
                        rw [Finset.card_pair hj] at this; exact this
                      omega
                    · cases c
                      · exact (h1 hju).elim
                      · exact (h2 hju).elim
                subst hw_eq
                simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj,
                  applyBudgetLata_raj, applyBudgetRaj_raj]
                have hpb2 := pairedBoard_place_pair (b := false) hpair.1 hi₁_e
                  (by omega : 0 < tl) hr.1
                have hnoE : ∀ u : Fin 6 × Bool,
                    ¬ IsEmptyVertex (placeAt f₁ (i₁, false) tl) (placeAt f₂' (i₁, true) r) u := by
                  intro ⟨j, c⟩ hu
                  rcases hpb2.1 j with hj | ⟨h1, h2⟩
                  · have := Finset.card_pos.mpr ⟨j, mem_emptyEdges_iff.mpr hj⟩; omega
                  · cases c
                    · exact h1 hu
                    · exact h2 hu
                refine .pass (fun ⟨_, u, hu⟩ => hnoE u hu)
                  (.toAttack (fun ⟨_, u, hu⟩ => hnoE u hu) ?_)
                refine attackGoal_matchingGraph_of_edgeSum
                  (Q := fun sL sR _ _ => (sR : Int) - (sL : Int) ≤
                    baseDiff f₁ f₂ h₀ + bound (e' + 1) tag tl tr) ?_
                change totalDiff (placeAt f₁ (i₁, false) tl) (placeAt f₂' (i₁, true) r) ≤ _
                have hps := edgeSums_place_pair (b := false) hi₁_e (by omega : 0 < tl) hr.1
                simp only [Bool.not_false] at hps
                have htd : totalDiff (placeAt f₁ (i₁, false) tl) (placeAt f₂' (i₁, true) r) ≤
                    totalDiff f₁ f₂' + (if tl = tr - kv then 0 else -1) := by
                  unfold totalDiff
                  split_ifs at hps ⊢ <;> omega
                subst he'0
                simp only [checkClose, show ¬ tr_eff < kv' by omega, Nat.add_one_ne_zero,
                  ↓reduceIte,
                  htr1_eq, htr1_0, htl_ge, and_self, decide_eq_true_eq] at hcl_check
                omega
              · obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < (emptyEdges f₁ f₂').card)
                have hi₁_e := mem_emptyEdges_iff.mp hi₁
                have hnot_e1 : ¬ (e' + 1 = 1 ∧ tr - kv ≤ tl) := fun h => he1 ⟨by omega, h.2⟩
                simp only [checkClose, show ¬ tr_eff < kv' by omega, Nat.add_one_ne_zero,
                  ↓reduceIte,
                  htr1_eq, htr1_0, hnot_e1, Nat.add_sub_cancel, decide_eq_true_eq] at hcl_check
                set rep := lataReplyEmpty (e' + 1) tl (tr - kv)
                have hlkv_def : (rep.1 = .l2 ∧ rep.2 = 2) ∨ (rep.1 = .l1 ∧ rep.2 = 1) := by
                  unfold rep lataReplyEmpty; split_ifs <;> simp
                have hlkv_le : rep.2 ≤ tl := hcl_check.1
                have hlkv_pos : 0 < rep.2 := by rcases hlkv_def with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
                refine .moveOwn (i₁, false) rep.2 hi₁_e.1
                  (by simp [legalTroops_false_iff]; omega) ?_
                simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
                  applyBudgetLata_lata, applyBudgetRaj_lata]
                have hvalid' : ValidHalfBoard e' rep.1 i₁ false
                    (placeAt f₁ (i₁, false) rep.2) f₂' := by
                  refine ⟨?_, ?_, ?_⟩
                  · have heq : emptyEdges (placeAt f₁ (i₁, false) rep.2) f₂' =
                        (emptyEdges f₁ f₂').erase i₁ := by
                      ext j
                      simp only [Finset.mem_erase, mem_emptyEdges_iff]
                      by_cases hj : j = i₁
                      · subst j; simp [isEmptyEdge_iff, isEmptyVertex_iff, placeAt_apply]; omega
                      · have h1 : (j, false) ≠ (i₁, false) := fun h => hj (congrArg Prod.fst h)
                        have h2 : (j, true) ≠ (i₁, false) := fun h => hj (congrArg Prod.fst h)
                        simp [hj, isEmptyEdge_iff, isEmptyVertex_iff, placeAt_of_ne _ h1,
                          placeAt_of_ne _ h2]
                    rw [heq, Finset.card_erase_of_mem hi₁]; omega
                  · have hft : (i₁, !false) ≠ (i₁, false) := fun h => by cases h
                    refine ⟨⟨by rw [placeAt_of_ne _ hft]; exact hi₁_e.2.1, hi₁_e.2.2⟩, ?_⟩
                    rcases hlkv_def with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
                      simp [hi₁_e.1.2]
                  · intro j hj
                    have h1 : (j, false) ≠ (i₁, false) := fun h => hj (congrArg Prod.fst h)
                    have h2 : (j, true) ≠ (i₁, false) := fun h => hj (congrArg Prod.fst h)
                    simpa only [isEmptyEdge_iff, isEmptyVertex_iff, placeAt_of_ne _ h1,
                      placeAt_of_ne _ h2] using hpair.1 j
                have hbase' :
                    baseDiff (placeAt f₁ (i₁, false) rep.2) f₂' i₁ = totalDiff f₁ f₂' := by
                  rw [totalDiff_eq_baseDiff_add f₁ f₂' i₁, edgeDiff_zero_of_empty hi₁_e, add_zero]
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hjne := Finset.ne_of_mem_erase hj
                  have h1 : (j, false) ≠ (i₁, false) := fun h => hjne (congrArg Prod.fst h)
                  have h2 : (j, true) ≠ (i₁, false) := fun h => hjne (congrArg Prod.fst h)
                  simp [edgeDiff, edgeSurvL_eq, edgeSurvR_eq, placeAt_of_ne _ h1,
                    placeAt_of_ne _ h2]
                have hbd' : closeDelta tag kv' + bound e' rep.1 (tl - rep.2) (tr - kv) ≤
                    bound (e' + 1) tag tl tr_eff := hcl_check.2
                have hd_ge := closeDelta_ge_neg_one tag kv'
                have hb_lt50 : bound e' rep.1 (tl - rep.2) (tr - kv) + 2 * (e' : Int) < 50 := by
                  omega
                refine (ih (by omega) rep.1 (tl - rep.2) (tr - kv) (by omega) (by omega) hb_lt50
                  i₁ false _ _ hvalid' fp false (by simp)).mono fun g₁ g₂ hg => ?_
                omega
          · -- Option B: Raj played kv on an empty edge i₁ ≠ h₀
            rcases v with ⟨i₁, b₁⟩
            simp only at hj_mem hj_ne
            have hi₁_e := mem_emptyEdges_iff.mp hj_mem
            have hemp_check : checkEmpty (e' + 1) tag tl tr_eff kv'
                (bound (e' + 1) tag tl tr_eff) = true := by
              have hkvc : kv' = 1 ∨ kv' = 2 ∨ kv' = 3 := by omega
              rcases hkvc with hk1 | hk2 | hk3
              · rw [hk1]; exact hst.1.1.2
              · rw [hk2]; exact hst.1.2
              · rw [hk3]; exact hst.2
            have htr1_eq : tr_eff - kv' = tr - kv := by omega
            simp only [checkEmpty, Nat.add_one_ne_zero, show ¬ tr_eff < kv' by omega, or_self,
              ↓reduceIte, htr1_eq, Nat.add_sub_cancel, decide_eq_true_eq] at hemp_check
            set r2 := lataReplyTwo e' tag kv' tl (tr - kv)
            set d := r2.1
            set nt := r2.2.1
            set lkv := r2.2.2.1
            set closeNew := r2.2.2.2
            have hlkv_le : lkv ≤ tl := hemp_check.1
            have hbd_le : d + bound e' nt (tl - lkv) (tr - kv) ≤ bound (e' + 1) tag tl tr_eff :=
              hemp_check.2
            have hd_ge : -2 ≤ d := lataReplyTwo_delta_ge e' tag kv' tl (tr - kv)
            have hbase_unch : ∀ (a' : Fin 6 × Bool → ℕ),
                (∀ j, j ≠ h₀ → j ≠ i₁ → edgeDiff a' (placeAt f₂ (i₁, b₁) kv) j = edgeDiff f₁ f₂ j) →
                baseDiff a' (placeAt f₂ (i₁, b₁) kv) h₀ =
                  baseDiff f₁ f₂ h₀ + edgeDiff a' (placeAt f₂ (i₁, b₁) kv) i₁ := by
              intro a' hrest
              have hmem_i : i₁ ∈ Finset.univ.erase h₀ :=
                Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩
              unfold baseDiff
              have s1 := Finset.add_sum_erase _ (edgeDiff a' (placeAt f₂ (i₁, b₁) kv)) hmem_i
              have s2 := Finset.add_sum_erase _ (edgeDiff f₁ f₂) hmem_i
              have hc : ∑ j ∈ (Finset.univ.erase h₀).erase i₁,
                    edgeDiff a' (placeAt f₂ (i₁, b₁) kv) j =
                  ∑ j ∈ (Finset.univ.erase h₀).erase i₁, edgeDiff f₁ f₂ j := by
                refine Finset.sum_congr rfl fun j hj => ?_
                exact hrest j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
                  (Finset.ne_of_mem_erase hj)
              have hz := edgeDiff_zero_of_empty hi₁_e
              omega
            by_cases hcn : closeNew = true
            · -- Lata closes the NEW edge i₁ at (i₁, !b₁) with lkv, keeping h₀ as half-edge
              have hspec : nt = tag ∧ 0 < lkv ∧
                  edgeDiff (placeAt f₁ (i₁, !b₁) lkv) (placeAt f₂ (i₁, b₁) kv) i₁ = d := by
                have hcases := lataReplyTwo_closeNew_true (by omega : 1 ≤ kv') hcn
                dsimp only [nt, lkv, d, r2]
                rcases hcases with ⟨hk1, hnt, ⟨hl2, hd⟩ | ⟨hl1, hd⟩⟩ | ⟨hk2, hnt, hl2, hd⟩ |
                    ⟨hk2, hnt, hl1, hd⟩
                · have hkv1 : kv = 1 := by omega
                  refine ⟨hnt, by omega, ?_⟩
                  rw [hl2, hd, hkv1]
                  rcases hi₁_e with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                  unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
                  cases b₁ <;> simp [placeAt_apply, h1, h2, h3, h4]
                · have hkv1 : kv = 1 := by omega
                  refine ⟨hnt, by omega, ?_⟩
                  rw [hl1, hd, hkv1]
                  rcases hi₁_e with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                  unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
                  cases b₁ <;> simp [placeAt_apply, h1, h2, h3, h4]
                · have hkv2 : kv = 2 := by omega
                  refine ⟨hnt, by omega, ?_⟩
                  rw [hl2, hd, hkv2]
                  rcases hi₁_e with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                  unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
                  cases b₁ <;> simp [placeAt_apply, h1, h2, h3, h4]
                · have hkv2 : 2 ≤ kv := by omega
                  refine ⟨hnt, by omega, ?_⟩
                  rw [hl1, hd]
                  rcases hi₁_e with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                  unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
                  cases b₁ <;> simp [placeAt_apply, h1, h2, h3, h4, show 0 < kv by omega,
                    show kv ≠ 0 by omega, show ¬ kv ≤ 1 by omega]
              have hv_nb : IsEmptyVertex f₁ (placeAt f₂ (i₁, b₁) kv) (i₁, !b₁) := by
                cases b₁ <;>
                  simp [isEmptyVertex_iff, placeAt_apply, hi₁_e.1.1, hi₁_e.1.2, hi₁_e.2.1,
                    hi₁_e.2.2]
              refine .moveOwn (i₁, !b₁) lkv hv_nb (by simp [legalTroops_false_iff]; omega) ?_
              simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
                applyBudgetLata_lata, applyBudgetRaj_lata]
              have hvalid' : ValidHalfBoard e' nt h₀ b₀
                  (placeAt f₁ (i₁, !b₁) lkv) (placeAt f₂ (i₁, b₁) kv) := by
                refine ⟨?_, ?_, ?_⟩
                · have heq : emptyEdges (placeAt f₁ (i₁, !b₁) lkv) (placeAt f₂ (i₁, b₁) kv) =
                      (emptyEdges f₁ f₂).erase i₁ := by
                    ext j
                    simp only [Finset.mem_erase, mem_emptyEdges_iff]
                    by_cases hj : j = i₁
                    · subst j; cases b₁ <;> simp [isEmptyEdge_iff, isEmptyVertex_iff,
                      placeAt_apply] <;> omega
                    · have h1 : (j, false) ≠ (i₁, !b₁) := fun h => hj (congrArg Prod.fst h)
                      have h2 : (j, true) ≠ (i₁, !b₁) := fun h => hj (congrArg Prod.fst h)
                      have h3 : (j, false) ≠ (i₁, b₁) := fun h => hj (congrArg Prod.fst h)
                      have h4 : (j, true) ≠ (i₁, b₁) := fun h => hj (congrArg Prod.fst h)
                      simp [hj, isEmptyEdge_iff, isEmptyVertex_iff, placeAt_of_ne _ h1,
                        placeAt_of_ne _ h2, placeAt_of_ne _ h3, placeAt_of_ne _ h4]
                  rw [heq, Finset.card_erase_of_mem hj_mem, hv.1]; omega
                · rw [hspec.1]
                  have h1 : (h₀, !b₀) ≠ (i₁, !b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                  have h2 : (h₀, !b₀) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                  have h3 : (h₀, b₀) ≠ (i₁, !b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                  have h4 : (h₀, b₀) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                  refine ⟨⟨by rw [placeAt_of_ne _ h1]; exact hv.2.1.1.1,
                    by rw [placeAt_of_ne _ h2]; exact hv.2.1.1.2⟩, ?_⟩
                  cases tag <;> simpa only [placeAt_of_ne _ h3, placeAt_of_ne _ h4] using hv.2.1.2
                · intro j hj
                  by_cases hji : j = i₁
                  · subst j; right
                    cases b₁ <;> simp [isEmptyVertex_iff, placeAt_apply] <;> omega
                  · have h1 : (j, false) ≠ (i₁, !b₁) := fun h => hji (congrArg Prod.fst h)
                    have h2 : (j, true) ≠ (i₁, !b₁) := fun h => hji (congrArg Prod.fst h)
                    have h3 : (j, false) ≠ (i₁, b₁) := fun h => hji (congrArg Prod.fst h)
                    have h4 : (j, true) ≠ (i₁, b₁) := fun h => hji (congrArg Prod.fst h)
                    simpa only [isEmptyEdge_iff, isEmptyVertex_iff, placeAt_of_ne _ h1,
                      placeAt_of_ne _ h2, placeAt_of_ne _ h3, placeAt_of_ne _ h4] using hv.2.2 j hj
              have hbase' : baseDiff (placeAt f₁ (i₁, !b₁) lkv) (placeAt f₂ (i₁, b₁) kv) h₀ =
                  baseDiff f₁ f₂ h₀ + d := by
                rw [hbase_unch _ (fun j _ hji => by
                  have h1 : (j, false) ≠ (i₁, !b₁) := fun h => hji (congrArg Prod.fst h)
                  have h2 : (j, true) ≠ (i₁, !b₁) := fun h => hji (congrArg Prod.fst h)
                  have h3 : (j, false) ≠ (i₁, b₁) := fun h => hji (congrArg Prod.fst h)
                  have h4 : (j, true) ≠ (i₁, b₁) := fun h => hji (congrArg Prod.fst h)
                  simp [edgeDiff, edgeSurvL_eq, edgeSurvR_eq, placeAt_of_ne _ h1,
                    placeAt_of_ne _ h2, placeAt_of_ne _ h3, placeAt_of_ne _ h4]), hspec.2.2]
              have hb_lt50 : bound e' nt (tl - lkv) (tr - kv) + 2 * (e' : Int) < 50 := by omega
              refine (ih (by omega) nt (tl - lkv) (tr - kv) (by omega) (by omega) hb_lt50
                h₀ b₀ _ _ hvalid' fp false (by simp)).mono fun g₁ g₂ hg => ?_
              omega
            · -- Lata closes the OLD edge h₀ at (h₀, !b₀) with lkv, leaving i₁ as half-edge
              have hspec : 0 < lkv ∧ nt = (if kv' = 2 then .r2 else .r3) ∧ 2 ≤ kv' ∧
                  edgeDiff (placeAt f₁ (h₀, !b₀) lkv) (placeAt f₂ (i₁, b₁) kv) h₀ = d := by
                have hcases := lataReplyTwo_closeNew_false (by omega : 1 ≤ kv') hcn
                dsimp only [nt, lkv, d, r2]
                rcases hcases with ⟨hk2, hnt, ⟨htl12, hl1, hd⟩ | ⟨htr2, hl2, hd⟩⟩
                · refine ⟨by omega, hnt, hk2, ?_⟩
                  rw [hl1, hd]
                  have h1 : (h₀, false) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                  have h2 : (h₀, true) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                  rcases hv.2.1 with ⟨⟨ha, hb⟩, htag⟩
                  rcases htl12 with rfl | rfl <;>
                    (unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
                     rw [placeAt_of_ne _ h1, placeAt_of_ne _ h2]
                     cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at ha hb ⊢ <;>
                       simp [placeAt_apply, hb, htag.1, htag.2])
                · subst htr2
                  refine ⟨by omega, hnt, hk2, ?_⟩
                  rw [hl2, hd]
                  have h1 : (h₀, false) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                  have h2 : (h₀, true) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                  rcases hv.2.1 with ⟨⟨ha, hb⟩, ht1, ht2⟩
                  unfold edgeDiff; simp only [edgeSurvL_eq, edgeSurvR_eq]
                  rw [placeAt_of_ne _ h1, placeAt_of_ne _ h2]
                  cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at ha hb ⊢ <;>
                    simp [placeAt_apply, hb, ht1, ht2]
              have hv_h0 : IsEmptyVertex f₁ (placeAt f₂ (i₁, b₁) kv) (h₀, !b₀) := by
                have hne : (h₀, !b₀) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                exact ⟨hv.2.1.1.1, by rw [placeAt_of_ne _ hne]; exact hv.2.1.1.2⟩
              refine .moveOwn (h₀, !b₀) lkv hv_h0 (by simp [legalTroops_false_iff]; omega) ?_
              simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
                applyBudgetLata_lata, applyBudgetRaj_lata]
              have hvalid' : ValidHalfBoard e' nt i₁ b₁
                  (placeAt f₁ (h₀, !b₀) lkv) (placeAt f₂ (i₁, b₁) kv) := by
                refine ⟨?_, ?_, ?_⟩
                · have heq : emptyEdges (placeAt f₁ (h₀, !b₀) lkv) (placeAt f₂ (i₁, b₁) kv) =
                      (emptyEdges f₁ f₂).erase i₁ := by
                    ext j
                    simp only [Finset.mem_erase, mem_emptyEdges_iff]
                    by_cases hj : j = i₁
                    · subst j; cases b₁ <;> simp [isEmptyEdge_iff, isEmptyVertex_iff,
                      placeAt_apply] <;> omega
                    · by_cases hj0 : j = h₀
                      · subst j
                        constructor
                        · intro he
                          cases b₀ <;> simp [isEmptyEdge_iff, isEmptyVertex_iff,
                            placeAt_apply] at he <;> omega
                        · intro ⟨_, he⟩
                          exact (halfEdge_not_mem_emptyEdges hv (mem_emptyEdges_iff.mpr he)).elim
                      · have h1 : (j, false) ≠ (h₀, !b₀) := fun h => hj0 (congrArg Prod.fst h)
                        have h2 : (j, true) ≠ (h₀, !b₀) := fun h => hj0 (congrArg Prod.fst h)
                        have h3 : (j, false) ≠ (i₁, b₁) := fun h => hj (congrArg Prod.fst h)
                        have h4 : (j, true) ≠ (i₁, b₁) := fun h => hj (congrArg Prod.fst h)
                        simp [hj, isEmptyEdge_iff, isEmptyVertex_iff, placeAt_of_ne _ h1,
                          placeAt_of_ne _ h2, placeAt_of_ne _ h3, placeAt_of_ne _ h4]
                  rw [heq, Finset.card_erase_of_mem hj_mem, hv.1]; omega
                · have h1 : (i₁, !b₁) ≠ (h₀, !b₀) := fun h => hj_ne (congrArg Prod.fst h)
                  have h2 : (i₁, b₁) ≠ (h₀, !b₀) := fun h => hj_ne (congrArg Prod.fst h)
                  refine ⟨⟨by rw [placeAt_of_ne _ h1]; cases b₁ <;> simp [hi₁_e.1.1, hi₁_e.2.1],
                    by cases b₁ <;> simp [placeAt_apply, hi₁_e.1.2, hi₁_e.2.2]⟩, ?_⟩
                  rw [hspec.2.1]
                  by_cases hkv2 : kv' = 2
                  · simp only [hkv2, ↓reduceIte]
                    exact ⟨by rw [placeAt_of_ne _ h2]; cases b₁ <;> simp [hi₁_e.1.1, hi₁_e.2.1],
                      by simp; omega⟩
                  · simp only [hkv2, ↓reduceIte]
                    exact ⟨by rw [placeAt_of_ne _ h2]; cases b₁ <;> simp [hi₁_e.1.1, hi₁_e.2.1],
                      by simp; omega⟩
                · intro j hj
                  by_cases hj0 : j = h₀
                  · subst j; right
                    have hne1 : (h₀, false) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                    have hne2 : (h₀, true) ≠ (i₁, b₁) := fun h => hj_ne (congrArg Prod.fst h).symm
                    rcases hv.2.1 with ⟨_, htag⟩
                    have hlkv_pos : 0 < lkv := hspec.1
                    cases b₀
                    · simp only [Bool.not_false]
                      refine ⟨?_, ?_⟩
                      · intro ⟨hl, hr⟩
                        rw [placeAt_of_ne _ (by simp)] at hl
                        rw [placeAt_of_ne _ hne1] at hr
                        cases tag <;> (dsimp only [HalfEdgeMatches] at htag; omega)
                      · intro ⟨hl, _⟩; simp at hl; omega
                    · simp only [Bool.not_true]
                      refine ⟨?_, ?_⟩
                      · intro ⟨hl, _⟩; simp at hl; omega
                      · intro ⟨hl, hr⟩
                        rw [placeAt_of_ne _ (by simp)] at hl
                        rw [placeAt_of_ne _ hne2] at hr
                        cases tag <;> (dsimp only [HalfEdgeMatches] at htag; omega)
                  · have h1 : (j, false) ≠ (h₀, !b₀) := fun h => hj0 (congrArg Prod.fst h)
                    have h2 : (j, true) ≠ (h₀, !b₀) := fun h => hj0 (congrArg Prod.fst h)
                    have h3 : (j, false) ≠ (i₁, b₁) := fun h => hj (congrArg Prod.fst h)
                    have h4 : (j, true) ≠ (i₁, b₁) := fun h => hj (congrArg Prod.fst h)
                    simpa only [isEmptyEdge_iff, isEmptyVertex_iff, placeAt_of_ne _ h1,
                      placeAt_of_ne _ h2, placeAt_of_ne _ h3, placeAt_of_ne _ h4] using hv.2.2 j hj0
              have hbase' : baseDiff (placeAt f₁ (h₀, !b₀) lkv) (placeAt f₂ (i₁, b₁) kv) i₁ =
                  baseDiff f₁ f₂ h₀ + d := by
                have hmem_h : h₀ ∈ Finset.univ.erase i₁ :=
                  Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ _⟩
                have hmem_i : i₁ ∈ Finset.univ.erase h₀ :=
                  Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩
                unfold baseDiff
                have s1 := Finset.add_sum_erase _
                  (edgeDiff (placeAt f₁ (h₀, !b₀) lkv) (placeAt f₂ (i₁, b₁) kv)) hmem_h
                have s2 := Finset.add_sum_erase _ (edgeDiff f₁ f₂) hmem_i
                have herase :
                    (Finset.univ.erase i₁).erase h₀ = (Finset.univ.erase h₀).erase i₁ := by
                  ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact and_comm
                have hc : ∑ j ∈ (Finset.univ.erase i₁).erase h₀,
                      edgeDiff (placeAt f₁ (h₀, !b₀) lkv) (placeAt f₂ (i₁, b₁) kv) j =
                    ∑ j ∈ (Finset.univ.erase h₀).erase i₁, edgeDiff f₁ f₂ j := by
                  rw [herase]
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hji := Finset.ne_of_mem_erase hj
                  have hj0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                  have h1 : (j, false) ≠ (h₀, !b₀) := fun h => hj0 (congrArg Prod.fst h)
                  have h2 : (j, true) ≠ (h₀, !b₀) := fun h => hj0 (congrArg Prod.fst h)
                  have h3 : (j, false) ≠ (i₁, b₁) := fun h => hji (congrArg Prod.fst h)
                  have h4 : (j, true) ≠ (i₁, b₁) := fun h => hji (congrArg Prod.fst h)
                  simp [edgeDiff, edgeSurvL_eq, edgeSurvR_eq, placeAt_of_ne _ h1,
                    placeAt_of_ne _ h2, placeAt_of_ne _ h3, placeAt_of_ne _ h4]
                have hz := edgeDiff_zero_of_empty hi₁_e
                have hd_eq := hspec.2.2.2
                omega
              have hb_lt50 : bound e' nt (tl - lkv) (tr - kv) + 2 * (e' : Int) < 50 := by omega
              refine (ih (by omega) nt (tl - lkv) (tr - kv) (by omega) (by omega) hb_lt50
                i₁ b₁ _ _ hvalid' fp false (by simp)).mono fun g₁ g₂ hg => ?_
              omega

/-! ### Public Case-2 refutation theorems for Section 4.1 Theorem, Part (b) -/

/-- Lata has an explicit strategy on `matchingGraph 6` with budgets `(T_L = 11, T_R = 12)` ensuring
that Raj never wins by two or more territories (`¬ IsStrongWin .raj`). -/
theorem lata_guard_strongWin_six_edges_eleven_twelve :
    HasStrategy (matchingGraph 6) 11 12 .lata (fun f₁ f₂ => ¬ IsStrongWin .raj f₁ f₂) := by
  refine .moveOwn (0, false) 2 ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]) ?_
  simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
    applyBudgetRaj_lata]
  have hvalid : ValidHalfBoard 5 .l2 0 false (placeAt (fun _ : Fin 6 × Bool => 0) (0, false) 2)
      (fun _ => 0) := by
    refine ⟨?_, ⟨by simp [isEmptyVertex_iff,
      placeAt_apply], by simp, rfl⟩, fun j hj => Or.inl ?_⟩
    · have heq : emptyEdges (placeAt (fun _ : Fin 6 × Bool => 0) (0, false) 2) (fun _ => 0) =
          Finset.univ.erase (0 : Fin 6) := by
        ext j
        simp only [mem_emptyEdges_iff, Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases hj : j = 0
        · subst j; simp [isEmptyEdge_iff, isEmptyVertex_iff, placeAt_apply]
        · have h1 : (j, false) ≠ (0, false) := fun h => hj (congrArg Prod.fst h)
          have h2 : (j, true) ≠ (0, false) := fun h => hj (congrArg Prod.fst h)
          simp [hj, isEmptyEdge_iff, isEmptyVertex_iff, placeAt_of_ne _ h1, placeAt_of_ne _ h2]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · have h1 : (j, false) ≠ (0, false) := fun h => hj (congrArg Prod.fst h)
      have h2 : (j, true) ≠ (0, false) := fun h => hj (congrArg Prod.fst h)
      simp [isEmptyEdge_iff, isEmptyVertex_iff, placeAt_of_ne _ h1, placeAt_of_ne _ h2]
  have hbase : baseDiff (placeAt (fun _ : Fin 6 × Bool => 0) (0, false) 2) (fun _ => 0) 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjne := Finset.ne_of_mem_erase hj
    have h1 : (j, false) ≠ (0, false) := fun h => hjne (congrArg Prod.fst h)
    have h2 : (j, true) ≠ (0, false) := fun h => hjne (congrArg Prod.fst h)
    simp [edgeDiff, edgeSurvL_eq, edgeSurvR_eq, placeAt_of_ne _ h1, placeAt_of_ne _ h2]
  have hb : bound 5 .l2 9 12 + 2 * (5 : Int) < 50 := by rw [bound_start]; omega
  refine (lata_guard_of_bound 5 (by omega) .l2 9 12 (by omega) (by omega) hb 0 false _ _ hvalid
    none false (by simp)).mono fun g₁ g₂ hg => ?_
  rw [hbase, bound_start] at hg
  simp only [isStrongWin_raj_iff]
  omega

/-- **Case-2 Refutation of Section 4.1 Theorem, Part (b)** (`main.tex:620-626`): on a disjoint union
of `N = 6` edges (`matchingGraph 6`) with Raj having `T_R = 12 = N + 6` troops and Lata having
`T_L = 11 < T_R` troops, Raj does *not* have a strongly winning strategy. -/
theorem not_raj_strongWinningStrategy_six_edges_eleven_twelve :
    ¬ HasStrongWinningStrategy (matchingGraph 6) 11 12 .raj :=
  not_hasStrongWinningStrategy_of_opp_guard (p := .raj)
    lata_guard_strongWin_six_edges_eleven_twelve

/-- Transfer of the Case-2 refutation of Section 4.1 Theorem, Part (b) to any finite simple graph
whose top subgraph is a perfect matching on 12 vertices (`N = 6` edges). -/
theorem not_raj_strongWinningStrategy_of_isPerfectMatching_six_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hpm : (⊤ : G.Subgraph).IsPerfectMatching)
    (hcard : Fintype.card V = 12) :
    ¬ HasStrongWinningStrategy G 11 12 .raj := by
  intro h
  obtain ⟨e⟩ := exists_iso_matchingGraph_of_isPerfectMatching G 6 hpm hcard
  exact not_raj_strongWinningStrategy_six_edges_eleven_twelve (h.iso_transfer e)

end Papers.arxiv_2406_05742
