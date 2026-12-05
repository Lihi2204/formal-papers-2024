module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakashima, Dominik Köppl, Mitsuru
   Funakoshi, Shunsuke Inenaga, Hideo Bannai, "Edit and Alphabet-Ordering Sensitivity of
   Lex-parse", arXiv:2402.19223, https://arxiv.org/abs/2402.19223. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19223.BmsAndLexParse
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Algorithms.Lean.EditDistance.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Upper Bounds on Edit and Alphabet-Ordering Sensitivity of Lex-parse

This module proves **Theorem 1 (`thm:sensitivity_UB`, `main.tex:255`)** of
*Edit and Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`):
`MS_sub(v, n), MS_ins(v, n), MS_del(v, n), AOS(v, n) ∈ O(log n)`.

Combining `BmsAndLexParse` (`b(w) ≤ v(w) ≤ 7 · b(w) · (log₂ |w| + 1)`) with constant-factor
stability of bidirectional macro schemes under single edit operations (`bmsSize_edit_bound`,
following Akagi–Funakoshi–Inenaga 2023), we derive all four `O(log n)` upper bounds under
standard Lean axioms.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Cslib.Algorithms.Lean.EditDistance
open Filter Asymptotics

/-! ## Constant-Factor Edit Stability of `b(w)` (Akagi et al. 2023) -/

private theorem editScript_src_eq_tgt_zero {α : Type*} [DecidableEq α] :
    ∀ (s : EditScript α), EditScript.cost Costs.unit s = 0 →
      EditScript.src s = EditScript.tgt s
  | [], _ => by simp
  | o :: s, hs => by
    rw [EditScript.cost_cons] at hs
    cases o with
    | del _ => simp [EditOp.cost] at hs
    | ins _ => simp [EditOp.cost] at hs
    | sub x y =>
      simp only [EditOp.cost, Costs.unit_sub] at hs
      split_ifs at hs with hxy
      · subst hxy
        simp [EditOp.src, EditOp.tgt, editScript_src_eq_tgt_zero s (by omega)]
      · omega

private theorem editScript_eq_one_cases {α : Type*} [DecidableEq α] :
    ∀ (s : EditScript α), EditScript.cost Costs.unit s = 1 →
      (∃ u v a b, a ≠ b ∧ EditScript.src s = u ++ [a] ++ v ∧ EditScript.tgt s = u ++ [b] ++ v) ∨
      (∃ u v a, EditScript.src s = u ++ [a] ++ v ∧ EditScript.tgt s = u ++ v) ∨
      (∃ u v b, EditScript.src s = u ++ v ∧ EditScript.tgt s = u ++ [b] ++ v)
  | [], h => by simp at h
  | o :: s, h => by
    rw [EditScript.cost_cons] at h
    cases o with
    | del a =>
      have hs0 : EditScript.cost Costs.unit s = 0 := by simp [EditOp.cost] at h; omega
      have hst := editScript_src_eq_tgt_zero s hs0
      exact Or.inr (Or.inl ⟨[], EditScript.src s, a,
        by simp [EditOp.src], by simp [EditOp.tgt, hst]⟩)
    | ins b =>
      have hs0 : EditScript.cost Costs.unit s = 0 := by simp [EditOp.cost] at h; omega
      have hst := editScript_src_eq_tgt_zero s hs0
      exact Or.inr (Or.inr ⟨[], EditScript.src s, b,
        by simp [EditOp.src], by simp [EditOp.tgt, hst]⟩)
    | sub a b =>
      simp only [EditOp.cost, Costs.unit_sub] at h
      split_ifs at h with hab
      · subst hab
        have hs1 : EditScript.cost Costs.unit s = 1 := by omega
        rcases editScript_eq_one_cases s hs1 with
          ⟨u, v, x, y, hxy, h1, h2⟩ | ⟨u, v, x, h1, h2⟩ | ⟨u, v, y, h1, h2⟩
        · exact Or.inl ⟨a :: u, v, x, y, hxy,
            by simp [EditOp.src, h1], by simp [EditOp.tgt, h2]⟩
        · exact Or.inr (Or.inl ⟨a :: u, v, x,
            by simp [EditOp.src, h1], by simp [EditOp.tgt, h2]⟩)
        · exact Or.inr (Or.inr ⟨a :: u, v, y,
            by simp [EditOp.src, h1], by simp [EditOp.tgt, h2]⟩)
      · have hs0 : EditScript.cost Costs.unit s = 0 := by omega
        have hst := editScript_src_eq_tgt_zero s hs0
        exact Or.inl ⟨[], EditScript.src s, a, b, hab,
          by simp [EditOp.src], by simp [EditOp.tgt, hst]⟩

private theorem list_take_drop_eq_of_eq_on {α : Type*} {w₁ w₂ : List α} {a b L : ℕ}
    (h1 : a + L ≤ w₁.length) (h2 : b + L ≤ w₂.length)
    (heq : ∀ t (ht : t < L), w₁[a + t]'(by omega) = w₂[b + t]'(by omega)) :
    (w₁.drop a).take L = (w₂.drop b).take L := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro t ht1 ht2
    simp only [List.length_take, List.length_drop] at ht1
    have ht : t < L := by omega
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
    exact heq t ht

private theorem length_flatMap_le {β γ : Type*} (l : List β) (f : β → List γ) (c : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ c) :
    (l.flatMap f).length ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- A phrase consistent with an existing BMS `S` on `w`: either an explicit single character or
a valid sub-copy whose pointers agree with `S.ptr`. -/
private structure IsValidPiece {α : Type*} (w : List α) (S : BidirectionalMacroScheme w)
    (q : BmsPhrase) : Prop where
  len_pos : 1 ≤ q.len
  end_le : q.start + q.len ≤ w.length
  src_spec : match q.src with
    | none => q.len = 1
    | some s =>
      s + q.len ≤ w.length ∧ (w.drop q.start).take q.len = (w.drop s).take q.len ∧
      ∀ t < q.len, S.ptr (q.start + t) = some (s + t)

private theorem isValidPiece_of_mem {α : Type*} {w : List α} (S : BidirectionalMacroScheme w)
    {p : BmsPhrase} (hp : p ∈ S.phrases) : IsValidPiece w S p := by
  have hpv := S.valid p hp
  refine ⟨hpv.1, hpv.2.1, ?_⟩
  cases hsrc : p.src with
  | none => rw [hsrc] at hpv; exact hpv.2.2
  | some s =>
    rw [hsrc] at hpv
    refine ⟨hpv.2.2.1, hpv.2.2.2, fun t ht ↦ ?_⟩
    obtain ⟨p', hp', h1, h2, hm⟩ := S.cover (p.start + t) (by omega)
    have hpeq := isPartitionFrom_unique S.partition hp' hp h1 h2 (by omega) (by omega)
    rw [hpeq, hsrc] at hm
    simpa using hm

private theorem isValidPiece_sub {α : Type*} {w : List α} {S : BidirectionalMacroScheme w}
    {p : BmsPhrase} (hp : IsValidPiece w S p) {off len : ℕ}
    (hlen : 1 ≤ len) (hoff : off + len ≤ p.len) :
    IsValidPiece w S ⟨p.start + off, len, p.src.map (· + off)⟩ := by
  have hp2 := hp.end_le
  have hp3 := hp.src_spec
  refine ⟨hlen, by dsimp only; omega, ?_⟩
  cases hsrc : p.src with
  | none =>
    rw [hsrc] at hp3
    simp only [Option.map_none]
    omega
  | some s =>
    rw [hsrc] at hp3
    simp only [Option.map_some]
    refine ⟨by omega, take_drop_eq_of_subinterval hp3.2.1 hoff, fun t ht ↦ ?_⟩
    simpa [Nat.add_assoc] using hp3.2.2 (off + t) (by omega)

private theorem isValidPiece_explicit {α : Type*} {w : List α} (S : BidirectionalMacroScheme w)
    {pos : ℕ} (hpos : pos < w.length) :
    IsValidPiece w S ⟨pos, 1, none⟩ :=
  ⟨le_rfl, by dsimp only; omega, rfl⟩

/-- Construct a BMS on `w₂` from a partition `ps` whose copy phrases map via `g : ℕ → ℕ` back to
matching substrings and valid pointers of `S` on `w₁`. -/
private noncomputable def bmsOfTransport {α : Type*} {w₁ w₂ : List α}
    (S : BidirectionalMacroScheme w₁) (ps : List BmsPhrase) (g : ℕ → ℕ)
    (hpart : IsPartitionFrom 0 w₂.length ps)
    (hvalid : ∀ r ∈ ps, 1 ≤ r.len ∧ r.start + r.len ≤ w₂.length ∧
      match r.src with
      | none => r.len = 1
      | some s =>
        s + r.len ≤ w₂.length ∧ (w₂.drop r.start).take r.len = (w₂.drop s).take r.len ∧
        ∀ t < r.len, g (r.start + t) < w₁.length ∧ S.ptr (g (r.start + t)) = some (g (s + t))) :
    BidirectionalMacroScheme w₂ where
  phrases := ps
  ptr := ptrOfPartition w₂ ps hpart
  partition := hpart
  valid := fun r hr ↦ by
    have hv := hvalid r hr
    refine ⟨hv.1, hv.2.1, ?_⟩
    cases hsrc : r.src with
    | none => simpa [hsrc] using hv.2.2
    | some s => rw [hsrc] at hv; exact ⟨hv.2.2.1, hv.2.2.2.1⟩
  cover := cover_ptrOfPartition w₂ ps hpart
  wf := by
    refine Subrelation.wf
      (r := InvImage (fun j i ↦ i < w₁.length ∧ S.ptr i = some j) g) ?_
      (InvImage.wf g S.wf)
    intro j i ⟨hi, hptr⟩
    obtain ⟨r, hr, hri, hir, hm⟩ := cover_ptrOfPartition w₂ ps hpart i hi
    have hrv := hvalid r hr
    cases hsrc : r.src with
    | none => rw [hsrc] at hm; rw [hm] at hptr; exact absurd hptr (by simp)
    | some s =>
      rw [hsrc] at hm hrv
      rw [hm] at hptr
      have hj : j = s + (i - r.start) := Option.some.inj hptr.symm
      subst hj
      change g i < w₁.length ∧ S.ptr (g i) = some (g (s + (i - r.start)))
      simpa [show r.start + (i - r.start) = i by omega] using hrv.2.2.2.2 (i - r.start) (by omega)

private def splitSrcAvoid (e : ℕ) (p : BmsPhrase) : List BmsPhrase :=
  match p.src with
  | none => [p]
  | some s =>
    if s ≤ e ∧ e < s + p.len then
      (if s < e then [⟨p.start, e - s, some s⟩] else []) ++
      [⟨p.start + (e - s), 1, none⟩] ++
      (if e + 1 < s + p.len then
        [⟨p.start + (e - s) + 1, s + p.len - (e + 1), some (e + 1)⟩] else [])
    else
      [p]

private theorem splitSrcAvoid_length_le (e : ℕ) (p : BmsPhrase) :
    (splitSrcAvoid e p).length ≤ 3 := by
  unfold splitSrcAvoid
  cases p.src with
  | none => simp
  | some s => dsimp only; split_ifs <;> simp

private theorem isPartitionFrom_splitSrcAvoid (e : ℕ) {p : BmsPhrase} (hlen : 1 ≤ p.len) :
    IsPartitionFrom p.start (p.start + p.len) (splitSrcAvoid e p) := by
  unfold splitSrcAvoid
  cases p.src with
  | none => simp [hlen]
  | some s =>
    dsimp only
    split_ifs <;> simp <;> omega

private theorem splitSrcAvoid_spec {α : Type*} {w : List α} {S : BidirectionalMacroScheme w}
    (e : ℕ) {p r : BmsPhrase} (hp : IsValidPiece w S p) (hr : r ∈ splitSrcAvoid e p) :
    IsValidPiece w S r ∧ p.start ≤ r.start ∧ r.start + r.len ≤ p.start + p.len ∧
      match r.src with
      | none => True
      | some s => e < s ∨ s + r.len ≤ e := by
  unfold splitSrcAvoid at hr
  cases hsrc : p.src with
  | none =>
    rw [hsrc] at hr
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨hp, le_rfl, le_rfl, by simp [hsrc]⟩
  | some s =>
    rw [hsrc] at hr
    dsimp only at hr
    split_ifs at hr with h1 h2 h3
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with (rfl | rfl) | rfl
      · have hsub := isValidPiece_sub hp (off := 0) (len := e - s) (by omega) (by omega)
        simp only [Nat.add_zero, hsrc, Option.map_some] at hsub
        exact ⟨hsub, le_rfl, by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
      · exact ⟨isValidPiece_explicit S (by have := hp.end_le; omega),
          by dsimp only; omega, by dsimp only; omega, trivial⟩
      · have hsub := isValidPiece_sub hp (off := e - s + 1) (len := s + p.len - (e + 1))
          (by omega) (by omega)
        simp only [hsrc, Option.map_some, show s + (e - s + 1) = e + 1 by omega,
          show p.start + (e - s + 1) = p.start + (e - s) + 1 by omega] at hsub
        exact ⟨hsub, by dsimp only; omega, by dsimp only; omega, Or.inl (by omega)⟩
    · simp only [List.mem_append, List.mem_singleton, List.append_nil] at hr
      rcases hr with rfl | rfl
      · have hsub := isValidPiece_sub hp (off := 0) (len := e - s) (by omega) (by omega)
        simp only [Nat.add_zero, hsrc, Option.map_some] at hsub
        exact ⟨hsub, le_rfl, by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
      · exact ⟨isValidPiece_explicit S (by have := hp.end_le; omega),
          by dsimp only; omega, by dsimp only; omega, trivial⟩
    · simp only [List.nil_append, List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨isValidPiece_explicit S (by have := hp.end_le; omega),
          by dsimp only; omega, by dsimp only; omega, trivial⟩
      · have hsub := isValidPiece_sub hp (off := e - s + 1) (len := s + p.len - (e + 1))
          (by omega) (by omega)
        simp only [hsrc, Option.map_some, show s + (e - s + 1) = e + 1 by omega,
          show p.start + (e - s + 1) = p.start + (e - s) + 1 by omega] at hsub
        exact ⟨hsub, by dsimp only; omega, by dsimp only; omega, Or.inl (by omega)⟩
    · simp only [List.nil_append, List.append_nil, List.mem_singleton] at hr; subst hr
      exact ⟨isValidPiece_explicit S (by have := hp.end_le; omega),
        by dsimp only; omega, by dsimp only; omega, trivial⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨hp, le_rfl, le_rfl, by rw [hsrc]; dsimp only; omega⟩

private def splitTgtSub (e : ℕ) (p : BmsPhrase) : List BmsPhrase :=
  if p.start ≤ e ∧ e < p.start + p.len then
    (if p.start < e then [⟨p.start, e - p.start, p.src⟩] else []) ++
    [⟨e, 1, none⟩] ++
    (if e + 1 < p.start + p.len then
      [⟨e + 1, p.start + p.len - (e + 1), p.src.map (· + (e + 1 - p.start))⟩] else [])
  else
    [p]

private theorem isPartitionFrom_splitTgtSub (e : ℕ) {p : BmsPhrase} (hlen : 1 ≤ p.len) :
    IsPartitionFrom p.start (p.start + p.len) (splitTgtSub e p) := by
  unfold splitTgtSub
  split_ifs <;> simp <;> omega

private theorem splitTgtSub_spec {α : Type*} {w : List α} {S : BidirectionalMacroScheme w}
    (e : ℕ) {p q : BmsPhrase} (hp : IsValidPiece w S p) (hq : q ∈ splitTgtSub e p) :
    IsValidPiece w S q ∧ (q.src = none ∨ e < q.start ∨ q.start + q.len ≤ e) := by
  unfold splitTgtSub at hq
  split_ifs at hq with h1 h2 h3
  · simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with (rfl | rfl) | rfl
    · have hsub := isValidPiece_sub hp (off := 0) (len := e - p.start) (by omega) (by omega)
      exact ⟨by simpa using hsub, Or.inr (Or.inr (by dsimp only; omega))⟩
    · exact ⟨isValidPiece_explicit S (by have := hp.end_le; omega), Or.inl rfl⟩
    · have hsub := isValidPiece_sub hp (off := e + 1 - p.start)
        (len := p.start + p.len - (e + 1)) (by omega) (by omega)
      simp only [show p.start + (e + 1 - p.start) = e + 1 by omega] at hsub
      exact ⟨hsub, Or.inr (Or.inl (by dsimp only; omega))⟩
  · simp only [List.mem_append, List.mem_singleton, List.append_nil] at hq
    rcases hq with rfl | rfl
    · have hsub := isValidPiece_sub hp (off := 0) (len := e - p.start) (by omega) (by omega)
      exact ⟨by simpa using hsub, Or.inr (Or.inr (by dsimp only; omega))⟩
    · exact ⟨isValidPiece_explicit S (by have := hp.end_le; omega), Or.inl rfl⟩
  · simp only [List.nil_append, List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨isValidPiece_explicit S (by have := hp.end_le; omega), Or.inl rfl⟩
    · have hsub := isValidPiece_sub hp (off := e + 1 - p.start)
        (len := p.start + p.len - (e + 1)) (by omega) (by omega)
      simp only [show p.start + (e + 1 - p.start) = e + 1 by omega] at hsub
      exact ⟨hsub, Or.inr (Or.inl (by dsimp only; omega))⟩
  · simp only [List.nil_append, List.append_nil, List.mem_singleton] at hq; subst hq
    exact ⟨isValidPiece_explicit S (by have := hp.end_le; omega), Or.inl rfl⟩
  · simp only [List.mem_singleton] at hq; subst hq
    exact ⟨hp, Or.inr (by omega)⟩

private theorem bmsSize_le_of_sub {α : Type*} {u v : List α} {a b : α} :
    bmsSize (u ++ [b] ++ v) ≤ 9 * bmsSize (u ++ [a] ++ v) := by
  let w₁ := u ++ [a] ++ v
  let w₂ := u ++ [b] ++ v
  let e := u.length
  have hlen : w₂.length = w₁.length := by simp [w₁, w₂]
  have hchar : ∀ i (hi : i < w₁.length), i ≠ e → w₂[i]'(by omega) = w₁[i] := by
    intro i hi hne
    simp only [w₁, w₂, List.append_assoc, List.singleton_append]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    · rw [List.getElem_append_right (le_of_lt hgt), List.getElem_append_right (le_of_lt hgt)]
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - u.length ≠ 0)
      simp [hd]
  obtain ⟨S, hS⟩ := exists_opt_bms w₁
  let ps1 := S.phrases.flatMap (splitTgtSub e)
  let ps2 := ps1.flatMap (splitSrcAvoid e)
  have hpart1 : IsPartitionFrom 0 w₁.length ps1 :=
    isPartitionFrom_flatMap S.partition fun p hp ↦ isPartitionFrom_splitTgtSub e (S.valid p hp).1
  have hpart2 : IsPartitionFrom 0 w₂.length ps2 := by
    rw [hlen]
    exact isPartitionFrom_flatMap hpart1 fun p hp ↦
      isPartitionFrom_splitSrcAvoid e (isPartitionFrom_mem_bounds hpart1 hp).2.1
  let S₂ := bmsOfTransport S ps2 id hpart2 fun r hr ↦ by
    obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr
    obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
    obtain ⟨hqv, hqne⟩ := splitTgtSub_spec e (isValidPiece_of_mem S hp) hqp
    obtain ⟨hrv, hst, hend, hrne⟩ := splitSrcAvoid_spec e hqv hrq
    have hr_end := hrv.end_le
    have hr_spec := hrv.src_spec
    refine ⟨hrv.len_pos, by omega, ?_⟩
    cases hsrc : r.src with
    | none => rw [hsrc] at hr_spec; exact hr_spec
    | some s =>
      rw [hsrc] at hr_spec hrne
      have hq_src_ne : q.src ≠ none := by
        intro hqn; unfold splitSrcAvoid at hrq; rw [hqn] at hrq
        simp only [List.mem_singleton] at hrq; subst hrq; rw [hqn] at hsrc; cases hsrc
      have hr_tgt : e < r.start ∨ r.start + r.len ≤ e := by
        rcases hqne with h | h | h
        · exact absurd h hq_src_ne
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      refine ⟨by omega, ?_, fun t ht ↦ ⟨by dsimp only [id]; omega, hr_spec.2.2 t ht⟩⟩
      apply list_take_drop_eq_of_eq_on (by omega) (by omega)
      intro t ht
      rw [hchar (r.start + t) (by omega) (by omega), hchar (s + t) (by omega) (by omega)]
      have hget := congrArg (fun l ↦ l[t]?) hr_spec.2.1
      simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : r.start + t < w₁.length),
        List.getElem?_eq_getElem (by omega : s + t < w₁.length), Option.some.injEq] at hget
      exact hget
  have hts_le : ∀ p, (splitTgtSub e p).length ≤ 3 := fun p ↦ by
    unfold splitTgtSub; split_ifs <;> simp
  calc bmsSize w₂ ≤ ps2.length := bmsSize_le S₂
    _ ≤ 3 * ps1.length :=
      length_flatMap_le ps1 (splitSrcAvoid e) 3 (fun p _ ↦ splitSrcAvoid_length_le e p)
    _ ≤ 3 * (3 * S.phrases.length) :=
      Nat.mul_le_mul_left 3 (length_flatMap_le S.phrases (splitTgtSub e) 3 (fun p _ ↦ hts_le p))
    _ = 9 * bmsSize w₁ := by rw [hS]; ring

private def splitTgtDel (e : ℕ) (p : BmsPhrase) : List BmsPhrase :=
  if p.start ≤ e ∧ e < p.start + p.len then
    (if p.start < e then [⟨p.start, e - p.start, p.src⟩] else []) ++
    (if e + 1 < p.start + p.len then
      [⟨e + 1, p.start + p.len - (e + 1), p.src.map (· + (e + 1 - p.start))⟩] else [])
  else
    [p]

private def shiftDelPhrase (e : ℕ) (p : BmsPhrase) : BmsPhrase :=
  ⟨if p.start < e then p.start else p.start - 1, p.len,
   p.src.map (fun s ↦ if s < e then s else s - 1)⟩

private theorem isPartitionFrom_del_flatMap (e : ℕ) :
    ∀ {a b : ℕ} {ps : List BmsPhrase}, IsPartitionFrom a b ps →
      IsPartitionFrom (if a ≤ e then a else a - 1) (if b ≤ e then b else b - 1)
        (((ps.flatMap (splitTgtDel e)).flatMap (splitSrcAvoid e)).map (shiftDelPhrase e))
  | a, b, [], h => by simp only [isPartitionFrom_nil] at h; subst h; simp
  | a, b, p :: qs, h => by
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨rfl, hlen, hrest⟩
    have ih := isPartitionFrom_del_flatMap e hrest
    simp only [List.flatMap_cons, List.flatMap_append, List.map_append]
    refine isPartitionFrom_append ?_ ih
    have hmap : ∀ c d (l : List BmsPhrase), IsPartitionFrom c d l → (e < c ∨ d ≤ e) →
        IsPartitionFrom (if c ≤ e then c else c - 1) (if d ≤ e then d else d - 1)
          (l.map (shiftDelPhrase e)) := by
      intro c d l hl hcd
      induction l generalizing c with
      | nil => simp only [isPartitionFrom_nil] at hl; subst hl; simp
      | cons r rs ihr =>
        rw [isPartitionFrom_cons] at hl
        rcases hl with ⟨rfl, hrl, hrr⟩
        have hd_ge := isPartitionFrom_le hrr
        simp only [List.map_cons, isPartitionFrom_cons, shiftDelPhrase]
        refine ⟨by rcases hcd with h | h <;> split_ifs <;> omega, hrl, ?_⟩
        have hnext : (if r.start ≤ e then r.start else r.start - 1) + r.len =
            if r.start + r.len ≤ e then r.start + r.len else r.start + r.len - 1 := by
          rcases hcd with h | h <;> split_ifs <;> omega
        rw [hnext]
        exact ihr (r.start + r.len) hrr
          (by rcases hcd with h | h <;> [exact Or.inl (by omega); exact Or.inr h])
    have hpiece : ∀ q : BmsPhrase, 1 ≤ q.len → (e < q.start ∨ q.start + q.len ≤ e) →
        IsPartitionFrom (if q.start ≤ e then q.start else q.start - 1)
          (if q.start + q.len ≤ e then q.start + q.len else q.start + q.len - 1)
          ((splitSrcAvoid e q).map (shiftDelPhrase e)) :=
      fun q hql hqne ↦ hmap q.start (q.start + q.len) _ (isPartitionFrom_splitSrcAvoid e hql) hqne
    unfold splitTgtDel
    by_cases h1 : p.start ≤ e ∧ e < p.start + p.len
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, show ¬(p.start + p.len ≤ e) by omega]
      by_cases h2 : p.start < e <;> by_cases h3 : e + 1 < p.start + p.len
      · simp only [h2, h3, ↓reduceIte, List.flatMap_append, List.flatMap_singleton, List.map_append]
        have hp1 := hpiece ⟨p.start, e - p.start, p.src⟩ (by dsimp only; omega)
          (Or.inr (by dsimp only; omega))
        have hp2 := hpiece ⟨e + 1, p.start + p.len - (e + 1),
          p.src.map (· + (e + 1 - p.start))⟩ (by dsimp only; omega) (Or.inl (by dsimp only; omega))
        dsimp only at hp1 hp2
        simp only [show p.start + (e - p.start) = e by omega,
          show e + 1 + (p.start + p.len - (e + 1)) = p.start + p.len by omega,
          h1.1, le_refl, ↓reduceIte, show ¬(e + 1 ≤ e) by omega, show e + 1 - 1 = e by omega,
          show ¬(p.start + p.len ≤ e) by omega] at hp1 hp2
        exact isPartitionFrom_append hp1 hp2
      · simp only [h2, h3, ↓reduceIte, List.append_nil, List.flatMap_singleton]
        have hp1 := hpiece ⟨p.start, e - p.start, p.src⟩ (by dsimp only; omega)
          (Or.inr (by dsimp only; omega))
        dsimp only at hp1
        simp only [show p.start + (e - p.start) = e by omega, h1.1, le_refl, ↓reduceIte] at hp1
        rwa [show p.start + p.len - 1 = e by omega]
      · simp only [h2, h3, ↓reduceIte, List.nil_append, List.flatMap_singleton]
        have hp2 := hpiece ⟨e + 1, p.start + p.len - (e + 1),
          p.src.map (· + (e + 1 - p.start))⟩ (by dsimp only; omega) (Or.inl (by dsimp only; omega))
        dsimp only at hp2
        simp only [show e + 1 + (p.start + p.len - (e + 1)) = p.start + p.len by omega,
          show ¬(e + 1 ≤ e) by omega, show e + 1 - 1 = e by omega,
          show ¬(p.start + p.len ≤ e) by omega, ↓reduceIte] at hp2
        have hpe : p.start = e := by omega
        rw [hpe] at hp2 ⊢
        exact hp2
      · simp only [h2, h3, ↓reduceIte, List.append_nil, List.flatMap_nil, List.map_nil,
          isPartitionFrom_nil]
        omega
    · simp only [h1, ↓reduceIte, List.flatMap_singleton]
      exact hpiece p hlen (by omega)

private theorem splitTgtDel_spec {α : Type*} {w : List α} {S : BidirectionalMacroScheme w}
    (e : ℕ) {p q : BmsPhrase} (hp : IsValidPiece w S p) (hq : q ∈ splitTgtDel e p) :
    IsValidPiece w S q ∧ (e < q.start ∨ q.start + q.len ≤ e) := by
  unfold splitTgtDel at hq
  split_ifs at hq with h1 h2 h3
  · simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | rfl
    · have hsub := isValidPiece_sub hp (off := 0) (len := e - p.start) (by omega) (by omega)
      exact ⟨by simpa using hsub, Or.inr (by dsimp only; omega)⟩
    · have hsub := isValidPiece_sub hp (off := e + 1 - p.start)
        (len := p.start + p.len - (e + 1)) (by omega) (by omega)
      simp only [show p.start + (e + 1 - p.start) = e + 1 by omega] at hsub
      exact ⟨hsub, Or.inl (by dsimp only; omega)⟩
  · simp only [List.append_nil, List.mem_singleton] at hq; subst hq
    have hsub := isValidPiece_sub hp (off := 0) (len := e - p.start) (by omega) (by omega)
    exact ⟨by simpa using hsub, Or.inr (by dsimp only; omega)⟩
  · simp only [List.nil_append, List.mem_singleton] at hq; subst hq
    have hsub := isValidPiece_sub hp (off := e + 1 - p.start)
      (len := p.start + p.len - (e + 1)) (by omega) (by omega)
    simp only [show p.start + (e + 1 - p.start) = e + 1 by omega] at hsub
    exact ⟨hsub, Or.inl (by dsimp only; omega)⟩
  · simp at hq
  · simp only [List.mem_singleton] at hq; subst hq
    exact ⟨hp, by omega⟩

private theorem bmsSize_le_of_del {α : Type*} {u v : List α} {a : α} :
    bmsSize (u ++ v) ≤ 6 * bmsSize (u ++ [a] ++ v) := by
  let w₁ := u ++ [a] ++ v
  let w₂ := u ++ v
  let e := u.length
  let g : ℕ → ℕ := fun j ↦ if j < e then j else j + 1
  have hlen : w₁.length = w₂.length + 1 := by simp [w₁, w₂]; omega
  have he_le : e ≤ w₂.length := by simp [w₂, e]
  have hchar : ∀ j (hj : j < w₂.length),
      w₂[j] = w₁[g j]'(by simp only [g]; split_ifs <;> omega) := by
    intro j hj
    simp only [w₁, w₂, g, List.append_assoc, List.singleton_append]
    split_ifs with hlt
    · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    · rw [List.getElem_append_right (not_lt.mp hlt), List.getElem_append_right (by omega)]
      simp [show j + 1 - u.length = (j - u.length) + 1 by omega]
  obtain ⟨S, hS⟩ := exists_opt_bms w₁
  let ps1 := S.phrases.flatMap (splitTgtDel e)
  let ps2 := ps1.flatMap (splitSrcAvoid e)
  let ps3 := ps2.map (shiftDelPhrase e)
  have hpart3 : IsPartitionFrom 0 w₂.length ps3 := by
    have h := isPartitionFrom_del_flatMap e S.partition
    simpa [Nat.zero_le, show ¬(w₁.length ≤ e) by omega, show w₁.length - 1 = w₂.length by omega]
      using h
  let S₂ := bmsOfTransport S ps3 g hpart3 fun r hr ↦ by
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr₀
    obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
    obtain ⟨hqv, hqne⟩ := splitTgtDel_spec e (isValidPiece_of_mem S hp) hqp
    obtain ⟨hrv, hst, hend, hrne⟩ := splitSrcAvoid_spec e hqv hrq
    have hr_end := hrv.end_le
    have hr_spec := hrv.src_spec
    have hr_tgt : e < r₀.start ∨ r₀.start + r₀.len ≤ e := by
      rcases hqne with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have ha_bd : (if r₀.start < e then r₀.start else r₀.start - 1) + r₀.len ≤ w₂.length := by
      rcases hr_tgt with h | h <;> split_ifs <;> omega
    have hga : ∀ t < r₀.len, g ((if r₀.start < e then r₀.start else r₀.start - 1) + t) =
        r₀.start + t := fun t ht ↦ by
      simp only [g]; rcases hr_tgt with h | h <;> split_ifs <;> omega
    simp only [shiftDelPhrase]
    refine ⟨hrv.len_pos, ha_bd, ?_⟩
    cases hsrc : r₀.src with
    | none => rw [hsrc] at hr_spec; simp only [Option.map_none]; exact hr_spec
    | some s =>
      rw [hsrc] at hr_spec hrne
      simp only [Option.map_some]
      have hs_bd : (if s < e then s else s - 1) + r₀.len ≤ w₂.length := by
        rcases hrne with h | h <;> split_ifs <;> omega
      have hgs : ∀ t < r₀.len, g ((if s < e then s else s - 1) + t) = s + t := fun t ht ↦ by
        simp only [g]; rcases hrne with h | h <;> split_ifs <;> omega
      refine ⟨hs_bd, ?_, fun t ht ↦ ⟨by rw [hga t ht]; omega,
        by rw [hga t ht, hgs t ht]; exact hr_spec.2.2 t ht⟩⟩
      apply list_take_drop_eq_of_eq_on ha_bd hs_bd
      intro t ht
      rw [hchar _ (by omega : (if r₀.start < e then r₀.start else r₀.start - 1) + t < w₂.length),
        hchar _ (by omega : (if s < e then s else s - 1) + t < w₂.length)]
      simp only [hga t ht, hgs t ht]
      have hget := congrArg (fun l ↦ l[t]?) hr_spec.2.1
      simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : r₀.start + t < w₁.length),
        List.getElem?_eq_getElem (by omega : s + t < w₁.length), Option.some.injEq] at hget
      exact hget
  have htd_le : ∀ p, (splitTgtDel e p).length ≤ 2 := fun p ↦ by
    unfold splitTgtDel; split_ifs <;> simp
  calc bmsSize w₂ ≤ ps3.length := bmsSize_le S₂
    _ = ps2.length := List.length_map _
    _ ≤ 3 * ps1.length :=
      length_flatMap_le ps1 (splitSrcAvoid e) 3 (fun p _ ↦ splitSrcAvoid_length_le e p)
    _ ≤ 3 * (2 * S.phrases.length) :=
      Nat.mul_le_mul_left 3 (length_flatMap_le S.phrases (splitTgtDel e) 2 (fun p _ ↦ htd_le p))
    _ = 6 * bmsSize w₁ := by rw [hS]; ring

private def splitSrcIns (e : ℕ) (p : BmsPhrase) : List BmsPhrase :=
  match p.src with
  | none => [p]
  | some s =>
    if s < e ∧ e < s + p.len then
      [⟨p.start, e - s, some s⟩, ⟨p.start + (e - s), s + p.len - e, some e⟩]
    else [p]

private def splitTgtIns (e : ℕ) (p : BmsPhrase) : List BmsPhrase :=
  if p.start < e ∧ e < p.start + p.len then
    [⟨p.start, e - p.start, p.src⟩, ⟨e, p.start + p.len - e, p.src.map (· + (e - p.start))⟩]
  else [p]

private def shiftInsPhrase (e : ℕ) (p : BmsPhrase) : BmsPhrase :=
  ⟨if p.start < e then p.start else p.start + 1, p.len,
   p.src.map (fun s ↦ if s < e then s else s + 1)⟩

private theorem isPartitionFrom_splitSrcIns (e : ℕ) {p : BmsPhrase} (hlen : 1 ≤ p.len) :
    IsPartitionFrom p.start (p.start + p.len) (splitSrcIns e p) := by
  unfold splitSrcIns
  cases p.src with
  | none => simp [hlen]
  | some s => dsimp only; split_ifs <;> simp <;> omega

private theorem isPartitionFrom_splitTgtIns (e : ℕ) {p : BmsPhrase} (hlen : 1 ≤ p.len) :
    IsPartitionFrom p.start (p.start + p.len) (splitTgtIns e p) := by
  unfold splitTgtIns
  split_ifs <;> simp <;> omega

private theorem isPartitionFrom_shift_left (e : ℕ) :
    ∀ {a b : ℕ} {ps : List BmsPhrase}, IsPartitionFrom a b ps → b ≤ e →
      IsPartitionFrom a b (ps.map (shiftInsPhrase e))
  | a, b, [], h, _ => by simpa using h
  | a, b, p :: qs, h, hb => by
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨rfl, hlen, hrest⟩
    have hle := isPartitionFrom_le hrest
    simp only [List.map_cons, isPartitionFrom_cons, shiftInsPhrase, show p.start < e by omega,
      ↓reduceIte, true_and]
    exact ⟨hlen, isPartitionFrom_shift_left e hrest hb⟩

private theorem isPartitionFrom_shift_right (e : ℕ) :
    ∀ {a b : ℕ} {ps : List BmsPhrase}, IsPartitionFrom a b ps → e ≤ a →
      IsPartitionFrom (a + 1) (b + 1) (ps.map (shiftInsPhrase e))
  | a, b, [], h, _ => by simp only [isPartitionFrom_nil] at h; subst h; simp
  | a, b, p :: qs, h, ha => by
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨rfl, hlen, hrest⟩
    simp only [List.map_cons, isPartitionFrom_cons, shiftInsPhrase, show ¬(p.start < e) by omega,
      ↓reduceIte, true_and]
    refine ⟨hlen, ?_⟩
    have h := isPartitionFrom_shift_right e hrest (by omega)
    rwa [show p.start + p.len + 1 = p.start + 1 + p.len by omega] at h

private theorem isPartitionFrom_split_at (e : ℕ) :
    ∀ {a b : ℕ} {ps : List BmsPhrase}, IsPartitionFrom a b ps → a ≤ e → e ≤ b →
      (∀ p ∈ ps, p.start + p.len ≤ e ∨ e ≤ p.start) →
      ∃ l₁ l₂ : List BmsPhrase, ps = l₁ ++ l₂ ∧ IsPartitionFrom a e l₁ ∧ IsPartitionFrom e b l₂
  | a, b, [], h, ha, hb, _ => by
    simp only [isPartitionFrom_nil] at h
    exact ⟨[], [], rfl, by simp; omega, by simp; omega⟩
  | a, b, p :: qs, h, ha, hb, hnc => by
    rw [isPartitionFrom_cons] at h
    rcases h with ⟨rfl, hlen, hrest⟩
    by_cases he : p.start = e
    · subst he; exact ⟨[], p :: qs, rfl, by simp, (isPartitionFrom_cons ..).mpr ⟨rfl, hlen, hrest⟩⟩
    · have hp_le : p.start + p.len ≤ e := by
        rcases hnc p (List.mem_cons_self ..) with h1 | h2 <;> omega
      obtain ⟨l₁, l₂, hqs, h1, h2⟩ := isPartitionFrom_split_at e hrest hp_le hb
        (fun q hq ↦ hnc q (List.mem_cons_of_mem p hq))
      exact ⟨p :: l₁, l₂, by simp [hqs], (isPartitionFrom_cons ..).mpr ⟨rfl, hlen, h1⟩, h2⟩

private theorem bmsSize_le_of_ins {α : Type*} {u v : List α} {b : α} :
    bmsSize (u ++ [b] ++ v) ≤ 4 * bmsSize (u ++ v) + 1 := by
  let w₁ := u ++ v
  let w₂ := u ++ [b] ++ v
  let e := u.length
  let g : ℕ → ℕ := fun j ↦ if j < e then j else j - 1
  have hlen : w₂.length = w₁.length + 1 := by simp [w₁, w₂]; omega
  have he_le : e ≤ w₁.length := by simp [w₁, e]
  have hchar : ∀ j (hj : j < w₂.length) (hne : j ≠ e),
      w₂[j] = w₁[g j]'(by simp only [g]; split_ifs <;> omega) := by
    intro j hj hne
    simp only [w₁, w₂, g, e, List.append_assoc, List.singleton_append]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [show j < u.length from hlt, ↓reduceIte]
      rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    · simp only [show ¬(j < u.length) by omega, ↓reduceIte]
      rw [List.getElem_append_right (le_of_lt hgt), List.getElem_append_right (by omega)]
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - u.length ≠ 0)
      simp [hd, show j - 1 - u.length = d by omega]
  obtain ⟨S, hS⟩ := exists_opt_bms w₁
  let ps1 := S.phrases.flatMap (splitTgtIns e)
  let ps2 := ps1.flatMap (splitSrcIns e)
  have hpart1 : IsPartitionFrom 0 w₁.length ps1 :=
    isPartitionFrom_flatMap S.partition fun p hp ↦ isPartitionFrom_splitTgtIns e (S.valid p hp).1
  have hpart2 : IsPartitionFrom 0 w₁.length ps2 :=
    isPartitionFrom_flatMap hpart1 fun p hp ↦
      isPartitionFrom_splitSrcIns e (isPartitionFrom_mem_bounds hpart1 hp).2.1
  have hps2_spec : ∀ r ∈ ps2, IsValidPiece w₁ S r ∧ (r.start + r.len ≤ e ∨ e ≤ r.start) ∧
      match r.src with | none => True | some s => s + r.len ≤ e ∨ e ≤ s := by
    intro r hr
    obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr
    obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
    have hpv := isValidPiece_of_mem S hp
    have hqv : IsValidPiece w₁ S q ∧ (q.start + q.len ≤ e ∨ e ≤ q.start) := by
      unfold splitTgtIns at hqp
      split_ifs at hqp with h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
        rcases hqp with rfl | rfl
        · have hsub := isValidPiece_sub hpv (off := 0) (len := e - p.start) (by omega) (by omega)
          exact ⟨by simpa using hsub, Or.inl (by dsimp only; omega)⟩
        · have hsub := isValidPiece_sub hpv (off := e - p.start) (len := p.start + p.len - e)
            (by omega) (by omega)
          simp only [show p.start + (e - p.start) = e by omega] at hsub
          exact ⟨hsub, Or.inr le_rfl⟩
      · simp only [List.mem_singleton] at hqp; subst hqp; exact ⟨hpv, by omega⟩
    unfold splitSrcIns at hrq
    cases hsrc : q.src with
    | none =>
      rw [hsrc] at hrq; simp only [List.mem_singleton] at hrq; subst hrq
      exact ⟨hqv.1, hqv.2, by simp [hsrc]⟩
    | some s =>
      rw [hsrc] at hrq; dsimp only at hrq
      split_ifs at hrq with h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrq
        rcases hrq with rfl | rfl
        · have hsub := isValidPiece_sub hqv.1 (off := 0) (len := e - s) (by omega) (by omega)
          simp only [Nat.add_zero, hsrc, Option.map_some] at hsub
          refine ⟨hsub, ?_, Or.inl (by dsimp only; omega)⟩
          rcases hqv.2 with h1 | h2
          · exact Or.inl (by dsimp only; omega)
          · exact Or.inr h2
        · have hsub := isValidPiece_sub hqv.1 (off := e - s) (len := s + q.len - e)
            (by omega) (by omega)
          simp only [hsrc, Option.map_some, show s + (e - s) = e by omega] at hsub
          refine ⟨hsub, ?_, Or.inr le_rfl⟩
          rcases hqv.2 with h1 | h2
          · exact Or.inl (by dsimp only; omega)
          · exact Or.inr (by dsimp only; omega)
      · simp only [List.mem_singleton] at hrq; subst hrq
        exact ⟨hqv.1, hqv.2, by rw [hsrc]; dsimp only; omega⟩
  obtain ⟨l₁, l₂, hps2_eq, hl₁, hl₂⟩ := isPartitionFrom_split_at e hpart2 (Nat.zero_le e) he_le
    (fun r hr ↦ (hps2_spec r hr).2.1)
  let ps3 := l₁.map (shiftInsPhrase e) ++ [⟨e, 1, none⟩] ++ l₂.map (shiftInsPhrase e)
  have hpart3 : IsPartitionFrom 0 w₂.length ps3 := by
    rw [hlen]
    exact isPartitionFrom_append
      (isPartitionFrom_append (isPartitionFrom_shift_left e hl₁ le_rfl)
        ((isPartitionFrom_cons ..).mpr ⟨rfl, le_rfl, (isPartitionFrom_nil ..).mpr rfl⟩))
      (isPartitionFrom_shift_right e hl₂ le_rfl)
  let S₂ := bmsOfTransport S ps3 g hpart3 fun r hr ↦ by
    have hshift : ∀ r₀ ∈ ps2,
        let r' := shiftInsPhrase e r₀
        1 ≤ r'.len ∧ r'.start + r'.len ≤ w₂.length ∧
        match r'.src with
        | none => r'.len = 1
        | some s =>
          s + r'.len ≤ w₂.length ∧ (w₂.drop r'.start).take r'.len = (w₂.drop s).take r'.len ∧
          ∀ t < r'.len, g (r'.start + t) < w₁.length ∧
            S.ptr (g (r'.start + t)) = some (g (s + t)) := by
      intro r₀ hr₀
      obtain ⟨hv, ha_nc, hs_nc⟩ := hps2_spec r₀ hr₀
      have hv_end := hv.end_le
      have hv_spec := hv.src_spec
      simp only [shiftInsPhrase]
      have ha_bd : (if r₀.start < e then r₀.start else r₀.start + 1) + r₀.len ≤ w₂.length := by
        rcases ha_nc with h | h <;> split_ifs <;> omega
      have hga : ∀ t < r₀.len, (if r₀.start < e then r₀.start else r₀.start + 1) + t ≠ e ∧
          g ((if r₀.start < e then r₀.start else r₀.start + 1) + t) = r₀.start + t := fun t ht ↦ by
        simp only [g]; rcases ha_nc with h | h <;> split_ifs <;> omega
      refine ⟨hv.len_pos, ha_bd, ?_⟩
      cases hsrc : r₀.src with
      | none => rw [hsrc] at hv_spec; simp only [Option.map_none]; exact hv_spec
      | some s =>
        rw [hsrc] at hv_spec hs_nc
        simp only [Option.map_some]
        have hs_bd : (if s < e then s else s + 1) + r₀.len ≤ w₂.length := by
          rcases hs_nc with h | h <;> split_ifs <;> omega
        have hgs : ∀ t < r₀.len, (if s < e then s else s + 1) + t ≠ e ∧
            g ((if s < e then s else s + 1) + t) = s + t := fun t ht ↦ by
          simp only [g]; rcases hs_nc with h | h <;> split_ifs <;> omega
        refine ⟨hs_bd, ?_, fun t ht ↦ ⟨by rw [(hga t ht).2]; omega,
          by rw [(hga t ht).2, (hgs t ht).2]; exact hv_spec.2.2 t ht⟩⟩
        apply list_take_drop_eq_of_eq_on ha_bd hs_bd
        intro t ht
        rw [hchar _ (by omega : (if r₀.start < e then r₀.start else r₀.start + 1) + t < w₂.length)
            (hga t ht).1,
          hchar _ (by omega : (if s < e then s else s + 1) + t < w₂.length) (hgs t ht).1]
        simp only [(hga t ht).2, (hgs t ht).2]
        have hget := congrArg (fun l ↦ l[t]?) hv_spec.2.1
        simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop,
          List.getElem?_eq_getElem (by omega : r₀.start + t < w₁.length),
          List.getElem?_eq_getElem (by omega : s + t < w₁.length), Option.some.injEq] at hget
        exact hget
    simp only [ps3, List.mem_append, List.mem_singleton] at hr
    rcases hr with (hr1 | rfl) | hr2
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr1
      exact hshift r₀ (by rw [hps2_eq]; exact List.mem_append_left _ hr₀)
    · exact ⟨le_rfl, by dsimp only; omega, rfl⟩
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr2
      exact hshift r₀ (by rw [hps2_eq]; exact List.mem_append_right _ hr₀)
  have hti_le : ∀ p, (splitTgtIns e p).length ≤ 2 := fun p ↦ by
    unfold splitTgtIns; split_ifs <;> simp
  have hsi_le : ∀ p, (splitSrcIns e p).length ≤ 2 := fun p ↦ by
    unfold splitSrcIns; cases p.src with | none => simp | some _ => dsimp only; split_ifs <;> simp
  have hps3_len : ps3.length = ps2.length + 1 := by
    simp only [ps3, List.length_append, List.length_map, List.length_singleton]
    have := congrArg List.length hps2_eq; rw [List.length_append] at this; omega
  calc bmsSize w₂ ≤ ps3.length := bmsSize_le S₂
    _ = ps2.length + 1 := hps3_len
    _ ≤ 2 * ps1.length + 1 :=
      Nat.add_le_add_right (length_flatMap_le ps1 (splitSrcIns e) 2 (fun p _ ↦ hsi_le p)) 1
    _ ≤ 2 * (2 * S.phrases.length) + 1 :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (length_flatMap_le S.phrases (splitTgtIns e) 2 (fun p _ ↦ hti_le p)))
        1
    _ = 4 * bmsSize w₁ + 1 := by rw [hS]; ring

/-- **BMS constant-factor stability under single edits**: whenever `w₁ ≠ []` and
`ed(w₁, w₂) = 1`, we have `b(w₂) ≤ 9 · b(w₁)`. -/
theorem bmsSize_edit_bound {α : Type*} [DecidableEq α] {w₁ w₂ : List α} (hw₁ : w₁ ≠ [])
    (hed : editDistUnit w₁ w₂ = 1) :
    bmsSize w₂ ≤ 9 * bmsSize w₁ := by
  have hspec := optScript_spec Costs.unit w₁ w₂
  have hcost : EditScript.cost Costs.unit (optScript Costs.unit w₁ w₂) = 1 := by
    rw [hspec.2.2]; exact hed
  rcases editScript_eq_one_cases _ hcost with
    ⟨u, v, a, b, _, h1, h2⟩ | ⟨u, v, a, h1, h2⟩ | ⟨u, v, b, h1, h2⟩
  · rw [← hspec.1, h1, ← hspec.2.1, h2]; exact bmsSize_le_of_sub
  · rw [← hspec.1, h1, ← hspec.2.1, h2]
    exact le_trans bmsSize_le_of_del (Nat.mul_le_mul_right _ (by omega))
  · have hb_pos : 1 ≤ bmsSize (u ++ v) := by
      have := bmsSize_pos hw₁
      rwa [← hspec.1, h1] at this
    rw [← hspec.1, h1, ← hspec.2.1, h2]
    have h := bmsSize_le_of_ins (u := u) (v := v) (b := b)
    omega

/-! ## Theorem 1: `MS_sub, MS_ins, MS_del, AOS ∈ O(log n)` -/

private theorem nat_log2_add_one_le_mul_log {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_le : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    calc (Nat.log 2 n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 n) :=
          (Real.log_pow 2 (Nat.log 2 n)).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow_le
  have h2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hsum : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    push_cast; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith

private theorem nat_log2_succ_add_one_le_mul_log {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ) ≤ (4 / Real.log 2) * Real.log (n : ℝ) := by
  have h1 := nat_log2_add_one_le_mul_log (n := n + 1) (by omega)
  have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n + 1 ≤ n * n := by nlinarith
    exact_mod_cast (by simpa [sq] using this : n + 1 ≤ n ^ 2)
  have hlog_sq : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : 0 ≤ 2 / Real.log 2 := by positivity
  calc ((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ)
      ≤ (2 / Real.log 2) * Real.log ((n + 1 : ℕ) : ℝ) := h1
    _ ≤ (2 / Real.log 2) * (2 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_sq hcoef
    _ = (4 / Real.log 2) * Real.log (n : ℝ) := by ring

/-- Pointwise upper bound on the edit sensitivity ratio `v(w₂) / v(w₁)`. -/
theorem lexParseSize_div_le_of_edit {α : Type*} [LinearOrder α] {w₁ w₂ : List α}
    (hw₁ : w₁ ≠ []) (hw₂ : w₂ ≠ []) (hed : editDistUnit w₁ w₂ = 1) :
    (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) ≤
      63 * ((Nat.log 2 w₂.length + 1 : ℕ) : ℝ) := by
  have hb₁_le : (bmsSize w₁ : ℝ) ≤ (lexParseSize w₁ : ℝ) :=
    Nat.cast_le.mpr (bmsSize_le_lexParseSize w₁)
  have hb₁_pos : (0 : ℝ) < (bmsSize w₁ : ℝ) := Nat.cast_pos.mpr (bmsSize_pos hw₁)
  have hv₁_pos : (0 : ℝ) < (lexParseSize w₁ : ℝ) := lt_of_lt_of_le hb₁_pos hb₁_le
  have hv₂_le : (lexParseSize w₂ : ℝ) ≤
      7 * (bmsSize w₂ : ℝ) * ((Nat.log 2 w₂.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast lexParseSize_le_bmsSize_mul_log hw₂
  have hb₂_le : (bmsSize w₂ : ℝ) ≤ 9 * (bmsSize w₁ : ℝ) := by
    exact_mod_cast bmsSize_edit_bound hw₁ hed
  rw [div_le_iff₀ hv₁_pos]
  calc (lexParseSize w₂ : ℝ)
      ≤ 7 * (bmsSize w₂ : ℝ) * ((Nat.log 2 w₂.length + 1 : ℕ) : ℝ) := hv₂_le
    _ ≤ 7 * (9 * (bmsSize w₁ : ℝ)) * ((Nat.log 2 w₂.length + 1 : ℕ) : ℝ) := by gcongr
    _ = 63 * ((Nat.log 2 w₂.length + 1 : ℕ) : ℝ) * (bmsSize w₁ : ℝ) := by ring
    _ ≤ 63 * ((Nat.log 2 w₂.length + 1 : ℕ) : ℝ) * (lexParseSize w₁ : ℝ) := by gcongr

/-- **Theorem 1 (`thm:sensitivity_UB`, `main.tex:255`) — substitution**:
`MS_sub(v, n) ∈ O(log n)`. -/
theorem msSub_isBigO_log (α : Type*) [LinearOrder α] :
    msSub α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine IsBigO.of_bound (126 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (msSub_nonneg α n), Real.norm_of_nonneg hlog_nonneg, msSub_eq_sSup]
  by_cases hne : (msSubRatios α n).Nonempty
  · refine csSup_le hne ?_
    intro r hr
    obtain ⟨w₁, w₂, h1, h2, hed, rfl⟩ := mem_msSubRatios.mp hr
    have hw₁ : w₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw₂ : w₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdiv := lexParseSize_div_le_of_edit hw₁ hw₂ hed
    rw [h2] at hdiv
    have hlog := nat_log2_add_one_le_mul_log hn
    calc (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ)
        ≤ 63 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := hdiv
      _ ≤ 63 * ((2 / Real.log 2) * Real.log (n : ℝ)) := by gcongr
      _ = 126 / Real.log 2 * Real.log (n : ℝ) := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity

/-- **Theorem 1 (`thm:sensitivity_UB`, `main.tex:255`) — insertion**: `MS_ins(v, n) ∈ O(log n)`. -/
theorem msIns_isBigO_log (α : Type*) [LinearOrder α] :
    msIns α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine IsBigO.of_bound (252 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (msIns_nonneg α n), Real.norm_of_nonneg hlog_nonneg, msIns_eq_sSup]
  by_cases hne : (msInsRatios α n).Nonempty
  · refine csSup_le hne ?_
    intro r hr
    obtain ⟨w₁, w₂, h1, h2, hed, rfl⟩ := mem_msInsRatios.mp hr
    have hw₁ : w₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw₂ : w₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdiv := lexParseSize_div_le_of_edit hw₁ hw₂ hed
    rw [h2] at hdiv
    have hlog := nat_log2_succ_add_one_le_mul_log hn
    calc (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ)
        ≤ 63 * ((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ) := hdiv
      _ ≤ 63 * ((4 / Real.log 2) * Real.log (n : ℝ)) := by gcongr
      _ = 252 / Real.log 2 * Real.log (n : ℝ) := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity

/-- **Theorem 1 (`thm:sensitivity_UB`, `main.tex:255`) — deletion**: `MS_del(v, n) ∈ O(log n)`. -/
theorem msDel_isBigO_log (α : Type*) [LinearOrder α] :
    msDel α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine IsBigO.of_bound (126 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (msDel_nonneg α n), Real.norm_of_nonneg hlog_nonneg, msDel_eq_sSup]
  by_cases hne : (msDelRatios α n).Nonempty
  · refine csSup_le hne ?_
    intro r hr
    obtain ⟨w₁, w₂, h1, h2, hed, rfl⟩ := mem_msDelRatios.mp hr
    have hw₁ : w₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw₂ : w₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdiv := lexParseSize_div_le_of_edit hw₁ hw₂ hed
    rw [h2] at hdiv
    have hmono : ((Nat.log 2 (n - 1) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le n 1)) 1)
    have hlog := nat_log2_add_one_le_mul_log hn
    calc (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ)
        ≤ 63 * ((Nat.log 2 (n - 1) + 1 : ℕ) : ℝ) := hdiv
      _ ≤ 63 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by gcongr
      _ ≤ 63 * ((2 / Real.log 2) * Real.log (n : ℝ)) := by gcongr
      _ = 126 / Real.log 2 * Real.log (n : ℝ) := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity

/-- **Theorem 1 (`thm:sensitivity_UB`, `main.tex:255`) — alphabet ordering**:
`AOS(v, n) ∈ O(log n)`. -/
theorem aos_isBigO_log (α : Type*) :
    aos α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine IsBigO.of_bound (14 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (aos_nonneg α n), Real.norm_of_nonneg hlog_nonneg, aos_eq_sSup]
  by_cases hne : (aosRatios α n).Nonempty
  · refine csSup_le hne ?_
    intro r hr
    obtain ⟨w, lo₁, lo₂, hw, rfl⟩ := mem_aosRatios.mp hr
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hb_le : (bmsSize w : ℝ) ≤ (@lexParseSize α lo₁ w : ℝ) :=
      Nat.cast_le.mpr (@bmsSize_le_lexParseSize α lo₁ w)
    have hb_pos : (0 : ℝ) < (bmsSize w : ℝ) := Nat.cast_pos.mpr (bmsSize_pos hw_ne)
    have hv₁_pos : (0 : ℝ) < (@lexParseSize α lo₁ w : ℝ) := lt_of_lt_of_le hb_pos hb_le
    have hv₂_le : (@lexParseSize α lo₂ w : ℝ) ≤
        7 * (bmsSize w : ℝ) * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) := by
      exact_mod_cast @lexParseSize_le_bmsSize_mul_log α lo₂ w hw_ne
    have hdiv : (@lexParseSize α lo₂ w : ℝ) / (@lexParseSize α lo₁ w : ℝ) ≤
        7 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hv₁_pos, ← hw]
      calc (@lexParseSize α lo₂ w : ℝ)
          ≤ 7 * (bmsSize w : ℝ) * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) := hv₂_le
        _ = 7 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) * (bmsSize w : ℝ) := by ring
        _ ≤ 7 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) * (@lexParseSize α lo₁ w : ℝ) := by gcongr
    have hlog := nat_log2_add_one_le_mul_log hn
    calc (@lexParseSize α lo₂ w : ℝ) / (@lexParseSize α lo₁ w : ℝ)
        ≤ 7 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := hdiv
      _ ≤ 7 * ((2 / Real.log 2) * Real.log (n : ℝ)) := by gcongr
      _ = 14 / Real.log 2 * Real.log (n : ℝ) := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity

/-- **Theorem 1 (`thm:sensitivity_UB`, `main.tex:255`)**: Combined statement asserting that
`MS_sub(v, n)`, `MS_ins(v, n)`, `MS_del(v, n)`, and `AOS(v, n)` all belong to `O(log n)`. -/
theorem sensitivity_upper_bounds (α : Type*) [LinearOrder α] :
    msSub α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
    msIns α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
    msDel α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
    aos α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
  ⟨msSub_isBigO_log α, msIns_isBigO_log α, msDel_isBigO_log α, aos_isBigO_log α⟩

end Papers.arxiv_2402_19223
