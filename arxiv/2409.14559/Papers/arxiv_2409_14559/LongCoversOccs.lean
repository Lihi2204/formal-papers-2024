module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.PackedPrimitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Four-Russians Aperiodic Occurrence Tables and Packed Scanner (`arXiv:2409.14559`)

This module implements sublinear-time exact pattern matching for any aperiodic length-`m` pattern
`P` (`2 ≤ m`, `2 * m ≤ n`) inside a `b`-bit packed text `T` of length `n`:

1. **`buildOccTablesProg`**: builds tables `(occ1, occ2)` of size `2^(2 * m * b)` recording up to
   two occurrence offsets (`j + 1`, or `0` if absent) of `patVal = packFactor b P` starting in
   `[0 .. m)` inside each `2m`-symbol packed block `x`.
2. **`findAperiodicOccsProg`**: scans `T` in `O(n / m + m)` time using `(occ1, occ2)` for full
   `2m`-symbol blocks at strides `0, m, 2m, ...` and direct `m`-symbol reads on the `< m` tail
   positions, outputting a strictly increasing array `posArr[0 .. M)` of all occurrences of `P` in
   `T` (since `P` is aperiodic, every length-`m` window contains at most two occurrences).

## Main definitions

* `Papers.arxiv_2409_14559.occHits`, `occFirst`, `occSecond`: pure occurrence-offset specs.
* `Papers.arxiv_2409_14559.buildOccTablesProg`: `O(2^(2 * m * b) * m)` table builder.
* `Papers.arxiv_2409_14559.findAperiodicOccsProg`: `O(n / m + m)` occurrence collector.

## Main results

* `Papers.arxiv_2409_14559.occHits_length_le_two`: an aperiodic length-`m` pattern occurs at
  most twice starting in `[0 .. m)` of any `2m`-symbol block.
* `Papers.arxiv_2409_14559.buildOccTablesProg_spec`, `realizes_buildOccTablesProg`: correctness
  and uniform `Realizes .exact` certificate.
* `Papers.arxiv_2409_14559.findAperiodicOccsProg_spec`, `realizes_findAperiodicOccsProg`: exact
  completeness, strict monotonicity, count bound, and `O(n / m + m)` Word RAM realization.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Pure Aperiodic Occurrence-Offset Specification -/

/-- Sorted list of offsets `j < m` where `((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal`. -/
@[expose] def occHits (b m patVal x : ℕ) : List ℕ :=
  (List.range m).filter fun j ↦ decide (((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal)

/-- First occurrence offset `+ 1` in `[0 .. m)`, or `0` if none. -/
@[expose] def occFirst (b m patVal x : ℕ) : ℕ :=
  match (occHits b m patVal x)[0]? with
  | none => 0
  | some j => j + 1

/-- Second occurrence offset `+ 1` in `[0 .. m)`, or `0` if fewer than two occurrences. -/
@[expose] def occSecond (b m patVal x : ℕ) : ℕ :=
  match (occHits b m patVal x)[1]? with
  | none => 0
  | some j => j + 1

theorem occHits_pairwise_lt (b m patVal x : ℕ) :
    (occHits b m patVal x).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem occHits_mem_packFactor {b m : ℕ} (hb : 0 < b) {F P : List ℕ}
    (hFlen : F.length = 2 * m) (hPlen : P.length = m)
    (hF : ∀ a ∈ F, a < 2 ^ b) (hP : ∀ a ∈ P, a < 2 ^ b) (j : ℕ) :
    j ∈ occHits b m (packFactor b P) (packFactor b F) ↔ j < m ∧ OccursAt P F j := by
  unfold occHits
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq, occursAt_iff_subword, hFlen, hPlen]
  constructor
  · rintro ⟨hjm, hbit⟩
    rw [packFactor_subword hb hF (by omega)] at hbit
    refine ⟨hjm, by omega, ?_⟩
    refine packFactor_inj hb (by rw [length_subword_of_le (by omega)]; omega) (fun a ha ↦ ?_) hP
      hbit
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
    rw [getElem_subword hu]; exact hF _ (List.getElem_mem _)
  · rintro ⟨hjm, _, hsub⟩
    refine ⟨hjm, ?_⟩
    rw [packFactor_subword hb hF (by omega), hsub]

/-- Any aperiodic pattern `P` of length `m` has at most two occurrences starting in `[0 .. m)` of
any length-`2m` factor `F`. -/
theorem occHits_length_le_two {b m : ℕ} (hb : 0 < b) {F P : List ℕ}
    (hFlen : F.length = 2 * m) (hPlen : P.length = m) (hA : IsAperiodic P)
    (hF : ∀ a ∈ F, a < 2 ^ b) (hP : ∀ a ∈ P, a < 2 ^ b) :
    (occHits b m (packFactor b P) (packFactor b F)).length ≤ 2 := by
  by_contra hgt
  set L := occHits b m (packFactor b P) (packFactor b F)
  have hlen3 : 3 ≤ L.length := by omega
  have hpw := occHits_pairwise_lt b m (packFactor b P) (packFactor b F)
  change L.Pairwise (· < ·) at hpw
  set i₁ := L[0]'(by omega)
  set i₂ := L[1]'(by omega)
  set i₃ := L[2]'(by omega)
  have h12 : i₁ < i₂ := List.pairwise_iff_getElem.mp hpw 0 1 (by omega) (by omega) (by decide)
  have h23 : i₂ < i₃ := List.pairwise_iff_getElem.mp hpw 1 2 (by omega) (by omega) (by decide)
  have ho1 := (occHits_mem_packFactor hb hFlen hPlen hF hP i₁).mp (List.getElem_mem _)
  have ho2 := (occHits_mem_packFactor hb hFlen hPlen hF hP i₂).mp (List.getElem_mem _)
  have ho3 := (occHits_mem_packFactor hb hFlen hPlen hF hP i₃).mp (List.getElem_mem _)
  have hd1 : m < 2 * (i₂ - i₁) := by
    by_contra hle
    have := occursAt_eq_of_isAperiodic_of_dist_le hA ho1.2 ho2.2 h12.le (by omega)
    omega
  have hd2 : m < 2 * (i₃ - i₂) := by
    by_contra hle
    have := occursAt_eq_of_isAperiodic_of_dist_le hA ho2.2 ho3.2 h23.le (by omega)
    omega
  have hi3 : i₃ < m := ho3.1
  omega

/-- Bounds and ordering properties of `occFirst` and `occSecond`. -/
theorem occFirst_occSecond_props {b m patVal x : ℕ} :
    occFirst b m patVal x ≤ m ∧
    occSecond b m patVal x ≤ m ∧
    (occFirst b m patVal x = 0 → occSecond b m patVal x = 0) ∧
    (0 < occSecond b m patVal x → occFirst b m patVal x < occSecond b m patVal x) := by
  unfold occFirst occSecond
  have hmem : ∀ j ∈ occHits b m patVal x, j < m := fun j hj ↦ by
    unfold occHits at hj; exact List.mem_range.mp (List.mem_filter.mp hj).1
  have hpw := occHits_pairwise_lt b m patVal x
  cases hL : occHits b m patVal x with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil =>
      have ha : a < m := hmem a (by rw [hL]; simp)
      simp; omega
    | cons c rest =>
      have ha : a < m := hmem a (by rw [hL]; simp)
      have hc : c < m := hmem c (by rw [hL]; simp)
      rw [hL] at hpw
      have hac : a < c := (List.pairwise_cons.mp hpw).1 c (by simp)
      simp; omega

/-- When `occHits` has length `≤ 2`, `occFirst` and `occSecond` recover all of its elements. -/
theorem mem_occHits_iff_of_len_le_two {b m patVal x j : ℕ}
    (hlen : (occHits b m patVal x).length ≤ 2) :
    j ∈ occHits b m patVal x ↔
      occFirst b m patVal x = j + 1 ∨ occSecond b m patVal x = j + 1 := by
  unfold occFirst occSecond
  cases hL : occHits b m patVal x with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp; omega
    | cons c rest =>
      rw [hL] at hlen
      have hrest : rest = [] := by cases rest <;> simp at hlen ⊢
      subst hrest
      simp; omega

/-! ## Word RAM Table Builder (`buildOccTablesProg`) and Scanner (`findAperiodicOccsProg`) -/

/-- Pure inner step finding the first two occurrences `j < m` of `patVal` (`m * b` bits) in `x`. -/
@[expose] def occInnerStep
    (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let ((((b, maskM), (_m, patVal)), x), (j, (o1, o2))) := p
  let hit := ((x >>> (j * b)) &&& maskM) = patVal
  let o1' := if hit then if o1 = 0 then j + 1 else o1 else o1
  let o2' := if hit then if o1 = 0 then o2 else if o2 = 0 then j + 1 else o2 else o2
  pure (j + 1, (o1', o2'))

/-- Outer step filling `occ1[x]` and `occ2[x]` for `x = 0 .. 2^(2 * m * b) - 1`. -/
@[expose] def occOuterStep (p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  let ((((occ1, occ2), (b, maskM)), (m, patVal)), x) := p
  do
    let res ← iterate occInnerStep (((b, maskM), (m, patVal)), x) m (0, (0, 0))
    Memory.write (occ1 + x) res.2.1
    Memory.write (occ2 + x) res.2.2
    pure (x + 1)

/-- Builds `(occ1, occ2)` tables of size `2^(2 * m * b)` recording up to two occurrences (`j + 1`,
or `0` if absent) of `patVal` starting in `[0 .. m)` inside each `2m`-symbol packed word `x`. -/
def buildOccTablesProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog (ℕ × ℕ) :=
  let ((b, m), patVal) := d
  let sz := 1 <<< (2 * m * b)
  let maskM := (1 <<< (m * b)) - 1
  do
    let occ1 ← Memory.alloc sz
    let occ2 ← Memory.alloc sz
    let _ ← iterate occOuterStep (((occ1, occ2), (b, maskM)), (m, patVal)) sz 0
    pure (occ1, occ2)

/-- Conditional append helper: if `0 < flag`, writes `basePos + (flag - 1)` at `posArr[cnt]` and
returns `cnt + 1`; otherwise returns `cnt`. -/
@[expose] def appendOccProg (p : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let ((posArr, basePos), (flag, cnt)) := p
  if 0 < flag then do
    Memory.write (posArr + cnt) (basePos + (flag - 1))
    pure (cnt + 1)
  else pure cnt

/-- Block scan step: reads length-`2m` block at `blk * m` and appends `≤ 2` hits from
`occ1`/`occ2`. -/
@[expose] def scanBlocksOccStep
    (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ))) : Memory.Prog (ℕ × ℕ) :=
  let (((((base, b), (w, m)), ((occ1, occ2), posArr))), (blk, cnt)) := p
  do
    let x ← readBlockProg (((base, blk * m), (b, w)), 2 * m * b)
    let o1 ← Memory.read (occ1 + x)
    let o2 ← Memory.read (occ2 + x)
    let cnt1 ← appendOccProg ((posArr, blk * m), (o1, cnt))
    let cnt2 ← appendOccProg ((posArr, blk * m), (o2, cnt1))
    pure (blk + 1, cnt2)

/-- Tail scan step: checks each remaining position `tailStart + i` directly via `readBlockProg`. -/
@[expose] def scanTailOccStep
    (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ))) : Memory.Prog (ℕ × ℕ) :=
  let (((((base, b), (w, m)), ((patVal, posArr), tailStart))), (i, cnt)) := p
  do
    let pos := tailStart + i
    let x ← readBlockProg (((base, pos), (b, w)), m * b)
    if x = patVal then do
      Memory.write (posArr + cnt) pos
      pure (i + 1, cnt + 1)
    else
      pure (i + 1, cnt)

/-- `O(n / m + m)` scanner collecting all occurrences of an aperiodic length-`m` pattern `patVal`
in packed text `T` (at `base`, length `n`, `2 * m ≤ n`) using `(occ1, occ2)` into a newly
allocated array `posArr`. Returns `(posArr, M)`. -/
def findAperiodicOccsProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) : Memory.Prog (ℕ × ℕ) :=
  let (((base, n), (b, w)), ((m, patVal), (occ1, occ2))) := d
  let numBlocks := (n - 2 * m) / m + 1
  let tailStart := numBlocks * m
  let tailLen := n - m + 1 - tailStart
  let maxOccs := 2 * numBlocks + tailLen + 1
  do
    let posArr ← Memory.alloc maxOccs
    let res1 ← iterate scanBlocksOccStep
      (((base, b), (w, m)), ((occ1, occ2), posArr)) numBlocks (0, 0)
    let res2 ← iterate scanTailOccStep
      (((base, b), (w, m)), ((patVal, posArr), tailStart)) tailLen (0, res1.2)
    pure (posArr, res2.2)

/-! ## 1. `buildOccTablesProg` Specification and Realization -/

private theorem pure_iterate_props_occ {α β : Type} (stp : α × β → Memory.Prog β)
    (hpure : ∀ p, ∃ v, stp p = pure v) (w : ℕ) (ctx : α) :
    ∀ k st (s : Memory.State),
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate stp ctx k st)) ∧
      memoryCost (iterate stp ctx k st) s = 0 ∧
      (Memory.spec 0).clientState s (iterate stp ctx k st) = s := by
  intro k; induction k with
  | zero =>
    intro st s
    exact ⟨validHistory_pure w s st, by rw [iterate]; exact memoryCost_pure st s,
      by rw [iterate, StateTransitionSpec.clientState_pure]⟩
  | succ k ih =>
    intro st s
    obtain ⟨v, hv⟩ := hpure (ctx, st)
    rw [show iterate stp ctx (k + 1) st = stp (ctx, st) >>= iterate stp ctx k from rfl, hv]
    refine ⟨validHistory_bind_step (validHistory_pure w s v) (by
        rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
        exact (ih v s).1),
      by rw [memoryCost_bind', memoryCost_pure, StateTransitionSpec.clientState_pure,
          StateTransitionSpec.clientResult_pure, (ih v s).2.1],
      by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
          StateTransitionSpec.clientResult_pure, (ih v s).2.2]⟩

private theorem iterationWork_const_occ {α β : Type} (stp : α × β → Memory.Prog β)
    (c : ℕ) (ctx : α) :
    ∀ k st s,
      iterationWork stp (fun _ _ ↦ c) ctx k st s = k * (c + 1) := by
  intro k; induction k with
  | zero => intro _ _; simp [iterationWork]
  | succ k ih => intro st s; simp only [iterationWork, ih]; ring

private theorem occInner_eval {b m patVal x : ℕ} (sc : Memory.State) :
    (Memory.spec 0).clientResult sc
      (iterate occInnerStep (((b, 2 ^ (m * b) - 1), (m, patVal)), x) m (0, (0, 0))) =
      (m, (occFirst b m patVal x, occSecond b m patVal x)) := by
  let pred : ℕ → Bool := fun j ↦ decide (((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal)
  let f1 : List ℕ → ℕ := fun L ↦ match L[0]? with | none => 0 | some a => a + 1
  let f2 : List ℕ → ℕ := fun L ↦ match L[1]? with | none => 0 | some a => a + 1
  have hgo : ∀ rem j o1 o2,
      o1 = f1 ((List.range j).filter pred) →
      o2 = f2 ((List.range j).filter pred) →
      (Memory.spec 0).clientResult sc
        (iterate occInnerStep (((b, 2 ^ (m * b) - 1), (m, patVal)), x) rem (j, (o1, o2))) =
        (j + rem, (f1 ((List.range (j + rem)).filter pred),
          f2 ((List.range (j + rem)).filter pred))) := by
    intro rem; induction rem with
    | zero =>
      intro j o1 o2 h1 h2
      simp only [iterate, StateTransitionSpec.clientResult_pure, Nat.add_zero, h1, h2]
    | succ rem ih =>
      intro j o1 o2 h1 h2
      rw [show iterate occInnerStep (((b, 2 ^ (m * b) - 1), (m, patVal)), x) (rem + 1)
              (j, (o1, o2)) =
            occInnerStep ((((b, 2 ^ (m * b) - 1), (m, patVal)), x), (j, (o1, o2))) >>=
              iterate occInnerStep (((b, 2 ^ (m * b) - 1), (m, patVal)), x) rem from rfl,
          StateTransitionSpec.clientResult_bind]
      change (Memory.spec 0).clientResult sc
        (iterate occInnerStep (((b, 2 ^ (m * b) - 1), (m, patVal)), x) rem
          (j + 1,
            (if ((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal then
               if o1 = 0 then j + 1 else o1 else o1,
             if ((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal then
               if o1 = 0 then o2 else if o2 = 0 then j + 1 else o2 else o2))) = _
      have hfilt : (List.range (j + 1)).filter pred =
          (List.range j).filter pred ++
            if ((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal then [j] else [] := by
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        by_cases hm : ((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal
        · simp only [pred, hm, decide_true, ↓reduceIte]
        · simp only [pred, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hs12 :
          (if ((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal then
              if o1 = 0 then j + 1 else o1 else o1) =
            f1 ((List.range (j + 1)).filter pred) ∧
          (if ((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal then
              if o1 = 0 then o2 else if o2 = 0 then j + 1 else o2 else o2) =
            f2 ((List.range (j + 1)).filter pred) := by
        rw [hfilt, h1, h2]
        by_cases hm : ((x >>> (j * b)) &&& (2 ^ (m * b) - 1)) = patVal
        · simp only [hm, ↓reduceIte]
          cases (List.range j).filter pred with
          | nil => simp [f1, f2]
          | cons a tl =>
            cases tl with
            | nil => simp [f1, f2]
            | cons c rest => simp [f1, f2]
        · simp only [hm, ↓reduceIte, List.append_nil, and_self]
      simpa only [show j + 1 + rem = j + (rem + 1) by omega] using
        ih (j + 1) _ _ hs12.1 hs12.2
  simpa [occFirst, occSecond, occHits, pred, f1, f2] using hgo m 0 0 0 (by simp [f1]) (by simp [f2])

/-- Specification of `buildOccTablesProg ((b, m), patVal)`. -/
theorem buildOccTablesProg_spec {w b m patVal : ℕ} {s : Memory.State}
    (hfit : Fits w (s.frontier + 2 * 2 ^ (2 * m * b) + 2)) (hfitM : Fits w (m + 1)) :
    let res := (Memory.spec 0).clientResult s (buildOccTablesProg ((b, m), patVal))
    let s' := (Memory.spec 0).clientState s (buildOccTablesProg ((b, m), patVal))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildOccTablesProg ((b, m), patVal))) ∧
    memoryCost (buildOccTablesProg ((b, m), patVal)) s ≤ 4 * 2 ^ (2 * m * b) + 2 ∧
    res = (s.frontier, s.frontier + 2 ^ (2 * m * b)) ∧
    s'.frontier = s.frontier + 2 * 2 ^ (2 * m * b) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    (∀ x < 2 ^ (2 * m * b), s'.mem (res.1 + x) = occFirst b m patVal x) ∧
    (∀ x < 2 ^ (2 * m * b), s'.mem (res.2 + x) = occSecond b m patVal x) := by
  set sz := 2 ^ (2 * m * b)
  set maskM := 2 ^ (m * b) - 1
  have hsz_eq : 1 <<< (2 * m * b) = sz := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hmask_eq : (1 <<< (m * b)) - 1 = maskM := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  set occ1 := s.frontier
  set occ2 := s.frontier + sz
  set s1 := (Memory.spec 0).clientState s (Memory.alloc sz)
  set s2 := (Memory.spec 0).clientState s1 (Memory.alloc sz)
  have ha1 : (Memory.spec 0).clientResult s (Memory.alloc sz) = occ1 := rfl
  have hs1_fr : s1.frontier = s.frontier + sz := rfl
  have ha2 : (Memory.spec 0).clientResult s1 (Memory.alloc sz) = occ2 := hs1_fr
  have hs2_fr : s2.frontier = s.frontier + 2 * sz := by change s.frontier + sz + sz = _; omega
  have hs2_pres : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦ by
    have h1 : s1.mem a = s.mem a := by
      change clear s.mem s.frontier sz a = s.mem a; unfold clear; split_ifs <;> omega
    have h2 : s2.mem a = s1.mem a := by
      change clear s1.mem s1.frontier sz a = s1.mem a
      unfold clear; rw [hs1_fr]; split_ifs <;> omega
    exact h2.trans h1
  have hloop : ∀ rem x (sc : Memory.State), x + rem ≤ sz → sc.frontier = s.frontier + 2 * sz →
      (∀ a < s.frontier, sc.mem a = s.mem a) →
      (∀ y < x, sc.mem (occ1 + y) = occFirst b m patVal y) →
      (∀ y < x, sc.mem (occ2 + y) = occSecond b m patVal y) →
      let p := iterate occOuterStep (((occ1, occ2), (b, maskM)), (m, patVal)) rem x
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 2 * rem ∧
      sEnd.frontier = s.frontier + 2 * sz ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      (∀ y < x + rem, sEnd.mem (occ1 + y) = occFirst b m patVal y) ∧
      (∀ y < x + rem, sEnd.mem (occ2 + y) = occSecond b m patVal y) := by
    intro rem; induction rem with
    | zero =>
      intro x sc _ hfr hp h1 h2
      exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure],
        by rw [iterate, StateTransitionSpec.clientState_pure]; exact hfr,
        fun a ha ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hp a ha,
        fun y hy ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact h1 y (by omega),
        fun y hy ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact h2 y (by omega)⟩
    | succ rem ih =>
      intro x sc hxrem hfr hp h1 h2
      have hpur := pure_iterate_props_occ occInnerStep
        (fun p ↦ ⟨_, rfl⟩) w (((b, maskM), (m, patVal)), x) m (0, (0, 0)) sc
      have hres_in := occInner_eval (b := b) (m := m) (patVal := patVal) (x := x) sc
      have hprops := occFirst_occSecond_props (b := b) (m := m) (patVal := patVal) (x := x)
      have hhv : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
          (occOuterStep ((((occ1, occ2), (b, maskM)), (m, patVal)), x))) := by
        unfold occOuterStep; dsimp only
        refine validHistory_bind_step hpur.1 ?_
        rw [hres_in, hpur.2.2]; dsimp only
        exact validHistory_write_bind (by omega) (hfitM.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfitM.of_le (by omega))
            (validHistory_pure w _ _))
      have hst : (Memory.spec 0).clientState sc
          (occOuterStep ((((occ1, occ2), (b, maskM)), (m, patVal)), x)) =
          ⟨Function.update (Function.update sc.mem (occ1 + x) (occFirst b m patVal x))
            (occ2 + x) (occSecond b m patVal x), sc.frontier⟩ := by
        unfold occOuterStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, hres_in, hpur.2.2,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc
          (occOuterStep ((((occ1, occ2), (b, maskM)), (m, patVal)), x)) = x + 1 := by
        unfold occOuterStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, hres_in, hpur.2.2,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost
          (occOuterStep ((((occ1, occ2), (b, maskM)), (m, patVal)), x)) sc = 2 := by
        unfold occOuterStep; dsimp only
        rw [memoryCost_bind', hpur.2.1, hres_in, hpur.2.2, memoryCost_bind', memoryCost_write,
          clientState_write, memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      set sNext : Memory.State :=
        ⟨Function.update (Function.update sc.mem (occ1 + x) (occFirst b m patVal x))
          (occ2 + x) (occSecond b m patVal x), sc.frontier⟩
      have ih' := ih (x + 1) sNext (by omega) hfr
        (fun a ha ↦ by
          dsimp only [sNext]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hp a ha)
        (fun y hy ↦ by
          dsimp only [sNext]
          rw [Function.update_of_ne (by omega)]
          by_cases hyx : y = x
          · subst hyx; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact h1 y (by omega))
        (fun y hy ↦ by
          dsimp only [sNext]
          by_cases hyx : y = x
          · subst hyx; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact h2 y (by omega))
      rw [show iterate occOuterStep (((occ1, occ2), (b, maskM)), (m, patVal)) (rem + 1) x =
            occOuterStep ((((occ1, occ2), (b, maskM)), (m, patVal)), x) >>=
              iterate occOuterStep (((occ1, occ2), (b, maskM)), (m, patVal)) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hcost, hst, hres]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.1,
        fun a ha ↦ by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.1 a ha,
        fun y hy ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]
          exact ih'.2.2.2.2.1 y (by omega),
        fun y hy ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]
          exact ih'.2.2.2.2.2 y (by omega)⟩
  have hL := hloop sz 0 s2 (by omega) hs2_fr hs2_pres (fun _ h ↦ by omega) (fun _ h ↦ by omega)
  have hres_all :
      (Memory.spec 0).clientResult s (buildOccTablesProg ((b, m), patVal)) = (occ1, occ2) := by
    unfold buildOccTablesProg; dsimp only; rw [hsz_eq, hmask_eq]
    rw [StateTransitionSpec.clientResult_bind, ha1]
    change (Memory.spec 0).clientResult s1 _ = (occ1, occ2)
    rw [StateTransitionSpec.clientResult_bind, ha2]
    change (Memory.spec 0).clientResult s2 _ = (occ1, occ2)
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s (buildOccTablesProg ((b, m), patVal)) =
      (Memory.spec 0).clientState s2
        (iterate occOuterStep (((occ1, occ2), (b, maskM)), (m, patVal)) sz 0) := by
    unfold buildOccTablesProg; dsimp only; rw [hsz_eq, hmask_eq]
    rw [StateTransitionSpec.clientState_bind, ha1]
    change (Memory.spec 0).clientState s1 _ = _
    rw [StateTransitionSpec.clientState_bind, ha2]
    change (Memory.spec 0).clientState s2 _ = _
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_, ?_⟩
  · unfold buildOccTablesProg; dsimp only; rw [hsz_eq, hmask_eq]
    refine validHistory_bind_step (validHistory_alloc (hfit.of_le (by omega))) ?_
    change (Memory.spec w).ValidHistory s1 _; rw [ha1]
    refine validHistory_bind_step (validHistory_alloc (hfit.of_le (by rw [hs1_fr]; omega))) ?_
    change (Memory.spec w).ValidHistory s2 _; rw [ha2]
    exact validHistory_bind_step hL.1 (validHistory_pure w _ _)
  · unfold buildOccTablesProg; dsimp only; rw [hsz_eq, hmask_eq]
    rw [memoryCost_bind', memoryCost_alloc, ha1]
    change (sz + 1) + memoryCost _ s1 ≤ _
    rw [memoryCost_bind', memoryCost_alloc, ha2]
    change (sz + 1) + ((sz + 1) + memoryCost _ s2) ≤ _
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have := hL.2.1; omega
  · rw [hst_all, hL.2.2.1]
  · intro a ha; rw [hst_all]; exact hL.2.2.2.1 a ha
  · intro x hx; rw [hres_all, hst_all]; exact hL.2.2.2.2.1 x (by omega)
  · intro x hx; rw [hres_all, hst_all]; exact hL.2.2.2.2.2 x (by omega)

/-- Uniform `Realizes .exact` certificate for `occOuterStep` (`work = m`). -/
private theorem realizes_occOuterStep :
    Realizes .exact occOuterStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ ↦
        let ((((occ1, occ2), (b, _maskM)), (m, _patVal)), x) := p
        1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ m ∧ 2 * m * b < w ∧
        Fits w (occ1 + x + 2) ∧ Fits w (occ2 + x + 2) ∧ Fits w (m + 1))
      (fun p _ ↦ p.1.2.1) := by
  unfold occOuterStep occInnerStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨occ1, occ2⟩, ⟨b, maskM⟩⟩, ⟨m, patVal⟩⟩, x⟩
    rcases h with ⟨hw1, hb1, hm1, h2mb, hfit1, hfit2, hfitM⟩
    dsimp only
    first
      | exact hfit1.of_le (by omega)
      | exact hfit2.of_le (by omega)
      | exact (iterationWork_zero _ _ _ _ _).le
      | (apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × (ℕ × ℕ)) _ ↦ st.1 + rem = m)
         · intro rem st _ hi
           dsimp only
           refine ⟨?_, by rw [StateTransitionSpec.clientResult_pure]; omega⟩
           have hjb : st.1 * b < w := by
             have h1 : st.1 * b ≤ m * b := Nat.mul_le_mul_right b (by omega)
             have h2 : m * b ≤ 2 * m * b := Nat.mul_le_mul_right b (by omega)
             omega
           have hjb_fit : Fits w (st.1 * b) := lt_trans hjb Nat.lt_two_pow_self
           split_ifs <;> repeat' first
             | apply And.intro
             | exact hfitM.of_le (by omega)
             | exact hjb_fit
         · exact Nat.zero_add m)

/-- Uniform `Realizes .exact` certificate for `buildOccTablesProg`. -/
theorem realizes_buildOccTablesProg :
    Realizes .exact buildOccTablesProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let ((b, m), _patVal) := d
        1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ m ∧ 2 * m * b < w ∧
        Fits w (s.frontier + 2 * 2 ^ (2 * m * b) + 2) ∧ Fits w (m + 1))
      (fun d _ ↦ 2 ^ (2 * d.1.2 * d.1.1) * (d.1.2 + 1)) := by
  unfold buildOccTablesProg
  realize [realizes_occOuterStep]
  all_goals
    rcases d with ⟨⟨b, m⟩, patVal⟩
    rcases h with ⟨hw1, hb1, hm1, h2mb, hfitF, hfitM⟩
    try dsimp only
    have hsz_eq : 1 <<< (2 * m * b) = 2 ^ (2 * m * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hmb_eq : 1 <<< (m * b) = 2 ^ (m * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hmb_lt : m * b < w := by
      have : m * b ≤ 2 * m * b := Nat.mul_le_mul_right b (by omega); omega
    have h2mb_lt : 2 * m * b < 2 ^ w := lt_trans h2mb Nat.lt_two_pow_self
    have hmb_fit : m * b < 2 ^ w := lt_trans hmb_lt Nat.lt_two_pow_self
    have h2m_lt : 2 * m < 2 ^ w := by
      have : 2 * m * 1 ≤ 2 * m * b := Nat.mul_le_mul_left (2 * m) hb1; omega
    first
      | exact (show Fits w 2 by
          by_cases hw2 : 2 ≤ w
          · exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
          · have : 2 * m * b ≥ 2 := by
              have : 2 * 1 * 1 ≤ 2 * m * b :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm1) hb1
              omega
            omega)
      | exact (show Fits w (2 * m) by unfold Fits; exact h2m_lt)
      | exact (show Fits w (2 * m * b) by unfold Fits; exact h2mb_lt)
      | (rw [hsz_eq]; exact Nat.pow_lt_pow_right (by decide) h2mb)
      | (rw [hsz_eq]
         exact (iterationWork_const_occ occOuterStep m _ _ _ _).le)
      | (rw [hsz_eq]
         apply iterationSafe_of_stepInv (I := fun rem (x : ℕ) _ ↦ x + rem = 2 ^ (2 * m * b))
         · intro rem x s' hx
           dsimp only
           refine ⟨⟨⟨by rw [hmb_eq]; exact Nat.one_le_two_pow,
             by rw [hmb_eq]; exact Nat.pow_lt_pow_right (by decide) hmb_lt, hmb_fit⟩,
             hw1, hb1, hm1, h2mb, hfitF.of_le (by omega), hfitF.of_le (by omega), hfitM⟩, ?_⟩
           have hres : (Memory.spec 0).clientResult s'
               (occOuterStep ((((s.frontier, s.frontier + 2 ^ (2 * m * b)),
                 (b, 2 ^ (m * b) - 1)), (m, patVal)), x)) = x + 1 := by
             unfold occOuterStep; dsimp only
             rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
               StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
           rw [hmb_eq, hres]; omega
         · exact Nat.zero_add _)

/-! ## 2. `findAperiodicOccsProg` Specification and Realization -/

private theorem appendOccProg_spec {w posArr basePos flag cnt : ℕ} {s : Memory.State}
    (hfront : posArr + cnt < s.frontier) (hfitVal : Fits w (basePos + flag)) :
    let p := appendOccProg ((posArr, basePos), (flag, cnt))
    let cnt' := (Memory.spec 0).clientResult s p
    let s' := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s ≤ 1 ∧
    s'.frontier = s.frontier ∧
    cnt' = (if 0 < flag then cnt + 1 else cnt) ∧
    (∀ a, a ≠ posArr + cnt → s'.mem a = s.mem a) ∧
    (0 < flag → s'.mem (posArr + cnt) = basePos + (flag - 1)) := by
  unfold appendOccProg; dsimp only
  by_cases hf : 0 < flag
  · simp only [hf, ↓reduceIte]
    refine ⟨validHistory_write_bind hfront (hfitVal.of_le (by omega)) (validHistory_pure w _ _),
      by rw [memoryCost_bind', memoryCost_write, memoryCost_pure],
      by rw [StateTransitionSpec.clientState_bind, clientState_write,
        StateTransitionSpec.clientState_pure],
      by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure],
      fun a ha ↦ by
        rw [StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
        exact Function.update_of_ne ha _ _,
      fun _ ↦ by
        rw [StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
        exact Function.update_self _ _ _⟩
  · simp only [hf, ↓reduceIte]
    exact ⟨validHistory_pure w _ _, by rw [memoryCost_pure]; exact Nat.zero_le _,
      by rw [StateTransitionSpec.clientState_pure], StateTransitionSpec.clientResult_pure _ _,
      fun _ _ ↦ rfl, False.elim⟩

private theorem realizes_appendOccProg :
    Realizes .exact appendOccProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ ↦
        let ((posArr, basePos), (flag, cnt)) := p
        1 ≤ w ∧ Fits w (posArr + cnt + 1) ∧ Fits w (basePos + flag + 1))
      (fun _ _ ↦ 0) := by
  unfold appendOccProg
  realize
  all_goals
    rcases d with ⟨⟨posArr, basePos⟩, ⟨flag, cnt⟩⟩
    rcases h with ⟨hw1, hfitP, hfitV⟩
    dsimp only at *
    first
      | omega
      | exact hfitP.of_le (by omega)
      | exact hfitV.of_le (by omega)

private theorem readBitSlice_lt (base wOff bOff kb w : ℕ) (mem : ℕ → ℕ) :
    readBitSlice base wOff bOff kb w mem < 2 ^ kb := by
  unfold readBitSlice; dsimp only
  set k₀ := min kb (w - bOff)
  set k₁ := kb - k₀
  have hlo : (mem (base + wOff) >>> bOff) &&& (2 ^ k₀ - 1) < 2 ^ kb :=
    (Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos k₀) one_pos)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
  have hhi : ((mem (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1)) <<< k₀ < 2 ^ kb := by
    rw [Nat.shiftLeft_eq]
    have h1 : (mem (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1) < 2 ^ k₁ :=
      Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos k₁) one_pos)
    calc ((mem (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1)) * 2 ^ k₀
        < 2 ^ k₁ * 2 ^ k₀ := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k₀)
      _ = 2 ^ (k₁ + k₀) := (Nat.pow_add 2 k₁ k₀).symm
      _ = 2 ^ kb := by congr 1; exact Nat.sub_add_cancel (Nat.min_le_left _ _)
  exact Nat.xor_lt_two_pow hlo hhi

private theorem realizes_scanBlocksOccStep :
    Realizes .exact scanBlocksOccStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p sc ↦
        let (((((base, b), (ww, m)), ((occ1, occ2), posArr))), (blk, cnt)) := p
        ∃ N, w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ m ∧ 2 * m * b < w ∧
        blk * m + 2 * m ≤ N ∧
        Fits w (base + packedWords N b w) ∧
        Fits w (occ1 + 2 ^ (2 * m * b) + 2) ∧
        Fits w (occ2 + 2 ^ (2 * m * b) + 2) ∧
        Fits w (posArr + cnt + 4) ∧
        Fits w (N + 2) ∧
        (∀ x < 2 ^ (2 * m * b), sc.mem (occ1 + x) ≤ m ∧ sc.mem (occ2 + x) ≤ m))
      (fun _ _ ↦ 0) := by
  unfold scanBlocksOccStep
  realize [realizes_readBlockProg, realizes_appendOccProg]
  all_goals
    rcases d with ⟨⟨⟨⟨base, b⟩, ⟨ww, m⟩⟩, ⟨⟨occ1, occ2⟩, posArr⟩⟩, ⟨blk, cnt⟩⟩
    rcases h with ⟨N, rfl, hw1, hb1, hm1, h2mb, hblkN, hfitB, hfit1, hfit2, hfitP, hfitN, hocc_le⟩
    dsimp only at *
    have h2m_lt : 2 * m < 2 ^ w := by
      have : 2 * m * 1 ≤ 2 * m * b := Nat.mul_le_mul_left (2 * m) hb1
      exact lt_of_le_of_lt (by omega) (lt_trans h2mb Nat.lt_two_pow_self)
    have h2mb_fit : 2 * m * b < 2 ^ w := lt_trans h2mb Nat.lt_two_pow_self
    have hx_lt : (Memory.spec 0).clientResult s
        (readBlockProg (((base, blk * m), (b, w)), 2 * m * b)) < 2 ^ (2 * m * b) := by
      rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
    have hrb_st : (Memory.spec 0).clientState s
        (readBlockProg (((base, blk * m), (b, w)), 2 * m * b)) = s :=
      clientState_readBlockProg base (blk * m) b w (2 * m * b) s
    have hbm_lt : blk * m ≤ N := by omega
    have hblk_le_N : blk + 1 ≤ N := by
      have : blk * 1 ≤ blk * m := Nat.mul_le_mul_left blk hm1; omega
    have hb_lt : b < w := by
      have : 1 * b ≤ 2 * m * b := Nat.mul_le_mul_right b (by omega); omega
    first
      | exact hw1
      | exact (show Fits w 2 by
          by_cases hw2 : 2 ≤ w
          · exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
          · have : 2 * 1 * 1 ≤ 2 * m * b :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm1) hb1
            omega)
      | exact (show Fits w (2 * m) by unfold Fits; exact h2m_lt)
      | exact (show Fits w (2 * m * b) by unfold Fits; exact h2mb_fit)
      | exact hfitN.of_le (by omega)
      | exact hfitP.of_le (by omega)
      | exact hfit1.of_le (by omega)
      | exact hfit2.of_le (by omega)
      | exact ⟨N, rfl, hw1, by omega, h2mb, by omega, hfitB⟩
      | (rw [hrb_st]
         have ho1 := (hocc_le _ hx_lt).1
         exact hfitN.of_le (by omega))
      | (rw [hrb_st]
         have ho2 := (hocc_le _ hx_lt).2
         exact hfitN.of_le (by omega))
      | (rw [hrb_st]
         have happ : (Memory.spec 0).clientResult s (appendOccProg ((posArr, blk * m),
             (s.mem (occ1 + (Memory.spec 0).clientResult s
               (readBlockProg (((base, blk * m), (b, w)), 2 * m * b))), cnt))) ≤ cnt + 1 := by
           unfold appendOccProg; dsimp only; split_ifs
           · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
           · rw [StateTransitionSpec.clientResult_pure]; omega
         exact hfitP.of_le (by omega))

private theorem realizes_scanTailOccStep :
    Realizes .exact scanTailOccStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p _ ↦
        let (((((base, b), (ww, m)), ((_patVal, posArr), tailStart))), (i, cnt)) := p
        ∃ N, w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ m ∧ m * b < w ∧
        tailStart + i + m ≤ N ∧
        Fits w (base + packedWords N b w) ∧
        Fits w (posArr + cnt + 2) ∧
        Fits w (N + 2))
      (fun _ _ ↦ 0) := by
  unfold scanTailOccStep
  realize [realizes_readBlockProg]
  all_goals
    rcases d with ⟨⟨⟨⟨base, b⟩, ⟨ww, m⟩⟩, ⟨⟨patVal, posArr⟩, tailStart⟩⟩, ⟨i, cnt⟩⟩
    rcases h with ⟨N, rfl, hw1, hb1, hm1, hmb, hposN, hfitB, hfitP, hfitN⟩
    dsimp only at *
    have hmb_fit : m * b < 2 ^ w := lt_trans hmb Nat.lt_two_pow_self
    have hb_lt : b < w := by
      have : 1 * b ≤ m * b := Nat.mul_le_mul_right b hm1; omega
    first
      | exact (show Fits w (m * b) by unfold Fits; exact hmb_fit)
      | exact hfitN.of_le (by omega)
      | exact hfitP.of_le (by omega)
      | exact ⟨N, rfl, hw1, by omega, hmb, by omega, hfitB⟩

/-- Exact specification of `findAperiodicOccsProg`: outputs a strictly increasing array
`posArr[0 .. M)` containing **all and only** occurrence positions of an aperiodic length-`m`
pattern `P` in `T`, with `M ≤ 2 * ((n - 2 * m) / m + 1) + m` and `O(n / m + m)` memory cost. -/
theorem findAperiodicOccsProg_spec {T P : List ℕ} {w base n b m patVal occ1 occ2 : ℕ}
    {s : Memory.State}
    (hn : n = T.length) (hPlen : P.length = m) (hm2 : 2 ≤ m) (h2mn : 2 * m ≤ n)
    (hA : IsAperiodic P) (hb : 0 < b) (h2mb : 2 * m * b < w)
    (hT : ∀ a ∈ T, a < 2 ^ b) (hP : ∀ a ∈ P, a < 2 ^ b)
    (hpat : patVal = packFactor b P)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hocc1_front : occ1 + 2 ^ (2 * m * b) ≤ s.frontier)
    (hocc2_front : occ2 + 2 ^ (2 * m * b) ≤ s.frontier)
    (hocc1 : ∀ x < 2 ^ (2 * m * b), s.mem (occ1 + x) = occFirst b m patVal x)
    (hocc2 : ∀ x < 2 ^ (2 * m * b), s.mem (occ2 + x) = occSecond b m patVal x)
    (hfitF : Fits w (s.frontier + 2 * ((n - 2 * m) / m + 1) + m + 4))
    (hfitN : Fits w (n + 2)) :
    let d := (((base, n), (b, w)), ((m, patVal), (occ1, occ2)))
    let res := (Memory.spec 0).clientResult s (findAperiodicOccsProg d)
    let s' := (Memory.spec 0).clientState s (findAperiodicOccsProg d)
    let numBlocks := (n - 2 * m) / m + 1
    let tailStart := numBlocks * m
    let tailLen := n - m + 1 - tailStart
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (findAperiodicOccsProg d)) ∧
    memoryCost (findAperiodicOccsProg d) s ≤ 8 * numBlocks + 4 * m + 4 ∧
    res.1 = s.frontier ∧
    s'.frontier = s.frontier + (2 * numBlocks + tailLen + 1) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    res.2 ≤ 2 * numBlocks + tailLen ∧
    (∀ i < res.2, s'.mem (res.1 + i) + m ≤ n) ∧
    (∀ i j, i < j → j < res.2 → s'.mem (res.1 + i) < s'.mem (res.1 + j)) ∧
    (∀ p, OccursAt P T p ↔ ∃ i < res.2, s'.mem (res.1 + i) = p) := by
  set numBlocks := (n - 2 * m) / m + 1
  set tailStart := numBlocks * m
  set tailLen := n - m + 1 - tailStart
  set maxOccs := 2 * numBlocks + tailLen + 1
  have hts_le : tailStart ≤ n - m := by
    dsimp only [tailStart, numBlocks]
    have hdm := Nat.div_mul_le_self (n - 2 * m) m
    rw [Nat.add_one_mul]; omega
  have htail_le : tailLen ≤ m := by
    dsimp only [tailLen, tailStart, numBlocks]
    have hdm : (n - 2 * m) / m * m + (n - 2 * m) % m = n - 2 * m := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (n - 2 * m) m
    have hml := Nat.mod_lt (n - 2 * m) (show 0 < m by omega)
    rw [Nat.add_one_mul]; omega
  have hblk_end : ∀ blk < numBlocks, blk * m + 2 * m ≤ n := fun blk hblk ↦ by
    have hle : blk * m ≤ (n - 2 * m) / m * m := Nat.mul_le_mul_right m (by omega)
    have hdm := Nat.div_mul_le_self (n - 2 * m) m
    omega
  have hcov_end : n - m + 1 ≤ tailStart + tailLen := by dsimp only [tailLen]; omega
  set posArr := s.frontier
  set s1 := (Memory.spec 0).clientState s (Memory.alloc maxOccs)
  have ha1 : (Memory.spec 0).clientResult s (Memory.alloc maxOccs) = posArr := rfl
  have hs1_fr : s1.frontier = s.frontier + maxOccs := rfl
  have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem s.frontier maxOccs a = s.mem a; unfold clear; split_ifs <;> omega
  have hread_pres : ∀ (mem : ℕ → ℕ), (∀ a < s.frontier, mem a = s.mem a) →
      ∀ j (hj : j < T.length), readPacked base b w mem j = T[j]'hj := fun mem hmem j hj ↦ by
    rw [← hread j hj]; unfold readPacked readBitSlice
    have hwo := wordOffset_add_one_lt_packedWords (N := n) (k := b) (w := w)
      (by omega) (show j < n by omega)
    rw [hmem _ (by omega), hmem _ (by omega)]
  -- Phase 1: Block scan loop
  have hblocks : ∀ rem blk cnt (sc : Memory.State),
      blk + rem = numBlocks → cnt ≤ 2 * blk → sc.frontier = s.frontier + maxOccs →
      (∀ a < s.frontier, sc.mem a = s.mem a) →
      (∀ i < cnt, sc.mem (posArr + i) < blk * m) →
      (∀ i j, i < j → j < cnt → sc.mem (posArr + i) < sc.mem (posArr + j)) →
      (∀ p < blk * m, OccursAt P T p ↔ ∃ i < cnt, sc.mem (posArr + i) = p) →
      let p := iterate scanBlocksOccStep
        (((base, b), (w, m)), ((occ1, occ2), posArr)) rem (blk, cnt)
      let res1 := (Memory.spec 0).clientResult sc p
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 6 * rem ∧
      sEnd.frontier = s.frontier + maxOccs ∧
      res1.2 ≤ 2 * numBlocks ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      (∀ i < res1.2, sEnd.mem (posArr + i) < tailStart) ∧
      (∀ i j, i < j → j < res1.2 → sEnd.mem (posArr + i) < sEnd.mem (posArr + j)) ∧
      (∀ p < tailStart, OccursAt P T p ↔ ∃ i < res1.2, sEnd.mem (posArr + i) = p) := by
    intro rem; induction rem with
    | zero =>
      intro blk cnt sc hblk hcnt hfr hpre hlt hmono hiff
      have hbe : blk = numBlocks := by omega
      subst hbe
      exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure],
        by rw [iterate, StateTransitionSpec.clientState_pure]; exact hfr,
        by rw [iterate, StateTransitionSpec.clientResult_pure]; exact hcnt,
        fun a ha ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hpre a ha,
        fun i hi ↦ by
          rw [iterate, StateTransitionSpec.clientResult_pure] at hi
          rw [iterate, StateTransitionSpec.clientState_pure]; exact hlt i hi,
        fun i j hij hj ↦ by
          rw [iterate, StateTransitionSpec.clientResult_pure] at hj
          rw [iterate, StateTransitionSpec.clientState_pure]
          exact hmono i j hij hj,
        fun p hp ↦ by
          rw [iterate, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
          exact hiff p hp⟩
    | succ rem ih =>
      intro blk cnt sc hblk hcnt hfr hpre hlt hmono hiff
      have hblk_lt : blk < numBlocks := by omega
      have hblk_le : blk * m + 2 * m ≤ n := hblk_end blk hblk_lt
      set F := subword T (blk * m) (blk * m + 2 * m)
      have hFlen : F.length = 2 * m := by rw [length_subword_of_le (by omega)]; omega
      have hFlt : ∀ a ∈ F, a < 2 ^ b := fun a ha ↦ by
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
        rw [getElem_subword hu]; exact hT _ (List.getElem_mem _)
      have hrb_res : (Memory.spec 0).clientResult sc
          (readBlockProg (((base, blk * m), (b, w)), 2 * m * b)) = packFactor b F := by
        rw [clientResult_readBlockProg]
        exact readBitSlice_eq_packFactor hb (by omega) (by omega) (by omega) hT
          (hread_pres sc.mem hpre)
      have hrb_st : (Memory.spec 0).clientState sc
          (readBlockProg (((base, blk * m), (b, w)), 2 * m * b)) = sc :=
        clientState_readBlockProg base (blk * m) b w (2 * m * b) sc
      have hx_lt : packFactor b F < 2 ^ (2 * m * b) := by
        have := packFactor_lt hFlt; rwa [hFlen] at this
      have ho1_eq : sc.mem (occ1 + packFactor b F) = occFirst b m patVal (packFactor b F) := by
        rw [hpre _ (by omega)]; exact hocc1 _ hx_lt
      have ho2_eq : sc.mem (occ2 + packFactor b F) = occSecond b m patVal (packFactor b F) := by
        rw [hpre _ (by omega)]; exact hocc2 _ hx_lt
      set o1 := occFirst b m patVal (packFactor b F)
      set o2 := occSecond b m patVal (packFactor b F)
      have hprops := occFirst_occSecond_props (b := b) (m := m) (patVal := patVal)
        (x := packFactor b F)
      have hhits_le : (occHits b m patVal (packFactor b F)).length ≤ 2 := by
        rw [hpat]; exact occHits_length_le_two hb hFlen hPlen hA hFlt hP
      have ha1_sp := appendOccProg_spec (w := w) (posArr := posArr) (basePos := blk * m)
        (flag := o1) (cnt := cnt) (s := sc) (by omega) (hfitN.of_le (by omega))
      set sc1 := (Memory.spec 0).clientState sc (appendOccProg ((posArr, blk * m), (o1, cnt)))
      set cnt1 := (Memory.spec 0).clientResult sc (appendOccProg ((posArr, blk * m), (o1, cnt)))
      have ha2_sp := appendOccProg_spec (w := w) (posArr := posArr) (basePos := blk * m)
        (flag := o2) (cnt := cnt1) (s := sc1) (by rw [ha1_sp.2.2.1]; split_ifs at ha1_sp <;> omega)
        (hfitN.of_le (by omega))
      set sc2 := (Memory.spec 0).clientState sc1 (appendOccProg ((posArr, blk * m), (o2, cnt1)))
      set cnt2 := (Memory.spec 0).clientResult sc1 (appendOccProg ((posArr, blk * m), (o2, cnt1)))
      have hcnt1_eq : cnt1 = if 0 < o1 then cnt + 1 else cnt := ha1_sp.2.2.2.1
      have hcnt2_eq : cnt2 = if 0 < o2 then cnt1 + 1 else cnt1 := ha2_sp.2.2.2.1
      have hhv_st : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
          (scanBlocksOccStep ((((base, b), (w, m)), ((occ1, occ2), posArr)), (blk, cnt)))) := by
        unfold scanBlocksOccStep; dsimp only
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_
        rw [hrb_st, hrb_res]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        rw [ho1_eq, ho2_eq]
        exact validHistory_bind_step ha1_sp.1
          (validHistory_bind_step ha2_sp.1 (validHistory_pure w _ _))
      have hcost_st : memoryCost
          (scanBlocksOccStep ((((base, b), (w, m)), ((occ1, occ2), posArr)), (blk, cnt))) sc ≤
          6 := by
        unfold scanBlocksOccStep; dsimp only
        rw [memoryCost_bind', memoryCost_readBlockProg, hrb_st, hrb_res,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, ho1_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, ho2_eq,
          memoryCost_bind', memoryCost_bind', memoryCost_pure]
        change 2 + (1 + (1 + (memoryCost (appendOccProg ((posArr, blk * m), (o1, cnt))) sc +
          (memoryCost (appendOccProg ((posArr, blk * m), (o2, cnt1))) sc1 + 0)))) ≤ 6
        have c1 := ha1_sp.2.1; have c2 := ha2_sp.2.1; omega
      have hst_st : (Memory.spec 0).clientState sc
          (scanBlocksOccStep ((((base, b), (w, m)), ((occ1, occ2), posArr)), (blk, cnt))) =
          sc2 := by
        unfold scanBlocksOccStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, hrb_st, hrb_res,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, ho1_eq,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, ho2_eq,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
      have hres_st : (Memory.spec 0).clientResult sc
          (scanBlocksOccStep ((((base, b), (w, m)), ((occ1, occ2), posArr)), (blk, cnt))) =
          (blk + 1, cnt2) := by
        unfold scanBlocksOccStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, hrb_st, hrb_res,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, ho1_eq,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, ho2_eq,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure]
      have hcnt_le1 : cnt ≤ cnt1 := by rw [hcnt1_eq]; split_ifs <;> omega
      have hcnt_le2 : cnt1 ≤ cnt2 := by rw [hcnt2_eq]; split_ifs <;> omega
      have hsc2_pre : ∀ a < s.frontier, sc2.mem a = s.mem a := fun a ha ↦
        (ha2_sp.2.2.2.2.1 a (by omega)).trans ((ha1_sp.2.2.2.2.1 a (by omega)).trans (hpre a ha))
      have hsc2_old : ∀ i < cnt, sc2.mem (posArr + i) = sc.mem (posArr + i) := fun i hi ↦
        (ha2_sp.2.2.2.2.1 _ (by omega)).trans (ha1_sp.2.2.2.2.1 _ (by omega))
      have hsc2_o1 : 0 < o1 → sc2.mem (posArr + cnt) = blk * m + (o1 - 1) := fun ho1 ↦ by
        have hc1' : cnt1 = cnt + 1 := by rw [hcnt1_eq]; simp [ho1]
        rw [ha2_sp.2.2.2.2.1 _ (by omega)]
        exact ha1_sp.2.2.2.2.2 ho1
      have hsc2_o2 : 0 < o2 → sc2.mem (posArr + cnt1) = blk * m + (o2 - 1) := ha2_sp.2.2.2.2.2
      have hblk_occ_iff : ∀ j < m,
          OccursAt P T (blk * m + j) ↔ o1 = j + 1 ∨ o2 = j + 1 := fun j hj ↦ by
        rw [← mem_occHits_iff_of_len_le_two hhits_le, hpat,
          occHits_mem_packFactor hb hFlen hPlen hFlt hP j]
        refine ⟨fun ho ↦ ⟨hj, ?_⟩, fun ⟨_, ho⟩ ↦ ?_⟩
        · have := ho.to_subword (l := blk * m) (r := blk * m + 2 * m) (by omega) (by omega)
            (by omega)
          simpa using this
        · exact ho.in_subword (by omega) (by omega)
      have hsc2_lt : ∀ i < cnt2, sc2.mem (posArr + i) < (blk + 1) * m := fun i hi ↦ by
        rw [Nat.add_one_mul]
        by_cases hic : i < cnt
        · rw [hsc2_old i hic]; exact (hlt i hic).trans (by omega)
        · by_cases hi1 : i < cnt1
          · have ho1 : 0 < o1 := by by_contra h0; rw [hcnt1_eq] at hi1; simp [h0] at hi1; omega
            have hi_eq : i = cnt := by rw [hcnt1_eq] at hi1; simp [ho1] at hi1; omega
            subst hi_eq; rw [hsc2_o1 ho1]; omega
          · have ho2 : 0 < o2 := by by_contra h0; rw [hcnt2_eq] at hi; simp [h0] at hi; omega
            have hi_eq : i = cnt1 := by rw [hcnt2_eq] at hi; simp [ho2] at hi; omega
            subst hi_eq; rw [hsc2_o2 ho2]; omega
      have hsc2_mono : ∀ i j, i < j → j < cnt2 → sc2.mem (posArr + i) < sc2.mem (posArr + j) := by
        intro i j hij hj
        by_cases hjc : j < cnt
        · rw [hsc2_old i (by omega), hsc2_old j hjc]; exact hmono i j hij hjc
        · by_cases hj1 : j < cnt1
          · have ho1 : 0 < o1 := by by_contra h0; rw [hcnt1_eq] at hj1; simp [h0] at hj1; omega
            have hj_eq : j = cnt := by rw [hcnt1_eq] at hj1; simp [ho1] at hj1; omega
            subst hj_eq; rw [hsc2_old i (by omega), hsc2_o1 ho1]
            exact (hlt i (by omega)).trans_le (Nat.le_add_right _ _)
          · have ho2 : 0 < o2 := by by_contra h0; rw [hcnt2_eq] at hj; simp [h0] at hj; omega
            have ho1 : 0 < o1 := by have := hprops.2.2.1; by_contra h0; omega
            have hc1' : cnt1 = cnt + 1 := by rw [hcnt1_eq]; simp [ho1]
            have hj_eq : j = cnt1 := by rw [hcnt2_eq] at hj; simp [ho2] at hj; omega
            subst hj_eq; rw [hsc2_o2 ho2]
            by_cases hic : i < cnt
            · rw [hsc2_old i hic]; exact (hlt i hic).trans_le (Nat.le_add_right _ _)
            · have hi_eq : i = cnt := by omega
              subst hi_eq; rw [hsc2_o1 ho1]
              have := hprops.2.2.2 ho2; omega
      have hsc2_iff : ∀ p < (blk + 1) * m,
          OccursAt P T p ↔ ∃ i < cnt2, sc2.mem (posArr + i) = p := fun p hp ↦ by
        rw [Nat.add_one_mul] at hp
        by_cases hpb : p < blk * m
        · rw [hiff p hpb]
          constructor
          · rintro ⟨i, hi, heq⟩
            exact ⟨i, by omega, (hsc2_old i hi).trans heq⟩
          · rintro ⟨i, hi, heq⟩
            by_cases hic : i < cnt
            · exact ⟨i, hic, (hsc2_old i hic).symm.trans heq⟩
            · exfalso
              by_cases hi1 : i < cnt1
              · have ho1 : 0 < o1 := by by_contra h0; rw [hcnt1_eq] at hi1; simp [h0] at hi1; omega
                have hi_eq : i = cnt := by rw [hcnt1_eq] at hi1; simp [ho1] at hi1; omega
                subst hi_eq; rw [hsc2_o1 ho1] at heq; omega
              · have ho2 : 0 < o2 := by by_contra h0; rw [hcnt2_eq] at hi; simp [h0] at hi; omega
                have hi_eq : i = cnt1 := by rw [hcnt2_eq] at hi; simp [ho2] at hi; omega
                subst hi_eq; rw [hsc2_o2 ho2] at heq; omega
        · set j := p - blk * m
          have hp_eq : p = blk * m + j := by omega
          rw [hp_eq, hblk_occ_iff j (by omega)]
          constructor
          · rintro (h1 | h2)
            · have ho1 : 0 < o1 := by omega
              refine ⟨cnt, by rw [hcnt2_eq, hcnt1_eq]; simp [ho1]; split_ifs <;> omega, ?_⟩
              rw [hsc2_o1 ho1]; omega
            · have ho2 : 0 < o2 := by omega
              refine ⟨cnt1, by rw [hcnt2_eq]; simp [ho2], ?_⟩
              rw [hsc2_o2 ho2]; omega
          · rintro ⟨i, hi, heq⟩
            by_cases hic : i < cnt
            · rw [hsc2_old i hic] at heq; have := hlt i hic; omega
            · by_cases hi1 : i < cnt1
              · have ho1 : 0 < o1 := by by_contra h0; rw [hcnt1_eq] at hi1; simp [h0] at hi1; omega
                have hi_eq : i = cnt := by rw [hcnt1_eq] at hi1; simp [ho1] at hi1; omega
                subst hi_eq; rw [hsc2_o1 ho1] at heq; left; omega
              · have ho2 : 0 < o2 := by by_contra h0; rw [hcnt2_eq] at hi; simp [h0] at hi; omega
                have hi_eq : i = cnt1 := by rw [hcnt2_eq] at hi; simp [ho2] at hi; omega
                subst hi_eq; rw [hsc2_o2 ho2] at heq; right; omega
      have ih' := ih (blk + 1) cnt2 sc2 (by omega)
        (by rw [hcnt2_eq, hcnt1_eq]; split_ifs <;> omega)
        (ha2_sp.2.2.1.trans (ha1_sp.2.2.1.trans hfr))
        hsc2_pre hsc2_lt hsc2_mono hsc2_iff
      rw [show iterate scanBlocksOccStep (((base, b), (w, m)), ((occ1, occ2), posArr)) (rem + 1)
              (blk, cnt) =
            scanBlocksOccStep ((((base, b), (w, m)), ((occ1, occ2), posArr)), (blk, cnt)) >>=
              iterate scanBlocksOccStep (((base, b), (w, m)), ((occ1, occ2), posArr)) rem from rfl]
      exact ⟨validHistory_bind_step hhv_st (by rw [hst_st, hres_st]; exact ih'.1),
        by rw [memoryCost_bind', hst_st, hres_st]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst_st, hres_st]; exact ih'.2.2.1,
        by rw [StateTransitionSpec.clientResult_bind, hst_st, hres_st]; exact ih'.2.2.2.1,
        fun a ha ↦ by
          rw [StateTransitionSpec.clientState_bind, hst_st, hres_st]; exact ih'.2.2.2.2.1 a ha,
        fun i hi ↦ by
          rw [StateTransitionSpec.clientResult_bind, hst_st, hres_st] at hi
          rw [StateTransitionSpec.clientState_bind, hst_st, hres_st]
          exact ih'.2.2.2.2.2.1 i hi,
        fun i j hij hj ↦ by
          rw [StateTransitionSpec.clientResult_bind, hst_st, hres_st] at hj
          rw [StateTransitionSpec.clientState_bind, hst_st, hres_st]
          exact ih'.2.2.2.2.2.2.1 i j hij hj,
        fun p hp ↦ by
          rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
            hst_st, hres_st]
          exact ih'.2.2.2.2.2.2.2 p hp⟩
  have hB := hblocks numBlocks 0 0 s1 (Nat.zero_add numBlocks) (Nat.zero_le _) hs1_fr hs1_pres
    (fun _ h ↦ by omega) (fun _ _ _ h ↦ by omega) (fun _ h ↦ by omega)
  set res1 := (Memory.spec 0).clientResult s1
    (iterate scanBlocksOccStep (((base, b), (w, m)), ((occ1, occ2), posArr)) numBlocks (0, 0))
  set s2 := (Memory.spec 0).clientState s1
    (iterate scanBlocksOccStep (((base, b), (w, m)), ((occ1, occ2), posArr)) numBlocks (0, 0))
  -- Phase 2: Tail scan loop
  have htail : ∀ rem i cnt (sc : Memory.State),
      i + rem = tailLen → cnt ≤ 2 * numBlocks + i → sc.frontier = s.frontier + maxOccs →
      (∀ a < s.frontier, sc.mem a = s.mem a) →
      (∀ u < cnt, sc.mem (posArr + u) < tailStart + i) →
      (∀ u v, u < v → v < cnt → sc.mem (posArr + u) < sc.mem (posArr + v)) →
      (∀ p < tailStart + i, OccursAt P T p ↔ ∃ u < cnt, sc.mem (posArr + u) = p) →
      let p := iterate scanTailOccStep (((base, b), (w, m)), ((patVal, posArr), tailStart)) rem
        (i, cnt)
      let res2 := (Memory.spec 0).clientResult sc p
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 3 * rem ∧
      sEnd.frontier = s.frontier + maxOccs ∧
      res2.2 ≤ 2 * numBlocks + tailLen ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      (∀ u < res2.2, sEnd.mem (posArr + u) < tailStart + tailLen) ∧
      (∀ u v, u < v → v < res2.2 → sEnd.mem (posArr + u) < sEnd.mem (posArr + v)) ∧
      (∀ p < tailStart + tailLen, OccursAt P T p ↔ ∃ u < res2.2, sEnd.mem (posArr + u) = p) := by
    intro rem; induction rem with
    | zero =>
      intro i cnt sc hi hcnt hfr hpre hlt hmono hiff
      have hie : i = tailLen := by omega
      subst hie
      exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure],
        by rw [iterate, StateTransitionSpec.clientState_pure]; exact hfr,
        by rw [iterate, StateTransitionSpec.clientResult_pure]; exact hcnt,
        fun a ha ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hpre a ha,
        fun u hu ↦ by
          rw [iterate, StateTransitionSpec.clientResult_pure] at hu
          rw [iterate, StateTransitionSpec.clientState_pure]; exact hlt u hu,
        fun u v huv hv ↦ by
          rw [iterate, StateTransitionSpec.clientResult_pure] at hv
          rw [iterate, StateTransitionSpec.clientState_pure]
          exact hmono u v huv hv,
        fun p hp ↦ by
          rw [iterate, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
          exact hiff p hp⟩
    | succ rem ih =>
      intro i cnt sc hi hcnt hfr hpre hlt hmono hiff
      have hpos_le : tailStart + i + m ≤ n := by dsimp only [tailLen] at hi; omega
      set pos := tailStart + i
      set F := subword T pos (pos + m)
      have hFlen : F.length = m := by rw [length_subword_of_le (by omega)]; omega
      have hFlt : ∀ a ∈ F, a < 2 ^ b := fun a ha ↦ by
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
        rw [getElem_subword hu]; exact hT _ (List.getElem_mem _)
      have hmb_lt : m * b < w := by
        have : m * b ≤ 2 * m * b := Nat.mul_le_mul_right b (by omega); omega
      have hrb_res : (Memory.spec 0).clientResult sc
          (readBlockProg (((base, pos), (b, w)), m * b)) = packFactor b F := by
        rw [clientResult_readBlockProg]
        exact readBitSlice_eq_packFactor hb (by omega) hmb_lt.le (by omega) hT
          (hread_pres sc.mem hpre)
      have hrb_st : (Memory.spec 0).clientState sc
          (readBlockProg (((base, pos), (b, w)), m * b)) = sc :=
        clientState_readBlockProg base pos b w (m * b) sc
      have hmatch_iff : packFactor b F = patVal ↔ OccursAt P T pos := by
        rw [hpat, occursAt_iff_subword, hPlen]
        constructor
        · intro heq
          exact ⟨by omega, packFactor_inj hb (by rw [hFlen, hPlen]) hFlt hP heq⟩
        · rintro ⟨_, hsub⟩; rw [show F = P from hsub]
      have hhv_st : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
          (scanTailOccStep ((((base, b), (w, m)), ((patVal, posArr), tailStart)), (i, cnt)))) := by
        unfold scanTailOccStep; dsimp only
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_
        rw [hrb_st, hrb_res]
        split_ifs
        · exact validHistory_write_bind (by omega) (hfitN.of_le (by omega))
            (validHistory_pure w _ _)
        · exact validHistory_pure w _ _
      have hcost_st : memoryCost
          (scanTailOccStep ((((base, b), (w, m)), ((patVal, posArr), tailStart)), (i, cnt))) sc ≤
          3 := by
        unfold scanTailOccStep; dsimp only
        rw [memoryCost_bind', memoryCost_readBlockProg, hrb_st, hrb_res]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
        · rw [memoryCost_pure]; omega
      set sc' : Memory.State :=
        if packFactor b F = patVal then ⟨Function.update sc.mem (posArr + cnt) pos, sc.frontier⟩
        else sc
      set cnt' : ℕ := if packFactor b F = patVal then cnt + 1 else cnt
      have hst_st : (Memory.spec 0).clientState sc
          (scanTailOccStep ((((base, b), (w, m)), ((patVal, posArr), tailStart)), (i, cnt))) =
          sc' := by
        unfold scanTailOccStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, hrb_st, hrb_res]
        dsimp only [sc']; split_ifs
        · rw [StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientState_pure]
      have hres_st : (Memory.spec 0).clientResult sc
          (scanTailOccStep ((((base, b), (w, m)), ((patVal, posArr), tailStart)), (i, cnt))) =
          (i + 1, cnt') := by
        unfold scanTailOccStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, hrb_st, hrb_res]
        dsimp only [cnt']; split_ifs
        · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        · rw [StateTransitionSpec.clientResult_pure]
      have hsc'_old : ∀ u < cnt, sc'.mem (posArr + u) = sc.mem (posArr + u) := fun u hu ↦ by
        dsimp only [sc']; split_ifs
        · exact Function.update_of_ne (by omega) _ _
        · rfl
      have hsc'_pre : ∀ a < s.frontier, sc'.mem a = s.mem a := fun a ha ↦ by
        dsimp only [sc']; split_ifs
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpre a ha
        · exact hpre a ha
      have ih' := ih (i + 1) cnt' sc' (by omega) (by dsimp only [cnt']; split_ifs <;> omega)
        (by dsimp only [sc']; split_ifs <;> exact hfr) hsc'_pre
        (fun u hu ↦ by
          by_cases huc : u < cnt
          · rw [hsc'_old u huc]; exact (hlt u huc).trans (by omega)
          · have hm : packFactor b F = patVal := by
              by_contra hne; dsimp only [cnt'] at hu; simp [hne] at hu; omega
            have hu_eq : u = cnt := by dsimp only [cnt'] at hu; simp [hm] at hu; omega
            subst hu_eq; dsimp only [sc']; simp only [hm, ↓reduceIte, Function.update_self]; omega)
        (fun u v huv hv ↦ by
          by_cases hvc : v < cnt
          · rw [hsc'_old u (by omega), hsc'_old v hvc]; exact hmono u v huv hvc
          · have hm : packFactor b F = patVal := by
              by_contra hne; dsimp only [cnt'] at hv; simp [hne] at hv; omega
            have hv_eq : v = cnt := by dsimp only [cnt'] at hv; simp [hm] at hv; omega
            subst hv_eq; rw [hsc'_old u (by omega)]
            dsimp only [sc']; simp only [hm, ↓reduceIte, Function.update_self]
            exact hlt u (by omega))
        (fun p hp ↦ by
          by_cases hpp : p < pos
          · rw [hiff p hpp]
            constructor
            · rintro ⟨u, hu, heq⟩
              exact ⟨u, by dsimp only [cnt']; split_ifs <;> omega, (hsc'_old u hu).trans heq⟩
            · rintro ⟨u, hu, heq⟩
              by_cases huc : u < cnt
              · exact ⟨u, huc, (hsc'_old u huc).symm.trans heq⟩
              · exfalso
                have hm : packFactor b F = patVal := by
                  by_contra hne; dsimp only [cnt'] at hu; simp [hne] at hu; omega
                have hu_eq : u = cnt := by dsimp only [cnt'] at hu; simp [hm] at hu; omega
                subst hu_eq; dsimp only [sc'] at heq
                simp only [hm, ↓reduceIte, Function.update_self] at heq; omega
          · have hp_eq : p = pos := by omega
            subst hp_eq; rw [← hmatch_iff]
            constructor
            · intro hm
              refine ⟨cnt, by dsimp only [cnt']; simp [hm], ?_⟩
              dsimp only [sc']; simp [hm]
            · rintro ⟨u, hu, heq⟩
              by_cases huc : u < cnt
              · rw [hsc'_old u huc] at heq; have := hlt u huc; omega
              · by_contra hne; dsimp only [cnt'] at hu; simp [hne] at hu; omega)
      rw [show iterate scanTailOccStep (((base, b), (w, m)), ((patVal, posArr), tailStart))
              (rem + 1) (i, cnt) =
            scanTailOccStep ((((base, b), (w, m)), ((patVal, posArr), tailStart)), (i, cnt)) >>=
              iterate scanTailOccStep (((base, b), (w, m)), ((patVal, posArr), tailStart)) rem
          from rfl]
      exact ⟨validHistory_bind_step hhv_st (by rw [hst_st, hres_st]; exact ih'.1),
        by rw [memoryCost_bind', hst_st, hres_st]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst_st, hres_st]; exact ih'.2.2.1,
        by rw [StateTransitionSpec.clientResult_bind, hst_st, hres_st]; exact ih'.2.2.2.1,
        fun a ha ↦ by
          rw [StateTransitionSpec.clientState_bind, hst_st, hres_st]; exact ih'.2.2.2.2.1 a ha,
        fun u hu ↦ by
          rw [StateTransitionSpec.clientResult_bind, hst_st, hres_st] at hu
          rw [StateTransitionSpec.clientState_bind, hst_st, hres_st]
          exact ih'.2.2.2.2.2.1 u hu,
        fun u v huv hv ↦ by
          rw [StateTransitionSpec.clientResult_bind, hst_st, hres_st] at hv
          rw [StateTransitionSpec.clientState_bind, hst_st, hres_st]
          exact ih'.2.2.2.2.2.2.1 u v huv hv,
        fun p hp ↦ by
          rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
            hst_st, hres_st]
          exact ih'.2.2.2.2.2.2.2 p hp⟩
  have hT2 := htail tailLen 0 res1.2 s2 (Nat.zero_add tailLen) (by have := hB.2.2.2.1; omega)
    hB.2.2.1 hB.2.2.2.2.1 (by simpa using hB.2.2.2.2.2.1) hB.2.2.2.2.2.2.1
    (by simpa using hB.2.2.2.2.2.2.2)
  set res2 := (Memory.spec 0).clientResult s2
    (iterate scanTailOccStep (((base, b), (w, m)), ((patVal, posArr), tailStart)) tailLen
      (0, res1.2))
  set s3 := (Memory.spec 0).clientState s2
    (iterate scanTailOccStep (((base, b), (w, m)), ((patVal, posArr), tailStart)) tailLen
      (0, res1.2))
  have hres_all : (Memory.spec 0).clientResult s
      (findAperiodicOccsProg (((base, n), (b, w)), ((m, patVal), (occ1, occ2)))) =
      (posArr, res2.2) := by
    unfold findAperiodicOccsProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, ha1]
    change (Memory.spec 0).clientResult s1 _ = (posArr, res2.2)
    rw [StateTransitionSpec.clientResult_bind]
    change (Memory.spec 0).clientResult s2 _ = (posArr, res2.2)
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s
      (findAperiodicOccsProg (((base, n), (b, w)), ((m, patVal), (occ1, occ2)))) = s3 := by
    unfold findAperiodicOccsProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, ha1]
    change (Memory.spec 0).clientState s1 _ = s3
    rw [StateTransitionSpec.clientState_bind]
    change (Memory.spec 0).clientState s2 _ = s3
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  have hfin_iff : ∀ p, OccursAt P T p ↔ ∃ i < res2.2, s3.mem (posArr + i) = p := fun p ↦ by
    by_cases hp : p < tailStart + tailLen
    · exact hT2.2.2.2.2.2.2.2 p hp
    · constructor
      · intro ho; have := ho.1; omega
      · rintro ⟨i, hi, heq⟩
        have hlt_i : s3.mem (posArr + i) < tailStart + tailLen := hT2.2.2.2.2.2.1 i hi
        omega
  refine ⟨?_, ?_, by rw [hres_all], by rw [hst_all, hT2.2.2.1],
    fun a ha ↦ by rw [hst_all]; exact hT2.2.2.2.2.1 a ha,
    by rw [hres_all]; exact hT2.2.2.2.1,
    fun i hi ↦ by
      rw [hres_all] at hi ⊢; rw [hst_all]; dsimp only at hi ⊢
      have ho := (hfin_iff (s3.mem (posArr + i))).mpr ⟨i, hi, rfl⟩
      have := ho.1; omega,
    fun i j hij hj ↦ by
      rw [hres_all] at hj ⊢; rw [hst_all]; dsimp only at hj ⊢
      exact hT2.2.2.2.2.2.2.1 i j hij hj,
    fun p ↦ by rw [hres_all, hst_all]; dsimp only; exact hfin_iff p⟩
  · unfold findAperiodicOccsProg; dsimp only
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by
      change s.frontier + (2 * numBlocks + tailLen + 1) ≤ _
      omega))) ?_
    change (Memory.spec w).ValidHistory s1 _; rw [ha1]
    refine validHistory_bind_step hB.1 ?_
    change (Memory.spec w).ValidHistory s2 _
    exact validHistory_bind_step hT2.1 (validHistory_pure w _ _)
  · unfold findAperiodicOccsProg; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, ha1]
    change (maxOccs + 1) + memoryCost _ s1 ≤ _
    rw [memoryCost_bind']
    change (maxOccs + 1) +
      (memoryCost (iterate scanBlocksOccStep (((base, b), (w, m)), ((occ1, occ2), posArr))
          numBlocks (0, 0)) s1 +
       memoryCost (iterate scanTailOccStep (((base, b), (w, m)), ((patVal, posArr), tailStart))
          tailLen (0, res1.2) >>= fun res2 ↦ pure (posArr, res2.2)) s2) ≤ _
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have c1 : memoryCost (iterate scanBlocksOccStep (((base, b), (w, m)), ((occ1, occ2), posArr))
        numBlocks (0, 0)) s1 ≤ 6 * numBlocks := hB.2.1
    have c2 : memoryCost (iterate scanTailOccStep (((base, b), (w, m)), ((patVal, posArr),
        tailStart)) tailLen (0, res1.2)) s2 ≤ 3 * tailLen := hT2.2.1
    omega

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `findAperiodicOccsProg` with work
`((n - 2 * m) / m + 1) + m` (`O(n / m + m)` Word RAM time). -/
theorem realizes_findAperiodicOccsProg :
    Realizes .exact findAperiodicOccsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let (((base, n), (b, ww)), ((m, _patVal), (occ1, occ2))) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 2 ≤ m ∧ 2 * m ≤ n ∧ 2 * m * b < w ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (occ1 + 2 ^ (2 * m * b) + 2) ∧
        Fits w (occ2 + 2 ^ (2 * m * b) + 2) ∧
        occ1 + 2 ^ (2 * m * b) ≤ s.frontier ∧
        occ2 + 2 ^ (2 * m * b) ≤ s.frontier ∧
        (∀ x < 2 ^ (2 * m * b), s.mem (occ1 + x) ≤ m ∧ s.mem (occ2 + x) ≤ m) ∧
        Fits w (s.frontier + 2 * ((n - 2 * m) / m + 1) + m + 4) ∧
        Fits w (n + 2))
      (fun d _ ↦
        let (((_, n), _), ((m, _), _)) := d
        3 * ((n - 2 * m) / m + 1) + 2 * m + 1) := by
  unfold findAperiodicOccsProg
  realize [realizes_scanBlocksOccStep, realizes_scanTailOccStep]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨m, patVal⟩, ⟨occ1, occ2⟩⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hm2, h2mn, h2mb, hfitB, hfit1, hfit2, hocc1F, hocc2F, hocc_le,
      hfitF, hfitN⟩
    dsimp only at *
    set maxOccs := 2 * ((n - 2 * m) / m + 1) + (n - m + 1 - ((n - 2 * m) / m + 1) * m) + 1
    have hdiv_le : (n - 2 * m) / m ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hts_le : ((n - 2 * m) / m + 1) * m ≤ n - m := by
      have hdm := Nat.div_mul_le_self (n - 2 * m) m
      rw [Nat.add_one_mul]; omega
    have htail_le : n - m + 1 - ((n - 2 * m) / m + 1) * m ≤ m := by
      have hdm : (n - 2 * m) / m * m + (n - 2 * m) % m = n - 2 * m := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (n - 2 * m) m
      have hml := Nat.mod_lt (n - 2 * m) (show 0 < m by omega)
      rw [Nat.add_one_mul]; omega
    have h2m_fit : 2 * m < 2 ^ w := by
      have : 2 * m * 1 ≤ 2 * m * b := Nat.mul_le_mul_left (2 * m) hb1
      exact lt_of_le_of_lt (by omega) (lt_trans h2mb Nat.lt_two_pow_self)
    first
      | omega
      | exact (show Fits w 2 by
          by_cases hw2 : 2 ≤ w
          · exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
          · have : 2 * 2 * 1 ≤ 2 * m * b :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm2) hb1
            omega)
      | exact hfitN.of_le (by omega)
      | exact hfitF.of_le (by omega)
      | (apply iterationSafe_of_stepInv
          (I := fun rem (st : ℕ × ℕ) sc ↦
            st.1 + rem = (n - 2 * m) / m + 1 ∧ st.2 ≤ 2 * st.1 ∧
            ∀ a < s.frontier, sc.mem a = s.mem a)
         · intro rem st sc ⟨hblk, hcnt, hpre⟩
           dsimp only
           have hblk_le : st.1 * m + 2 * m ≤ n := by
             have hle : st.1 * m ≤ (n - 2 * m) / m * m := Nat.mul_le_mul_right m (by omega)
             have hdm := Nat.div_mul_le_self (n - 2 * m) m
             omega
           refine ⟨⟨n, rfl, hw1, hb1, by omega, h2mb, hblk_le, hfitB, hfit1, hfit2,
             hfitF.of_le (by omega), hfitN, fun x hx ↦ by
               rw [hpre _ (by omega), hpre _ (by omega)]; exact hocc_le x hx⟩, ?_⟩
           unfold scanBlocksOccStep; dsimp only
           rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
             clientState_readBlockProg, StateTransitionSpec.clientResult_bind,
             StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
             StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
             clientState_read, clientResult_read, StateTransitionSpec.clientResult_bind,
             StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
             StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_pure,
             StateTransitionSpec.clientState_pure]
           dsimp only
           set x := (Memory.spec 0).clientResult sc
             (readBlockProg (((base, st.1 * m), (b, w)), 2 * m * b))
           set o1 := sc.mem (occ1 + x)
           set o2 := sc.mem (occ2 + x)
           have happ1 : ∀ sA cA, (Memory.spec 0).clientResult sA
               (appendOccProg ((s.frontier, st.1 * m), (o1, cA))) ≤ cA + 1 ∧
               ∀ a < s.frontier, ((Memory.spec 0).clientState sA
                 (appendOccProg ((s.frontier, st.1 * m), (o1, cA)))).mem a = sA.mem a := by
             intro sA cA; unfold appendOccProg; dsimp only; split_ifs
             · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
                 StateTransitionSpec.clientState_bind, clientState_write,
                 StateTransitionSpec.clientState_pure]
               exact ⟨le_rfl, fun a ha ↦ Function.update_of_ne (by omega) _ _⟩
             · rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
               exact ⟨by omega, fun _ _ ↦ rfl⟩
           have happ2 : ∀ sA cA, (Memory.spec 0).clientResult sA
               (appendOccProg ((s.frontier, st.1 * m), (o2, cA))) ≤ cA + 1 ∧
               ∀ a < s.frontier, ((Memory.spec 0).clientState sA
                 (appendOccProg ((s.frontier, st.1 * m), (o2, cA)))).mem a = sA.mem a := by
             intro sA cA; unfold appendOccProg; dsimp only; split_ifs
             · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
                 StateTransitionSpec.clientState_bind, clientState_write,
                 StateTransitionSpec.clientState_pure]
               exact ⟨le_rfl, fun a ha ↦ Function.update_of_ne (by omega) _ _⟩
             · rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
               exact ⟨by omega, fun _ _ ↦ rfl⟩
           have h1 := happ1 sc st.2
           have h2 := happ2
             ((Memory.spec 0).clientState sc (appendOccProg ((s.frontier, st.1 * m), (o1, st.2))))
             ((Memory.spec 0).clientResult sc (appendOccProg ((s.frontier, st.1 * m), (o1, st.2))))
           exact ⟨by omega, by omega, fun a ha ↦ (h2.2 a ha).trans ((h1.2 a ha).trans (hpre a ha))⟩
         · exact ⟨Nat.zero_add _, Nat.zero_le _, fun a ha ↦ by
             change clear s.mem s.frontier maxOccs a = s.mem a
             unfold clear; split_ifs <;> omega⟩)
      | (have hcnt_b : ∀ rem blk cnt (sc : Memory.State), cnt ≤ 2 * blk →
             ((Memory.spec 0).clientResult sc (iterate scanBlocksOccStep
               (((base, b), (w, m)), ((occ1, occ2), s.frontier)) rem (blk, cnt))).2 ≤
               2 * (blk + rem) := by
           intro rem; induction rem with
           | zero =>
             intro blk cnt sc hcnt
             rw [iterate, StateTransitionSpec.clientResult_pure]; omega
           | succ rem ih =>
             intro blk cnt sc hcnt
             rw [show iterate scanBlocksOccStep (((base, b), (w, m)), ((occ1, occ2), s.frontier))
                   (rem + 1) (blk, cnt) =
                 scanBlocksOccStep ((((base, b), (w, m)), ((occ1, occ2), s.frontier)), (blk, cnt))
                   >>= iterate scanBlocksOccStep (((base, b), (w, m)), ((occ1, occ2), s.frontier))
                     rem from rfl,
                 StateTransitionSpec.clientResult_bind]
             have hst_res : ((Memory.spec 0).clientResult sc (scanBlocksOccStep
                 ((((base, b), (w, m)), ((occ1, occ2), s.frontier)), (blk, cnt)))).1 = blk + 1 ∧
               ((Memory.spec 0).clientResult sc (scanBlocksOccStep
                 ((((base, b), (w, m)), ((occ1, occ2), s.frontier)), (blk, cnt)))).2 ≤ cnt + 2 := by
               unfold scanBlocksOccStep; dsimp only
               rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                 StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                 StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
                 StateTransitionSpec.clientResult_pure]
               dsimp only
               have hle1 : ∀ f cA sA, (Memory.spec 0).clientResult sA
                   (appendOccProg ((s.frontier, blk * m), (f, cA))) ≤ cA + 1 := by
                 intro f cA sA; unfold appendOccProg; dsimp only; split_ifs
                 · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
                 · rw [StateTransitionSpec.clientResult_pure]; omega
               set x := (Memory.spec 0).clientResult sc
                 (readBlockProg (((base, blk * m), (b, w)), 2 * m * b))
               have h1 := hle1 (sc.mem (occ1 + x)) cnt sc
               have h2 := hle1 (sc.mem (occ2 + x))
                 ((Memory.spec 0).clientResult sc
                   (appendOccProg ((s.frontier, blk * m), (sc.mem (occ1 + x), cnt))))
                 ((Memory.spec 0).clientState sc
                   (appendOccProg ((s.frontier, blk * m), (sc.mem (occ1 + x), cnt))))
               exact ⟨rfl, by omega⟩
             set resS := (Memory.spec 0).clientResult sc (scanBlocksOccStep
               ((((base, b), (w, m)), ((occ1, occ2), s.frontier)), (blk, cnt)))
             set stS := (Memory.spec 0).clientState sc (scanBlocksOccStep
               ((((base, b), (w, m)), ((occ1, occ2), s.frontier)), (blk, cnt)))
             have hpair : resS = (resS.1, resS.2) := Prod.ext rfl rfl
             rw [hpair]
             have := ih resS.1 resS.2 stS (by omega)
             omega
         have hcnt_init := hcnt_b ((n - 2 * m) / m + 1) 0 0
           ⟨clear s.mem s.frontier maxOccs, s.frontier + maxOccs⟩ (Nat.zero_le _)
         apply iterationSafe_of_stepInv
           (I := fun rem (st : ℕ × ℕ) _ ↦
             st.1 + rem = n - m + 1 - ((n - 2 * m) / m + 1) * m ∧
             st.2 ≤ 2 * ((n - 2 * m) / m + 1) + st.1)
         · intro rem st sc ⟨hi, hcnt⟩
           dsimp only
           have hpos_le : ((n - 2 * m) / m + 1) * m + st.1 + m ≤ n := by omega
           have hmb_lt : m * b < w := by
             have : m * b ≤ 2 * m * b := Nat.mul_le_mul_right b (by omega); omega
           have h2fit : Fits w 2 := by
             by_cases hw2 : 2 ≤ w
             · exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
             · have : 2 * 2 * 1 ≤ 2 * m * b :=
                 Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm2) hb1
               omega
           refine ⟨⟨⟨⟨by omega, by omega⟩, hfitN.of_le (by omega), hfitN.of_le (by omega), h2fit⟩,
             ⟨n, rfl, hw1, hb1, by omega, hmb_lt, hpos_le, hfitB,
               hfitF.of_le (by omega), hfitN⟩⟩, ?_⟩
           unfold scanTailOccStep; dsimp only
           rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg]
           split_ifs
           · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
             omega
           · rw [StateTransitionSpec.clientResult_pure]; omega
         · exact ⟨Nat.zero_add _, by simpa using hcnt_init⟩)

end Papers.arxiv_2409_14559

end
