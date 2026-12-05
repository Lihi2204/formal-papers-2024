module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.DoubleWedgeRedChain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner-Chain Sub-Segment Walk and Linear-Time Stabbing Scan (Section 7.1)

This module walks an inner boundary chain `P_j` (or `Q_j`) of `A(B*)` through the refined
arrangement `A(B* ∪ R*)` in `O(|chain| + |R*|)` time to produce the ordered sequence of `R*`-free
open sub-segments separated by red-line crossings, and implements the single linear-time scan
`scanChainM` that partitions the chain at splitting lines and finds the stabbing-score maximizer
on each piece (`main.tex:901-903`).

## Main definitions

- `ChainSubSeg`, `pickNonVertPair`: `R*`-free open sub-segment along an inner-chain edge and
  non-vertical endpoint pair selector (`p.1 ≠ q.1`).
- `SubSegOK`, `ChainWalkOK`: geometric and crossing-transition invariants along a walked chain.
- `walkChainSubSegsM`: linear-time chain walker using `walkSubChainM`.
- `chainStabScore`, `scanChainM`: unified linear-time stabbing-score scanner handling both `P_j`
  (`flipSign = 1`) and `Q_j` (`flipSign = -1`).

## Main results

- `pickNonVertPair_spec`: guarantees `p.1 ≠ q.1` while preserving all cell and red-line signs.
- `walkChainSubSegsM_spec`: exact time, validity, step transitions, completeness, and crossing
  counts of `walkChainSubSegsM`.
- `scanChainM_spec`: exact time `|R*| + |steps|`, splitting-line partition, adjacent-piece flip
  invariance, and piece-wise stabbing-score optimality.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Open `R*`-Free Sub-Segments and Non-Vertical Pair Picker -/

/-- An `R*`-free open sub-segment `(p0, p1)` of a `.line _` edge along an inner chain of `A(B*)`. -/
structure ChainSubSeg where
  /-- Start endpoint of the sub-segment. -/
  p0 : ℝ × ℝ
  /-- End endpoint of the sub-segment. -/
  p1 : ℝ × ℝ

/-- Default placeholder sub-segment for totalized lookups. -/
def defaultSubSeg : ChainSubSeg := ⟨(0, 0), (1, 0)⟩

/-- Midpoint of a `ChainSubSeg`. -/
@[expose]
noncomputable def ChainSubSeg.mid (s : ChainSubSeg) : ℝ × ℝ :=
  segLerp s.p0 s.p1 (1 / 2)

/-- Geometric validity invariant for an `R*`-free open sub-segment of cell `σf`. -/
@[expose]
def SubSegOK (Bstar Rstar : List (ℝ × ℝ)) (box : BoundingBox)
    (σf : Fin Bstar.length → Bool) (s : ChainSubSeg) : Prop :=
  s.p0.1 ≠ s.p1.1 ∧
  (∀ u : ℝ, (0 : ℝ) < u → u < 1 →
    closedBox box (segLerp s.p0 s.p1 u) ∧ InClosedCell Bstar σf (segLerp s.p0 s.p1 u)) ∧
  (∀ u : ℝ, (0 : ℝ) < u → u < 1 → ∀ r ∈ Rstar,
    (0 : ℝ) < lineSign r (segLerp s.p0 s.p1 u) * lineSign r s.mid)

/-- Every `SubSegOK` sub-segment has midpoint in `closedBox ∩ InClosedCell` avoiding all `R*`. -/
theorem SubSegOK.mid_ok {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {σf : Fin Bstar.length → Bool} {s : ChainSubSeg} (hs : SubSegOK Bstar Rstar box σf s) :
    closedBox box s.mid ∧ InClosedCell Bstar σf s.mid ∧ ∀ r ∈ Rstar, lineSign r s.mid ≠ 0 := by
  have h1 := hs.2.1 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨h1.1, h1.2, fun r hr h0 ↦ ?_⟩
  have h2 := hs.2.2 (1 / 2) (by norm_num) (by norm_num) r hr
  change (0 : ℝ) < lineSign r s.mid * lineSign r s.mid at h2
  rw [h0, mul_zero] at h2
  exact lt_irrefl _ h2

/-- Picks a pair `(p, q)` on the open sub-segments `(sP, sQ)` with `p.1 ≠ q.1`. -/
noncomputable def pickNonVertPair (sP sQ : ChainSubSeg) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let q := sQ.mid
  if decProp (sP.mid.1 ≠ q.1) then (sP.mid, q) else (segLerp sP.p0 sP.p1 (1 / 3), q)

/-- `pickNonVertPair` always yields `p.1 ≠ q.1`, points in `closedBox ∩ InClosedCell`, and the
exact same strict `lineSign` as `(sP.mid, sQ.mid)` on every red line `r ∈ R*`. -/
theorem pickNonVertPair_spec {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {σP σQ : Fin Bstar.length → Bool} {sP sQ : ChainSubSeg}
    (hP : SubSegOK Bstar Rstar box σP sP) (hQ : SubSegOK Bstar Rstar box σQ sQ) :
    let pq := pickNonVertPair sP sQ
    pq.1.1 ≠ pq.2.1 ∧
    closedBox box pq.1 ∧ InClosedCell Bstar σP pq.1 ∧
    closedBox box pq.2 ∧ InClosedCell Bstar σQ pq.2 ∧
    (∀ r ∈ Rstar,
      (0 : ℝ) < lineSign r pq.1 * lineSign r sP.mid ∧
      (lineSign r pq.1 * lineSign r pq.2 < 0 ↔ lineSign r sP.mid * lineSign r sQ.mid < 0)) := by
  dsimp only
  unfold pickNonVertPair
  have hQm := hQ.mid_ok
  have hPm := hP.mid_ok
  by_cases hne : sP.mid.1 ≠ sQ.mid.1
  · have hdt : decProp (sP.mid.1 ≠ sQ.mid.1) = true := (decProp_eq_true _).mpr hne
    simp only [hdt, ↓reduceIte]
    refine ⟨hne, hPm.1, hPm.2.1, hQm.1, hQm.2.1, fun r hr ↦ ⟨?_, trivial⟩⟩
    exact hP.2.2 (1 / 2) (by norm_num) (by norm_num) r hr
  · have hdf : decProp (sP.mid.1 ≠ sQ.mid.1) = false := (decProp_eq_false _).mpr hne
    push Not at hne
    simp only [hdf, Bool.false_eq_true, ↓reduceIte]
    have h13_ne : (segLerp sP.p0 sP.p1 (1 / 3)).1 ≠ sQ.mid.1 := by
      rw [← hne]
      intro heq
      unfold ChainSubSeg.mid at heq; simp only [segLerp_eq_mk] at heq
      apply hP.1
      linarith
    have hboxP := hP.2.1 (1 / 3) (by norm_num) (by norm_num)
    refine ⟨h13_ne, hboxP.1, hboxP.2, hQm.1, hQm.2.1, fun r hr ↦ ?_⟩
    have hsame := hP.2.2 (1 / 3) (by norm_num) (by norm_num) r hr
    refine ⟨hsame, ?_⟩
    have hqnz := hQm.2.2 r hr
    constructor <;> intro h <;>
      (rcases lt_or_gt_of_ne (hPm.2.2 r hr) with hp | hp <;>
       rcases lt_or_gt_of_ne hqnz with hq | hq <;> nlinarith)

/-! ### Section 2: Walking an Inner Chain in `A(B* ∪ R*)` -/

/-- Converts `walkSubChainM`'s crossing list on one coarse edge into `(firstSeg, steps ++ tail)`
in `crossings.length + 1` ticks without list appends. -/
def buildEdgeSubSegsM (m : ℕ) (pEnd : ℝ × ℝ) (tail : List (Option ℕ × ChainSubSeg)) :
    ℝ × ℝ → List (ℕ × ℝ × ℝ) → TimeM ℕ (ChainSubSeg × List (Option ℕ × ChainSubSeg))
  | pCur, [] => do
    tick1
    pure (⟨pCur, pEnd⟩, tail)
  | pCur, (idx, q) :: rest => do
    tick1
    let (nextFirst, nextSteps) ← buildEdgeSubSegsM m pEnd tail q rest
    pure (⟨pCur, q⟩, (some (idx - m), nextFirst) :: nextSteps)

private lemma buildEdgeSubSegsM_spec (m : ℕ) (pEnd : ℝ × ℝ)
    (tail : List (Option ℕ × ChainSubSeg)) (pCur : ℝ × ℝ) (cs : List (ℕ × ℝ × ℝ)) :
    let res := buildEdgeSubSegsM m pEnd tail pCur cs
    res.time = cs.length + 1 ∧
    ∃ (edgeSteps : List (Option ℕ × ChainSubSeg)) (hlen : edgeSteps.length = cs.length),
      res.ret.2 = edgeSteps ++ tail ∧
      edgeSteps.map Prod.fst = cs.map (fun x ↦ some (x.1 - m)) ∧
      (∀ (a b : ℝ × ℝ) (ts : List ℝ) (hts : ts.length = cs.length + 2),
        pCur = segLerp a b (ts[0]'(by omega)) →
        pEnd = segLerp a b (ts[cs.length + 1]'(by omega)) →
        (∀ (k : ℕ) (hk : k < cs.length), cs[k].2 = segLerp a b (ts[k + 1]'(by omega))) →
        let segs := res.ret.1 :: edgeSteps.map Prod.snd
        ∀ (c : ℕ) (hc : c < cs.length + 1),
          segs[c]'(by simp [segs, hlen]; omega) =
            ⟨segLerp a b (ts[c]'(by omega)), segLerp a b (ts[c + 1]'(by omega))⟩) := by
  induction cs generalizing pCur with
  | nil =>
    dsimp only
    simp only [buildEdgeSubSegsM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_nil, zero_add]
    refine ⟨trivial, [], rfl, rfl, rfl, ?_⟩
    intro a b ts hts h0 h1 _ c hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp only [List.map_nil, List.getElem_cons_zero]
    rw [h0, h1]
  | cons x rest ih =>
    rcases x with ⟨idx, q⟩
    dsimp only
    simp only [buildEdgeSubSegsM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_cons]
    obtain ⟨ht, restSteps, hlen, hret2, hfst, hsegs⟩ := ih q
    refine ⟨by omega, (some (idx - m), (buildEdgeSubSegsM m pEnd tail q rest).ret.1) :: restSteps,
      by simp [hlen], by simp [hret2], by simp [hfst], ?_⟩
    intro a b ts hts h0 h1 hcs c hc
    cases c with
    | zero =>
      simp only [List.map_cons, List.getElem_cons_zero]
      have hq := hcs 0 (by simp)
      simp only [List.getElem_cons_zero] at hq
      rw [h0, hq]
    | succ c' =>
      simp only [List.map_cons, List.getElem_cons_succ]
      have hts_tail : ts.tail.length = rest.length + 2 := by rw [List.length_tail]; omega
      have hq0 : q = segLerp a b (ts.tail[0]'(by omega)) := by
        rw [List.getElem_tail]; exact hcs 0 (by simp)
      have hq1 : pEnd = segLerp a b (ts.tail[rest.length + 1]'(by omega)) := by
        rw [List.getElem_tail]; exact h1
      have hcs' : ∀ (k : ℕ) (hk : k < rest.length),
          rest[k].2 = segLerp a b (ts.tail[k + 1]'(by omega)) := fun k hk ↦ by
        rw [List.getElem_tail]
        exact hcs (k + 1) (by simp; omega)
      have hrec := hsegs a b ts.tail hts_tail hq0 hq1 hcs' c' (by omega)
      rw [List.getElem_tail, List.getElem_tail] at hrec
      exact hrec

/-- Walks an entire inner boundary chain `chain` inside `arrBR` in linear time
`2 * ∑_{e ∈ chain} (walkSubChainM ... e).time`, returning `(firstSeg, steps)`. -/
noncomputable def walkChainSubSegsM (arrB arrBR : Arrangement) (m : ℕ) :
    List ℕ → TimeM ℕ (ChainSubSeg × List (Option ℕ × ChainSubSeg))
  | [] => pure (defaultSubSeg, [])
  | [e] => do
    let he := getEdge arrB e
    let cs ← walkSubChainM arrBR m arrBR.edges.size e
    buildEdgeSubSegsM m he.pEnd [] he.pStart cs
  | e :: e2 :: rest => do
    let he := getEdge arrB e
    let cs ← walkSubChainM arrBR m arrBR.edges.size e
    let (f2, s2) ← walkChainSubSegsM arrB arrBR m (e2 :: rest)
    buildEdgeSubSegsM m he.pEnd ((none, f2) :: s2) he.pStart cs

/-- Abstract invariant for a walked chain `(firstSeg, steps)` starting at `pA` along cell `σf`. -/
structure ChainWalkOK (Bstar Rstar : List (ℝ × ℝ)) (box : BoundingBox)
    (σf : Fin Bstar.length → Bool) (pA : ℝ × ℝ)
    (firstSeg : ChainSubSeg) (steps : List (Option ℕ × ChainSubSeg)) : Prop where
  /-- Every sub-segment along the chain satisfies `SubSegOK`. -/
  sub_ok : ∀ s ∈ firstSeg :: steps.map Prod.snd, SubSegOK Bstar Rstar box σf s
  /-- First sub-segment matches the starting vertex `pA` in strict sign wrt all `R*`. -/
  start_sign : ∀ r ∈ Rstar, (0 : ℝ) < lineSign r firstSeg.mid * lineSign r pA
  /-- Crossing a `none` (vertex) step preserves strict signs of all red lines. -/
  step_none : ∀ (t : ℕ) (ht : t < steps.length), steps[t].1 = none →
    let segs := firstSeg :: steps.map Prod.snd
    ∀ k : Fin Rstar.length,
      (0 : ℝ) < lineSign Rstar[k] (segs[t]'(by simp [segs]; omega)).mid *
          lineSign Rstar[k] (segs[t + 1]'(by simp [segs]; omega)).mid
  /-- Crossing a `some rIdx` step flips ONLY `Rstar[rIdx]` and preserves all other red lines. -/
  step_some : ∀ (t : ℕ) (ht : t < steps.length) (rIdx : ℕ), steps[t].1 = some rIdx →
    let segs := firstSeg :: steps.map Prod.snd
    ∃ hlt : rIdx < Rstar.length,
      lineSign Rstar[rIdx] (segs[t]'(by simp [segs]; omega)).mid *
        lineSign Rstar[rIdx] (segs[t + 1]'(by simp [segs]; omega)).mid < (0 : ℝ) ∧
      ∀ k : Fin Rstar.length, k.1 ≠ rIdx →
        (0 : ℝ) < lineSign Rstar[k] (segs[t]'(by simp [segs]; omega)).mid *
            lineSign Rstar[k] (segs[t + 1]'(by simp [segs]; omega)).mid

/-- Helper: affine reparameterization `segLerp (segLerp a b t0) (segLerp a b t1) u =
segLerp a b (t0 + u * (t1 - t0))`. -/
private lemma segLerp_segLerp (a b : ℝ × ℝ) (t0 t1 u : ℝ) :
    segLerp (segLerp a b t0) (segLerp a b t1) u = segLerp a b (t0 + u * (t1 - t0)) := by
  ext <;> simp only [segLerp_eq_mk] <;> ring

/-- Helper: if `lineSign ℓ (segLerp a b t) ≠ 0` for all `t ∈ [0, 1]`, then `lineSign ℓ` has the
exact same strict sign at all `u, v ∈ [0, 1]`. -/
private lemma lineSign_same_of_no_root {ℓ a b : ℝ × ℝ} {u v : ℝ}
    (hu0 : (0 : ℝ) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : ℝ) ≤ v) (hv1 : v ≤ 1)
    (hno : ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ 1 → lineSign ℓ (segLerp a b t) ≠ 0) :
    (0 : ℝ) < lineSign ℓ (segLerp a b u) * lineSign ℓ (segLerp a b v) := by
  have hu_nz := hno u hu0 hu1
  have hv_nz := hno v hv0 hv1
  by_contra hle
  push Not at hle
  have hneg : lineSign ℓ (segLerp a b u) * lineSign ℓ (segLerp a b v) < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero hu_nz hv_nz)
  rw [lineSign_segLerp_eq, lineSign_segLerp_eq] at hneg
  set s0 := lineSign ℓ a
  set d := lineSign ℓ b - lineSign ℓ a
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, mul_zero, add_zero, mul_zero, add_zero] at hneg
    nlinarith [sq_nonneg s0]
  let tStar := -s0 / d
  have hroot : lineSign ℓ (segLerp a b tStar) = 0 := by
    rw [lineSign_segLerp_eq]; dsimp only [tStar, s0, d]
    have hmul : -s0 / d * d = -s0 := div_mul_cancel₀ (-s0) hd_ne
    linarith
  have hfac : (s0 + u * d) * (s0 + v * d) = (d * d) * ((u - tStar) * (v - tStar)) := by
    have hmul : d * (-s0 / d) = -s0 := mul_div_cancel₀ (-s0) hd_ne
    have h1 : d * (u - tStar) = s0 + u * d := by dsimp only [tStar]; rw [mul_sub, hmul]; ring
    have h2 : d * (v - tStar) = s0 + v * d := by dsimp only [tStar]; rw [mul_sub, hmul]; ring
    rw [← h1, ← h2]; ring
  rw [hfac] at hneg
  have hd2 : (0 : ℝ) < d * d := mul_self_pos.mpr hd_ne
  have hpn : (u - tStar) * (v - tStar) < 0 := by nlinarith
  have hne_ut : u - tStar ≠ 0 := fun h ↦ by rw [h, zero_mul] at hpn; exact lt_irrefl _ hpn
  have hin : (0 : ℝ) ≤ tStar ∧ tStar ≤ 1 := by
    rcases lt_or_gt_of_ne hne_ut with h1 | h1
    · have h2 : (0 : ℝ) < v - tStar := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · have h2 : v - tStar < 0 := by nlinarith
      exact ⟨by linarith, by linarith⟩
  exact hno tStar hin.1 hin.2 hroot

/-- Helper: if `ℓ` strictly crosses `a -- b` at `t*` (`lineSign ℓ (segLerp a b t*) = 0`), then
`lineSign ℓ` has the same strict sign on each side of `t*` and opposite signs across `t*`. -/
private lemma lineSign_around_root {ℓ a b : ℝ × ℝ} {tStar : ℝ}
    (hs0 : lineSign ℓ a ≠ 0) (hroot : lineSign ℓ (segLerp a b tStar) = 0) :
    (∀ u v : ℝ, (u < tStar ∧ v < tStar) ∨ (tStar < u ∧ tStar < v) →
      (0 : ℝ) < lineSign ℓ (segLerp a b u) * lineSign ℓ (segLerp a b v)) ∧
    (∀ u v : ℝ, u < tStar → tStar < v →
      lineSign ℓ (segLerp a b u) * lineSign ℓ (segLerp a b v) < (0 : ℝ)) := by
  rw [lineSign_segLerp_eq] at hroot
  set s0 := lineSign ℓ a
  set d := lineSign ℓ b - lineSign ℓ a
  have hd_ne : d ≠ 0 := by
    intro hd0; rw [hd0, mul_zero, add_zero] at hroot; exact hs0 hroot
  have heq : ∀ t : ℝ, lineSign ℓ (segLerp a b t) = (t - tStar) * d := fun t ↦ by
    rw [lineSign_segLerp_eq]; dsimp only [s0, d] at hroot ⊢; linarith
  have hd2 : (0 : ℝ) < d * d := mul_self_pos.mpr hd_ne
  constructor
  · intro u v h
    rw [heq u, heq v]
    have hfac : (u - tStar) * d * ((v - tStar) * d) = (d * d) * ((u - tStar) * (v - tStar)) := by
      ring
    rw [hfac]
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact mul_pos hd2 (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    · exact mul_pos hd2 (mul_pos (by linarith) (by linarith))
  · intro u v hu hv
    rw [heq u, heq v]
    have hfac : (u - tStar) * d * ((v - tStar) * d) = (d * d) * ((u - tStar) * (v - tStar)) := by
      ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg hd2 (mul_neg_of_neg_of_pos (by linarith) (by linarith))

/-- Transitivity of strict same-sign products: `a * b > 0` and `b * c > 0` imply `a * c > 0`. -/
private lemma sign_mul_trans {a b c : ℝ} (h1 : (0 : ℝ) < a * b) (h2 : (0 : ℝ) < b * c) :
    (0 : ℝ) < a * c := by
  have hnz : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne hnz with hb | hb
  · exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  · exact mul_pos (by nlinarith) (by nlinarith)

/-- Helper: a convex combination of two strictly negative (or two strictly positive) reals is
nonzero. -/
private lemma convex_ne_zero {a b t : ℝ} (ht0 : (0 : ℝ) ≤ t) (ht1 : t ≤ 1)
    (hsame : (a < 0 ∧ b < 0) ∨ ((0 : ℝ) < a ∧ (0 : ℝ) < b)) :
    (1 - t) * a + t * b ≠ 0 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · rcases hsame with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
  · rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : (1 - t) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt ha)
      have h2 : t * b < 0 := mul_neg_of_pos_of_neg ht0' hb
      linarith
    · have h1 : (0 : ℝ) ≤ (1 - t) * a := mul_nonneg (by linarith) (le_of_lt ha)
      have h2 : (0 : ℝ) < t * b := mul_pos ht0' hb
      linarith

/-- Helper: exact crossing count per red line on a single walked edge. -/
private lemma edgeSteps_filter_count {Rstar : List (ℝ × ℝ)} {m : ℕ} {a b : ℝ × ℝ}
    {cs : List (ℕ × ℝ × ℝ)} {edgeSteps : List (Option ℕ × ChainSubSeg)}
    (hb_fst : edgeSteps.map Prod.fst = cs.map (fun x ↦ some (x.1 - m)))
    (hw_nd : (cs.map Prod.fst).Nodup)
    (hw_idx : ∀ (k : ℕ) (hk : k < cs.length),
      ∃ j : Fin Rstar.length, cs[k].1 = m + j.1 ∧ lineSign Rstar[j] cs[k].2 = 0)
    (hw_cross : ∀ j : Fin Rstar.length, lineSign Rstar[j] a ≠ 0 ∧ lineSign Rstar[j] b ≠ 0 ∧
      ((∃ q, (m + j.1, q) ∈ cs) ↔
        ((0 : ℝ) < lineSign Rstar[j] a ∧ lineSign Rstar[j] b < 0) ∨
        (lineSign Rstar[j] a < 0 ∧ (0 : ℝ) < lineSign Rstar[j] b)))
    (rIdx : Fin Rstar.length) :
    (edgeSteps.filter (fun st ↦ st.1 == some rIdx.1)).length =
      if decProp (lineSign Rstar[rIdx] a * lineSign Rstar[rIdx] b < 0) then 1 else 0 := by
  have hflt_map : (edgeSteps.filter (fun st ↦ st.1 == some rIdx.1)).length =
      ((edgeSteps.map Prod.fst).filter (fun o ↦ o == some rIdx.1)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hflt_map, hb_fst, List.filter_map, List.length_map]
  have hnd_src : (cs.filter (fun x ↦ (some (x.1 - m) == some rIdx.1))).Nodup :=
    (List.Nodup.of_map Prod.fst hw_nd).filter _
  by_cases hcr : lineSign Rstar[rIdx] a * lineSign Rstar[rIdx] b < 0
  · simp only [(decProp_eq_true _).mpr hcr, ↓reduceIte]
    obtain ⟨q, hq_mem⟩ := (hw_cross rIdx).2.2.mpr (mul_neg_iff.mp hcr)
    have hmem_f : (m + rIdx.1, q) ∈ cs.filter (fun x ↦ (some (x.1 - m) == some rIdx.1)) := by
      rw [List.mem_filter]; exact ⟨hq_mem, by simp⟩
    have huniq : ∀ y ∈ cs.filter (fun x ↦ (some (x.1 - m) == some rIdx.1)),
        y = (m + rIdx.1, q) := by
      intro y hy; rw [List.mem_filter] at hy
      obtain ⟨k1, hk1, hget1⟩ := List.getElem_of_mem hy.1
      obtain ⟨k2, hk2, hget2⟩ := List.getElem_of_mem hq_mem
      obtain ⟨j1, hj1, _⟩ := hw_idx k1 hk1
      have hsub : y.1 - m = rIdx.1 := by simpa using hy.2
      have hsame : (cs.map Prod.fst)[k1]'(by simp [hk1]) =
          (cs.map Prod.fst)[k2]'(by simp [hk2]) := by
        simp only [List.getElem_map, hget1, hget2]; rw [hget1] at hj1; omega
      have hk_eq := (List.Nodup.getElem_inj_iff hw_nd).mp hsame
      subst hk_eq; rw [← hget1, ← hget2]
    have hperm : (cs.filter (fun x ↦ (some (x.1 - m) == some rIdx.1))).Perm [(m + rIdx.1, q)] := by
      rw [List.perm_ext_iff_of_nodup hnd_src (List.nodup_singleton _)]
      intro y; simp only [List.mem_singleton]; exact ⟨huniq y, fun h ↦ h ▸ hmem_f⟩
    exact hperm.length_eq
  · simp only [(decProp_eq_false _).mpr hcr, Bool.false_eq_true, ↓reduceIte]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx hmatch
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj_eq, _⟩ := hw_idx k hk
    have hsub : x.1 - m = rIdx.1 := by simpa using hmatch
    rw [hget] at hj_eq
    have hjeq : j = rIdx := Fin.ext (by omega)
    subst hjeq
    rcases (hw_cross j).2.2.mp ⟨x.2, by rwa [← hj_eq]⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcr (mul_neg_of_pos_of_neg h1 h2)
    · exact hcr (mul_neg_of_neg_of_pos h1 h2)

/-- Helper: single-edge analysis of `walkSubChainM` + `buildEdgeSubSegsM`. -/
private lemma walk_single_edge_spec {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {arrB arrBR : Arrangement} {σB : ℕ → (Fin Bstar.length → Bool)}
    (hinv : ArrInvWith Bstar box arrB σB) (hm : MultiRefines Bstar Rstar arrB arrBR)
    {f e : ℕ} (hf : f < arrB.faces.size) (he_mem : e ∈ arrB.faces[f].edges)
    (he_line : ∃ i : ℕ, (getEdge arrB e).tag = .line i)
    (tail : List (Option ℕ × ChainSubSeg)) :
    let he := getEdge arrB e
    let cs := (walkSubChainM arrBR Bstar.length arrBR.edges.size e).ret
    let res := buildEdgeSubSegsM Bstar.length he.pEnd tail he.pStart cs
    res.time = (walkSubChainM arrBR Bstar.length arrBR.edges.size e).time ∧
    ∃ (edgeSteps : List (Option ℕ × ChainSubSeg)) (hlen : edgeSteps.length = cs.length),
      res.ret.2 = edgeSteps ++ tail ∧
      let segs := res.ret.1 :: edgeSteps.map Prod.snd
      let lastSeg := segs[cs.length]'(by simp [segs, hlen])
      (∀ s ∈ segs, SubSegOK Bstar Rstar box (σB f) s) ∧
      (∀ r ∈ Rstar, (0 : ℝ) < lineSign r res.ret.1.mid * lineSign r he.pStart) ∧
      (∀ r ∈ Rstar, (0 : ℝ) < lineSign r lastSeg.mid * lineSign r he.pEnd) ∧
      (∀ (t : ℕ) (ht : t < edgeSteps.length),
        ∃ rIdx : Fin Rstar.length, edgeSteps[t].1 = some rIdx.1 ∧
          lineSign Rstar[rIdx] (segs[t]'(by simp [segs]; omega)).mid *
            lineSign Rstar[rIdx] (segs[t + 1]'(by simp [segs]; omega)).mid < (0 : ℝ) ∧
          ∀ k : Fin Rstar.length, k.1 ≠ rIdx.1 →
            (0 : ℝ) < lineSign Rstar[k] (segs[t]'(by simp [segs]; omega)).mid *
                lineSign Rstar[k] (segs[t + 1]'(by simp [segs]; omega)).mid) ∧
      (∀ u : ℝ, (0 : ℝ) ≤ u → u ≤ 1 →
        (∀ r ∈ Rstar, lineSign r (segLerp he.pStart he.pEnd u) ≠ 0) →
        ∃ s ∈ segs, ∀ r ∈ Rstar,
          (0 : ℝ) < lineSign r (segLerp he.pStart he.pEnd u) * lineSign r s.mid) ∧
      (∀ rIdx : Fin Rstar.length,
        (edgeSteps.filter (fun st ↦ st.1 == some rIdx.1)).length =
          if decProp (lineSign Rstar[rIdx] he.pStart * lineSign Rstar[rIdx] he.pEnd < 0)
          then 1 else 0) := by
  dsimp only
  have he_lt : e < arrB.edges.size := hinv.face_edges_lt f hf e he_mem
  have he_own : (getEdge arrB e).face = f := hinv.face_edges_owner f hf e he_mem
  have hgeom : EdgeGeom Bstar box (σB f) (getEdge arrB e) := by
    rw [getEdge_eq arrB he_lt] at he_own ⊢; rw [← he_own]; exact hinv.edge_geom e he_lt
  have hxne : (getEdge arrB e).pStart.1 ≠ (getEdge arrB e).pEnd.1 := by
    obtain ⟨i, hi⟩ := he_line
    have hd := (edgeDirOK_of_line hi).mp hgeom.dir
    obtain ⟨hi', _, _, hdir⟩ := hd
    cases hσ : σB f ⟨i, hi'⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hdir
    · exact ne_of_gt hdir
    · exact ne_of_lt hdir
  have hw := walkSubChainM_spec hm he_lt
  dsimp only at hw
  obtain ⟨hw_time, hw_idx, ⟨ts, hts_len, hts_0, hts_last, hts_pw, hts_pt⟩, hw_nd, hw_cross⟩ := hw
  set cs := (walkSubChainM arrBR Bstar.length arrBR.edges.size e).ret
  set a := (getEdge arrB e).pStart
  set b := (getEdge arrB e).pEnd
  obtain ⟨hb_time, edgeSteps, hb_len, hb_ret2, hb_fst, hb_segs⟩ :=
    buildEdgeSubSegsM_spec Bstar.length b tail a cs
  have hts_lt : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i] < ts[j] :=
    fun i j hi hj hij ↦ (List.pairwise_iff_getElem.mp hts_pw) i j hi hj hij
  have hts_bounds : ∀ (c : ℕ) (hc : c < cs.length + 1),
      (0 : ℝ) ≤ ts[c]'(by omega) ∧ ts[c]'(by omega) < ts[c + 1]'(by omega) ∧
      ts[c + 1]'(by omega) ≤ 1 := fun c hc ↦ by
    refine ⟨?_, hts_lt c (c + 1) (by omega) (by omega) (by omega), ?_⟩
    · rcases Nat.eq_zero_or_pos c with rfl | hpos
      · rw [hts_0]
      · rw [← hts_0]; exact le_of_lt (hts_lt 0 c (by omega) (by omega) hpos)
    · rcases eq_or_lt_of_le (show c + 1 ≤ cs.length + 1 by omega) with heq | hlt
      · have h : ts[c + 1]'(by omega) = ts[cs.length + 1]'(by omega) := by congr 1
        rw [h, hts_last]
      · rw [← hts_last]; exact le_of_lt (hts_lt (c + 1) (cs.length + 1) (by omega) (by omega) hlt)
  have hsegs_eq : ∀ (c : ℕ) (hc : c < cs.length + 1),
      ((buildEdgeSubSegsM Bstar.length b tail a cs).ret.1 :: edgeSteps.map Prod.snd)[c]'(by
        simp [hb_len]; omega) =
        ⟨segLerp a b (ts[c]'(by omega)), segLerp a b (ts[c + 1]'(by omega))⟩ :=
    hb_segs a b ts hts_len (by rw [hts_0]; ext <;> simp [segLerp_eq_mk])
      (by rw [hts_last]; ext <;> simp [segLerp_eq_mk]) hts_pt
  have hroot_char : ∀ (idx : ℕ) (hidx : idx < Rstar.length),
      lineSign Rstar[idx] a ≠ 0 ∧ lineSign Rstar[idx] b ≠ 0 ∧
      ((∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ 1 → lineSign Rstar[idx] (segLerp a b t) ≠ 0) ∨
       (∃ k : ℕ, ∃ hk : k < cs.length,
          cs[k].1 = Bstar.length + idx ∧
          lineSign Rstar[idx] (segLerp a b (ts[k + 1]'(by omega))) = 0)) := by
    intro idx hidx
    obtain ⟨hnz0, hnz1, hiff⟩ := hw_cross ⟨idx, hidx⟩
    simp only [Fin.getElem_fin] at hnz0 hnz1 hiff
    refine ⟨hnz0, hnz1, ?_⟩
    by_cases hcr : ((0 : ℝ) < lineSign Rstar[idx] a ∧ lineSign Rstar[idx] b < 0) ∨
        (lineSign Rstar[idx] a < 0 ∧ (0 : ℝ) < lineSign Rstar[idx] b)
    · right
      obtain ⟨q, hq_mem⟩ := hiff.mpr hcr
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hq_mem
      have hk1 : cs[k].1 = Bstar.length + idx := congrArg Prod.fst hget
      obtain ⟨j', hj'_eq, hj'_ls⟩ := hw_idx k hk
      have hjeq : j' = ⟨idx, hidx⟩ :=
        Fin.ext (show j'.1 = idx by dsimp only [cs] at hk1; rw [hk1] at hj'_eq; omega)
      subst hjeq
      rw [hts_pt k hk] at hj'_ls
      exact ⟨k, hk, hk1, hj'_ls⟩
    · left
      intro t ht0 ht1
      rw [lineSign_segLerp_eq]
      have hconv : lineSign Rstar[idx] a + t * (lineSign Rstar[idx] b - lineSign Rstar[idx] a) =
          (1 - t) * lineSign Rstar[idx] a + t * lineSign Rstar[idx] b := by ring
      rw [hconv]
      rcases lt_or_gt_of_ne hnz0 with ha | ha <;> rcases lt_or_gt_of_ne hnz1 with hb | hb
      · exact convex_ne_zero ht0 ht1 (Or.inl ⟨ha, hb⟩)
      · exact absurd (Or.inr ⟨ha, hb⟩) hcr
      · exact absurd (Or.inl ⟨ha, hb⟩) hcr
      · exact convex_ne_zero ht0 ht1 (Or.inr ⟨ha, hb⟩)
  have hsame_cell : ∀ (c : ℕ) (hc : c < cs.length + 1) (u v : ℝ),
      ts[c]'(by omega) < u → u < ts[c + 1]'(by omega) →
      ts[c]'(by omega) < v → v < ts[c + 1]'(by omega) →
      ∀ r ∈ Rstar, (0 : ℝ) < lineSign r (segLerp a b u) * lineSign r (segLerp a b v) := by
    intro c hc u v hu0 hu1 hv0 hv1 r hr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨hnz0, _, hch⟩ := hroot_char idx hidx
    obtain ⟨htc0, _, htc1⟩ := hts_bounds c hc
    rcases hch with hno | ⟨k, hk, _, hroot⟩
    · exact lineSign_same_of_no_root (by linarith) (by linarith) (by linarith) (by linarith) hno
    · have hor : ts[c + 1]'(by omega) ≤ ts[k + 1]'(by omega) ∨
          ts[k + 1]'(by omega) ≤ ts[c]'(by omega) := by
        by_cases hck : c ≤ k
        · left
          rcases eq_or_lt_of_le hck with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hts_lt (c + 1) (k + 1) (by omega) (by omega) (by omega))
        · right
          rcases eq_or_lt_of_le (show k + 1 ≤ c by omega) with heq | hlt
          · have : ts[k + 1]'(by omega) = ts[c]'(by omega) := by congr 1
            exact le_of_eq this
          · exact le_of_lt (hts_lt (k + 1) c (by omega) (by omega) hlt)
      refine (lineSign_around_root hnz0 hroot).1 u v ?_
      rcases hor with hle | hle
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  have hmid_param : ∀ (c : ℕ) (hc : c < cs.length + 1),
      (((buildEdgeSubSegsM Bstar.length b tail a cs).ret.1 :: edgeSteps.map Prod.snd)[c]'(by
        simp [hb_len]; omega)).mid =
      segLerp a b ((ts[c]'(by omega) + ts[c + 1]'(by omega)) / 2) := fun c hc ↦ by
    rw [hsegs_eq c hc, ChainSubSeg.mid, segLerp_segLerp]
    congr 1; ring
  refine ⟨hb_time.trans hw_time.symm, edgeSteps, hb_len, hb_ret2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `SubSegOK` on every sub-segment.
    intro s hs
    obtain ⟨c, hc_len, rfl⟩ := List.getElem_of_mem hs
    have hc : c < cs.length + 1 := by simp [hb_len] at hc_len; omega
    obtain ⟨htc0, htc01, htc1⟩ := hts_bounds c hc
    have hse := hsegs_eq c hc
    refine ⟨?_, ?_, ?_⟩
    · rw [hse]; simp only [segLerp_eq_mk]
      intro heq; apply hxne; nlinarith
    · intro u hu0 hu1
      rw [hse, segLerp_segLerp]
      set t := ts[c]'(by omega) + u * (ts[c + 1]'(by omega) - ts[c]'(by omega))
      have ht_lo : (0 : ℝ) < t := by nlinarith
      have ht_hi : t < 1 := by nlinarith
      have hon : onOpenSeg a b (segLerp a b t) := ⟨t, ht_lo, ht_hi, rfl⟩
      exact ⟨closedBox_of_onOpenSeg hgeom.start_box hgeom.end_box hon,
        inClosedCell_of_onOpenSeg hgeom.start_cell hgeom.end_cell hon⟩
    · intro u hu0 hu1 r hr
      rw [hmid_param c hc, hse, segLerp_segLerp]
      exact hsame_cell c hc _ _ (by nlinarith) (by nlinarith) (by linarith) (by linarith) r hr
  · -- Start sign matches `he.pStart = a`.
    intro r hr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨hnz0, _, hch⟩ := hroot_char idx hidx
    have hm0 := hmid_param 0 (by omega)
    simp only [List.getElem_cons_zero] at hm0
    rw [hm0]
    have htb := hts_bounds 0 (by omega)
    have hmid_lo : (0 : ℝ) < (ts[0]'(by omega) + ts[1]'(by omega)) / 2 := by rw [hts_0]; linarith
    have hmid_hi : (ts[0]'(by omega) + ts[1]'(by omega)) / 2 < ts[1]'(by omega) := by
      rw [hts_0]; linarith
    rw [show lineSign Rstar[idx] a = lineSign Rstar[idx] (segLerp a b 0) by
      congr 1; ext <;> simp [segLerp_eq_mk]]
    rcases hch with hno | ⟨k, hk, _, hroot⟩
    · exact lineSign_same_of_no_root (by linarith) (by linarith) le_rfl (by norm_num) hno
    · have hle : ts[1]'(by omega) ≤ ts[k + 1]'(by omega) := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact le_rfl
        · exact le_of_lt (hts_lt 1 (k + 1) (by omega) (by omega) (by omega))
      exact (lineSign_around_root hnz0 hroot).1 _ 0
        (Or.inl ⟨by linarith, by linarith [htb.2.1, hts_0]⟩)
  · -- End sign matches `he.pEnd = b`.
    intro r hr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨hnz0, _, hch⟩ := hroot_char idx hidx
    rw [hmid_param cs.length (by omega)]
    have htb := hts_bounds cs.length (by omega)
    have hmid_lo : ts[cs.length]'(by omega) <
        (ts[cs.length]'(by omega) + ts[cs.length + 1]'(by omega)) / 2 := by linarith
    have hmid_hi : (ts[cs.length]'(by omega) + ts[cs.length + 1]'(by omega)) / 2 < 1 := by
      rw [hts_last]; linarith
    rw [show lineSign Rstar[idx] b = lineSign Rstar[idx] (segLerp a b 1) by
      congr 1; ext <;> simp [segLerp_eq_mk]]
    rcases hch with hno | ⟨k, hk, _, hroot⟩
    · exact lineSign_same_of_no_root (by linarith) (by linarith) (by norm_num) le_rfl hno
    · have hle : ts[k + 1]'(by omega) ≤ ts[cs.length]'(by omega) := by
        rcases eq_or_lt_of_le (show k + 1 ≤ cs.length by omega) with heq | hlt
        · have : ts[k + 1]'(by omega) = ts[cs.length]'(by omega) := by congr 1
          exact le_of_eq this
        · exact le_of_lt (hts_lt (k + 1) cs.length (by omega) (by omega) hlt)
      exact (lineSign_around_root hnz0 hroot).1 _ 1
        (Or.inr ⟨by linarith, by linarith [htb.2.1, hts_last]⟩)
  · -- Step transitions across interior crossings `t < edgeSteps.length`.
    intro t ht
    have ht_cs : t < cs.length := by omega
    obtain ⟨rIdx, hr_eq, hr_ls⟩ := hw_idx t ht_cs
    have he_fst : edgeSteps[t].1 = some rIdx.1 := by
      have hget : (edgeSteps.map Prod.fst)[t]'(by simp [ht]) =
          (cs.map (fun x ↦ some (x.1 - Bstar.length)))[t]'(by simp [ht_cs]) := by
        simp only [hb_fst]
      simp only [List.getElem_map] at hget
      rw [hget, hr_eq]; congr 1; omega
    refine ⟨rIdx, he_fst, ?_, ?_⟩
    · rw [hmid_param t (by omega), hmid_param (t + 1) (by omega)]
      have hroot : lineSign Rstar[rIdx] (segLerp a b (ts[t + 1]'(by omega))) = 0 := by
        rw [← hts_pt t ht_cs]; exact hr_ls
      have ht1 := (hts_bounds t (by omega)).2.1
      have ht2 := (hts_bounds (t + 1) (by omega)).2.1
      exact (lineSign_around_root (hw_cross rIdx).1 hroot).2 _ _ (by linarith) (by linarith)
    · intro k hkne
      rw [hmid_param t (by omega), hmid_param (t + 1) (by omega)]
      obtain ⟨hnz0, _, hch⟩ := hroot_char k.1 k.2
      have htb1 := hts_bounds t (by omega)
      have htb2 := hts_bounds (t + 1) (by omega)
      rcases hch with hno | ⟨k', hk', hk'_eq, hroot⟩
      · exact lineSign_same_of_no_root (by linarith) (by linarith) (by linarith) (by linarith) hno
      · have hk'_ne : k' ≠ t := fun h ↦ by
          subst h; rw [hk'_eq] at hr_eq; exact hkne (by omega)
        refine (lineSign_around_root hnz0 hroot).1 _ _ ?_
        rcases lt_or_gt_of_ne hk'_ne with hlt | hgt
        · have hle : ts[k' + 1]'(by omega) ≤ ts[t]'(by omega) := by
            rcases eq_or_lt_of_le (show k' + 1 ≤ t by omega) with heq | hlt'
            · have : ts[k' + 1]'(by omega) = ts[t]'(by omega) := by congr 1
              exact le_of_eq this
            · exact le_of_lt (hts_lt (k' + 1) t (by omega) (by omega) hlt')
          exact Or.inr ⟨by linarith, by linarith⟩
        · have hle : ts[t + 2]'(by omega) ≤ ts[k' + 1]'(by omega) := by
            rcases eq_or_lt_of_le (show t + 2 ≤ k' + 1 by omega) with heq | hlt'
            · have : ts[t + 2]'(by omega) = ts[k' + 1]'(by omega) := by congr 1
              exact le_of_eq this
            · exact le_of_lt (hts_lt (t + 2) (k' + 1) (by omega) (by omega) hlt')
          exact Or.inl ⟨by linarith, by linarith⟩
  · -- Completeness: every point `segLerp a b u` (`u ∈ [0, 1]`) avoiding `R*` matches some sub-seg.
    intro u hu0 hu1 hav
    have hex_c : ∃ c, ∃ hc : c < cs.length + 1,
        ts[c]'(by omega) ≤ u ∧ u ≤ ts[c + 1]'(by omega) := by
      have hwalk : ∀ (d k : ℕ) (hk : k + d = cs.length), ts[k]'(by omega) ≤ u →
          ∃ c, ∃ hc : c < cs.length + 1, ts[c]'(by omega) ≤ u ∧ u ≤ ts[c + 1]'(by omega) := by
        intro d
        induction d with
        | zero =>
          intro k hk hle
          have hkeq : k = cs.length := by omega
          subst hkeq
          exact ⟨cs.length, by omega, hle, by rw [hts_last]; exact hu1⟩
        | succ d ih =>
          intro k hk hle
          by_cases hle' : u ≤ ts[k + 1]'(by omega)
          · exact ⟨k, by omega, hle, hle'⟩
          · push Not at hle'
            exact ih (k + 1) (by omega) (le_of_lt hle')
      exact hwalk cs.length 0 (by omega) (by rw [hts_0]; exact hu0)
    obtain ⟨c, hc, hlo, hhi⟩ := hex_c
    have hmem_c : ((buildEdgeSubSegsM Bstar.length b tail a cs).ret.1 ::
        edgeSteps.map Prod.snd)[c]'(by simp [hb_len]; omega) ∈
        (buildEdgeSubSegsM Bstar.length b tail a cs).ret.1 :: edgeSteps.map Prod.snd :=
      List.getElem_mem _
    refine ⟨_, hmem_c, fun r hr ↦ ?_⟩
    rw [hmid_param c hc]
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨hnz0, _, hch⟩ := hroot_char idx hidx
    have htb := hts_bounds c hc
    have hm_lo : ts[c]'(by omega) < (ts[c]'(by omega) + ts[c + 1]'(by omega)) / 2 := by linarith
    have hm_hi : (ts[c]'(by omega) + ts[c + 1]'(by omega)) / 2 < ts[c + 1]'(by omega) := by linarith
    rcases hch with hno | ⟨k, hk, _, hroot⟩
    · exact lineSign_same_of_no_root hu0 hu1 (by linarith) (by linarith) hno
    · have hu_ne : u ≠ ts[k + 1]'(by omega) := fun h ↦ by
        have hnz := hav Rstar[idx] (List.getElem_mem hidx)
        rw [h] at hnz; exact hnz hroot
      have hor : ts[c + 1]'(by omega) ≤ ts[k + 1]'(by omega) ∨
          ts[k + 1]'(by omega) ≤ ts[c]'(by omega) := by
        by_cases hck : c ≤ k
        · left
          rcases eq_or_lt_of_le hck with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hts_lt (c + 1) (k + 1) (by omega) (by omega) (by omega))
        · right
          rcases eq_or_lt_of_le (show k + 1 ≤ c by omega) with heq | hlt
          · have : ts[k + 1]'(by omega) = ts[c]'(by omega) := by congr 1
            exact le_of_eq this
          · exact le_of_lt (hts_lt (k + 1) c (by omega) (by omega) hlt)
      refine (lineSign_around_root hnz0 hroot).1 u _ ?_
      rcases hor with hle | hle
      · exact Or.inl ⟨lt_of_le_of_ne (le_trans hhi hle) hu_ne, by linarith⟩
      · exact Or.inr ⟨lt_of_le_of_ne (le_trans hle hlo) hu_ne.symm, by linarith⟩
  · -- Crossing count match on this edge.
    exact edgeSteps_filter_count hb_fst hw_nd hw_idx hw_cross

/-- **Full Chain Walk Specification (`walkChainSubSegsM`)**: given any inner chain `chain` of
face `f` in `arrB`, `walkChainSubSegsM` runs in `2 * ∑ walkSubChainM.time` ticks and produces
`(firstSeg, steps)` satisfying `ChainWalkOK`, full point completeness, and exact crossing counts. -/
theorem walkChainSubSegsM_spec {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {arrB arrBR : Arrangement} {σB : ℕ → (Fin Bstar.length → Bool)}
    (hinv : ArrInvWith Bstar box arrB σB) (hm : MultiRefines Bstar Rstar arrB arrBR)
    {f : ℕ} (hf : f < arrB.faces.size) {pA pB : ℝ × ℝ} {walls chain : List ℕ}
    (hc : InnerChainOK arrB f pA pB walls chain) :
    let res := walkChainSubSegsM arrB arrBR Bstar.length chain
    res.time = 2 *
      (chain.map (fun e ↦ (walkSubChainM arrBR Bstar.length arrBR.edges.size e).time)).sum ∧
    res.ret.2.length + 1 =
      (chain.map (fun e ↦ (walkSubChainM arrBR Bstar.length arrBR.edges.size e).time)).sum ∧
    ChainWalkOK Bstar Rstar box (σB f) pA res.ret.1 res.ret.2 ∧
    (∀ e ∈ chain, ∀ u : ℝ, (0 : ℝ) ≤ u → u ≤ 1 →
      (∀ r ∈ Rstar, lineSign r (segLerp (getEdge arrB e).pStart (getEdge arrB e).pEnd u) ≠ 0) →
      ∃ s ∈ res.ret.1 :: res.ret.2.map Prod.snd,
        ∀ r ∈ Rstar,
          (0 : ℝ) < lineSign r (segLerp (getEdge arrB e).pStart (getEdge arrB e).pEnd u) *
            lineSign r s.mid) ∧
    (∀ rIdx : Fin Rstar.length,
      (res.ret.2.filter (fun st ↦ st.1 == some rIdx.1)).length =
        (chain.filter (fun e ↦
          decProp (lineSign Rstar[rIdx] (getEdge arrB e).pStart *
            lineSign Rstar[rIdx] (getEdge arrB e).pEnd < 0))).length) := by
  dsimp only
  have hgen : ∀ (cs : List ℕ) (hne : cs ≠ []),
      (∀ e ∈ cs, e ∈ arrB.faces[f].edges) →
      (∀ e ∈ cs, ∃ i : ℕ, (getEdge arrB e).tag = .line i) →
      (∀ (k : ℕ) (hk : k + 1 < cs.length),
        (getEdge arrB cs[k]).pEnd = (getEdge arrB cs[k + 1]).pStart) →
      let res := walkChainSubSegsM arrB arrBR Bstar.length cs
      res.time = 2 *
        (cs.map (fun e ↦ (walkSubChainM arrBR Bstar.length arrBR.edges.size e).time)).sum ∧
      res.ret.2.length + 1 =
        (cs.map (fun e ↦ (walkSubChainM arrBR Bstar.length arrBR.edges.size e).time)).sum ∧
      ChainWalkOK Bstar Rstar box (σB f)
        (getEdge arrB (cs[0]'(List.length_pos_of_ne_nil hne))).pStart res.ret.1 res.ret.2 ∧
      (∀ e ∈ cs, ∀ u : ℝ, (0 : ℝ) ≤ u → u ≤ 1 →
        (∀ r ∈ Rstar, lineSign r (segLerp (getEdge arrB e).pStart (getEdge arrB e).pEnd u) ≠ 0) →
        ∃ s ∈ res.ret.1 :: res.ret.2.map Prod.snd,
          ∀ r ∈ Rstar, (0 : ℝ) <
            lineSign r (segLerp (getEdge arrB e).pStart (getEdge arrB e).pEnd u) *
            lineSign r s.mid) ∧
      (∀ rIdx : Fin Rstar.length,
        (res.ret.2.filter (fun st ↦ st.1 == some rIdx.1)).length =
          (cs.filter (fun e ↦
            decProp (lineSign Rstar[rIdx] (getEdge arrB e).pStart *
              lineSign Rstar[rIdx] (getEdge arrB e).pEnd < 0))).length) := by
    intro cs
    induction cs with
    | nil => intro hne; exact absurd rfl hne
    | cons e rest ih =>
      intro _ hsub hline hconn
      cases rest with
      | nil =>
        dsimp only
        unfold walkChainSubSegsM
        simp only [TimeM.ret_bind, TimeM.time_bind, List.map_singleton, List.sum_singleton]
        have hs := walk_single_edge_spec hinv hm hf (hsub e (by simp)) (hline e (by simp)) []
        dsimp only at hs
        obtain ⟨hbt, edgeSteps, hlen, hret2, hok, hst, _, hstep, hcomp, hcnt⟩ := hs
        have hwt := (walkSubChainM_spec hm (hinv.face_edges_lt f hf e (hsub e (by simp)))).1
        simp only [List.append_nil] at hret2
        rw [hret2]
        refine ⟨by omega, by omega, ⟨hok, hst, fun t ht hnone ↦ ?_, fun t ht rIdx hsome ↦ ?_⟩,
          fun e' he' u hu0 hu1 hav ↦ ?_, fun rIdx ↦ ?_⟩
        · obtain ⟨rIdx, hsome, _, _⟩ := hstep t ht
          rw [hsome] at hnone; cases hnone
        · obtain ⟨rIdx', hsome', hflip, hpres⟩ := hstep t ht
          rw [hsome'] at hsome; injection hsome with hr; subst hr
          exact ⟨rIdx'.2, hflip, hpres⟩
        · rcases List.mem_singleton.mp he' with rfl
          exact hcomp u hu0 hu1 hav
        · rw [hcnt rIdx, List.filter_cons, List.filter_nil]
          split_ifs <;> rfl
      | cons e2 tail =>
        dsimp only
        unfold walkChainSubSegsM
        simp only [TimeM.ret_bind, TimeM.time_bind]
        have hrec := ih (by simp) (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hline x (List.mem_cons_of_mem _ hx))
          (fun k hk ↦ by
            have hc1 := hconn (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
            simpa only [List.getElem_cons_succ] using hc1)
        dsimp only at hrec
        obtain ⟨hrec_t, hrec_l, hrec_ok, hrec_comp, hrec_cnt⟩ := hrec
        set w2 := (walkChainSubSegsM arrB arrBR Bstar.length (e2 :: tail)).ret
        have hs := walk_single_edge_spec hinv hm hf (hsub e (by simp)) (hline e (by simp))
          ((none, w2.1) :: w2.2)
        dsimp only at hs
        obtain ⟨hbt, edgeSteps, hlen, hret2, hok, hst, hend, hstep, hcomp, hcnt⟩ := hs
        have hwt := (walkSubChainM_spec hm (hinv.face_edges_lt f hf e (hsub e (by simp)))).1
        have hmeet : (getEdge arrB e).pEnd = (getEdge arrB e2).pStart := by
          simpa using hconn 0 (by simp)
        set f1 := (buildEdgeSubSegsM Bstar.length (getEdge arrB e).pEnd
          ((none, w2.1) :: w2.2) (getEdge arrB e).pStart
          (walkSubChainM arrBR Bstar.length arrBR.edges.size e).ret).ret.1
        set segs1 := f1 :: edgeSteps.map Prod.snd
        set segs2 := w2.1 :: w2.2.map Prod.snd
        have hsegs_app : f1 :: (edgeSteps ++ (none, w2.1) :: w2.2).map Prod.snd =
            segs1 ++ segs2 := by
          simp [segs1, segs2, List.map_append, List.cons_append]
        have hsegs1_len : segs1.length = edgeSteps.length + 1 := by simp [segs1]
        have hsegs2_len : segs2.length = w2.2.length + 1 := by simp [segs2]
        rw [hret2]
        refine ⟨by rw [hbt, hrec_t]; simp only [List.map_cons, List.sum_cons]; omega,
          (by
            simp only [List.length_append, List.length_cons, List.map_cons,
              List.sum_cons] at hrec_l ⊢
            rw [hlen]; omega),
          ⟨?_, hst, ?_, ?_⟩, ?_, ?_⟩
        · intro s hs_mem
          rw [hsegs_app, List.mem_append] at hs_mem
          rcases hs_mem with h1 | h2
          · exact hok s h1
          · exact hrec_ok.sub_ok s h2
        · -- `step_none`
          intro t ht hnone
          dsimp only
          intro k
          simp only [hsegs_app]
          by_cases h1 : t < edgeSteps.length
          · rw [List.getElem_append_left h1] at hnone
            obtain ⟨rIdx, hsome, _, _⟩ := hstep t h1
            rw [hsome] at hnone; cases hnone
          · by_cases h2 : t = edgeSteps.length
            · subst h2
              have hget1 : (segs1 ++ segs2)[edgeSteps.length]'(by
                  simp [hsegs1_len, hsegs2_len]; omega) =
                  segs1[edgeSteps.length]'(by simp [hsegs1_len]) :=
                List.getElem_append_left (by simp [hsegs1_len])
              have hget2 : (segs1 ++ segs2)[edgeSteps.length + 1]'(by
                  simp [hsegs1_len, hsegs2_len]) = w2.1 := by
                rw [List.getElem_append_right (by simp [hsegs1_len])]
                have hsub0 : edgeSteps.length + 1 - segs1.length = 0 := by omega
                simp [segs2, hsub0]
              rw [hget1, hget2]
              have he1 := hend Rstar[k] (List.getElem_mem k.2)
              have he2 := hrec_ok.start_sign Rstar[k] (List.getElem_mem k.2)
              simp only [List.getElem_cons_zero] at he2; rw [hmeet] at he1
              have hlast_eq : segs1[edgeSteps.length]'(by simp [hsegs1_len]) =
                  segs1[(walkSubChainM arrBR Bstar.length arrBR.edges.size e).ret.length]'(by
                    simp [segs1, hlen]) := by simp [hlen]
              rw [hlast_eq]
              exact sign_mul_trans he1 (by rw [mul_comm]; exact he2)
            · have ht' : t - (edgeSteps.length + 1) < w2.2.length := by
                simp only [List.length_append, List.length_cons] at ht; omega
              rw [List.getElem_append_right (by omega)] at hnone
              have hsub1 : t - edgeSteps.length = (t - (edgeSteps.length + 1)) + 1 := by omega
              simp only [hsub1, List.getElem_cons_succ] at hnone
              have hget1 : (segs1 ++ segs2)[t]'(by simp [hsegs1_len, hsegs2_len]; omega) =
                  segs2[t - (edgeSteps.length + 1)]'(by simp [hsegs2_len]; omega) := by
                rw [List.getElem_append_right (by omega)]
                have : t - segs1.length = t - (edgeSteps.length + 1) := by omega
                simp [this]
              have hget2 : (segs1 ++ segs2)[t + 1]'(by simp [hsegs1_len, hsegs2_len]; omega) =
                  segs2[t - (edgeSteps.length + 1) + 1]'(by simp [hsegs2_len]; omega) := by
                rw [List.getElem_append_right (by omega)]
                have : t + 1 - segs1.length = t - (edgeSteps.length + 1) + 1 := by omega
                simp [this]
              rw [hget1, hget2]
              exact hrec_ok.step_none (t - (edgeSteps.length + 1)) ht' hnone k
        · -- `step_some`
          intro t ht rIdx hsome
          dsimp only
          simp only [hsegs_app]
          by_cases h1 : t < edgeSteps.length
          · rw [List.getElem_append_left h1] at hsome
            obtain ⟨rIdx', hsome', hflip, hpres⟩ := hstep t h1
            rw [hsome'] at hsome; injection hsome with hr; subst hr
            have hget1 : (segs1 ++ segs2)[t]'(by simp [hsegs1_len, hsegs2_len]; omega) =
                segs1[t]'(by simp [hsegs1_len]; omega) :=
              List.getElem_append_left (by simp [hsegs1_len]; omega)
            have hget2 : (segs1 ++ segs2)[t + 1]'(by simp [hsegs1_len, hsegs2_len]; omega) =
                segs1[t + 1]'(by simp [hsegs1_len]; omega) :=
              List.getElem_append_left (by simp [hsegs1_len]; omega)
            rw [hget1, hget2]
            exact ⟨rIdx'.2, hflip, hpres⟩
          · by_cases h2 : t = edgeSteps.length
            · subst h2
              rw [List.getElem_append_right le_rfl] at hsome
              simp at hsome
            · have ht' : t - (edgeSteps.length + 1) < w2.2.length := by
                simp only [List.length_append, List.length_cons] at ht; omega
              rw [List.getElem_append_right (by omega)] at hsome
              have hsub1 : t - edgeSteps.length = (t - (edgeSteps.length + 1)) + 1 := by omega
              simp only [hsub1, List.getElem_cons_succ] at hsome
              have hget1 : (segs1 ++ segs2)[t]'(by simp [hsegs1_len, hsegs2_len]; omega) =
                  segs2[t - (edgeSteps.length + 1)]'(by simp [hsegs2_len]; omega) := by
                rw [List.getElem_append_right (by omega)]
                have : t - segs1.length = t - (edgeSteps.length + 1) := by omega
                simp [this]
              have hget2 : (segs1 ++ segs2)[t + 1]'(by simp [hsegs1_len, hsegs2_len]; omega) =
                  segs2[t - (edgeSteps.length + 1) + 1]'(by simp [hsegs2_len]; omega) := by
                rw [List.getElem_append_right (by omega)]
                have : t + 1 - segs1.length = t - (edgeSteps.length + 1) + 1 := by omega
                simp [this]
              rw [hget1, hget2]
              exact hrec_ok.step_some (t - (edgeSteps.length + 1)) ht' rIdx hsome
        · -- Completeness
          intro e' he' u hu0 hu1 hav
          rw [hsegs_app]
          rcases List.mem_cons.mp he' with rfl | hrest
          · obtain ⟨s, hs_m, hs_s⟩ := hcomp u hu0 hu1 hav
            exact ⟨s, List.mem_append_left _ hs_m, hs_s⟩
          · obtain ⟨s, hs_m, hs_s⟩ := hrec_comp e' hrest u hu0 hu1 hav
            exact ⟨s, List.mem_append_right _ hs_m, hs_s⟩
        · -- Crossing count
          intro rIdx
          rw [List.filter_append, List.length_append, List.filter_cons]
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hcnt rIdx, hrec_cnt rIdx,
            List.filter_cons]
          split_ifs <;> simp <;> omega
  have hres := hgen chain hc.ne_nil
    (fun e he ↦ by have := hc.sub_face e he; simpa [Array.getD, hf] using this)
    hc.is_line hc.connected
  rw [hc.start_eq] at hres
  exact hres

/-! ### Section 3: Unified Linear-Time Stabbing-Score Scanner (`scanChainM`) -/

/-- Exact stabbing score of a point `p` wrt antipodal pair `j < B*.length` and orientation
`flipSign` (`+1` for `xCount` on `P_j`, `-1` for `yCount` on `Q_j`). -/
@[expose]
noncomputable def chainStabScore (Bstar Rstar : List (ℝ × ℝ)) (j : ℕ) (flipSign : ℝ)
    (p : ℝ × ℝ) : ℕ :=
  ((List.range Rstar.length).filter (fun k ↦
    let r := Rstar.getD k (0, 0)
    !isSplitLine Bstar j r && decProp (flipSign * stabOrient Bstar j r * lineSign r p < 0))).length

/-- Equivalence between `chainStabScore` and the list-filter form in `stab_identity`. -/
theorem chainStabScore_eq_filter_length (Bstar Rstar : List (ℝ × ℝ)) (j : ℕ) (flipSign : ℝ)
    (p : ℝ × ℝ) :
    chainStabScore Bstar Rstar j flipSign p =
      ((Rstar.filter (fun r ↦ !isSplitLine Bstar j r)).filter (fun r ↦
        decProp (flipSign * stabOrient Bstar j r * lineSign r p < 0))).length := by
  unfold chainStabScore
  have hR_eq : Rstar = (List.range Rstar.length).map (fun k ↦ Rstar.getD k (0, 0)) := by
    apply List.ext_getElem
    · simp
    · intro k hk _; simp only [List.getElem_map, List.getElem_range]
      exact (list_getD_eq Rstar k (0, 0) hk).symm
  conv_rhs => rw [hR_eq, List.filter_map, List.filter_map, List.length_map]
  simp [List.filter_filter, Bool.and_comm]

/-- Computes the initial stabbing score at `p` in `|Rstar|` ticks. -/
noncomputable def countInitScoreM (Bstar : List (ℝ × ℝ)) (j : ℕ) (flipSign : ℝ) (p : ℝ × ℝ) :
    List (ℝ × ℝ) → ℕ → TimeM ℕ ℕ
  | [], acc => pure acc
  | r :: rest, acc => do
    tick1
    let acc' :=
      if !isSplitLine Bstar j r && decProp (flipSign * stabOrient Bstar j r * lineSign r p < 0)
      then acc + 1 else acc
    countInitScoreM Bstar j flipSign p rest acc'

private lemma countInitScoreM_spec (Bstar : List (ℝ × ℝ)) (j : ℕ) (flipSign : ℝ) (p : ℝ × ℝ)
    (rs : List (ℝ × ℝ)) (acc : ℕ) :
    let res := countInitScoreM Bstar j flipSign p rs acc
    res.ret = acc + chainStabScore Bstar rs j flipSign p ∧ res.time = rs.length := by
  induction rs generalizing acc with
  | nil => simp [countInitScoreM, chainStabScore]
  | cons r rest ih =>
    simp only [countInitScoreM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      List.length_cons]
    set acc' :=
      if !isSplitLine Bstar j r && decProp (flipSign * stabOrient Bstar j r * lineSign r p < 0)
      then acc + 1 else acc
    have hih := ih acc'
    rw [chainStabScore_eq_filter_length] at hih ⊢
    refine ⟨?_, by omega⟩
    rw [hih.1]
    dsimp only [acc']
    simp only [List.filter_cons]
    cases hs : isSplitLine Bstar j r <;>
      cases hp : decProp (flipSign * stabOrient Bstar j r * lineSign r p < 0) <;>
      simp [hp, Nat.add_assoc, Nat.add_comm]

/-- Linear-time structural scan along `steps`, tracking the exact stabbing score and splitting
into `s + 1` pieces with per-piece stabbing-score maximizers. -/
noncomputable def scanStepsM (Bstar : List (ℝ × ℝ)) (Rarr : Array (ℝ × ℝ)) (j : ℕ)
    (flipSign : ℝ) :
    ℕ → ChainSubSeg → ℕ → List (Option ℕ × ChainSubSeg) →
    TimeM ℕ (List (ChainSubSeg × ℕ) × List ℕ)
  | _, bestSeg, bestCount, [] => pure ([(bestSeg, bestCount)], [])
  | curCount, bestSeg, bestCount, (none, nextSeg) :: rest => do
    tick1
    let (bestSeg', bestCount') :=
      if bestCount < curCount then (nextSeg, curCount) else (bestSeg, bestCount)
    scanStepsM Bstar Rarr j flipSign curCount bestSeg' bestCount' rest
  | curCount, bestSeg, bestCount, (some rIdx, nextSeg) :: rest => do
    tick1
    let r := Rarr.getD rIdx (0, 0)
    if isSplitLine Bstar j r then
      let (pcs, sps) ← scanStepsM Bstar Rarr j flipSign curCount nextSeg curCount rest
      pure ((bestSeg, bestCount) :: pcs, rIdx :: sps)
    else
      let curCount' :=
        if decProp (flipSign * stabOrient Bstar j r * lineSign r nextSeg.mid < 0) then
          curCount + 1
        else
          curCount - 1
      let (bestSeg', bestCount') :=
        if bestCount < curCount' then (nextSeg, curCount') else (bestSeg, bestCount)
      scanStepsM Bstar Rarr j flipSign curCount' bestSeg' bestCount' rest

/-- Unified linear-time scanner for an inner chain `(firstSeg, steps)`: runs in
`|Rstar| + |steps|` ticks. -/
noncomputable def scanChainM (Bstar Rstar : List (ℝ × ℝ)) (Rarr : Array (ℝ × ℝ)) (j : ℕ)
    (flipSign : ℝ) (firstSeg : ChainSubSeg) (steps : List (Option ℕ × ChainSubSeg)) :
    TimeM ℕ (List (ChainSubSeg × ℕ) × List ℕ) := do
  let init ← countInitScoreM Bstar j flipSign firstSeg.mid Rstar 0
  scanStepsM Bstar Rarr j flipSign init firstSeg init steps

/-- Helper: same strict sign preserves the per-line stabbing-score predicate. -/
private lemma stabPred_congr {Bstar : List (ℝ × ℝ)} {j : ℕ} {flipSign : ℝ} {r p q : ℝ × ℝ}
    (hsame : (0 : ℝ) < lineSign r p * lineSign r q) :
    decProp (flipSign * stabOrient Bstar j r * lineSign r p < 0) =
      decProp (flipSign * stabOrient Bstar j r * lineSign r q < 0) := by
  have hp_nz : lineSign r p ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsame; exact lt_irrefl _ hsame
  have hiff : flipSign * stabOrient Bstar j r * lineSign r p < 0 ↔
      flipSign * stabOrient Bstar j r * lineSign r q < 0 := by
    rcases lt_or_gt_of_ne hp_nz with hp | hp
    · have hq : lineSign r q < 0 := by nlinarith
      constructor <;> intro h <;> nlinarith
    · have hq : (0 : ℝ) < lineSign r q := by nlinarith
      constructor <;> intro h <;> nlinarith
  by_cases h1 : flipSign * stabOrient Bstar j r * lineSign r p < 0
  · rw [(decProp_eq_true _).mpr h1, (decProp_eq_true _).mpr (hiff.mp h1)]
  · rw [(decProp_eq_false _).mpr h1, (decProp_eq_false _).mpr (fun h ↦ h1 (hiff.mpr h))]

/-- Helper: `chainStabScore` is invariant when all stabbing lines keep strict signs. -/
private lemma chainStabScore_congr {Bstar Rstar : List (ℝ × ℝ)} {j : ℕ} {flipSign : ℝ}
    {p q : ℝ × ℝ}
    (hsame : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = false →
      (0 : ℝ) < lineSign Rstar[k] p * lineSign Rstar[k] q) :
    chainStabScore Bstar Rstar j flipSign p = chainStabScore Bstar Rstar j flipSign q := by
  unfold chainStabScore; congr 1
  apply List.filter_congr; intro k hk
  have hk_lt : k < Rstar.length := List.mem_range.mp hk
  dsimp only; rw [list_getD_eq Rstar k (0, 0) hk_lt]
  cases hs : isSplitLine Bstar j Rstar[k] with
  | true => simp
  | false =>
    simp only [Bool.not_false, Bool.true_and]
    exact stabPred_congr (by simpa only [Fin.getElem_fin] using hsame ⟨k, hk_lt⟩ hs)

/-- Helper: flipping a single stabbing line `rIdx` updates `chainStabScore` by `±1`. -/
private lemma chainStabScore_flip_one {Bstar Rstar : List (ℝ × ℝ)} {j : ℕ} {flipSign : ℝ}
    (hflip_nz : flipSign = 1 ∨ flipSign = -1)
    {rIdx : ℕ} (hr_lt : rIdx < Rstar.length) (hstab : isSplitLine Bstar j Rstar[rIdx] = false)
    {p q : ℝ × ℝ}
    (hflip : lineSign Rstar[rIdx] p * lineSign Rstar[rIdx] q < 0)
    (hpres : ∀ k : Fin Rstar.length, k.1 ≠ rIdx →
      (0 : ℝ) < lineSign Rstar[k] p * lineSign Rstar[k] q) :
    chainStabScore Bstar Rstar j flipSign q =
      if decProp (flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] q < 0) then
        chainStabScore Bstar Rstar j flipSign p + 1
      else
        chainStabScore Bstar Rstar j flipSign p - 1 := by
  let pred : (ℝ × ℝ) → ℕ → Bool := fun pt k ↦
    let r := Rstar.getD k (0, 0)
    !isSplitLine Bstar j r && decProp (flipSign * stabOrient Bstar j r * lineSign r pt < 0)
  have hsplit : List.range Rstar.length =
      List.range rIdx ++ rIdx :: (List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk _; simp only [List.getElem_range]
      by_cases h1 : k < rIdx
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h2 : k = rIdx
        · simp [h2]
        · have hsub : k - (List.range rIdx).length = (k - rIdx - 1) + 1 := by simp; omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
  have hcongr_ne : ∀ (k : ℕ), k < Rstar.length → k ≠ rIdx → pred p k = pred q k := by
    intro k hk hne; dsimp only [pred]; rw [list_getD_eq Rstar k (0, 0) hk]
    cases hs : isSplitLine Bstar j Rstar[k] with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.true_and]
      exact stabPred_congr (by simpa only [Fin.getElem_fin] using hpres ⟨k, hk⟩ hne)
  have h1_eq : ((List.range rIdx).filter (pred p)).length =
      ((List.range rIdx).filter (pred q)).length := by
    congr 1; apply List.filter_congr; intro k hk
    have := List.mem_range.mp hk; exact hcongr_ne k (by omega) (by omega)
  have h2_eq : (((List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1))).filter
        (pred p)).length =
      (((List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1))).filter (pred q)).length := by
    congr 1; apply List.filter_congr; intro k hk
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
    have := List.mem_range.mp hm; exact hcongr_ne _ (by omega) (by omega)
  have hor_nz : flipSign * stabOrient Bstar j Rstar[rIdx] = 1 ∨
      flipSign * stabOrient Bstar j Rstar[rIdx] = -1 := by
    have hs1 : stabOrient Bstar j Rstar[rIdx] = 1 ∨ stabOrient Bstar j Rstar[rIdx] = -1 := by
      by_cases hj0 : j = 0
      · subst hj0; rw [stabOrient_zero]; exact Or.inl rfl
      · rw [stabOrient_of_ne_zero Bstar hj0]; split_ifs <;> simp
    rcases hflip_nz with h1 | h1 <;> rcases hs1 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hprod_flip :
      (flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] p) *
      (flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] q) < 0 := by
    rcases hor_nz with h | h <;> rw [h]
    · simpa using hflip
    · have : (-1 * lineSign Rstar[rIdx] p) * (-1 * lineSign Rstar[rIdx] q) =
          lineSign Rstar[rIdx] p * lineSign Rstar[rIdx] q := by ring
      linarith
  have hscore_p : chainStabScore Bstar Rstar j flipSign p =
      ((List.range rIdx).filter (pred p)).length + (if pred p rIdx then 1 else 0) +
      (((List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1))).filter (pred p)).length := by
    change ((List.range Rstar.length).filter (pred p)).length = _
    rw [hsplit, List.filter_append, List.length_append, List.filter_cons]
    cases hp : pred p rIdx with
    | false => simp
    | true => simp; omega
  have hscore_q : chainStabScore Bstar Rstar j flipSign q =
      ((List.range rIdx).filter (pred q)).length + (if pred q rIdx then 1 else 0) +
      (((List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1))).filter (pred q)).length := by
    change ((List.range Rstar.length).filter (pred q)).length = _
    rw [hsplit, List.filter_append, List.length_append, List.filter_cons]
    cases hq : pred q rIdx with
    | false => simp
    | true => simp; omega
  rw [hscore_p, hscore_q, h1_eq, h2_eq]
  have hp_r : pred p rIdx =
      decProp (flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] p < 0) := by
    dsimp only [pred]; rw [list_getD_eq Rstar rIdx (0, 0) hr_lt, hstab]; simp
  have hq_r : pred q rIdx =
      decProp (flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] q < 0) := by
    dsimp only [pred]; rw [list_getD_eq Rstar rIdx (0, 0) hr_lt, hstab]; simp
  rw [hp_r, hq_r]
  by_cases hq_lt : flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] q < 0
  · have hp_ge : ¬ flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] p < 0 := by
      nlinarith
    simp only [(decProp_eq_true _).mpr hq_lt, (decProp_eq_false _).mpr hp_ge, Bool.false_eq_true,
      ↓reduceIte]
    omega
  · have hp_lt : flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] p < 0 := by
      have hq_nz : flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] q ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hprod_flip; exact lt_irrefl _ hprod_flip
      have hq_pos : (0 : ℝ) < flipSign * stabOrient Bstar j Rstar[rIdx] * lineSign Rstar[rIdx] q :=
        lt_of_le_of_ne (not_lt.mp hq_lt) hq_nz.symm
      nlinarith
    simp only [(decProp_eq_false _).mpr hq_lt, (decProp_eq_true _).mpr hp_lt, Bool.false_eq_true,
      ↓reduceIte]
    omega

/-- Helper: inductive step invariant for `scanStepsM`. -/
private lemma scanStepsM_spec {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {σf : Fin Bstar.length → Bool} {j : ℕ} {flipSign : ℝ}
    (hflip_nz : flipSign = 1 ∨ flipSign = -1)
    (sts : List (Option ℕ × ChainSubSeg)) (curSeg bestSeg : ChainSubSeg) (curCount bestCount : ℕ)
    (hwc : ChainWalkOK Bstar Rstar box σf curSeg.mid curSeg sts)
    (hbest : SubSegOK Bstar Rstar box σf bestSeg)
    (hcc : curCount = chainStabScore Bstar Rstar j flipSign curSeg.mid)
    (hbc : bestCount = chainStabScore Bstar Rstar j flipSign bestSeg.mid)
    (hle : curCount ≤ bestCount)
    (hsame : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
      (0 : ℝ) < lineSign Rstar[k] bestSeg.mid * lineSign Rstar[k] curSeg.mid) :
    let res := scanStepsM Bstar Rstar.toArray j flipSign curCount bestSeg bestCount sts
    let pcs := res.ret.1
    let sps := res.ret.2
    res.time = sts.length ∧
    ∃ hlen : pcs.length = sps.length + 1,
      sps = (sts.filterMap (fun st ↦
        match st.1 with
        | none => none
        | some rIdx =>
            if isSplitLine Bstar j (Rstar.getD rIdx (0, 0)) then some rIdx else none)) ∧
      (∀ pc ∈ pcs, SubSegOK Bstar Rstar box σf pc.1 ∧
        pc.2 = chainStabScore Bstar Rstar j flipSign pc.1.mid) ∧
      bestCount ≤ (pcs[0]'(by omega)).2 ∧
      (∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
        (0 : ℝ) < lineSign Rstar[k] (pcs[0]'(by omega)).1.mid * lineSign Rstar[k] curSeg.mid) ∧
      (∀ (a : ℕ) (ha : a < sps.length),
        ∃ hlt : sps[a] < Rstar.length,
          lineSign Rstar[sps[a]] (pcs[a]'(by omega)).1.mid *
            lineSign Rstar[sps[a]] (pcs[a + 1]'(by omega)).1.mid < (0 : ℝ) ∧
          ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true → k.1 ≠ sps[a] →
            (0 : ℝ) < lineSign Rstar[k] (pcs[a]'(by omega)).1.mid *
                lineSign Rstar[k] (pcs[a + 1]'(by omega)).1.mid) ∧
      (∀ s ∈ curSeg :: sts.map Prod.snd,
        ∃ (a : ℕ) (ha : a < pcs.length),
          (∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
            (0 : ℝ) < lineSign Rstar[k] s.mid * lineSign Rstar[k] (pcs[a]'ha).1.mid) ∧
          chainStabScore Bstar Rstar j flipSign s.mid ≤ (pcs[a]'ha).2) := by
  have hArr : ∀ k : ℕ, Rstar.toArray.getD k (0, 0) = Rstar.getD k (0, 0) := fun k ↦ by
    unfold Array.getD; split_ifs with hk
    · rw [list_getD_eq Rstar k (0, 0) (by simpa using hk)]; simp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp at hk; omega : Rstar.length ≤
      k)]
  induction sts generalizing curSeg bestSeg curCount bestCount with
  | nil =>
      dsimp only
      simp only [scanStepsM, TimeM.ret_pure, TimeM.time_pure, List.length_nil,
        List.length_singleton, List.filterMap_nil, List.map_nil]
      refine ⟨trivial, trivial, trivial, fun pc hpc ↦ ?_, le_rfl, hsame, fun a ha ↦ by omega,
        fun s hs ↦ ?_⟩
      · rcases List.mem_singleton.mp hpc with rfl; exact ⟨hbest, hbc⟩
      · rcases List.mem_singleton.mp hs with rfl
        exact ⟨0, by simp, fun k hk ↦ by simpa [mul_comm] using hsame k hk,
          by simp only [List.getElem_cons_zero]; omega⟩
  | cons st rest ih =>
      rcases st with ⟨optR, nextSeg⟩
      have hcur_ok : SubSegOK Bstar Rstar box σf curSeg := hwc.sub_ok curSeg (by simp)
      have hnext_ok : SubSegOK Bstar Rstar box σf nextSeg := hwc.sub_ok nextSeg (by simp)
      have hwc_rest : ChainWalkOK Bstar Rstar box σf nextSeg.mid nextSeg rest :=
        { sub_ok := fun s hs ↦ hwc.sub_ok s (List.mem_cons_of_mem _ hs)
          start_sign := fun r hr ↦ mul_self_pos.mpr (hnext_ok.mid_ok.2.2 r hr)
          step_none := fun t ht hnone k ↦ by
            simpa only [List.map_cons, List.getElem_cons_succ] using
              hwc.step_none (t + 1) (by simp; omega) (by simpa using hnone) k
          step_some := fun t ht rIdx hsome ↦ by
            simpa only [List.map_cons, List.getElem_cons_succ] using
              hwc.step_some (t + 1) (by simp; omega) rIdx (by simpa using hsome) }
      cases optR with
      | none =>
        have hstep_n := hwc.step_none 0 (by simp) rfl
        simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hstep_n
        have hcc_next : curCount = chainStabScore Bstar Rstar j flipSign nextSeg.mid :=
          hcc.trans (chainStabScore_congr (fun k _ ↦ hstep_n k))
        dsimp only; unfold scanStepsM
        simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons,
          List.filterMap_cons, show ¬ bestCount < curCount by omega, ↓reduceIte]
        have hrec := ih nextSeg bestSeg curCount bestCount hwc_rest hbest hcc_next hbc hle
          (fun k hk ↦ sign_mul_trans (hsame k hk) (hstep_n k))
        dsimp only at hrec
        obtain ⟨hrt, hrlen, hrsps, hrpcs, hrb0, hr0, hradj, hropt⟩ := hrec
        refine ⟨by omega, hrlen, hrsps, hrpcs, hrb0, fun k hk ↦ ?_, hradj, fun s hs ↦ ?_⟩
        · exact sign_mul_trans (hr0 k hk) (by rw [mul_comm]; exact hstep_n k)
        · rcases List.mem_cons.mp hs with rfl | hrest
          · exact ⟨0, by omega, fun k hk ↦
              sign_mul_trans (hstep_n k) (by rw [mul_comm]; exact hr0 k hk), by omega⟩
          · exact hropt s hrest
      | some rIdx =>
        have hstep_s := hwc.step_some 0 (by simp) rIdx rfl
        simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hstep_s
        obtain ⟨hr_lt, hflip, hpres⟩ := hstep_s
        have hArr_r : Rstar.toArray.getD rIdx (0, 0) = Rstar[rIdx] :=
          (hArr rIdx).trans (list_getD_eq Rstar rIdx (0, 0) hr_lt)
        by_cases hsp : isSplitLine Bstar j Rstar[rIdx] = true
        · have heq_step : scanStepsM Bstar Rstar.toArray j flipSign curCount bestSeg bestCount
              ((some rIdx, nextSeg) :: rest) = (do
                tick1
                let (pcs, sps) ← scanStepsM Bstar Rstar.toArray j flipSign
                  curCount nextSeg curCount rest
                pure ((bestSeg, bestCount) :: pcs, rIdx :: sps)) := by
            conv_lhs => unfold scanStepsM
            dsimp only; rw [hArr_r]; simp only [hsp, ↓reduceIte]
          dsimp only
          simp only [heq_step, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
            time_tick1, add_zero, List.length_cons, List.filterMap_cons,
            list_getD_eq Rstar rIdx (0, 0) hr_lt, hsp, ↓reduceIte]
          have hcc_next : curCount = chainStabScore Bstar Rstar j flipSign nextSeg.mid := by
            refine hcc.trans (chainStabScore_congr fun k hks ↦ hpres k fun h ↦ ?_)
            have hfe : k = ⟨rIdx, hr_lt⟩ := Fin.ext h
            rw [hfe] at hks; simp only [Fin.getElem_fin] at hks; rw [hsp] at hks; cases hks
          have hrec := ih nextSeg nextSeg curCount curCount hwc_rest hnext_ok hcc_next hcc_next
            le_rfl (fun k _ ↦
              mul_self_pos.mpr (hnext_ok.mid_ok.2.2 Rstar[k] (List.getElem_mem k.2)))
          dsimp only at hrec
          obtain ⟨hrt, hrlen, hrsps, hrpcs, _, hr0, hradj, hropt⟩ := hrec
          refine ⟨by omega, by omega, by simp [hrsps], ?_, by simp, ?_, ?_, ?_⟩
          · intro pc hpc
            rcases List.mem_cons.mp hpc with rfl | hrest
            · exact ⟨hbest, hbc⟩
            · exact hrpcs pc hrest
          · intro k hk; simp only [List.getElem_cons_zero]; exact hsame k hk
          · intro a ha
            cases a with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              refine ⟨hr_lt, ?_, fun k hk hne ↦ ?_⟩
              · have h1 := hsame ⟨rIdx, hr_lt⟩ hsp
                have h2 := hr0 ⟨rIdx, hr_lt⟩ hsp
                simp only [Fin.getElem_fin] at h1 h2
                rcases lt_or_gt_of_ne (hcur_ok.mid_ok.2.2 Rstar[rIdx] (List.getElem_mem hr_lt)) with
                    ha1 | ha1 <;>
                  rcases lt_or_gt_of_ne (hnext_ok.mid_ok.2.2 Rstar[rIdx] (List.getElem_mem hr_lt))
                    with ha2 | ha2
                · nlinarith
                · exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
                · exact mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith)
                · nlinarith
              · exact sign_mul_trans (sign_mul_trans (hsame k hk) (hpres k hne))
                  (by simpa [mul_comm] using hr0 k hk)
            | succ a' => simp only [List.getElem_cons_succ]; exact hradj a' (by omega)
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hrest
            · exact ⟨0, by simp, fun k hk ↦ by simpa [mul_comm] using hsame k hk,
                by simp only [List.getElem_cons_zero]; omega⟩
            · obtain ⟨a, ha, has, hle'⟩ := hropt s hrest
              exact ⟨a + 1, by simp; omega, has, hle'⟩
        · have hsp_f : isSplitLine Bstar j Rstar[rIdx] = false := Bool.eq_false_iff.mpr hsp
          set curCount' :=
            if decProp (flipSign * stabOrient Bstar j Rstar[rIdx] *
              lineSign Rstar[rIdx] nextSeg.mid < 0)
            then curCount + 1 else curCount - 1
          have hcc_next : curCount' = chainStabScore Bstar Rstar j flipSign nextSeg.mid := by
            rw [chainStabScore_flip_one hflip_nz hr_lt hsp_f hflip hpres, ← hcc]
          have hsame_next : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
              (0 : ℝ) < lineSign Rstar[k] curSeg.mid * lineSign Rstar[k] nextSeg.mid := fun k hk ↦
            hpres k (fun h ↦ by
              have hfe : k = ⟨rIdx, hr_lt⟩ := Fin.ext h
              rw [hfe] at hk; simp only [Fin.getElem_fin] at hk; rw [hsp_f] at hk; cases hk)
          suffices h : ∃ (bSeg : ChainSubSeg) (bCnt : ℕ),
              scanStepsM Bstar Rstar.toArray j flipSign curCount bestSeg bestCount
                ((some rIdx, nextSeg) :: rest) =
                (do tick1; scanStepsM Bstar Rstar.toArray j flipSign curCount' bSeg bCnt rest) ∧
              SubSegOK Bstar Rstar box σf bSeg ∧
              bCnt = chainStabScore Bstar Rstar j flipSign bSeg.mid ∧
              curCount' ≤ bCnt ∧ bestCount ≤ bCnt ∧
              (∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
                (0 : ℝ) < lineSign Rstar[k] bSeg.mid * lineSign Rstar[k] nextSeg.mid) by
            obtain ⟨bSeg, bCnt, heq_s, hb_ok, hb_c, hle1, hle2, hb_same⟩ := h
            dsimp only
            simp only [heq_s, TimeM.ret_bind, TimeM.time_bind, time_tick1,
              List.length_cons, List.filterMap_cons, list_getD_eq Rstar rIdx (0, 0) hr_lt, hsp_f,
              Bool.false_eq_true, ↓reduceIte]
            have hrec := ih nextSeg bSeg curCount' bCnt hwc_rest hb_ok hcc_next hb_c hle1 hb_same
            dsimp only at hrec
            obtain ⟨hrt, hrlen, hrsps, hrpcs, hrb0, hr0, hradj, hropt⟩ := hrec
            refine ⟨by omega, hrlen, hrsps, hrpcs, by omega, fun k hk ↦ ?_, hradj, fun s hs ↦ ?_⟩
            · exact sign_mul_trans (hr0 k hk) (by rw [mul_comm]; exact hsame_next k hk)
            · rcases List.mem_cons.mp hs with rfl | hrest
              · exact ⟨0, by omega, fun k hk ↦
                  sign_mul_trans (hsame_next k hk) (by rw [mul_comm]; exact hr0 k hk), by omega⟩
              · exact hropt s hrest
          by_cases hlt : bestCount < curCount'
          · refine ⟨nextSeg, curCount', ?_, hnext_ok, hcc_next, le_rfl, by omega,
              fun k _ ↦ mul_self_pos.mpr (hnext_ok.mid_ok.2.2 Rstar[k] (List.getElem_mem k.2))⟩
            conv_lhs => unfold scanStepsM
            dsimp only; rw [hArr_r]; simp only [hsp_f, Bool.false_eq_true, ↓reduceIte]
            change (do
              tick1
              let p := if bestCount < curCount' then (nextSeg, curCount') else (bestSeg, bestCount)
              scanStepsM Bstar Rstar.toArray j flipSign curCount' p.1 p.2 rest) = _
            simp only [hlt, ↓reduceIte]
          · refine ⟨bestSeg, bestCount, ?_, hbest, hbc, by omega, le_rfl,
              fun k hk ↦ sign_mul_trans (hsame k hk) (hsame_next k hk)⟩
            conv_lhs => unfold scanStepsM
            dsimp only; rw [hArr_r]; simp only [hsp_f, Bool.false_eq_true, ↓reduceIte]
            change (do
              tick1
              let p := if bestCount < curCount' then (nextSeg, curCount') else (bestSeg, bestCount)
              scanStepsM Bstar Rstar.toArray j flipSign curCount' p.1 p.2 rest) = _
            simp only [hlt, ↓reduceIte]

/-- **Unified Linear-Time Scanner Specification (`scanChainM`)**: given a walked chain satisfying
`ChainWalkOK` where each splitting line appears exactly once in `steps`, `scanChainM` runs in
`|Rstar| + |steps|` ticks and returns `(pieces, splits)` with exact splitting-line flip structure
and per-piece stabbing-score maximizers. -/
theorem scanChainM_spec {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {σf : Fin Bstar.length → Bool} {pA : ℝ × ℝ} {j : ℕ} {flipSign : ℝ}
    (hflip_nz : flipSign = 1 ∨ flipSign = -1)
    {firstSeg : ChainSubSeg} {steps : List (Option ℕ × ChainSubSeg)}
    (hw : ChainWalkOK Bstar Rstar box σf pA firstSeg steps)
    (hsplit_once : ∀ rIdx : Fin Rstar.length, isSplitLine Bstar j Rstar[rIdx] = true →
      (steps.filter (fun st ↦ st.1 == some rIdx.1)).length = 1) :
    let res := scanChainM Bstar Rstar Rstar.toArray j flipSign firstSeg steps
    let pcs := res.ret.1
    let sps := res.ret.2
    res.time = Rstar.length + steps.length ∧
    sps.length = (Rstar.filter (isSplitLine Bstar j)).length ∧
    ∃ hlen : pcs.length = sps.length + 1,
      sps.Nodup ∧
      (∀ idx ∈ sps, ∃ h : idx < Rstar.length, isSplitLine Bstar j Rstar[idx] = true) ∧
      (∀ pc ∈ pcs, SubSegOK Bstar Rstar box σf pc.1 ∧
        pc.2 = chainStabScore Bstar Rstar j flipSign pc.1.mid) ∧
      (∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
        (0 : ℝ) < lineSign Rstar[k] (pcs[0]'(by omega)).1.mid * lineSign Rstar[k] pA) ∧
      (∀ (a : ℕ) (ha : a < sps.length),
        ∃ hlt : sps[a] < Rstar.length,
          lineSign Rstar[sps[a]] (pcs[a]'(by omega)).1.mid *
            lineSign Rstar[sps[a]] (pcs[a + 1]'(by omega)).1.mid < (0 : ℝ) ∧
          ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true → k.1 ≠ sps[a] →
            (0 : ℝ) < lineSign Rstar[k] (pcs[a]'(by omega)).1.mid *
                lineSign Rstar[k] (pcs[a + 1]'(by omega)).1.mid) ∧
      (∀ s ∈ firstSeg :: steps.map Prod.snd,
        ∃ (a : ℕ) (ha : a < pcs.length),
          (∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
            (0 : ℝ) < lineSign Rstar[k] s.mid * lineSign Rstar[k] (pcs[a]'ha).1.mid) ∧
          chainStabScore Bstar Rstar j flipSign s.mid ≤ (pcs[a]'ha).2) := by
  dsimp only; unfold scanChainM; simp only [TimeM.ret_bind, TimeM.time_bind]
  have hinit := countInitScoreM_spec Bstar j flipSign firstSeg.mid Rstar 0
  dsimp only at hinit
  have hfirst_ok := hw.sub_ok firstSeg (by simp)
  have hw0 : ChainWalkOK Bstar Rstar box σf firstSeg.mid firstSeg steps :=
    { sub_ok := hw.sub_ok
      start_sign := fun r hr ↦ mul_self_pos.mpr (hfirst_ok.mid_ok.2.2 r hr)
      step_none := hw.step_none, step_some := hw.step_some }
  have hrec := scanStepsM_spec (j := j) hflip_nz steps firstSeg firstSeg
    (countInitScoreM Bstar j flipSign firstSeg.mid Rstar 0).ret
    (countInitScoreM Bstar j flipSign firstSeg.mid Rstar 0).ret
    hw0 hfirst_ok (by omega) (by omega) le_rfl
    (fun k _ ↦ mul_self_pos.mpr (hfirst_ok.mid_ok.2.2 Rstar[k] (List.getElem_mem k.2)))
  dsimp only at hrec
  obtain ⟨hrt, hrlen, hrsps, hrpcs, _, hr0, hradj, hropt⟩ := hrec
  set sps := (scanStepsM Bstar Rstar.toArray j flipSign
    (countInitScoreM Bstar j flipSign firstSeg.mid Rstar 0).ret firstSeg
    (countInitScoreM Bstar j flipSign firstSeg.mid Rstar 0).ret steps).ret.2
  have hcount_sps : ∀ idx : ℕ, sps.count idx =
      if h : idx < Rstar.length then
        if isSplitLine Bstar j Rstar[idx] then
          (steps.filter (fun st ↦ st.1 == some idx)).length
        else 0
      else 0 := by
    intro idx
    have hmem_steps_lt : ∀ st ∈ steps, ∀ rIdx, st.1 = some rIdx → rIdx < Rstar.length := by
      intro st hst rIdx hsome
      obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hst
      rw [← hget] at hsome
      exact (hw.step_some t ht rIdx hsome).1
    have haux : ∀ l : List (Option ℕ × ChainSubSeg),
        (∀ st ∈ l, ∀ rIdx, st.1 = some rIdx → rIdx < Rstar.length) →
        (l.filterMap (fun st ↦
          match st.1 with
          | none => none
          | some rIdx =>
              if isSplitLine Bstar j (Rstar.getD rIdx (0, 0)) then some rIdx else none)).count
          idx =
        if h : idx < Rstar.length then
          if isSplitLine Bstar j Rstar[idx] then
            (l.filter (fun st ↦ st.1 == some idx)).length
          else 0
        else 0 := by
      intro l
      induction l with
      | nil => intro _; split_ifs <;> simp
      | cons st rest ihl =>
        intro hlt_l
        have hih := ihl (fun x hx ↦ hlt_l x (List.mem_cons_of_mem _ hx))
        rcases st with ⟨opt, seg⟩
        cases opt with
        | none =>
          simp only [List.filterMap_cons, List.filter_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact hih
        | some rIdx =>
          have hr_lt := hlt_l (some rIdx, seg) (by simp) rIdx rfl
          simp only [List.filterMap_cons, list_getD_eq Rstar rIdx (0, 0) hr_lt, List.filter_cons]
          cases hsp : isSplitLine Bstar j Rstar[rIdx] with
          | true =>
            simp only [↓reduceIte, List.count_cons]
            by_cases heq : rIdx = idx
            · subst heq
              rw [hih]
              simp only [hr_lt, hsp, ↓reduceDIte, ↓reduceIte, beq_self_eq_true, List.length_cons]
            · have hne_b : (some rIdx == some idx) = false := by simp [heq]
              have hne_b' : (rIdx == idx) = false := by simp [heq]
              simp only [hne_b, hne_b', Bool.false_eq_true, ↓reduceIte, add_zero]
              exact hih
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases heq : rIdx = idx
            · subst heq
              rw [hih]
              simp only [hr_lt, hsp, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
            · have hne_b : (some rIdx == some idx) = false := by simp [heq]
              simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
              exact hih
    rw [hrsps]; exact haux steps hmem_steps_lt
  have hperm_sps : sps.Perm ((List.range Rstar.length).filter (fun k ↦
      isSplitLine Bstar j (Rstar.getD k (0, 0)))) := by
    rw [List.perm_iff_count]
    intro idx
    rw [hcount_sps idx]
    split_ifs with hlt hsp
    · rw [hsplit_once ⟨idx, hlt⟩ hsp]
      have hmem : idx ∈ (List.range Rstar.length).filter
          (fun k ↦ isSplitLine Bstar j (Rstar.getD k (0, 0))) := by
        rw [List.mem_filter, List.mem_range, list_getD_eq Rstar idx (0, 0) hlt]; exact ⟨hlt, hsp⟩
      rw [List.Nodup.count (List.nodup_range.filter _)]; split_ifs; rfl
    · have hnot : idx ∉ (List.range Rstar.length).filter
          (fun k ↦ isSplitLine Bstar j (Rstar.getD k (0, 0))) := by
        rw [List.mem_filter, List.mem_range, list_getD_eq Rstar idx (0,
          0) hlt]; exact fun h ↦ hsp h.2
      exact (List.count_eq_zero.mpr hnot).symm
    · have hnot : idx ∉ (List.range Rstar.length).filter
          (fun k ↦ isSplitLine Bstar j (Rstar.getD k (0, 0))) := by
        rw [List.mem_filter, List.mem_range]; exact fun h ↦ hlt h.1
      exact (List.count_eq_zero.mpr hnot).symm
  have hsps_len : sps.length = (Rstar.filter (isSplitLine Bstar j)).length := by
    rw [hperm_sps.length_eq]
    have hR_eq : Rstar = (List.range Rstar.length).map (fun k ↦ Rstar.getD k (0, 0)) :=
      List.ext_getElem (by simp) (fun k hk _ ↦ by
        simp only [List.getElem_map, List.getElem_range]
        exact (list_getD_eq Rstar k (0, 0) hk).symm)
    conv_rhs => rw [hR_eq, List.filter_map, List.length_map]
    rfl
  have hsps_nd : sps.Nodup := (hperm_sps.nodup_iff).mpr (List.nodup_range.filter _)
  have hsps_mem : ∀ idx ∈ sps, ∃ h : idx < Rstar.length, isSplitLine Bstar j Rstar[idx] = true := by
    intro idx hidx
    have hm := List.mem_filter.mp (hperm_sps.mem_iff.mp hidx)
    have hlt := List.mem_range.mp hm.1
    exact ⟨hlt, by have h2 := hm.2; rw [list_getD_eq Rstar idx (0, 0) hlt] at h2; exact h2⟩
  refine ⟨by omega, hsps_len, hrlen, hsps_nd, hsps_mem, hrpcs, ?_, hradj, hropt⟩
  exact fun k hk ↦ sign_mul_trans (hr0 k hk) (hw.start_sign Rstar[k] (List.getElem_mem k.2))

end Papers.arxiv_2401_02897
