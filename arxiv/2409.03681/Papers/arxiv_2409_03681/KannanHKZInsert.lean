module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.KannanHKZCore
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unimodular Primitive Vector Insertion and Span-Invariance Lemmas

This module provides computable unimodular basis replacement (`intBezout`, `insertPrimitiveVec`)
and lattice-span invariance lemmas (`gramPrefixDet_eq_of_span_eq`,
`projected_shortest_iff_of_span_eq`) used by Kannan's HKZ basis reduction algorithm.

## Main definitions

* `Papers.arxiv_2409_03681.intBezout`: computable Bézout identity via `Nat.gcd` and
  `BinaryGcd.modInv`.
* `Papers.arxiv_2409_03681.insertPrimitiveStep`,
  `Papers.arxiv_2409_03681.insertPrimitiveVec`: unimodular `2 × 2` suffix elimination placing a
  primitive generator of `∑_{s ≥ start} α_s b_s` at row `start`.

## Main results

* `Papers.arxiv_2409_03681.intBezout_spec`: exact divisibility, Bézout identity, and entry bounds.
* `Papers.arxiv_2409_03681.insertPrimitiveVec_spec`: preserves `span_ℤ`, linear independence,
  and prefix rows `0 .. start - 1` while inserting a vector with norm `≤ projNormSq b start α`.
* `Papers.arxiv_2409_03681.gramPrefixDet_eq_of_span_eq`: full Gram determinant is invariant across
  unimodularly equivalent bases.
* `Papers.arxiv_2409_03681.projected_shortest_iff_of_span_eq`: projected shortest-vector
  optimality transfers across bases with identical prefix and `ℤ`-span.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix Cslib.Algorithms.LatticeReduction InnerProductSpace

section UnimodularPrimitiveInsertion

/-- Given integers `(x, y)`, computes `(g, p, q, u, v)` using `Nat.gcd` and `BinaryGcd.modInv`
such that `x = g * p`, `y = g * q`, `p * u + q * v = 1`, `g = (Nat.gcd x.natAbs y.natAbs : ℤ)`,
`|p| ≤ |x|`, `|q| ≤ |y|`, `|u| ≤ |y| + 1`, and `|v| ≤ |x| + 1`. -/
@[expose] def intBezout (x y : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let gN : ℕ := Nat.gcd x.natAbs y.natAbs
  if decide (gN = 0) then (0, 1, 0, 1, 0)
  else
    let g : ℤ := (gN : ℤ)
    let p : ℤ := x / g
    let q : ℤ := y / g
    let a : ℕ := p.natAbs
    let b : ℕ := q.natAbs
    if decide (b = 0) then (g, p, 0, p, 0)
    else if decide (b = 1) then (g, p, q, 0, q)
    else
      let u0 : ℕ := Turing.MultiTapeTM.BinaryGcd.modInv a b
      let v0 : ℕ := (a * u0 - 1) / b
      let u : ℤ := if decide (p < 0) then -(u0 : ℤ) else (u0 : ℤ)
      let v : ℤ := if decide (q < 0) then (v0 : ℤ) else -(v0 : ℤ)
      (g, p, q, u, v)

/-- Specification of `intBezout`. -/
theorem intBezout_spec (x y : ℤ) :
    let r := intBezout x y
    let g := r.1; let p := r.2.1; let q := r.2.2.1; let u := r.2.2.2.1; let v := r.2.2.2.2
    g = (Nat.gcd x.natAbs y.natAbs : ℤ) ∧
    x = g * p ∧ y = g * q ∧ p * u + q * v = 1 ∧
    |p| ≤ |x| + 1 ∧ |q| ≤ |y| + 1 ∧ |u| ≤ |y| + 1 ∧ |v| ≤ |x| + 1 := by
  unfold intBezout; dsimp only
  set gN : ℕ := Nat.gcd x.natAbs y.natAbs
  by_cases hg0 : gN = 0
  · simp only [hg0, decide_true, ↓reduceIte, Nat.cast_zero]
    have ⟨hx0, hy0⟩ : x.natAbs = 0 ∧ y.natAbs = 0 := Nat.gcd_eq_zero_iff.mp hg0
    have hx : x = 0 := Int.natAbs_eq_zero.mp hx0
    have hy : y = 0 := Int.natAbs_eq_zero.mp hy0
    subst hx; subst hy; norm_num
  · simp only [hg0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hg_pos : 0 < gN := Nat.pos_of_ne_zero hg0
    set g : ℤ := (gN : ℤ)
    set p : ℤ := x / g
    set q : ℤ := y / g
    have hdvd_x : g ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left x.natAbs y.natAbs)
    have hdvd_y : g ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right x.natAbs y.natAbs)
    have hxp : x = g * p := (Int.mul_ediv_cancel' hdvd_x).symm
    have hyq : y = g * q := (Int.mul_ediv_cancel' hdvd_y).symm
    have hp_abs : p.natAbs = x.natAbs / gN := by
      have h1 : x.natAbs = gN * p.natAbs := by
        simpa [g, Int.natAbs_mul] using congrArg Int.natAbs hxp
      rw [h1, Nat.mul_div_cancel_left _ hg_pos]
    have hq_abs : q.natAbs = y.natAbs / gN := by
      have h1 : y.natAbs = gN * q.natAbs := by
        simpa [g, Int.natAbs_mul] using congrArg Int.natAbs hyq
      rw [h1, Nat.mul_div_cancel_left _ hg_pos]
    have hcop : Nat.Coprime p.natAbs q.natAbs := by
      rw [hp_abs, hq_abs]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hp_le : |p| ≤ |x| := by
      have h1 : p.natAbs ≤ x.natAbs := by rw [hp_abs]; exact Nat.div_le_self _ _
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast h1
    have hq_le : |q| ≤ |y| := by
      have h1 : q.natAbs ≤ y.natAbs := by rw [hq_abs]; exact Nat.div_le_self _ _
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast h1
    by_cases hb0 : q.natAbs = 0
    · simp only [hb0, decide_true, ↓reduceIte]
      have hq0 : q = 0 := Int.natAbs_eq_zero.mp hb0
      have hp1 : p.natAbs = 1 := by
        have := hcop.gcd_eq_one; rw [hb0, Nat.gcd_zero_right] at this; exact this
      have hpp : p * p = 1 := by
        rcases Int.natAbs_eq p with h | h <;> rw [hp1] at h <;> rw [h] <;> norm_num
      have hpa : |p| = 1 := by
        rw [← Int.natCast_natAbs, hp1]; rfl
      refine ⟨trivial, hxp, by rw [hq0] at hyq; exact hyq, by rw [hpp]; ring,
        by linarith, by rw [abs_zero]; linarith [abs_nonneg y], by linarith [abs_nonneg y],
        by rw [abs_zero]; linarith [abs_nonneg x]⟩
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hb1 : q.natAbs = 1
      · simp only [hb1, decide_true, ↓reduceIte]
        have hqq : q * q = 1 := by
          rcases Int.natAbs_eq q with h | h <;> rw [hb1] at h <;> rw [h] <;> norm_num
        have hqa : |q| = 1 := by rw [← Int.natCast_natAbs, hb1]; rfl
        refine ⟨trivial, hxp, hyq, by rw [hqq]; ring,
          by linarith, by linarith, by rw [abs_zero]; linarith [abs_nonneg y],
          by linarith [abs_nonneg x]⟩
      · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hb2 : 2 ≤ q.natAbs := by omega
        have hb_pos : 0 < q.natAbs := by omega
        set a : ℕ := p.natAbs
        set b : ℕ := q.natAbs
        have hb2' : 2 ≤ b := hb2
        set u0 : ℕ := Turing.MultiTapeTM.BinaryGcd.modInv a b
        set v0 : ℕ := (a * u0 - 1) / b
        have hu0_lt : u0 < b := Turing.MultiTapeTM.BinaryGcd.modInv_lt hb_pos
        have hmod : a * u0 ≡ 1 [MOD b] := by
          have h1 := Turing.MultiTapeTM.BinaryGcd.mul_modInv_modEq_gcd a hb_pos
          rwa [Nat.gcd_comm, hcop.gcd_eq_one] at h1
        have hau_ge1 : 1 ≤ a * u0 := by
          by_contra h0
          have hzero : a * u0 = 0 := by omega
          rw [hzero] at hmod
          have hmod' : 0 % b = 1 % b := hmod
          rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hmod'
          omega
        have hdvd_b : b ∣ a * u0 - 1 := by
          have hrem : (a * u0) % b = 1 := by
            have h1 : (a * u0) % b = 1 % b := hmod
            have h1mod : 1 % b = 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1mod] at h1; exact h1
          have hdiv := Nat.div_add_mod (a * u0) b
          exact ⟨a * u0 / b, by omega⟩
        have hbv0 : b * v0 = a * u0 - 1 := Nat.mul_div_cancel' hdvd_b
        have hbez_nat : (a : ℤ) * (u0 : ℤ) - (b : ℤ) * (v0 : ℤ) = 1 := by
          have h1 : b * v0 + 1 = a * u0 := by omega
          have h2 : ((b * v0 + 1 : ℕ) : ℤ) = ((a * u0 : ℕ) : ℤ) := by exact_mod_cast h1
          push_cast at h2; linarith
        have hpu : p * (if decide (p < 0) then -(u0 : ℤ) else (u0 : ℤ)) = (a : ℤ) * (u0 : ℤ) := by
          by_cases hpneg : p < 0
          · simp only [hpneg, decide_true, ↓reduceIte]
            have ha_eq : (a : ℤ) = -p := by
              have := Int.ofNat_natAbs_of_nonpos (le_of_lt hpneg); exact this
            rw [ha_eq]; ring
          · simp only [hpneg, decide_false, Bool.false_eq_true, ↓reduceIte]
            have ha_eq : (a : ℤ) = p := Int.natAbs_of_nonneg (not_lt.mp hpneg)
            rw [ha_eq]
        have hqv : q * (if decide (q < 0) then (v0 : ℤ) else -(v0 : ℤ)) =
          -((b : ℤ) * (v0 : ℤ)) := by
          by_cases hqneg : q < 0
          · simp only [hqneg, decide_true, ↓reduceIte]
            have hb_eq : (b : ℤ) = -q := Int.ofNat_natAbs_of_nonpos (le_of_lt hqneg)
            rw [hb_eq]; ring
          · simp only [hqneg, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hb_eq : (b : ℤ) = q := Int.natAbs_of_nonneg (not_lt.mp hqneg)
            rw [hb_eq]; ring
        have hv0_le : v0 ≤ a := by
          have h1 : a * u0 - 1 ≤ a * b :=
            le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left a (le_of_lt hu0_lt))
          calc v0 = (a * u0 - 1) / b := rfl
            _ ≤ (a * b) / b := Nat.div_le_div_right h1
            _ = a := Nat.mul_div_cancel a hb_pos
        have hu_abs : |if decide (p < 0) then -(u0 : ℤ) else (u0 : ℤ)| ≤ |y| + 1 := by
          have h1 : (u0 : ℤ) ≤ |q| := by
            rw [← Int.natCast_natAbs]; exact_mod_cast le_of_lt hu0_lt
          split_ifs <;> simp only [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] <;> linarith
        have hv_abs : |if decide (q < 0) then (v0 : ℤ) else -(v0 : ℤ)| ≤ |x| + 1 := by
          have h1 : (v0 : ℤ) ≤ |p| := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hv0_le
          split_ifs <;> simp only [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] <;> linarith
        refine ⟨trivial, hxp, hyq, by rw [hpu, hqv]; linarith,
          by linarith, by linarith, hu_abs, hv_abs⟩

/-- Single unimodular `2 × 2` reduction step eliminating coefficient `s` into `s - 1`. -/
@[expose] def insertPrimitiveStep (m : ℕ) (st : List (List ℤ) × List ℤ) (s : ℕ) :
    List (List ℤ) × List ℤ :=
  let B := st.1
  let a := st.2
  let x := a.getD (s - 1) 0
  let y := a.getD s 0
  let r := intBezout x y
  let g := r.1; let p := r.2.1; let q := r.2.2.1; let u := r.2.2.2.1; let v := r.2.2.2.2
  let b1 := B.getD (s - 1) []
  let b2 := B.getD s []
  let b1' := (List.range m).map fun k ↦ p * b1.getD k 0 + q * b2.getD k 0
  let b2' := (List.range m).map fun k ↦ -v * b1.getD k 0 + u * b2.getD k 0
  let B' := (B.set (s - 1) b1').set s b2'
  let a' := (a.set (s - 1) g).set s 0
  (B', a')

/-- Explicit state update formula for `insertPrimitiveStep`. -/
theorem insertPrimitiveStep_eq (m : ℕ) (st : List (List ℤ) × List ℤ) (s : ℕ) :
    let r := intBezout (st.2.getD (s - 1) 0) (st.2.getD s 0)
    insertPrimitiveStep m st s =
      ((st.1.set (s - 1) ((List.range m).map fun k ↦
          r.2.1 * (st.1.getD (s - 1) []).getD k 0 + r.2.2.1 * (st.1.getD s []).getD k 0)).set s
        ((List.range m).map fun k ↦
          -r.2.2.2.2 * (st.1.getD (s - 1) []).getD k 0 + r.2.2.2.1 * (st.1.getD s []).getD k 0),
       (st.2.set (s - 1) r.1).set s 0) := rfl

/-- Unimodular primitive vector insertion: replaces rows `start .. n - 1` of `B` by a unimodularly
equivalent integer basis (leaving rows `0 .. start - 1` unchanged) whose row `start` is the
primitive lattice vector dividing `∑_{s=start}^{n-1} α[s] · B[s]`. -/
@[expose] def insertPrimitiveVec (n m start : ℕ) (B : List (List ℤ)) (α : List ℤ) :
    List (List ℤ) :=
  let B₀ := normIntMat n m B
  let α₀ := (List.range n).map fun i ↦ if decide (start ≤ i) then α.getD i 0 else 0
  let steps := n - 1 - start
  ((List.range steps).foldl (fun st t ↦ insertPrimitiveStep m st (n - 1 - t)) (B₀, α₀)).1

/-- Specification of `insertPrimitiveVec`: preserves matrix dimensions, fixes rows `< start`,
preserves `span_ℤ` and linear independence, and sets row `start` to a primitive vector dividing
`∑_{s ≥ start} α_s b_s`, so its projected norm satisfies `‖b'*_start‖ ^ 2 ≤
  projNormSq b start α`. -/
theorem insertPrimitiveVec_spec {n m start : ℕ} (hstart : start < n) (B : List (List ℤ))
    (α : List ℤ) (hli : LinearIndependent ℝ (realRowsOfList n m B))
    (hα_nz : ∃ s : Fin n, start ≤ s.val ∧ α.getD s.val 0 ≠ 0) :
    let B' := insertPrimitiveVec n m start B α
    B'.length = n ∧ (∀ r ∈ B', r.length = m) ∧
    (∀ j : Fin n, j.val < start → intRowsOfList n m B' j = intRowsOfList n m B j) ∧
    (∀ j : Fin n, j.val < start → realRowsOfList n m B' j = realRowsOfList n m B j) ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
    LinearIndependent ℝ (realRowsOfList n m B') ∧
    ∃ g : ℤ, g ≠ 0 ∧
      g • intRowsOfList n m B' ⟨start, hstart⟩ =
        ∑ s : Fin n, (if start ≤ s.val then α.getD s.val 0 else 0) • intRowsOfList n m B s ∧
      ‖gramSchmidt ℝ (realRowsOfList n m B') ⟨start, hstart⟩‖ ^ 2 ≤
        projNormSq (realRowsOfList n m B) start (fun s ↦ α.getD s.val 0) := by
  -- Loop invariant after `t ≤ n - 1 - start` steps: `a` is zero on `> n - 1 - t` and `< start`,
  -- `∑ s, a[s] • B_cur[s]` is invariant, and `span_ℤ(B_cur) = span_ℤ(B)`.
  set B₀ := normIntMat n m B
  set α₀ := (List.range n).map fun i ↦ if decide (start ≤ i) then α.getD i 0 else 0
  set target : Fin m → ℤ :=
    ∑ s : Fin n, (if start ≤ s.val then α.getD s.val 0 else 0) • intRowsOfList n m B s
  set steps := n - 1 - start
  let Inv (t : ℕ) (st : List (List ℤ) × List ℤ) : Prop :=
    st.1.length = n ∧ (∀ r ∈ st.1, r.length = m) ∧ st.2.length = n ∧
    (∀ j : Fin n, j.val < start → intRowsOfList n m st.1 j = intRowsOfList n m B j) ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m st.1)) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
    LinearIndependent ℝ (realRowsOfList n m st.1) ∧
    (∀ i : Fin n, i.val < start ∨ n - 1 - t < i.val → st.2.getD i.val 0 = 0) ∧
    (∑ s : Fin n, st.2.getD s.val 0 • intRowsOfList n m st.1 s = target) ∧
    (∃ s : Fin n, start ≤ s.val ∧ st.2.getD s.val 0 ≠ 0)
  have hinit : Inv 0 (B₀, α₀) := by
    obtain ⟨h0len, h0rlen⟩ := normIntMat_dims n m B
    have hαlen : α₀.length = n := by simp [α₀]
    have hα_get : ∀ i : Fin n, α₀.getD i.val 0 = if start ≤ i.val then α.getD i.val 0 else 0 := by
      intro i
      rw [getD_map_range_kl n _ i.val 0 i.isLt]
      by_cases h : start ≤ i.val <;> simp [h]
    refine ⟨h0len, h0rlen, hαlen,
      fun j _ ↦ by rw [intRowsOfList_normIntMat],
      by rw [intRowsOfList_normIntMat],
      by rw [realRowsOfList_normIntMat]; exact hli,
      fun i hi ↦ ?_, ?_, ?_⟩
    · rw [hα_get i]
      rcases hi with hlt | hgt
      · simp [not_le.mpr hlt]
      · omega
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hα_get s, intRowsOfList_normIntMat]
    · obtain ⟨s, hs1, hs2⟩ := hα_nz
      exact ⟨s, hs1, by rw [hα_get s]; simp only [hs1, ↓reduceIte]; exact hs2⟩
  have hstep_inv : ∀ t : ℕ, t < steps → ∀ st : List (List ℤ) × List ℤ,
      Inv t st → Inv (t + 1) (insertPrimitiveStep m st (n - 1 - t)) := by
    intro t ht st ⟨hlen, hrlen, halen, hpref, hspan, hli_cur, hzero, hsum, hnz⟩
    set s := n - 1 - t
    have hs_gt : start < s := by omega
    have hs_lt : s < n := by omega
    have hs1_lt : s - 1 < n := by omega
    have hs_ne : s - 1 ≠ s := by omega
    unfold insertPrimitiveStep; dsimp only
    set x := st.2.getD (s - 1) 0
    set y := st.2.getD s 0
    set r := intBezout x y
    set g := r.1; set p := r.2.1; set q := r.2.2.1; set u := r.2.2.2.1; set v := r.2.2.2.2
    obtain ⟨hg_eq, hxp, hyq, hpuqv, _, _, _, _⟩ := intBezout_spec x y
    set b1' := (List.range m).map fun k ↦ p * (st.1.getD (s - 1) []).getD k 0 +
      q * (st.1.getD s []).getD k 0
    set b2' := (List.range m).map fun k ↦ -v * (st.1.getD (s - 1) []).getD k 0 +
      u * (st.1.getD s []).getD k 0
    set B' := (st.1.set (s - 1) b1').set s b2'
    set a' := (st.2.set (s - 1) g).set s 0
    have hB'len : B'.length = n := by simp [B', hlen]
    have ha'len : a'.length = n := by simp [a', halen]
    have hb1'_len : b1'.length = m := by simp [b1']
    have hb2'_len : b2'.length = m := by simp [b2']
    have hB'rlen : ∀ row ∈ B', row.length = m := by
      intro row hrow
      have hmem : row ∈ st.1.set (s - 1) b1' ∨ row = b2' := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
        by_cases his : i = s
        · subst his; right; simp [B', List.getElem_set_self]
        · left; rw [List.getElem_set_ne (Ne.symm his)]
          exact List.getElem_mem (by rw [List.length_set]; simpa only [B',
            List.length_set] using hi)
      rcases hmem with h1 | rfl
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
        by_cases his1 : i = s - 1
        · subst his1; simpa [List.getElem_set_self] using hb1'_len
        · rw [List.getElem_set_ne (Ne.symm his1)]
          exact hrlen _ (List.getElem_mem (by simp only [List.length_set] at hi; exact hi))
      · exact hb2'_len
    -- Compute `intRowsOfList n m B'` explicitly on every row index.
    let i1 : Fin n := ⟨s - 1, hs1_lt⟩
    let i2 : Fin n := ⟨s, hs_lt⟩
    have hi12 : i1 ≠ i2 := by
      intro h; have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
    have hB'_row : ∀ j : Fin n, intRowsOfList n m B' j =
        if j = i1 then p • intRowsOfList n m st.1 i1 + q • intRowsOfList n m st.1 i2
        else if j = i2 then (-v) • intRowsOfList n m st.1 i1 + u • intRowsOfList n m st.1 i2
        else intRowsOfList n m st.1 j := by
      intro j; ext k
      by_cases hj1 : j = i1
      · subst hj1
        simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [intRowsOfList_apply, intRowsOfList_apply, intRowsOfList_apply]; dsimp only [B']
        rw [List.getD_eq_getElem ((st.1.set (s - 1) b1').set s b2') [] (by simp [hlen]),
          List.getElem_set_ne (by dsimp only [i1]; omega),
          List.getElem_set_self (by simp [hlen, hs1_lt])]
        exact getD_map_range_kl m _ k.val 0 k.isLt
      · by_cases hj2 : j = i2
        · subst hj2
          simp only [hj1, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [intRowsOfList_apply, intRowsOfList_apply, intRowsOfList_apply]; dsimp only [B']
          rw [List.getD_eq_getElem ((st.1.set (s - 1) b1').set s b2') [] (by simp [hlen]),
            List.getElem_set_self (by simp [hlen, hs_lt])]
          exact getD_map_range_kl m _ k.val 0 k.isLt
        · simp only [hj1, hj2, ↓reduceIte]
          rw [intRowsOfList_apply, intRowsOfList_apply]; dsimp only [B']
          have hne1 : s - 1 ≠ j.val := fun h ↦ hj1 (Fin.ext h.symm)
          have hne2 : s ≠ j.val := fun h ↦ hj2 (Fin.ext h.symm)
          rw [List.getD_eq_getElem ((st.1.set (s - 1) b1').set s b2') [] (by simp [hlen]),
            List.getElem_set_ne hne2, List.getElem_set_ne hne1,
            ← List.getD_eq_getElem st.1 [] (by simp [hlen])]
    have ha'_get : ∀ j : Fin n, a'.getD j.val 0 =
        if j = i1 then g else if j = i2 then 0 else st.2.getD j.val 0 := by
      intro j
      by_cases hj1 : j = i1
      · subst hj1
        simp only [↓reduceIte, a']
        rw [List.getD_eq_getElem _ _ (by simp [halen]),
          List.getElem_set_ne (by dsimp only [i1]; omega),
          List.getElem_set_self (by simp [halen, hs1_lt])]
      · by_cases hj2 : j = i2
        · subst hj2
          simp only [hj1, ↓reduceIte, a']
          rw [List.getD_eq_getElem _ _ (by simp [halen]),
            List.getElem_set_self (by simp [halen, hs_lt])]
        · simp only [hj1, hj2, ↓reduceIte, a']
          have hne1 : s - 1 ≠ j.val := fun h ↦ hj1 (Fin.ext h.symm)
          have hne2 : s ≠ j.val := fun h ↦ hj2 (Fin.ext h.symm)
          rw [List.getD_eq_getElem _ _ (by simp [halen]),
            List.getElem_set_ne hne2, List.getElem_set_ne hne1,
            ← List.getD_eq_getElem _ _ (by simp [halen])]
    -- Inverse relations recovering `st.1` rows `i1, i2` from `B'` rows `i1, i2`.
    have hinv1 : intRowsOfList n m st.1 i1 =
        u • intRowsOfList n m B' i1 - q • intRowsOfList n m B' i2 := by
      rw [hB'_row i1, hB'_row i2]; simp only [↓reduceIte, hi12.symm]
      ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination intRowsOfList n m st.1 i1 k * hpuqv.symm
    have hinv2 : intRowsOfList n m st.1 i2 =
        v • intRowsOfList n m B' i1 + p • intRowsOfList n m B' i2 := by
      rw [hB'_row i1, hB'_row i2]; simp only [↓reduceIte, hi12.symm]
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination intRowsOfList n m st.1 i2 k * hpuqv.symm
    have hspan' : Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
        Submodule.span ℤ (Set.range (intRowsOfList n m st.1)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [hB'_row j]
        split_ifs
        · exact Submodule.add_mem _
            (Submodule.smul_mem _ p (Submodule.subset_span ⟨i1, rfl⟩))
            (Submodule.smul_mem _ q (Submodule.subset_span ⟨i2, rfl⟩))
        · exact Submodule.add_mem _
            (Submodule.smul_mem _ (-v) (Submodule.subset_span ⟨i1, rfl⟩))
            (Submodule.smul_mem _ u (Submodule.subset_span ⟨i2, rfl⟩))
        · exact Submodule.subset_span ⟨j, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        by_cases hj1 : j = i1
        · subst hj1; rw [hinv1]
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ u (Submodule.subset_span ⟨i1, rfl⟩))
            (Submodule.smul_mem _ q (Submodule.subset_span ⟨i2, rfl⟩))
        · by_cases hj2 : j = i2
          · subst hj2; rw [hinv2]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ v (Submodule.subset_span ⟨i1, rfl⟩))
              (Submodule.smul_mem _ p (Submodule.subset_span ⟨i2, rfl⟩))
          · have heq := hB'_row j
            simp only [hj1, hj2, ↓reduceIte] at heq
            rw [← heq]; exact Submodule.subset_span ⟨j, rfl⟩
    -- Linear independence of `realRowsOfList n m B'`.
    have hli' : LinearIndependent ℝ (realRowsOfList n m B') := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hrowR : ∀ j : Fin n, realRowsOfList n m B' j =
          if j = i1 then (p : ℝ) • realRowsOfList n m st.1 i1 + (q : ℝ) • realRowsOfList n m st.1 i2
          else if j = i2 then
            (-(v : ℝ)) • realRowsOfList n m st.1 i1 + (u : ℝ) • realRowsOfList n m st.1 i2
          else realRowsOfList n m st.1 j := by
        intro j
        have h := congrArg (intToEuclidean (m := m)) (hB'_row j)
        change realRowsOfList n m B' j = _ at h
        rw [h]
        split_ifs <;>
          simp only [realRowsOfList_apply, map_add, map_zsmul,
            ← Int.cast_smul_eq_zsmul ℝ, Int.cast_neg]
      let c' : Fin n → ℝ := fun j ↦
        if j = i1 then (p : ℝ) * c i1 - (v : ℝ) * c i2
        else if j = i2 then (q : ℝ) * c i1 + (u : ℝ) * c i2
        else c j
      have hcomb : ∑ j : Fin n, c' j • realRowsOfList n m st.1 j = 0 := by
        rw [← hc]
        have h1 : ∀ f : Fin n → EuclideanSpace ℝ (Fin m),
            ∑ j : Fin n, f j = f i1 + f i2 + ∑ j ∈ (Finset.univ.erase i1).erase i2, f j := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩),
            add_assoc]
        rw [h1, h1]
        have hrest :
            ∑ j ∈ (Finset.univ.erase i1).erase i2, c' j • realRowsOfList n m st.1 j =
              ∑ j ∈ (Finset.univ.erase i1).erase i2, c j • realRowsOfList n m B' j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj2 : j ≠ i2 := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp only [c', hrowR j, hj1, hj2, ↓reduceIte]
        rw [hrest]; congr 1
        simp only [c', hrowR i1, hrowR i2, ↓reduceIte, hi12.symm]
        module
      have hc'0 := Fintype.linearIndependent_iff.mp hli_cur c' hcomb
      have hci1 : (p : ℝ) * c i1 - (v : ℝ) * c i2 = 0 := by simpa [c'] using hc'0 i1
      have hci2 : (q : ℝ) * c i1 + (u : ℝ) * c i2 = 0 := by simpa [c', hi12.symm] using hc'0 i2
      have hpuqvR : (p : ℝ) * (u : ℝ) + (q : ℝ) * (v : ℝ) = 1 := by exact_mod_cast hpuqv
      intro j
      by_cases hj1 : j = i1
      · subst hj1; linear_combination (u : ℝ) * hci1 + (v : ℝ) * hci2 - c i1 * hpuqvR
      · by_cases hj2 : j = i2
        · subst hj2; linear_combination -(q : ℝ) * hci1 + (p : ℝ) * hci2 - c i2 * hpuqvR
        · simpa [c', hj1, hj2] using hc'0 j
    -- Target sum preservation.
    have hsum' : ∑ j : Fin n, a'.getD j.val 0 • intRowsOfList n m B' j = target := by
      rw [← hsum]
      have h1 : ∀ f : Fin n → Fin m → ℤ,
          ∑ j : Fin n, f j = f i1 + f i2 + ∑ j ∈ (Finset.univ.erase i1).erase i2, f j := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩),
          add_assoc]
      rw [h1, h1]
      have hrest :
          ∑ j ∈ (Finset.univ.erase i1).erase i2, a'.getD j.val 0 • intRowsOfList n m B' j =
            ∑ j ∈ (Finset.univ.erase i1).erase i2,
              st.2.getD j.val 0 • intRowsOfList n m st.1 j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj2 : j ≠ i2 := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [ha'_get j, hB'_row j]; simp only [hj1, hj2, ↓reduceIte]
      rw [hrest]; congr 1
      rw [ha'_get i1, ha'_get i2, hB'_row i1, hB'_row i2]
      simp only [↓reduceIte, hi12.symm, zero_smul, add_zero]
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change g * (p * intRowsOfList n m st.1 i1 k + q * intRowsOfList n m st.1 i2 k) =
        x * intRowsOfList n m st.1 i1 k + y * intRowsOfList n m st.1 i2 k
      linear_combination -intRowsOfList n m st.1 i1 k * hxp - intRowsOfList n m st.1 i2 k * hyq
    refine ⟨hB'len, hB'rlen, ha'len, fun j hj ↦ ?_, hspan'.trans hspan, hli',
      fun j hj ↦ ?_, hsum', ?_⟩
    · have hj1 : j ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp only [i1] at this; omega
      have hj2 : j ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp only [i2] at this; omega
      rw [hB'_row j]; simp only [hj1, hj2, ↓reduceIte]; exact hpref j hj
    · rw [ha'_get j]
      by_cases hj1 : j = i1
      · exfalso; have := congrArg Fin.val hj1; dsimp only [i1] at this; omega
      · by_cases hj2 : j = i2
        · subst hj2; simp [hi12.symm]
        · simp only [hj1, hj2, ↓reduceIte]
          apply hzero j
          rcases hj with h1 | h2
          · left; exact h1
          · right; have hne2 : j.val ≠ s := fun h ↦ hj2 (Fin.ext h); omega
    · obtain ⟨w, hw1, hw2⟩ := hnz
      by_cases hw12 : w = i1 ∨ w = i2
      · refine ⟨i1, by dsimp only [i1]; omega, ?_⟩
        rw [ha'_get i1]; simp only [↓reduceIte]
        have hg_ne0 : Nat.gcd x.natAbs y.natAbs ≠ 0 := by
          intro h0
          obtain ⟨hx0, hy0⟩ := Nat.gcd_eq_zero_iff.mp h0
          rcases hw12 with rfl | rfl
          · exact hw2 (Int.natAbs_eq_zero.mp hx0)
          · exact hw2 (Int.natAbs_eq_zero.mp hy0)
        change (intBezout x y).1 ≠ 0
        rw [hg_eq]; exact Int.natCast_ne_zero.mpr hg_ne0
      · push Not at hw12
        refine ⟨w, hw1, ?_⟩
        rw [ha'_get w]; simp only [hw12.1, hw12.2, ↓reduceIte]; exact hw2
  -- Run the fold induction over `List.range steps`.
  have hfold : ∀ k : ℕ, k ≤ steps →
      Inv k ((List.range k).foldl (fun st t ↦ insertPrimitiveStep m st (n - 1 - t)) (B₀, α₀)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hinit
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep_inv k (by omega) _ (ih (by omega))
  obtain ⟨hlen, hrlen, _, hpref, hspan, hli', hzero, hsum, hnz⟩ := hfold steps le_rfl
  set finalSt := (List.range steps).foldl (fun st t ↦ insertPrimitiveStep m st (n - 1 - t)) (B₀, α₀)
  have hB'_eq : insertPrimitiveVec n m start B α = finalSt.1 := rfl
  rw [hB'_eq]
  -- Extract the sole nonzero entry at `start`.
  have honly : ∀ j : Fin n, j ≠ ⟨start, hstart⟩ → finalSt.2.getD j.val 0 = 0 := by
    intro j hj
    apply hzero j
    have hne : j.val ≠ start := fun h ↦ hj (Fin.ext h)
    omega
  set g0 : ℤ := finalSt.2.getD start 0
  have hg0_ne : g0 ≠ 0 := by
    obtain ⟨w, hw1, hw2⟩ := hnz
    have hweq : w = ⟨start, hstart⟩ := by
      by_contra hne; exact hw2 (honly w hne)
    subst hweq; exact hw2
  have hsum_single : g0 • intRowsOfList n m finalSt.1 ⟨start, hstart⟩ = target := by
    rw [← hsum]
    symm
    refine Finset.sum_eq_single (⟨start, hstart⟩ : Fin n) ?_ ?_
    · intro j _ hj; rw [honly j hj, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprefR : ∀ j : Fin n, j.val < start →
      realRowsOfList n m finalSt.1 j = realRowsOfList n m B j := fun j hj ↦ by
    simp only [realRowsOfList_apply, hpref j hj]
  have hnorm_le : ‖gramSchmidt ℝ (realRowsOfList n m finalSt.1) ⟨start, hstart⟩‖ ^ 2 ≤
      projNormSq (realRowsOfList n m B) start (fun s ↦ α.getD s.val 0) := by
    have htargetR : (g0 : ℝ) • realRowsOfList n m finalSt.1 ⟨start, hstart⟩ =
        ∑ s : Fin n, ((if start ≤ s.val then α.getD s.val 0 else 0 : ℤ) : ℝ) •
          realRowsOfList n m B s := by
      have h := congrArg (intToEuclidean (m := m)) hsum_single
      simp only [target, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at h
      exact h
    have horth_eq : orthTailNormSq (realRowsOfList n m finalSt.1) start
          ((g0 : ℝ) • realRowsOfList n m finalSt.1 ⟨start, hstart⟩) =
        orthTailNormSq (realRowsOfList n m B) start
          (∑ s : Fin n, ((if start ≤ s.val then α.getD s.val 0 else 0 : ℤ) : ℝ) •
            realRowsOfList n m B s) := by
      rw [htargetR, orthTailNormSq_eq_of_prefix_eq hprefR]
    have hlhs : orthTailNormSq (realRowsOfList n m finalSt.1) start
          ((g0 : ℝ) • realRowsOfList n m finalSt.1 ⟨start, hstart⟩) =
        (g0 : ℝ) ^ 2 * ‖gramSchmidt ℝ (realRowsOfList n m finalSt.1) ⟨start, hstart⟩‖ ^ 2 := by
      let w0 : Fin n → ℝ := Pi.single (⟨start, hstart⟩ : Fin n) (g0 : ℝ)
      have h1 : (g0 : ℝ) • realRowsOfList n m finalSt.1 ⟨start, hstart⟩ =
          ∑ s : Fin n, w0 s • realRowsOfList n m finalSt.1 s := by
        rw [Finset.sum_eq_single ⟨start, hstart⟩]
        · simp [w0]
        · intro s _ hs; simp [w0, Pi.single_eq_of_ne hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, ← projNormSqR_eq_orthTailNormSq hli', projNormSqR_eq_sum]
      rw [Finset.sum_eq_single ⟨start, hstart⟩]
      · rw [projCoordR_eq_add_sum]
        have hsz : ∑ s ∈ Finset.Ioi (⟨start, hstart⟩ : Fin n),
            gramSchmidtCoeff ℝ (realRowsOfList n m finalSt.1) s ⟨start, hstart⟩ * w0 s = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by
            simp [w0, Pi.single_eq_of_ne (ne_of_gt (Finset.mem_Ioi.mp hs))]
        rw [hsz, add_zero]; simp [w0]
      · intro r hr hne
        have hgt : (⟨start, hstart⟩ : Fin n) < r :=
          lt_of_le_of_ne (Finset.mem_filter.mp hr).2 (Ne.symm hne)
        rw [projCoordR_eq_add_sum]
        have h1' : w0 r = 0 := by simp [w0, Pi.single_eq_of_ne (ne_of_gt hgt)]
        have h2' : ∑ s ∈ Finset.Ioi r,
            gramSchmidtCoeff ℝ (realRowsOfList n m finalSt.1) s r * w0 s = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by
            simp [w0, Pi.single_eq_of_ne (ne_of_gt (lt_trans hgt (Finset.mem_Ioi.mp hs)))]
        rw [h1', h2']; simp
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨start, hstart⟩ : Fin n), le_rfl⟩) h
    have hrhs : orthTailNormSq (realRowsOfList n m B) start
          (∑ s : Fin n, ((if start ≤ s.val then α.getD s.val 0 else 0 : ℤ) : ℝ) •
            realRowsOfList n m B s) =
        projNormSq (realRowsOfList n m B) start (fun s ↦ α.getD s.val 0) := by
      rw [← projNormSqR_eq_orthTailNormSq hli, projNormSq_eq_projNormSqR, projNormSqR_eq_sum,
        projNormSqR_eq_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_ge : start ≤ r.val := (Finset.mem_filter.mp hr).2
      congr 2
      rw [projCoordR_eq_add_sum, projCoordR_eq_add_sum]
      simp only [hr_ge, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_ge : start ≤ s.val := le_trans hr_ge (le_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hs)))
      simp only [hs_ge, ↓reduceIte]
    rw [hlhs, hrhs] at horth_eq
    have hg0_sq : (1 : ℝ) ≤ (g0 : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |g0| := Int.one_le_abs hg0_ne
      have habsR : (1 : ℝ) ≤ |(g0 : ℝ)| := by exact_mod_cast habs
      nlinarith [sq_abs (g0 : ℝ)]
    nlinarith [sq_nonneg ‖gramSchmidt ℝ (realRowsOfList n m finalSt.1) ⟨start, hstart⟩‖]
  exact ⟨hlen, hrlen, hpref, hprefR, hspan, hli', g0, hg0_ne, hsum_single, hnorm_le⟩

/-- Two linearly independent integer bases with the same `ℤ`-span have the same full Gram
determinant `gramPrefixDet _ n`. -/
theorem gramPrefixDet_eq_of_span_eq {n m : ℕ} {b b' : Fin n → Fin m → ℤ}
    (hli' : LinearIndependent ℝ (fun i ↦ intToEuclidean (b' i)))
    (hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b)) :
    gramPrefixDet (fun i ↦ intToEuclidean (b' i)) n =
      gramPrefixDet (fun i ↦ intToEuclidean (b i)) n := by
  -- Express each `b' i` as an integer combination of `b`, and vice versa.
  have hmem1 : ∀ i : Fin n, ∃ u : Fin n → ℤ, ∑ j : Fin n, u j • b j = b' i := fun i ↦ by
    have h : b' i ∈ Submodule.span ℤ (Set.range b) := by
      rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp h
  have hmem2 : ∀ i : Fin n, ∃ v : Fin n → ℤ, ∑ j : Fin n, v j • b' j = b i := fun i ↦ by
    have h : b i ∈ Submodule.span ℤ (Set.range b') := by
      rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp h
  choose U hU using hmem1
  choose V hV using hmem2
  let MU : Matrix (Fin n) (Fin n) ℤ := Matrix.of U
  let MV : Matrix (Fin n) (Fin n) ℤ := Matrix.of V
  have hUV : MU * MV = 1 := by
    ext i k
    have hcomb : ∑ l : Fin n, ((MU * MV) i l : ℝ) • intToEuclidean (b' l) =
        intToEuclidean (b' i) := by
      have h1 : intToEuclidean (b' i) = ∑ j : Fin n, (U i j : ℝ) • intToEuclidean (b j) := by
        have := congrArg (intToEuclidean (m := m)) (hU i)
        simp only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at this
        exact this.symm
      have h2 : ∀ j : Fin n, intToEuclidean (b j) =
          ∑ l : Fin n, (V j l : ℝ) • intToEuclidean (b' l) := fun j ↦ by
        have := congrArg (intToEuclidean (m := m)) (hV j)
        simp only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at this
        exact this.symm
      rw [h1]
      simp_rw [h2, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [MU, MV, Matrix.mul_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
    have hdiff : ∑ l : Fin n, (((MU * MV) i l : ℝ) - ((1 : Matrix (Fin n) (Fin n) ℤ) i l : ℝ)) •
        intToEuclidean (b' l) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [hcomb]
      have h1 : ∑ l : Fin n, ((1 : Matrix (Fin n) (Fin n) ℤ) i l : ℝ) • intToEuclidean (b' l) =
          intToEuclidean (b' i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [hl.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hli' _ hdiff k
    have heqR : ((MU * MV) i k : ℝ) = ((1 : Matrix (Fin n) (Fin n) ℤ) i k : ℝ) :=
      sub_eq_zero.mp hzero
    exact_mod_cast heqR
  have hdet_sq : (MU.det : ℝ) ^ 2 = 1 := by
    have h1 : MU.det * MV.det = 1 := by
      rw [← Matrix.det_mul, hUV, Matrix.det_one]
    have h2 : MU.det = 1 ∨ MU.det = -1 :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 |>.imp And.left And.left
    rcases h2 with h | h <;> rw [h] <;> norm_num
  have hgram_eq : Matrix.gram ℝ (fun i ↦ intToEuclidean (b' i)) =
      (MU.map (Int.cast : ℤ → ℝ)) * Matrix.gram ℝ (fun i ↦ intToEuclidean (b i)) *
        (MU.map (Int.cast : ℤ → ℝ))ᵀ := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, MU,
      Matrix.of_apply]
    have hi : intToEuclidean (b' i) = ∑ p : Fin n, (U i p : ℝ) • intToEuclidean (b p) := by
      have := congrArg (intToEuclidean (m := m)) (hU i)
      simp only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at this
      exact this.symm
    have hj : intToEuclidean (b' j) = ∑ q : Fin n, (U j q : ℝ) • intToEuclidean (b q) := by
      have := congrArg (intToEuclidean (m := m)) (hU j)
      simp only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at this
      exact this.symm
    rw [hi, hj, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [gramPrefixDet_eq_det _ le_rfl, gramPrefixDet_eq_det _ le_rfl]
  have hcast : ∀ f : Fin n → EuclideanSpace ℝ (Fin m), f ∘ Fin.castLE (le_refl n) = f := fun _ ↦ rfl
  rw [hcast, hcast, hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdet_map : (MU.map (Int.cast : ℤ → ℝ)).det = (MU.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det MU).symm
  rw [hdet_map]
  linear_combination (Matrix.gram ℝ (fun i ↦ intToEuclidean (b i))).det * hdet_sq

/-- If two linearly independent integer bases `b` and `b'` agree on `0 .. start - 1` and have
the same `ℤ`-span, then `b'` is projected-shortest at `start` iff
`‖b'*_start‖ ^ 2 ≤ projNormSq b start z` for all `z : Fin n → ℤ` with `∃ s ≥ start, z s ≠ 0`. -/
theorem projected_shortest_iff_of_span_eq {n m start : ℕ} (hstart : start < n)
    {b b' : Fin n → Fin m → ℤ}
    (hli : LinearIndependent ℝ (fun i ↦ intToEuclidean (b i)))
    (hli' : LinearIndependent ℝ (fun i ↦ intToEuclidean (b' i)))
    (hpref : ∀ j : Fin n, j.val < start → b' j = b j)
    (hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b)) :
    (∀ z' : Fin n → ℤ, (∃ s : Fin n, start ≤ s.val ∧ z' s ≠ 0) →
      ‖gramSchmidt ℝ (fun i ↦ intToEuclidean (b' i)) ⟨start, hstart⟩‖ ^ 2 ≤
        projNormSq (fun i ↦ intToEuclidean (b' i)) start z') ↔
    (∀ z : Fin n → ℤ, (∃ s : Fin n, start ≤ s.val ∧ z s ≠ 0) →
      ‖gramSchmidt ℝ (fun i ↦ intToEuclidean (b' i)) ⟨start, hstart⟩‖ ^ 2 ≤
        projNormSq (fun i ↦ intToEuclidean (b i)) start z) := by
  let bR := fun i : Fin n ↦ intToEuclidean (b i)
  let b'R := fun i : Fin n ↦ intToEuclidean (b' i)
  have hprefR : ∀ j : Fin n, j.val < start → b'R j = bR j := fun j hj ↦ by
    dsimp only [bR, b'R]; rw [hpref j hj]
  -- Helper: any vector `v ∈ span_ℤ(b)` has `∃ s ≥ start, z s ≠ 0` iff `v ∉ span_ℝ{b_j | j <
  -- start}`.
  have htransfer : ∀ (c c' : Fin n → Fin m → ℤ)
      (hlic : LinearIndependent ℝ (fun i ↦ intToEuclidean (c i)))
      (hlic' : LinearIndependent ℝ (fun i ↦ intToEuclidean (c' i)))
      (hp : ∀ j : Fin n, j.val < start → c' j = c j)
      (hs : Submodule.span ℤ (Set.range c') = Submodule.span ℤ (Set.range c))
      (z : Fin n → ℤ) (hz : ∃ s : Fin n, start ≤ s.val ∧ z s ≠ 0),
      ∃ z' : Fin n → ℤ, (∃ s : Fin n, start ≤ s.val ∧ z' s ≠ 0) ∧
        projNormSq (fun i ↦ intToEuclidean (c' i)) start z' =
          projNormSq (fun i ↦ intToEuclidean (c i)) start z := by
    intro c c' hlic hlic' hp hs z hz
    have hmem : (∑ s : Fin n, z s • c s) ∈ Submodule.span ℤ (Set.range c') := by
      rw [hs]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ (z s) (Submodule.subset_span ⟨s,
        rfl⟩)
    obtain ⟨z', hz'eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    have hvecR : ∑ s : Fin n, (z' s : ℝ) • intToEuclidean (c' s) =
        ∑ s : Fin n, (z s : ℝ) • intToEuclidean (c s) := by
      have h := congrArg (intToEuclidean (m := m)) hz'eq
      simpa only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] using h
    have hproj_eq : projNormSq (fun i ↦ intToEuclidean (c' i)) start z' =
        projNormSq (fun i ↦ intToEuclidean (c i)) start z := by
      rw [projNormSq_eq_projNormSqR, projNormSq_eq_projNormSqR,
        projNormSqR_eq_orthTailNormSq hlic', projNormSqR_eq_orthTailNormSq hlic, hvecR]
      exact orthTailNormSq_eq_of_prefix_eq (fun j hj ↦ congrArg intToEuclidean (hp j hj)) _
    have hz'_nz : ∃ s : Fin n, start ≤ s.val ∧ z' s ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : projNormSq (fun i ↦ intToEuclidean (c' i)) start z' = 0 := by
        rw [projNormSq_eq_projNormSqR, projNormSqR_eq_sum]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrg : start ≤ r.val := (Finset.mem_filter.mp hr).2
        rw [projCoordR_eq_add_sum]
        have h1 : z' r = 0 := hall r hrg
        have h2 : ∑ s ∈ Finset.Ioi r,
            gramSchmidtCoeff ℝ (fun i ↦ intToEuclidean (c' i)) s r * (z' s : ℝ) = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by
            rw [hall s (le_trans hrg (le_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hs))))]; simp
        rw [h1, h2]; simp
      obtain ⟨r, _, hr_le⟩ := norm_sq_gramSchmidt_le_projNormSq (fun i ↦ intToEuclidean (c i))
        start z hz
      have hpos : 0 < ‖gramSchmidt ℝ (fun i ↦ intToEuclidean (c i)) r‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero r hlic))
      linarith
    exact ⟨z', hz'_nz, hproj_eq⟩
  constructor
  · intro h z hz
    obtain ⟨z', hz', hpeq⟩ := htransfer b b' hli hli' hpref hspan z hz
    rw [← hpeq]; exact h z' hz'
  · intro h z' hz'
    obtain ⟨z, hz, hpeq⟩ := htransfer b' b hli' hli (fun j hj ↦ (hpref j hj).symm) hspan.symm z' hz'
    rw [← hpeq]; exact h z hz

end UnimodularPrimitiveInsertion

end Papers.arxiv_2409_03681
