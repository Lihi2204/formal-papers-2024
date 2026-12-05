module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.MarriottWatrousSpectral
public import CslibFrontier.Computability.Circuit.Quantum.Controlled

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Reversible `Π₀` Check and Alternating Measurement Circuit for Marriott–Watrous Amplification

Constructs Bennett uncomputation (`classicalRun_uncompute_cnot`), the reversible `Π₀` subspace
membership check (`checkP0Codes`), the alternating measurement circuit (`mwAlternatingCodes`), and
the agreement-bit extractor (`mwMatchCodes`), proving `eval_mwCopy_alternating` in pure `GateCode`.

## Main definitions

* `Papers.arxiv_2411_02602.checkP0Codes`: reversible `Π₀` membership test with uncomputed scratch.
* `Papers.arxiv_2411_02602.mwAlternatingCodes`: `L`-round alternating `(U, Π_acc, U†, Π₀)`
  circuit.
* `Papers.arxiv_2411_02602.mwCopyXCodes`: input-copying CNOT bank.
* `Papers.arxiv_2411_02602.mwMatchCodes`: reversible agreement-bit computation
  `e_t = (b_t == b_{t-1})`.

## Main results

* `Papers.arxiv_2411_02602.classicalRun_uncompute_cnot`: general Bennett uncomputation lemma.
* `Papers.arxiv_2411_02602.eval_mwCopy_alternating`: exact state evolution of `mwCopyXCodes ++
  mwAlternatingCodes` matching the operator-level branches `mwBranch`.

## References

* Chris Marriott and John Watrous, *Quantum Arthur–Merlin games*, Computational Complexity 14(2),
  122–152 (2005).
* Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı,
  *Quantum Approximate Counting with Additive Error: Hardness and Optimality*, `arXiv:2411.02602`.
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity
open GateCode Turing.MultiTapeTM
open Finset Module
open scoped InnerProductSpace

/-! ### Part 3: Bennett uncomputation, reversible `Π₀` check, and `strongAmplify` -/

section StrongAmplifyCircuit

/-- **Bennett uncomputation of a classical CNOT readout**: if a classical circuit `C` neither
targets nor reads wire `tgt`, then `C ++ [CNOT(flag → tgt)] ++ C.reverse` leaves
every wire other than `tgt` unchanged and XORs `readBit (classicalRun C Y) flag` into `tgt`. -/
theorem classicalRun_uncompute_cnot {N : ℕ} {C : List GateCode} {flag tgt : ℕ}
    (hC : IsClassical N C) (htgt : tgt < N)
    (hno : ∀ g ∈ C, g.2.1 ≠ tgt ∧ tgt ∉ g.2.2) (Y : Fin N → Bool) :
    classicalRun (C ++ [(false, tgt, [flag])] ++ C.reverse) Y =
      Function.update Y ⟨tgt, htgt⟩ (Y ⟨tgt, htgt⟩ ^^ readBit (classicalRun C Y) flag) := by
  let e : Fin 1 ↪ Fin N := ⟨fun _ => ⟨tgt, htgt⟩, fun i j _ => Subsingleton.elim i j⟩
  set Z := classicalRun C Y
  have hstep : classicalRun [(false, tgt, [flag])] Z =
      glue e (fun _ => Z ⟨tgt, htgt⟩ ^^ readBit Z flag) Z := by
    refine funext_readBit fun c => ?_
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
      GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
    by_cases hct : c = tgt
    · rw [hct, readBit_of_lt _ htgt, readBit_of_lt _ htgt]
      have : (⟨tgt, htgt⟩ : Fin N) = e 0 := rfl
      rw [this, glue_apply_emb]
      simp [htgt]
    · simp only [hct, false_and, decide_false, Bool.false_and, Bool.xor_false]
      exact (readBit_glue_of_forall_ne e _ Z fun _ => Ne.symm hct).symm
  have hrev_comm :
      classicalRun C.reverse (glue e (fun _ => Z ⟨tgt, htgt⟩ ^^ readBit Z flag) Z) =
      glue e (fun _ => Z ⟨tgt, htgt⟩ ^^ readBit Z flag) (classicalRun C.reverse Z) :=
    classicalRun_glue e (fun g hg _ => (hno g (List.mem_reverse.mp hg)).1.symm)
      (fun g hg _ => (hno g (List.mem_reverse.mp hg)).2) _ Z
  have hrev_Z : classicalRun C.reverse Z = Y := by
    rw [← classicalUnrun_eq_classicalRun_reverse]
    exact classicalUnrun_classicalRun hC Y
  have hZ_tgt : Z ⟨tgt, htgt⟩ = Y ⟨tgt, htgt⟩ := by
    have := readBit_classicalRun_of_forall_ne (fun g hg => (hno g hg).1) Y
    simpa [Z, readBit_of_lt _ htgt] using this
  rw [classicalRun_append, classicalRun_append, hstep, hrev_comm, hrev_Z, hZ_tgt]
  funext q
  by_cases hq : q = ⟨tgt, htgt⟩
  · subst hq
    have : (⟨tgt, htgt⟩ : Fin N) = e 0 := rfl
    rw [this, glue_apply_emb, Function.update_self]
  · rw [glue_of_not e _ Y (fun _ h => hq h.symm), Function.update_of_ne hq]

/-- Forward phase of checking `AgreeOff (blockEmb n _) y x_copy`: computes `a_i` for the `k = m - w`
non-witness wires and their running prefix AND `p_k` at wire `s_base + 2 * (m - w)`. -/
@[expose] def checkP0Fwd (n w m x_base s_base : ℕ) : List GateCode :=
  [(false, s_base + (m - w), [])] ++
    ((List.range n).flatMap fun i =>
      [(false, s_base + i, []), (false, s_base + i, [i]), (false, s_base + i, [x_base + i])]) ++
    ((List.range (m - (n + w))).flatMap fun j =>
      [(false, s_base + n + j, []), (false, s_base + n + j, [n + w + j])]) ++
    ((List.range (m - w)).map fun t =>
      (false, s_base + (m - w) + t + 1, [s_base + (m - w) + t, s_base + t]))

/-- Complete reversible `Π₀` measurement into `tgt`, cleanly uncomputing all scratchpad wires. -/
@[expose] def checkP0Codes (n w m x_base s_base tgt : ℕ) : List GateCode :=
  checkP0Fwd n w m x_base s_base ++
    [(false, tgt, [s_base + 2 * (m - w)])] ++
    (checkP0Fwd n w m x_base s_base).reverse

private theorem isClassical_checkP0Fwd {n w m x_base s_base N : ℕ}
    (hnm : n + w ≤ m) (hmx : m ≤ x_base) (hxs : x_base + n ≤ s_base)
    (hsN : s_base + 2 * (m - w) + 1 ≤ N) :
    IsClassical N (checkP0Fwd n w m x_base s_base) := by
  unfold checkP0Fwd
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    refine ⟨rfl, by simp, by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]; omega
  · refine IsClassical.flatMap fun i hi => ?_
    have hi := List.mem_range.mp hi
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega
  · refine IsClassical.flatMap fun j hj => ?_
    have hj := List.mem_range.mp hj
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    have ht := List.mem_range.mp ht
    refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega

private theorem checkP0Fwd_avoids {n w m x_base s_base tgt : ℕ}
    (hnm : n + w ≤ m) (hmx : m ≤ x_base)
    (htgt_lo : x_base + n ≤ tgt) (htgt_hi : tgt < s_base ∨ s_base + 2 * (m - w) + 1 ≤ tgt) :
    ∀ g ∈ checkP0Fwd n w m x_base s_base, g.2.1 ≠ tgt ∧ tgt ∉ g.2.2 := by
  intro g hg
  unfold checkP0Fwd at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · simp only [List.mem_singleton] at hg; subst hg; simp; omega
      · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
        have hi := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> simp <;> omega
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      have hj := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp <;> omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    have ht := List.mem_range.mp ht
    simp; omega

private theorem isClassical_checkP0Codes {n w m x_base s_base tgt N : ℕ}
    (hnm : n + w ≤ m) (hmx : m ≤ x_base) (hxs : x_base + n ≤ s_base)
    (hsN : s_base + 2 * (m - w) + 1 ≤ N)
    (htgt_hi : tgt < s_base ∨ s_base + 2 * (m - w) + 1 ≤ tgt)
    (htgtN : tgt < N) :
    IsClassical N (checkP0Codes n w m x_base s_base tgt) := by
  have hfwd := isClassical_checkP0Fwd hnm hmx hxs hsN
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hfwd, ?_⟩, hfwd.reverse⟩
  intro g hg
  simp only [List.mem_singleton] at hg; subst hg
  refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega

/-- Exact semantics of `checkP0Fwd`: when scratchpad wires `s_base .. s_base + 2*(m - w)` start at
`false` and `x_copy` holds `x`, wire `s_base + 2*(m - w)` becomes `true` iff `y` agrees with
`inputState m x` off `blockEmb n hnm`. -/
private theorem readBit_classicalRun_checkP0Fwd {n w m x_base s_base N : ℕ}
    (hnm : n + w ≤ m) (hmx : m ≤ x_base) (hxs : x_base + n ≤ s_base)
    (hsN : s_base + 2 * (m - w) + 1 ≤ N) (x : List Bool) (hx : x.length = n)
    (Y : Fin N → Bool)
    (hxcopy : ∀ i < n, readBit Y (x_base + i) = x.getD i false)
    (hzero : ∀ r < 2 * (m - w) + 1, readBit Y (s_base + r) = false) :
    readBit (classicalRun (checkP0Fwd n w m x_base s_base) Y) (s_base + 2 * (m - w)) =
      decide (AgreeOff (blockEmb n hnm)
        (Y ∘ blockEmb 0 (by omega : 0 + m ≤ N)) (inputState m x)) := by
  set k := m - w
  -- Part 1: p_0 = true
  set Y1 := classicalRun [(false, s_base + k, [])] Y
  have hY1 (c : ℕ) : readBit Y1 c = if c = s_base + k then true else readBit Y c := by
    simp only [Y1, classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
      GateCode.controls_mk, List.all_nil, Bool.and_true]
    by_cases hc : c = s_base + k
    · subst hc
      have hlt : s_base + k < N := by omega
      simp [hlt, hzero k (by omega)]
    · simp [hc]
  -- Part 2: compute a_i for i < n
  set C2 := (List.range n).flatMap fun i =>
      [(false, s_base + i, []), (false, s_base + i, [i]), (false, s_base + i, [x_base + i])]
  set Y2 := classicalRun C2 Y1
  have hY2_a : ∀ i < n, readBit Y2 (s_base + i) = (readBit Y i == x.getD i false) := by
    have haux : ∀ r ≤ n,
        ∀ c, readBit (classicalRun ((List.range r).flatMap fun i =>
          [(false, s_base + i, []), (false, s_base + i, [i]),
            (false, s_base + i, [x_base + i])]) Y1) c =
          if h : s_base ≤ c ∧ c < s_base + r then
            (readBit Y (c - s_base) == x.getD (c - s_base) false)
          else readBit Y1 c := by
      intro r hr
      induction r with
      | zero =>
        intro c
        rw [List.range_zero, List.flatMap_nil, classicalRun_nil,
          dite_eq_right (by omega : ¬ (s_base ≤ c ∧ c < s_base + 0))]
      | succ r ih =>
        intro c
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
        set Z := classicalRun ((List.range r).flatMap fun i =>
          [(false, s_base + i, []), (false, s_base + i, [i]), (false, s_base + i, [x_base + i])]) Y1
        have hZ := ih (by omega)
        simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
          GateCode.controls_mk, List.all_nil, List.all_cons, Bool.and_true]
        by_cases hcr : c = s_base + r
        · subst hcr
          rw [dite_eq_left (by omega : s_base ≤ s_base + r ∧ s_base + r < s_base + (r + 1))]
          have hs_lt : s_base + r < N := by omega
          have hZr : readBit Z (s_base + r) = false := by
            rw [hZ, dite_eq_right (by omega), hY1, ite_eq_right (by omega), hzero r (by omega)]
          have hZi : readBit Z r = readBit Y r := by
            rw [hZ, dite_eq_right (by omega), hY1, ite_eq_right (by omega)]
          have hZx : readBit Z (x_base + r) = x.getD r false := by
            rw [hZ, dite_eq_right (by omega), hY1, ite_eq_right (by omega), hxcopy r (by omega)]
          have hne1 : r ≠ s_base + r := by omega
          have hne2 : x_base + r ≠ s_base + r := by omega
          simp only [hs_lt, and_self, decide_true, hne1, hne2, false_and, decide_false,
            Bool.false_and, Bool.xor_false, Bool.true_and, hZr, hZi, hZx, Nat.add_sub_cancel_left]
          cases readBit Y r <;> cases x.getD r false <;> rfl
        · simp only [hcr, false_and, decide_false, Bool.false_and, Bool.xor_false, hZ]
          by_cases h1 : s_base ≤ c ∧ c < s_base + r
          · rw [dite_eq_left h1, dite_eq_left (by omega : s_base ≤ c ∧ c < s_base + (r + 1))]
          · rw [dite_eq_right h1, dite_eq_right (by omega : ¬ (s_base ≤ c ∧ c < s_base + (r + 1)))]
    intro i hi
    have := haux n le_rfl (s_base + i)
    rw [dite_eq_left (by omega : s_base ≤ s_base + i ∧ s_base + i < s_base + n),
      Nat.add_sub_cancel_left] at this
    exact this
  have hY2_other : ∀ c, (c < s_base ∨ s_base + n ≤ c) → readBit Y2 c = readBit Y1 c := fun c hc =>
    readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have hi := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> (change s_base + i ≠ c; omega)) Y1
  -- Part 3: compute a_{n + j} for j < m - (n + w)
  set C3 := (List.range (m - (n + w))).flatMap fun j =>
      [(false, s_base + n + j, []), (false, s_base + n + j, [n + w + j])]
  set Y3 := classicalRun C3 Y2
  have hY3_a : ∀ j < m - (n + w), readBit Y3 (s_base + n + j) = !(readBit Y (n + w + j)) := by
    have haux : ∀ r ≤ m - (n + w),
        ∀ c, readBit (classicalRun ((List.range r).flatMap fun j =>
          [(false, s_base + n + j, []), (false, s_base + n + j, [n + w + j])]) Y2) c =
          if h : s_base + n ≤ c ∧ c < s_base + n + r then !(readBit Y (n + w + (c - (s_base + n))))
          else readBit Y2 c := by
      intro r hr
      induction r with
      | zero =>
        intro c
        rw [List.range_zero, List.flatMap_nil, classicalRun_nil,
          dite_eq_right (by omega : ¬ (s_base + n ≤ c ∧ c < s_base + n + 0))]
      | succ r ih =>
        intro c
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
        set Z := classicalRun ((List.range r).flatMap fun j =>
          [(false, s_base + n + j, []), (false, s_base + n + j, [n + w + j])]) Y2
        have hZ := ih (by omega)
        simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
          GateCode.controls_mk, List.all_nil, List.all_cons, Bool.and_true]
        by_cases hcr : c = s_base + n + r
        · subst hcr
          rw [dite_eq_left
            (by omega : s_base + n ≤ s_base + n + r ∧ s_base + n + r < s_base + n + (r + 1))]
          have hs_lt : s_base + n + r < N := by omega
          have hZr : readBit Z (s_base + n + r) = false := by
            rw [hZ, dite_eq_right (by omega), hY2_other _ (Or.inr (by omega)),
              hY1, ite_eq_right (by omega),
              show s_base + n + r = s_base + (n + r) by omega, hzero (n + r) (by omega)]
          have hZw : readBit Z (n + w + r) = readBit Y (n + w + r) := by
            rw [hZ, dite_eq_right (by omega), hY2_other _ (Or.inl (by omega)),
              hY1, ite_eq_right (by omega)]
          have hne1 : n + w + r ≠ s_base + n + r := by omega
          simp only [hs_lt, and_self, decide_true, hne1, false_and, decide_false,
            Bool.xor_false, Bool.true_and, hZr, hZw, Nat.add_sub_cancel_left]
          cases readBit Y (n + w + r) <;> rfl
        · simp only [hcr, false_and, decide_false, Bool.false_and, Bool.xor_false, hZ]
          by_cases h1 : s_base + n ≤ c ∧ c < s_base + n + r
          · rw [dite_eq_left h1,
              dite_eq_left (by omega : s_base + n ≤ c ∧ c < s_base + n + (r + 1))]
          · rw [dite_eq_right h1,
              dite_eq_right (by omega : ¬ (s_base + n ≤ c ∧ c < s_base + n + (r + 1)))]
    intro j hj
    have := haux (m - (n + w)) le_rfl (s_base + n + j)
    rw [dite_eq_left
        (by omega : s_base + n ≤ s_base + n + j ∧ s_base + n + j < s_base + n + (m - (n + w))),
      Nat.add_sub_cancel_left] at this
    exact this
  have hY3_other : ∀ c, (c < s_base + n ∨ s_base + k ≤ c) → readBit Y3 c = readBit Y2 c :=
    fun c hc =>
    readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      have hj := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> (change s_base + n + j ≠ c; omega)) Y2
  -- Part 4: running prefix AND p_{t+1} = p_t && a_t
  have hY3_all_a (t : ℕ) (ht : t < k) :
      readBit Y3 (s_base + t) =
        if t < n then (readBit Y t == x.getD t false)
        else !(readBit Y (w + t)) := by
    by_cases htn : t < n
    · rw [ite_eq_left htn, hY3_other _ (Or.inl (by omega)), hY2_a t htn]
    · rw [ite_eq_right htn]
      have h1 : s_base + t = s_base + n + (t - n) := by omega
      have h2 : w + t = n + w + (t - n) := by omega
      rw [h1, h2]
      exact hY3_a (t - n) (by omega)
  have hY4 : ∀ r ≤ k,
      readBit (classicalRun ((List.range r).map fun t =>
        (false, s_base + k + t + 1, [s_base + k + t, s_base + t])) Y3) (s_base + k + r) =
      decide (∀ t < r, readBit Y3 (s_base + t) = true) ∧
      ∀ c, (c ≤ s_base + k ∨ s_base + k + r < c) →
        readBit (classicalRun ((List.range r).map fun t =>
          (false, s_base + k + t + 1, [s_base + k + t, s_base + t])) Y3) c = readBit Y3 c := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨?_, fun c _ => rfl⟩
      simp only [List.range_zero, List.map_nil, classicalRun_nil, Nat.add_zero, Nat.not_lt_zero,
        IsEmpty.forall_iff, implies_true, decide_true]
      rw [hY3_other _ (Or.inr le_rfl), hY2_other _ (Or.inr (by omega)), hY1, ite_eq_left rfl]
    | succ r ih =>
      obtain ⟨ih_p, ih_o⟩ := ih (by omega)
      set Z := classicalRun ((List.range r).map fun t =>
        (false, s_base + k + t + 1, [s_base + k + t, s_base + t])) Y3
      rw [List.range_succ, List.map_append, List.map_singleton, classicalRun_append]
      have hstep (c : ℕ) :
          readBit (classicalRun [(false, s_base + k + r + 1, [s_base + k + r, s_base + r])] Z) c =
          if c = s_base + k + r + 1 then
            readBit Z (s_base + k + r + 1) ^^ (readBit Z (s_base + k + r) && readBit Z (s_base + r))
          else readBit Z c := by
        simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
          GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
        by_cases hc : c = s_base + k + r + 1
        · subst hc
          have hlt : s_base + k + r + 1 < N := by omega
          simp [hlt]
        · simp [hc]
      refine ⟨?_, fun c hc => ?_⟩
      · rw [show s_base + k + (r + 1) = s_base + k + r + 1 by omega, hstep, ite_eq_left rfl]
        have hZnext : readBit Z (s_base + k + r + 1) = false := by
          rw [ih_o _ (Or.inr (by omega)), hY3_other _ (Or.inr (by omega)),
            hY2_other _ (Or.inr (by omega)), hY1, ite_eq_right (by omega),
            show s_base + k + r + 1 = s_base + (k + r + 1) by omega, hzero _ (by omega)]
        have hZa : readBit Z (s_base + r) = readBit Y3 (s_base + r) :=
          ih_o _ (Or.inl (by omega))
        rw [hZnext, Bool.false_xor, ih_p, hZa]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hall, hr'⟩ t ht
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
          · exact hall t hlt
          · exact hr'
        · intro hall
          exact ⟨fun t ht => hall t (by omega), hall r (by omega)⟩
      · rw [hstep, ite_eq_right (by omega), ih_o c (by omega)]
  -- Combine all 4 parts
  have hfinal : readBit (classicalRun (checkP0Fwd n w m x_base s_base) Y) (s_base + 2 * k) =
      decide (∀ t < k, readBit Y3 (s_base + t) = true) := by
    unfold checkP0Fwd
    rw [classicalRun_append, classicalRun_append, classicalRun_append,
      show s_base + 2 * k = s_base + k + k by omega]
    exact (hY4 k le_rfl).1
  rw [hfinal, decide_eq_decide]
  constructor
  · intro hall j hj
    have hjm : (j : ℕ) < m := j.2
    have hnot : (j : ℕ) < n ∨ n + w ≤ (j : ℕ) := by
      by_contra hmid
      push Not at hmid
      exact hj ⟨(j : ℕ) - n, by omega⟩ (Fin.ext (by change (j : ℕ) - n + n = (j : ℕ); omega))
    have hread_j : (Y ∘ blockEmb 0 (by omega : 0 + m ≤ N)) j = readBit Y (j : ℕ) := by
      simp [blockEmb, readBit_of_lt _ (by omega : (j : ℕ) < N)]
    rw [hread_j]
    rcases hnot with hjn | hjw
    · have h := hall (j : ℕ) (by omega)
      rw [hY3_all_a (j : ℕ) (by omega), ite_eq_left hjn, beq_iff_eq] at h
      exact h
    · have h := hall ((j : ℕ) - w) (by omega)
      rw [hY3_all_a ((j : ℕ) - w) (by omega), ite_eq_right (by omega),
        show w + ((j : ℕ) - w) = (j : ℕ) by omega, Bool.not_eq_true'] at h
      rw [h, inputState, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  · intro hagree t ht
    rw [hY3_all_a t ht]
    by_cases htn : t < n
    · rw [ite_eq_left htn, beq_iff_eq]
      have hj : ∀ i : Fin w, blockEmb n hnm i ≠ ⟨t, by omega⟩ := by
        intro i hi
        have := congrArg Fin.val hi
        change (i : ℕ) + n = t at this
        omega
      have h := hagree ⟨t, by omega⟩ hj
      simpa [blockEmb, readBit_of_lt _ (by omega : t < N), inputState] using h
    · rw [ite_eq_right htn, Bool.not_eq_true']
      have hj : ∀ i : Fin w, blockEmb n hnm i ≠ ⟨w + t, by omega⟩ := by
        intro i hi
        have := congrArg Fin.val hi
        change (i : ℕ) + n = w + t at this
        omega
      have h := hagree ⟨w + t, by omega⟩ hj
      have hzero_in : inputState m x ⟨w + t, by omega⟩ = false := by
        rw [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by dsimp only; omega)]
        rfl
      simpa [blockEmb, readBit_of_lt _ (by omega : w + t < N), hzero_in] using h

/-- Exact circuit codes for `L` alternating Marriott–Watrous measurement rounds on active register
`0..m-1`, input backup `x_base..x_base+n-1`, record wires `r_base..r_base+L-1`, and reusable
scratchpad `s_base..s_base+2*(m-w)`. -/
@[expose] def mwAlternatingCodes (n w m x_base r_base s_base : ℕ) (gs : List GateCode) (L : ℕ) :
    List GateCode :=
  (List.range L).flatMap fun t =>
    if t % 2 = 0 then
      gs ++ [(false, r_base + t, [0])]
    else
      gs.reverse ++ checkP0Codes n w m x_base s_base (r_base + t)

/-- Copy `x` from `0..n-1` into backup `x_base..x_base+n-1`. -/
@[expose] def mwCopyXCodes (n x_base : ℕ) : List GateCode :=
  (List.range n).map fun i => (false, x_base + i, [i])

/-- Compute agreement bits `e_0, ..., e_{L-1}` into `e_base..e_base+L-1` from record wires
`r_base..r_base+L-1`. -/
@[expose] def mwMatchCodes (r_base e_base L : ℕ) : List GateCode :=
  (List.range L).flatMap fun t =>
    if t = 0 then
      [(false, e_base, [r_base])]
    else
      [(false, e_base + t, []), (false, e_base + t, [r_base + t]),
        (false, e_base + t, [r_base + (t - 1)])]

private theorem gateCode_shift_zero (g : GateCode) : GateCode.shift 0 g = g := by
  rcases g with ⟨b, t, cs⟩
  simp [GateCode.shift]

private theorem ofCodes_map_shift_zero {m N : ℕ} (hmN : 0 + m ≤ N) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    Circuit.ofCodes N gs = (Circuit.ofCodes m gs).mapWires (blockEmb 0 hmN) := by
  have hmap : gs.map (GateCode.shift 0) = gs := by
    clear hgs
    induction gs with
    | nil => rfl
    | cons g gs ih => rw [List.map_cons, gateCode_shift_zero, ih]
  have h := Circuit.ofCodes_map_shift (o := 0) hmN hgs
  rwa [hmap] at h

theorem wellFormed_mwAlternatingCodes {n w m x_base r_base s_base L N : ℕ}
    {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed m) (hm0 : 0 < m)
    (hnm : n + w ≤ m) (hmx : m ≤ x_base) (hxr : x_base + n ≤ r_base)
    (hrs : r_base + L ≤ s_base) (hsN : s_base + 2 * (m - w) + 1 ≤ N) :
    ∀ g ∈ mwAlternatingCodes n w m x_base r_base s_base gs L, g.WellFormed N := by
  intro g hg
  obtain ⟨t, ht, hg⟩ := List.mem_flatMap.mp hg
  have ht := List.mem_range.mp ht
  split_ifs at hg with hpar
  · rcases List.mem_append.mp hg with hg | hg
    · simpa [gateCode_shift_zero] using (hgs g hg).shift (o := 0) (N := N) (by omega)
    · simp only [List.mem_singleton] at hg; subst hg
      refine ⟨by simp, ?_, ?_⟩ <;> simp <;> omega
  · rcases List.mem_append.mp hg with hg | hg
    · simpa [gateCode_shift_zero] using
        (hgs g (List.mem_reverse.mp hg)).shift (o := 0) (N := N) (by omega)
    · exact (isClassical_checkP0Codes hnm hmx (by omega) hsN (Or.inl (by omega))
        (by omega) g hg).2

/-- Exact state after `mwCopyXCodes ++ mwAlternatingCodes`: superposition over `b : Fin L → Bool`
of `mwBranch V x L b ψ` on wires `0..m-1`, `x` on `x_base..x_base+n-1`, `b` on
`r_base..r_base+L-1`, and zeros elsewhere! -/
theorem eval_mwCopy_alternating (V : UniformVerifierFamily) (x : List Bool) (L N : ℕ)
    (hN : V.width x.length + x.length + L +
      2 * (V.width x.length - V.witnessLength x.length) + 1 ≤ N)
    (ψ : Qubits (V.witnessLength x.length)) :
    let n := x.length
    let m := V.width n
    let w := V.witnessLength n
    let x_base := m
    let r_base := m + n
    let s_base := m + n + L
    let baseX : Fin N → Bool := fun q =>
      if x_base ≤ (q : ℕ) ∧ (q : ℕ) < x_base + n then x.getD (q - x_base) false else false
    Circuit.eval (Circuit.ofCodes N
        (mwCopyXCodes n x_base ++ mwAlternatingCodes n w m x_base r_base s_base (V.gates n) L))
        (embedState (blockEmb n (by
          have := V.add_witnessLength_le x.length
          dsimp only [n, w]; omega : n + w ≤ N))
          (inputState N x) ψ) =
      ∑ b : Fin L → Bool,
        embedState (blockEmb 0 (by
          have := V.add_witnessLength_le x.length
          dsimp only [m, n]; omega : 0 + m ≤ N))
          (glue (blockEmb r_base (by
            have := V.add_witnessLength_le x.length
            dsimp only [r_base, m, n]; omega : r_base + L ≤ N))
            b baseX)
          (mwBranch V x L b ψ) := by
  dsimp only
  let n := x.length
  let m := V.width n
  let w := V.witnessLength n
  let x_base := m
  let r_base := m + n
  let s_base := m + n + L
  have hN' : m + n + L + 2 * (m - w) + 1 ≤ N := hN
  have hnm : n + w ≤ m := V.add_witnessLength_le n
  have hm0 : 0 < m := V.width_pos n
  let baseX : Fin N → Bool := fun q =>
    if x_base ≤ (q : ℕ) ∧ (q : ℕ) < x_base + n then x.getD (q - x_base) false else false
  -- Step 0: copying x into x_base..x_base+n-1
  have hcl_copy : IsClassical N (mwCopyXCodes n x_base) := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi := List.mem_range.mp hi
    refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega
  have hcopy_state :
      Circuit.eval (Circuit.ofCodes N (mwCopyXCodes n x_base))
        (embedState (blockEmb n (by omega : n + w ≤ N)) (inputState N x) ψ) =
      embedState (blockEmb 0 (by omega : 0 + m ≤ N)) baseX
        (embedState (V.witnessQubits n) (inputState m x) ψ) := by
    rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl_copy,
      embedState_ket, embedState_ket]
    congr 1
    -- Show classicalRun (mwCopyXCodes n x_base) (glue (blockEmb n _) z (inputState N x))
    --   = glue (blockEmb 0 _) (glue (V.witnessQubits n) z (inputState m x)) baseX
    congr 1
    have hnodup : ((mwCopyXCodes n x_base).map fun g => g.2.1).Nodup := by
      simp only [mwCopyXCodes, List.map_map, Function.comp_def]
      exact List.nodup_range.map fun i j h => by omega
    have hdisj : ∀ g ∈ mwCopyXCodes n x_base, ∀ g' ∈ mwCopyXCodes n x_base, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
      have hi := List.mem_range.mp hi; have hj := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    refine funext_readBit fun c => ?_
    by_cases hcx : x_base ≤ c ∧ c < x_base + n
    · have hmem : ((false, x_base + (c - x_base), [c - x_base]) : GateCode) ∈
          mwCopyXCodes n x_base :=
        List.mem_map.mpr ⟨c - x_base, List.mem_range.mpr (by omega), rfl⟩
      have hrun := readBit_classicalRun_of_mem (m := N) (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
        simp only [GateCode.target_mk]; omega) hnodup hdisj
        (glue (blockEmb n (by omega : n + w ≤ N)) z (inputState N x)) hmem
      have hceq : x_base + (c - x_base) = c := by omega
      rw [hceq] at hrun
      rw [hrun]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true]
      have h0 : readBit (glue (blockEmb n (by omega : n + w ≤ N)) z (inputState N x)) c =
          false := by
        rw [readBit_of_lt _ (by omega), glue_blockEmb_apply,
          dite_eq_right (by dsimp only; omega), inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by dsimp only [n]; omega)]
        rfl
      have h1 : readBit (glue (blockEmb n (by omega : n + w ≤ N)) z (inputState N x)) (c - x_base) =
          x.getD (c - x_base) false := by
        rw [readBit_of_lt _ (by omega), glue_blockEmb_apply,
          dite_eq_right (by dsimp only; omega)]
        rfl
      rw [h0, h1, Bool.false_xor, readBit_of_lt _ (by omega), glue_blockEmb_apply,
        dite_eq_right (by dsimp only; omega)]
      simp only [baseX, ite_eq_left hcx]
    · rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
        change x_base + i ≠ c; omega)]
      by_cases hcN : c < N
      · rw [readBit_of_lt _ hcN, readBit_of_lt _ hcN, glue_blockEmb_apply, glue_blockEmb_apply]
        by_cases hcm : 0 ≤ c ∧ c < 0 + m
        · rw [dite_eq_left hcm, UniformVerifierFamily.witnessQubits, glue_blockEmb_apply]
          by_cases hcw : n ≤ c ∧ c < n + w
          · rw [dite_eq_left hcw, dite_eq_left (by simp; omega)]
            congr 1
          · rw [dite_eq_right hcw, dite_eq_right (by simp; omega)]
            simp [inputState]
        · rw [dite_eq_right hcm, dite_eq_right (by dsimp only; omega)]
          simp only [baseX, ite_eq_right hcx, inputState, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by dsimp only [n] at *; omega)]
          rfl
      · rw [readBit_of_le _ (not_lt.mp hcN), readBit_of_le _ (not_lt.mp hcN)]
  -- Step 1: induction on k ≤ L for mwAlternatingCodes ... k
  have hind : ∀ (k : ℕ) (hk : k ≤ L),
      Circuit.eval (Circuit.ofCodes N (mwAlternatingCodes n w m x_base r_base s_base (V.gates n) k))
        (embedState (blockEmb 0 (by omega : 0 + m ≤ N)) baseX
          (embedState (V.witnessQubits n) (inputState m x) ψ)) =
      ∑ b : Fin k → Bool,
        embedState (blockEmb 0 (by omega : 0 + m ≤ N))
          (glue (blockEmb r_base (by omega : r_base + k ≤ N)) b baseX)
          (mwBranch V x k b ψ) := by
    intro k hk
    induction k with
    | zero =>
      simp only [mwAlternatingCodes, List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil,
        Circuit.eval_nil, mwBranch_zero, Fintype.sum_unique]
      refine congrArg (fun bg => embedState (blockEmb 0 (by omega : 0 + m ≤ N)) bg _) ?_
      funext q
      rw [glue_blockEmb_apply, dite_eq_right (by omega)]
    | succ k ih =>
      rw [mwAlternatingCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        Circuit.ofCodes_append, Circuit.eval_append]
      change Circuit.eval _ (Circuit.eval (Circuit.ofCodes N
        (mwAlternatingCodes n w m x_base r_base s_base (V.gates n) k)) _) = _
      rw [ih (by omega), map_sum]
      rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      set Xb := glue (blockEmb r_base (by omega : r_base + k ≤ N)) b baseX
      have hXb_upd (c : Bool) :
          Function.update Xb ⟨r_base + k, by omega⟩ c =
          glue (blockEmb r_base (by omega : r_base + (k + 1) ≤ N)) (Fin.snoc b c) baseX := by
        funext q
        by_cases hq : (q : ℕ) = r_base + k
        · have hqf : q = ⟨r_base + k, by omega⟩ := Fin.ext hq
          rw [hqf, Function.update_self, glue_blockEmb_apply, dite_eq_left (by omega)]
          have : (⟨r_base + k - r_base, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
          rw [this, Fin.snoc_last]
        · rw [Function.update_of_ne (fun h => hq (congrArg Fin.val h))]
          dsimp only [Xb]
          rw [glue_blockEmb_apply, glue_blockEmb_apply]
          by_cases h1 : r_base ≤ (q : ℕ) ∧ (q : ℕ) < r_base + k
          · rw [dite_eq_left h1,
              dite_eq_left (by omega : r_base ≤ (q : ℕ) ∧ (q : ℕ) < r_base + (k + 1))]
            have : (⟨(q : ℕ) - r_base, by omega⟩ : Fin (k + 1)) =
                Fin.castSucc ⟨(q : ℕ) - r_base, by omega⟩ := rfl
            rw [this, Fin.snoc_castSucc]
          · rw [dite_eq_right h1,
              dite_eq_right (by omega : ¬ (r_base ≤ (q : ℕ) ∧ (q : ℕ) < r_base + (k + 1)))]
      have hXb_rk : Xb ⟨r_base + k, by omega⟩ = false := by
        dsimp only [Xb]
        rw [glue_blockEmb_apply, dite_eq_right (by dsimp only; omega)]
        dsimp only [baseX]
        rw [ite_eq_right (by omega)]
      split_ifs with hpar
      · -- Even step k: apply U, then CNOT(0 → r_base + k)
        have hVmap : Circuit.ofCodes N (V.gates n) =
            (Circuit.ofCodes m (V.gates n)).mapWires (blockEmb 0 (by omega : 0 + m ≤ N)) :=
          ofCodes_map_shift_zero (by omega : 0 + m ≤ N) (V.wellFormed n)
        have hcl_cnot : IsClassical N [(false, r_base + k, [0])] := by
          intro g hg; simp only [List.mem_singleton] at hg; subst hg
          refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega
        rw [Circuit.ofCodes_append, Circuit.eval_append, hVmap, Circuit.eval_mapWires_embedState]
        set φ := Circuit.eval (Circuit.ofCodes m (V.gates n)) (mwBranch V x k b ψ)
        rw [Fintype.sum_bool]
        -- Expand φ = proj_true φ + proj_false φ
        have hsplit : φ =
            projOutcomes (fun y : Fin m → Bool => y ⟨0, hm0⟩ = true) φ +
            projOutcomes (fun y : Fin m → Bool => y ⟨0, hm0⟩ = false) φ := by
          ext y; simp only [WithLp.ofLp_add, Pi.add_apply, projOutcomes_apply]
          cases y ⟨0, hm0⟩ <;> simp
        have hbranch_cnot (c : Bool) :
            Circuit.eval (Circuit.ofCodes N [(false, r_base + k, [0])])
              (embedState (blockEmb 0 (by omega : 0 + m ≤ N)) Xb
                (projOutcomes (fun y : Fin m → Bool => y ⟨0, hm0⟩ = c) φ)) =
            embedState (blockEmb 0 (by omega : 0 + m ≤ N))
              (Function.update Xb ⟨r_base + k, by omega⟩ c)
              (projOutcomes (fun y : Fin m → Bool => y ⟨0, hm0⟩ = c) φ) := by
          rw [embedState_eq_sum, embedState_eq_sum, map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_smul, projOutcomes_apply]
          by_cases hy : y ⟨0, hm0⟩ = c
          · rw [ite_eq_left hy, Circuit.eval_ofCodes_ket hcl_cnot]
            congr 2
            refine funext_readBit fun q => ?_
            simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
              GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
            by_cases hq : q = r_base + k
            · subst hq
              have hlt : r_base + k < N := by omega
              have h0 : readBit (glue (blockEmb 0 (by omega : 0 + m ≤ N)) y Xb) 0 = c := by
                rw [readBit_of_lt _ (by omega : 0 < N)]
                have : (⟨0, by omega⟩ : Fin N) = blockEmb 0 (by omega : 0 + m ≤ N) ⟨0, hm0⟩ := rfl
                rw [this, glue_apply_emb, hy]
              have hr : readBit (glue (blockEmb 0 (by omega : 0 + m ≤ N)) y Xb) (r_base + k) =
                  false := by
                rw [readBit_of_lt _ hlt, glue_blockEmb_apply,
                  dite_eq_right (by dsimp only; omega), hXb_rk]
              rw [h0, hr, Bool.false_xor, readBit_of_lt _ hlt, glue_blockEmb_apply,
                dite_eq_right (by dsimp only; omega), Function.update_self]
              simp [hlt]
            · simp only [hq, false_and, decide_false, Bool.false_and, Bool.xor_false]
              by_cases hqN : q < N
              · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN,
                  glue_blockEmb_apply, glue_blockEmb_apply]
                split_ifs with h1
                · rfl
                · rw [Function.update_of_ne (fun h => hq (congrArg Fin.val h))]
              · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
          · rw [ite_eq_right hy]; simp
        conv_lhs => rw [hsplit, map_add, map_add]
        rw [hbranch_cnot true, hbranch_cnot false, hXb_upd true, hXb_upd false]
        simp only [Fin.snocEquiv_apply, mwBranch_succ, hpar, ↓reduceIte, Fin.init_snoc,
          Fin.snoc_last]
        rw [add_comm]
      · -- Odd step k: apply U†, then checkP0Codes
        have hVrev : Circuit.ofCodes N (V.gates n).reverse =
            (Circuit.ofCodes m (V.gates n).reverse).mapWires (blockEmb 0 (by omega : 0 + m ≤ N)) :=
          ofCodes_map_shift_zero (by omega : 0 + m ≤ N)
            (fun g hg => V.wellFormed n g (List.mem_reverse.mp hg))
        have hcl_p0 : IsClassical N (checkP0Codes n w m x_base s_base (r_base + k)) :=
          isClassical_checkP0Codes hnm (le_refl m) (by omega) (by omega)
            (Or.inl (by omega)) (by omega)
        rw [Circuit.ofCodes_append, Circuit.eval_append, hVrev, Circuit.eval_mapWires_embedState]
        set φ := Circuit.eval (Circuit.ofCodes m (V.gates n).reverse) (mwBranch V x k b ψ)
        rw [Fintype.sum_bool]
        have hsplit : φ =
            projOutcomes (fun y : Fin m → Bool =>
              decide (AgreeOff (V.witnessQubits n) y (inputState m x)) = true) φ +
            projOutcomes (fun y : Fin m → Bool =>
              decide (AgreeOff (V.witnessQubits n) y (inputState m x)) = false) φ := by
          ext y; simp only [WithLp.ofLp_add, Pi.add_apply, projOutcomes_apply]
          cases decide (AgreeOff (V.witnessQubits n) y (inputState m x)) <;> simp
        have hbranch_p0 (c : Bool) :
            Circuit.eval (Circuit.ofCodes N (checkP0Codes n w m x_base s_base (r_base + k)))
              (embedState (blockEmb 0 (by omega : 0 + m ≤ N)) Xb
                (projOutcomes (fun y : Fin m → Bool =>
                  decide (AgreeOff (V.witnessQubits n) y (inputState m x)) = c) φ)) =
            embedState (blockEmb 0 (by omega : 0 + m ≤ N))
              (Function.update Xb ⟨r_base + k, by omega⟩ c)
              (projOutcomes (fun y : Fin m → Bool =>
                decide (AgreeOff (V.witnessQubits n) y (inputState m x)) = c) φ) := by
          rw [embedState_eq_sum, embedState_eq_sum, map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_smul, projOutcomes_apply]
          by_cases hy : decide (AgreeOff (V.witnessQubits n) y (inputState m x)) = c
          · rw [ite_eq_left hy, Circuit.eval_ofCodes_ket hcl_p0]
            congr 2
            set Y := glue (blockEmb 0 (by omega : 0 + m ≤ N)) y Xb
            have hfwd_cl := isClassical_checkP0Fwd (N := N) hnm (le_refl m)
              (by omega : x_base + n ≤ s_base) (by omega)
            have hfwd_no := checkP0Fwd_avoids (s_base := s_base) (tgt := r_base + k) hnm (le_refl m)
              (by omega) (Or.inl (by omega))
            have huncomp := classicalRun_uncompute_cnot (flag := s_base + 2 * (m - w)) hfwd_cl
              (by omega) hfwd_no Y
            change classicalRun (checkP0Codes n w m x_base s_base (r_base + k)) Y = _
            unfold checkP0Codes
            rw [huncomp]
            have hY_xcopy : ∀ i < n, readBit Y (x_base + i) = x.getD i false := by
              intro i hi
              dsimp only [Y]
              rw [readBit_of_lt _ (by omega), glue_blockEmb_apply,
                dite_eq_right (by dsimp only; omega)]
              dsimp only [Xb]
              rw [glue_blockEmb_apply, dite_eq_right (by dsimp only; omega)]
              dsimp only [baseX]
              rw [ite_eq_left (by omega : x_base ≤ x_base + i ∧ x_base + i < x_base + n),
                Nat.add_sub_cancel_left]
            have hY_zero : ∀ r < 2 * (m - w) + 1, readBit Y (s_base + r) = false := by
              intro r hr
              dsimp only [Y]
              rw [readBit_of_lt _ (by omega), glue_blockEmb_apply,
                dite_eq_right (by dsimp only; omega)]
              dsimp only [Xb]
              rw [glue_blockEmb_apply, dite_eq_right (by dsimp only; omega)]
              dsimp only [baseX]
              rw [ite_eq_right (by omega)]
            have hflag := readBit_classicalRun_checkP0Fwd hnm (le_refl m) (by omega) (by omega)
              x rfl Y hY_xcopy hY_zero
            have hY_comp : Y ∘ blockEmb 0 (by omega : 0 + m ≤ N) = y := glue_comp _ y Xb
            rw [hY_comp] at hflag
            have hY_rk : Y ⟨r_base + k, by omega⟩ = false := by
              dsimp only [Y]
              rw [glue_blockEmb_apply, dite_eq_right (by dsimp only; omega), hXb_rk]
            rw [hflag, hY_rk, Bool.false_xor]
            have hhy : decide (AgreeOff (blockEmb n hnm) y (inputState m x)) = c := hy
            rw [hhy]
            funext q
            by_cases hq : q = ⟨r_base + k, by omega⟩
            · subst hq
              rw [Function.update_self, glue_blockEmb_apply, dite_eq_right (by dsimp only; omega),
                Function.update_self]
            · rw [Function.update_of_ne hq]
              dsimp only [Y]
              rw [glue_blockEmb_apply, glue_blockEmb_apply]
              split_ifs with h1
              · rfl
              · rw [Function.update_of_ne hq]
          · rw [ite_eq_right hy]; simp
        conv_lhs => rw [hsplit, map_add, map_add]
        rw [hbranch_p0 true, hbranch_p0 false, hXb_upd true, hXb_upd false]
        simp only [Fin.snocEquiv_apply, mwBranch_succ, hpar, ↓reduceIte, Fin.init_snoc,
          Fin.snoc_last]
        rw [add_comm]
  rw [Circuit.ofCodes_append, Circuit.eval_append, hcopy_state]
  exact hind L le_rfl

/-- `mwMatchCodes r_base e_base L` is a well-formed classical circuit. -/
theorem isClassical_mwMatchCodes {r_base e_base L N : ℕ}
    (hre : r_base + L ≤ e_base) (heN : e_base + L ≤ N) :
    IsClassical N (mwMatchCodes r_base e_base L) := by
  unfold mwMatchCodes
  refine IsClassical.flatMap fun t ht => ?_
  have ht := List.mem_range.mp ht
  split_ifs with h0
  · subst h0
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega

/-- Exact classical bit semantics of `mwMatchCodes r_base e_base L`. -/
theorem readBit_classicalRun_mwMatchCodes {r_base e_base L N : ℕ}
    (hre : r_base + L ≤ e_base) (heN : e_base + L ≤ N) (Y : Fin N → Bool)
    (he0 : ∀ t < L, readBit Y (e_base + t) = false) :
    (∀ p < e_base, readBit (classicalRun (mwMatchCodes r_base e_base L) Y) p = readBit Y p) ∧
    (∀ p, e_base + L ≤ p →
      readBit (classicalRun (mwMatchCodes r_base e_base L) Y) p = readBit Y p) ∧
    (∀ t : Fin L, readBit (classicalRun (mwMatchCodes r_base e_base L) Y) (e_base + t) =
      mwMatchBit (fun i : Fin L => readBit Y (r_base + i)) t) := by
  have haux : ∀ k (hk : k ≤ L) (c : ℕ),
      readBit (classicalRun ((List.range k).flatMap fun t =>
        if t = 0 then [(false, e_base, [r_base])]
        else [(false, e_base + t, []), (false, e_base + t, [r_base + t]),
          (false, e_base + t, [r_base + (t - 1)])]) Y) c =
      if h : e_base ≤ c ∧ c < e_base + k then
        mwMatchBit (fun i : Fin L => readBit Y (r_base + i)) ⟨c - e_base, by omega⟩
      else readBit Y c := by
    intro k hk
    induction k with
    | zero => intro c; simp
    | succ k ih =>
      intro c
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Z := classicalRun ((List.range k).flatMap fun t =>
        if t = 0 then [(false, e_base, [r_base])]
        else [(false, e_base + t, []), (false, e_base + t, [r_base + t]),
          (false, e_base + t, [r_base + (t - 1)])]) Y
      have hZ := ih (by omega)
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
          GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
        by_cases hc : c = e_base
        · subst c
          rw [dite_eq_left (by omega : e_base ≤ e_base ∧ e_base < e_base + 1)]
          have hlt : e_base < N := by omega
          have hZe : readBit Z e_base = false := by
            rw [hZ, dite_eq_right (by omega), show e_base = e_base + 0 by omega, he0 0 (by omega)]
          have hZr : readBit Z r_base = readBit Y r_base := by rw [hZ, dite_eq_right (by omega)]
          have hfin : (⟨e_base - e_base, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
            Fin.ext (by simp)
          rw [hfin, mwMatchBit_zero]
          simp [hlt, hZe, hZr]
        · simp only [hc, false_and, decide_false, Bool.false_and, Bool.xor_false, hZ]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      · simp only [ite_eq_right hk0, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
          GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
        by_cases hc : c = e_base + k
        · subst c
          rw [dite_eq_left (by omega : e_base ≤ e_base + k ∧ e_base + k < e_base + (k + 1))]
          have hlt : e_base + k < N := by omega
          have hZk : readBit Z (e_base + k) = false := by
            rw [hZ, dite_eq_right (by omega), he0 k (by omega)]
          have hZr1 : readBit Z (r_base + k) = readBit Y (r_base + k) := by
            rw [hZ, dite_eq_right (by omega)]
          have hZr0 : readBit Z (r_base + (k - 1)) = readBit Y (r_base + (k - 1)) := by
            rw [hZ, dite_eq_right (by omega)]
          have hne1 : r_base + k ≠ e_base + k := by omega
          have hne2 : r_base + (k - 1) ≠ e_base + k := by omega
          simp only [hlt, and_self, decide_true, hne1, hne2, false_and, decide_false,
            Bool.false_and, Bool.xor_false, Bool.true_and, hZk, hZr1, hZr0]
          rw [mwMatchBit_of_pos _ ⟨e_base + k - e_base, by omega⟩ (by dsimp only; omega)]
          simp only [Nat.add_sub_cancel_left]
          cases readBit Y (r_base + k) <;> cases readBit Y (r_base + (k - 1)) <;> rfl
        · simp only [hc, false_and, decide_false, Bool.false_and, Bool.xor_false, hZ]
          by_cases h1 : e_base ≤ c ∧ c < e_base + k
          · rw [dite_eq_left h1, dite_eq_left (by omega : e_base ≤ c ∧ c < e_base + (k + 1))]
          · rw [dite_eq_right h1, dite_eq_right (by omega : ¬ (e_base ≤ c ∧ c < e_base + (k + 1)))]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun t => ?_⟩
  · exact (haux L le_rfl p).trans (dite_eq_right (by omega))
  · exact (haux L le_rfl p).trans (dite_eq_right (by omega))
  · have := haux L le_rfl (e_base + t)
    rw [dite_eq_left (by omega : e_base ≤ e_base + (t : ℕ) ∧ e_base + (t : ℕ) < e_base + L)] at this
    simpa [mwMatchCodes, Nat.add_sub_cancel_left] using this

private theorem computableInPolyTime_checkP0Fwd {γ : Type} {enc : γ ↪ List Bool}
    {n w m x_base s_base : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hx : ComputableInPolyTime x_base enc encUnary)
    (hs : ComputableInPolyTime s_base enc encUnary) :
    ComputableInPolyTime (fun c => checkP0Fwd (n c) (w c) (m c) (x_base c) (s_base c))
      enc (encList encGateCode) := by
  unfold checkP0Fwd
  fun_prop

theorem computableInPolyTime_checkP0Codes {γ : Type} {enc : γ ↪ List Bool}
    {n w m x_base s_base tgt : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hx : ComputableInPolyTime x_base enc encUnary)
    (hs : ComputableInPolyTime s_base enc encUnary) (ht : ComputableInPolyTime tgt enc encUnary) :
    ComputableInPolyTime (fun c => checkP0Codes (n c) (w c) (m c) (x_base c) (s_base c) (tgt c))
      enc (encList encGateCode) := by
  have hfwd := computableInPolyTime_checkP0Fwd hn hw hm hx hs
  unfold checkP0Codes
  fun_prop

theorem computableInPolyTime_mwCopyXCodes {γ : Type} {enc : γ ↪ List Bool}
    {n x_base : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hx : ComputableInPolyTime x_base enc encUnary) :
    ComputableInPolyTime (fun c => mwCopyXCodes (n c) (x_base c)) enc (encList encGateCode) := by
  unfold mwCopyXCodes; fun_prop

theorem computableInPolyTime_mwMatchCodes {γ : Type} {enc : γ ↪ List Bool}
    {r_base e_base L : γ → ℕ}
    (hr : ComputableInPolyTime r_base enc encUnary) (he : ComputableInPolyTime e_base enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun c => mwMatchCodes (r_base c) (e_base c) (L c))
      enc (encList encGateCode) := by
  unfold mwMatchCodes; fun_prop

theorem computableInPolyTime_mwAlternatingCodes {γ : Type} {enc : γ ↪ List Bool}
    {n w m x_base r_base s_base L : γ → ℕ} {gs : γ → List GateCode}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hx : ComputableInPolyTime x_base enc encUnary)
    (hr : ComputableInPolyTime r_base enc encUnary) (hs : ComputableInPolyTime s_base enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime
      (fun c => mwAlternatingCodes (n c) (w c) (m c) (x_base c) (r_base c) (s_base c) (gs c) (L c))
      enc (encList encGateCode) := by
  have hcheck := computableInPolyTime_checkP0Codes (enc := encPair enc encUnary)
    (n := fun p => n p.1) (w := fun p => w p.1) (m := fun p => m p.1)
    (x_base := fun p => x_base p.1) (s_base := fun p => s_base p.1)
    (tgt := fun p => r_base p.1 + p.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have heven : ComputableInPolyTime (fun p : γ × ℕ => decide (p.2 % 2 = 0))
      (encPair enc encUnary) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_mod.comp
        ((ComputableInPolyTime.snd enc encUnary).prod (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 0)
  have hbody : ComputableInPolyTime (fun p : γ × ℕ =>
      if p.2 % 2 = 0 then gs p.1 ++ [(false, r_base p.1 + p.2, [0])]
      else (gs p.1).reverse ++ checkP0Codes (n p.1) (w p.1) (m p.1) (x_base p.1) (s_base p.1)
        (r_base p.1 + p.2))
      (encPair enc encUnary) (encList encGateCode) := by
    have hthen : ComputableInPolyTime
        (fun p : γ × ℕ => gs p.1 ++ [(false, r_base p.1 + p.2, [0])])
        (encPair enc encUnary) (encList encGateCode) := by fun_prop
    have helse : ComputableInPolyTime
        (fun p : γ × ℕ => (gs p.1).reverse ++ checkP0Codes (n p.1) (w p.1) (m p.1)
          (x_base p.1) (s_base p.1) (r_base p.1 + p.2))
        (encPair enc encUnary) (encList encGateCode) := by fun_prop
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite heven hthen helse
  unfold mwAlternatingCodes
  exact ComputableInPolyTime.flatMapWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hL)


end StrongAmplifyCircuit

end Papers.arxiv_2411_02602
