module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Bradley Fox, Nathan H. Fox, Helen G.
   Grundman, Rachel Lynn, Changningphaabi Namoijam, Mary Vanderschoot, "Elated Numbers",
   arXiv:2409.09863, https://arxiv.org/abs/2409.09863. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09863.Heights
import Mathlib.Data.List.Sort

/-!
# Table 3 Thresholds $a_b^*$ and $C_b$ and Corollary 18

This module verifies the exact thresholds $a_b^*$ and $C_b$ for all bases $3 \le b \le 10$
(Table 3) and the base-10 periodicity of $\mathscr{S}_{2,10}(a)$ for $a > 486$ (Corollary 18) in
Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot, *Elated Numbers* (`arXiv:2409.09863`).

It also provides the structural binary-tree quantifier and 5-bit-packed dynamic-programming
verifier reused in `Base10Tables.lean`. All verifications are carried out by structural kernel
evaluators under standard Lean axioms.
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Structural binary-tree quantifier and packed dynamic-programming verifier -/

/-- Balanced binary-tree quantifier checking `p a = true` for all `lo ≤ a < min hi (lo + 2^d)`. -/
@[expose] def allPow2 (p : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if Nat.ble (lo + 1) hi then p lo else true
  | d + 1, lo =>
    if Nat.ble hi lo then true else allPow2 p hi d lo && allPow2 p hi d (lo + 2 ^ d)

/-- Soundness of the balanced binary-tree quantifier `allPow2`. -/
theorem allPow2_sound {p : ℕ → Bool} {hi d lo a : ℕ}
    (h : allPow2 p hi d lo = true) (hlo : lo ≤ a) (hhi : a < lo + 2 ^ d) (ha : a < hi) :
    p a = true := by
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero] at hhi
    have heq : lo = a := by omega
    subst heq
    have hble : Nat.ble (lo + 1) hi = true := Nat.ble_eq.mpr ha
    simpa [allPow2, hble] using h
  | succ d ih =>
    have hble : Nat.ble hi lo = false :=
      Bool.eq_false_iff.mpr fun h' => by have := Nat.ble_eq.mp h'; omega
    simp only [allPow2, hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hmid : a < lo + 2 ^ d
    · exact ih h.1 hlo hmid
    · exact ih h.2 (by omega) (by rw [pow_succ'] at hhi; omega)

/-- Read entry `a` from a 5-bit-packed DP table stored in a natural number `t`. -/
@[expose] def dpGet (t a : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight t (Nat.mul 5 a)) 32

/-- Minimum predecessor DP value `dpGet t (a - x^2) + 1` over `1 ≤ x ≤ m` with `x^2 ≤ a`. -/
@[expose] def minPred (t a : ℕ) : ℕ → ℕ → ℕ
  | 0, best => best
  | x + 1, best =>
    let sq := Nat.mul (x + 1) (x + 1)
    let best' :=
      if Nat.ble sq a then
        let cand := dpGet t (Nat.sub a sq) + 1
        if Nat.ble cand best then cand else best
      else best
    minPred t a x best'

/-- Balanced binary-tree DP builder visiting `a` in increasing order across `[a, min hi (a + 2^k))`
and storing 5-bit entries in `t`, strictly forcing `t` at each split to keep WHNF depth `O(d)`. -/
@[expose] def buildDPPow2 (maxD : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, hi, a, t =>
    if Nat.ble (a + 1) hi then
      let v := minPred t a maxD (a + 1)
      Nat.add t (Nat.shiftLeft v (Nat.mul 5 a))
    else t
  | k + 1, hi, a, t =>
    if Nat.ble hi a then t
    else
      match buildDPPow2 maxD k hi a t with
      | 0 => buildDPPow2 maxD k hi (Nat.add a (Nat.pow 2 k)) 0
      | t1 + 1 => buildDPPow2 maxD k hi (Nat.add a (Nat.pow 2 k)) (t1 + 1)

/-- Build the 5-bit-packed shortest-length sum-of-squares DP table up to `M` for digits `1..maxD`.
-/
@[expose] def buildDP (maxD d M : ℕ) : ℕ :=
  buildDPPow2 maxD d (M + 1) 1 0

/-- Verify `dpGet t a ≤ dpGet t (a - x^2) + 1` for all `1 ≤ x ≤ m` with `x^2 ≤ a`. -/
@[expose] def allLePred (t a : ℕ) : ℕ → Bool
  | 0 => true
  | x + 1 =>
    let sq := Nat.mul (x + 1) (x + 1)
    (if Nat.ble sq a then
      Nat.ble (dpGet t a) (dpGet t (Nat.sub a sq) + 1)
    else true) && allLePred t a x

/-- Verify existence of `1 ≤ x ≤ m` with `x^2 ≤ a` and `dpGet t a = dpGet t (a - x^2) + 1`. -/
@[expose] def anyEqPred (t a : ℕ) : ℕ → Bool
  | 0 => false
  | x + 1 =>
    let sq := Nat.mul (x + 1) (x + 1)
    (if Nat.ble sq a then
      Nat.beq (dpGet t a) (dpGet t (Nat.sub a sq) + 1)
    else false) || anyEqPred t a x

/-- Certificate checker for a 5-bit-packed DP table `t` on `0..M`. -/
@[expose] def checkDP (maxD d M t : ℕ) : Bool :=
  match t with
  | 0 => false
  | t1 + 1 =>
    Nat.beq (dpGet (t1 + 1) 0) 0 &&
      allPow2 (fun a => allLePred (t1 + 1) a maxD && anyEqPred (t1 + 1) a maxD) (M + 1) d 1

private lemma checkDP_unfold {maxD d M t : ℕ} (h : checkDP maxD d M t = true) :
    dpGet t 0 = 0 ∧
      allPow2 (fun a => allLePred t a maxD && anyEqPred t a maxD) (M + 1) d 1 = true := by
  cases t with
  | zero => simp [checkDP] at h
  | succ t1 =>
    simp only [checkDP, Bool.and_eq_true, Nat.beq_eq] at h
    exact h

private lemma allLePred_sound {t a m x : ℕ}
    (h : allLePred t a m = true) (hx1 : 1 ≤ x) (hxm : x ≤ m) (hsq : x ^ 2 ≤ a) :
    dpGet t a ≤ dpGet t (a - x ^ 2) + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [allLePred, Bool.and_eq_true] at h
    by_cases hxe : x = m + 1
    · subst hxe
      have hsq' : Nat.mul (m + 1) (m + 1) ≤ a := by simpa [sq] using hsq
      have hble : Nat.ble (Nat.mul (m + 1) (m + 1)) a = true := Nat.ble_eq.mpr hsq'
      have h1 := h.1
      simp only [hble, ↓reduceIte, Nat.ble_eq] at h1
      simpa [sq] using h1
    · exact ih h.2 (by omega)

private lemma anyEqPred_sound {t a m : ℕ} (h : anyEqPred t a m = true) :
    ∃ x, 1 ≤ x ∧ x ≤ m ∧ x ^ 2 ≤ a ∧ dpGet t a = dpGet t (a - x ^ 2) + 1 := by
  induction m with
  | zero => simp [anyEqPred] at h
  | succ m ih =>
    simp only [anyEqPred, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · split_ifs at h1 with hsq
      have hsq' : (m + 1) ^ 2 ≤ a := by simpa [sq] using Nat.ble_eq.mp hsq
      have heq : dpGet t a = dpGet t (a - (m + 1) ^ 2) + 1 := by
        simpa [sq] using Nat.beq_eq.mp h1
      exact ⟨m + 1, by omega, le_rfl, hsq', heq⟩
    · rcases ih h2 with ⟨x, hx1, hxm, hsq, heq⟩
      exact ⟨x, hx1, by omega, hsq, heq⟩

private lemma dp_le_length {maxD d M t : ℕ}
    (hdp : checkDP maxD d M t = true) (hM : M < 2 ^ d) :
    ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x ∧ x ≤ maxD) → (L.map (· ^ 2)).sum ≤ M →
      dpGet t (L.map (· ^ 2)).sum ≤ L.length := by
  rcases checkDP_unfold hdp with ⟨h0, hall⟩
  intro L
  induction L with
  | nil => intro _ _; simp [h0]
  | cons x xs ih =>
    intro hL hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum ⊢
    have hx := hL x (List.mem_cons_self ..)
    have hxsq_pos : 1 ≤ x ^ 2 := by nlinarith
    have hsum_pos : 1 ≤ x ^ 2 + (xs.map (· ^ 2)).sum := by omega
    have hcell := allPow2_sound hall hsum_pos (by omega) (by omega)
    simp only [Bool.and_eq_true] at hcell
    have hstep := allLePred_sound hcell.1 hx.1 hx.2 (by omega)
    have hsub : x ^ 2 + (xs.map (· ^ 2)).sum - x ^ 2 = (xs.map (· ^ 2)).sum := by omega
    rw [hsub] at hstep
    have hih := ih (fun y hy => hL y (List.mem_cons_of_mem x hy)) (by omega)
    omega

private lemma exists_list_of_dp {maxD d M t : ℕ}
    (hdp : checkDP maxD d M t = true) (hM : M < 2 ^ d) :
    ∀ a ≤ M, ∃ L : List ℕ, (∀ x ∈ L, 1 ≤ x ∧ x ≤ maxD) ∧
      (L.map (· ^ 2)).sum = a ∧ L.length = dpGet t a := by
  rcases checkDP_unfold hdp with ⟨h0, hall⟩
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro haM
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · exact ⟨[], (fun _ h => nomatch h), by simp, by simp [h0]⟩
    · have hcell := allPow2_sound hall ha_pos (by omega) (by omega)
      simp only [Bool.and_eq_true] at hcell
      rcases anyEqPred_sound hcell.2 with ⟨x, hx1, hxm, hsq, heq⟩
      have hlt : a - x ^ 2 < a := by
        have : 1 ≤ x ^ 2 := by nlinarith
        omega
      rcases ih (a - x ^ 2) hlt (by omega) with ⟨L, hL, hLsum, hLlen⟩
      refine ⟨x :: L, ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hx1, hxm⟩
        · exact hL y hy'
      · simp only [List.map_cons, List.sum_cons, hLsum]; omega
      · simp only [List.length_cons, hLlen, heq]

private lemma ofDigits_pos_of_all_pos {b : ℕ} {L : List ℕ}
    (hne : L ≠ []) (hpos : ∀ d ∈ L, 0 < d) : 0 < Nat.ofDigits b L := by
  cases L with
  | nil => exact absurd rfl hne
  | cons d ds =>
    rw [Nat.ofDigits_cons]
    have hd : 0 < d := hpos d (List.mem_cons_self ..)
    omega

/-- From a certified DP table, construct a fully basic base-`b` preimage of `a` attaining the
minimum digit length `dpGet t a`. -/
theorem exists_fullyBasic_of_dp {b maxD d M a t : ℕ}
    (hb : 2 ≤ b) (hmax : maxD < b) (hdp : checkDP maxD d M t = true) (hM : M < 2 ^ d)
    (ha_pos : 0 < a) (haM : a ≤ M) :
    ∃ u : ℕ, IsFullyBasic b u ∧ S₂ b u = a ∧ (Nat.digits b u).length = dpGet t a := by
  rcases exists_list_of_dp hdp hM a haM with ⟨L, hL, hLsum, hLlen⟩
  let L' := L.mergeSort (· ≤ ·)
  have hperm : L'.Perm L := List.mergeSort_perm L (· ≤ ·)
  have hpw : L'.Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort (le := fun x y => decide (x ≤ y))
      (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun x y => by
        rw [Bool.or_eq_true]
        rcases le_total x y with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h)) L
      |>.imp fun h => of_decide_eq_true h
  have hL'_mem : ∀ x ∈ L', 1 ≤ x ∧ x ≤ maxD := fun x hx => hL x (hperm.subset hx)
  have hL'_sum : (L'.map (· ^ 2)).sum = a := by
    rw [(hperm.map (· ^ 2)).sum_eq, hLsum]
  have hL'_ne : L' ≠ [] := by
    intro hnil; rw [hnil] at hL'_sum; simp at hL'_sum; omega
  let u := Nat.ofDigits b L'.reverse
  have hu_dig : Nat.digits b u = L'.reverse :=
    Nat.digits_ofDigits b (by omega) L'.reverse
      (fun x hx => by have := (hL'_mem x (List.mem_reverse.mp hx)).2; omega)
      (fun hne => by
        have hmem : L'.reverse.getLast hne ∈ L' :=
          List.mem_reverse.mp (List.getLast_mem hne)
        have := (hL'_mem _ hmem).1
        omega)
  have hu_pos : 0 < u :=
    ofDigits_pos_of_all_pos (by simp [hL'_ne])
      (fun x hx => by have := (hL'_mem x (List.mem_reverse.mp hx)).1; omega)
  refine ⟨u, (isFullyBasic_iff b u).mpr ⟨hu_pos, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp only [digitsBE_def, hu_dig, List.reverse_reverse] at hx
    exact (hL'_mem x hx).1
  · simpa [digitsBE_def, hu_dig] using hpw
  · rw [S₂_eq_sum_digitsBE, digitsBE_def, hu_dig, List.reverse_reverse, hL'_sum]
  · rw [hu_dig, List.length_reverse, hperm.length_eq, hLlen]

/-! ### Structural digit-list checks and Table 3 (`aStar` and `cBase` for `3 ≤ b ≤ 10`) -/

/-- Boolean check that a list of natural numbers is nondecreasing. -/
@[expose] def isNondecrList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isNondecrList (b :: rest)

private lemma isNondecrList_sound {L : List ℕ} (h : isNondecrList L = true) :
    L.Pairwise (· ≤ ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.pairwise_singleton _ a
    | cons b rest =>
      simp only [isNondecrList, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact le_trans h.1 ((List.pairwise_cons.mp hpw).1 x hx')

/-- Fuel-bounded Boolean check that `u` is fully basic in base `b`. -/
@[expose] def isFullyBasicFuel (b fuel u : ℕ) : Bool :=
  let ds := (digitsFuel b fuel u).reverse
  decide (0 < u) && ds.all (fun x => decide (0 < x)) && isNondecrList ds

/-- Soundness of `isFullyBasicFuel` for numbers strictly below `b ^ fuel`. -/
theorem isFullyBasicFuel_sound {b fuel u : ℕ} (hb : 2 ≤ b) (hu : u < b ^ fuel)
    (h : isFullyBasicFuel b fuel u = true) : IsFullyBasic b u := by
  simp only [isFullyBasicFuel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [digitsFuel_eq_digits hb hu] at h
  exact (isFullyBasic_iff b u).mpr
    ⟨h.1.1, fun d hd => h.1.2 d hd, isNondecrList_sound h.2⟩

/-- Lower bound from a certified DP table on the base-`b` digit length of `u`. -/
theorem dp_le_digits_length {b maxD d M u t : ℕ}
    (hdp : checkDP maxD d M t = true) (hM : M < 2 ^ d)
    (hpos : ∀ x ∈ Nat.digits b u, 1 ≤ x ∧ x ≤ maxD) (hS : S₂ b u ≤ M) :
    dpGet t (S₂ b u) ≤ (Nat.digits b u).length := by
  rw [S₂_def] at hS ⊢
  exact dp_le_length hdp hM (Nat.digits b u) hpos hS

private lemma isFullyBasic_digits_le_of_mod_ne {b u : ℕ} (hb : 3 ≤ b)
    (hu : IsFullyBasic b u) (hmod : u % b ≠ b - 1) :
    ∀ x ∈ Nat.digits b u, 1 ≤ x ∧ x ≤ b - 2 := by
  rcases (isFullyBasic_iff b u).mp hu with ⟨hu_pos, hpos, hpw⟩
  have hne : digitsBE b u ≠ [] := by
    simp [digitsBE_def, Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hu_pos)]
  have hlast : (digitsBE b u).getLast hne = u % b := by
    simp only [digitsBE_def, List.getLast_reverse]
    simp [Nat.digits_def' (by omega : 1 < b) hu_pos]
  intro x hx
  have hxBE : x ∈ digitsBE b u := List.mem_reverse.mpr hx
  refine ⟨hpos x hxBE, ?_⟩
  have hdecomp := List.dropLast_append_getLast hne
  have hpw' := hpw
  rw [← hdecomp, List.pairwise_append] at hpw'
  have hle_last : x ≤ (digitsBE b u).getLast hne := by
    rw [← hdecomp, List.mem_append, List.mem_singleton] at hxBE
    rcases hxBE with hx' | rfl
    · exact hpw'.2.2 x hx' _ (by simp)
    · exact le_rfl
  have hmod_lt : u % b < b := Nat.mod_lt u (by omega)
  rw [hlast] at hle_last
  omega

private def checkStrict (d M aVal tFull tNoTop : ℕ) : Bool :=
  match tFull, tNoTop with
  | 0, _ => false
  | _, 0 => false
  | f + 1, g + 1 =>
    allPow2 (fun a => Nat.ble (dpGet (f + 1) a + 1) (dpGet (g + 1) a)) (M + 1) d (aVal + 1)

private lemma aStar_eq_of_dp {b d aVal u tFull tNoTop : ℕ}
    (hb : 3 ≤ b) (ha_pos : 0 < aVal)
    (ha_le : aVal ≤ (2 * b - 1) * (b - 2) ^ 2)
    (hM : (2 * b - 1) * (b - 2) ^ 2 < 2 ^ d)
    (hu_lt : u < b ^ 10)
    (hfull : checkDP (b - 1) d ((2 * b - 1) * (b - 2) ^ 2) tFull = true)
    (hnoTop : checkDP (b - 2) d ((2 * b - 1) * (b - 2) ^ 2) tNoTop = true)
    (hstrict : checkStrict d ((2 * b - 1) * (b - 2) ^ 2) aVal tFull tNoTop = true)
    (hwit : (isFullyBasicFuel b 10 u && decide (S₂Fuel b 10 u = aVal) &&
      decide (u % b ≠ b - 1) &&
      decide ((digitsFuel b 10 u).length = dpGet tFull aVal)) = true) :
    aStar b = aVal := by
  set M := (2 * b - 1) * (b - 2) ^ 2
  have hwit' := hwit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwit'
  rcases hwit' with ⟨⟨⟨hfb_b, hS_b⟩, hmod⟩, hlen_b⟩
  have hfb : IsFullyBasic b u := isFullyBasicFuel_sound (by omega) hu_lt hfb_b
  have hS : S₂ b u = aVal := by rwa [S₂Fuel_eq (by omega) hu_lt] at hS_b
  have hlen : (Nat.digits b u).length = dpGet tFull aVal := by
    rwa [digitsFuel_eq_digits (by omega) hu_lt] at hlen_b
  have hu_min : u ∈ minPreimage b aVal := by
    refine (mem_minPreimage_iff b aVal u).mpr ⟨hfb, hS, fun v hv hSv => ?_⟩
    rw [hlen, ← hSv]
    refine dp_le_digits_length hfull hM (fun x hx => ?_) (by omega)
    have hlt := Nat.digits_lt_base (by omega : 1 < b) hx
    have hpos := ((isFullyBasic_iff b v).mp hv).2.1 x (List.mem_reverse.mpr hx)
    omega
  apply aStar_eq_of hb ((hasNonTopEnding_iff b aVal).mpr ⟨ha_pos, u, hu_min, hmod⟩)
  intro m hm
  by_contra hgt
  push Not at hgt
  have hmM : m ≤ M := le_of_hasNonTopEnding hb hm
  rcases (hasNonTopEnding_iff b m).mp hm with ⟨hm_pos, w, hw, hw_mod⟩
  rcases (mem_minPreimage_iff b m w).mp hw with ⟨hw_fb, hw_S, hw_min⟩
  have hle_noTop : dpGet tNoTop m ≤ (Nat.digits b w).length := by
    rw [← hw_S]
    exact dp_le_digits_length hnoTop hM
      (isFullyBasic_digits_le_of_mod_ne hb hw_fb hw_mod) (by omega)
  rcases exists_fullyBasic_of_dp (b := b) (maxD := b - 1) (by omega) (by omega) hfull hM
      hm_pos hmM with ⟨v, hv_fb, hv_S, hv_len⟩
  have hmin_le : (Nat.digits b w).length ≤ dpGet tFull m := by
    rw [← hv_len]; exact hw_min v hv_fb hv_S
  have hstrict' : allPow2 (fun a => Nat.ble (dpGet tFull a + 1) (dpGet tNoTop a))
      (M + 1) d (aVal + 1) = true := by
    cases tFull with
    | zero => simp [checkStrict] at hstrict
    | succ f =>
      cases tNoTop with
      | zero => simp [checkStrict] at hstrict
      | succ g => simpa [checkStrict] using hstrict
  have hlt := allPow2_sound (a := m) hstrict' (by omega) (by omega) (by omega)
  have hlt' : dpGet tFull m + 1 ≤ dpGet tNoTop m := Nat.ble_eq.mp hlt
  omega

/-- Precomputed 5-bit-packed base-10 shortest-length sum-of-squares DP table up to `1216`. -/
@[expose] def dpFull10 : ℕ := buildDP 9 11 1216

/-- Certificate that `dpFull10` satisfies the DP recurrence up to `1216`. -/
theorem dpFull10_ok : checkDP 9 11 1216 dpFull10 = true := rfl

private def dpNoTop10 : ℕ := buildDP 8 11 1216
private lemma dpNoTop10_ok : checkDP 8 11 1216 dpNoTop10 = true := rfl
private lemma dpStrict10_ok : checkStrict 11 1216 561 dpFull10 dpNoTop10 = true := rfl

private def dpFull9 : ℕ := buildDP 8 10 833
private def dpNoTop9 : ℕ := buildDP 7 10 833
private lemma dpFull9_ok : checkDP 8 10 833 dpFull9 = true := rfl
private lemma dpNoTop9_ok : checkDP 7 10 833 dpNoTop9 = true := rfl
private lemma dpStrict9_ok : checkStrict 10 833 368 dpFull9 dpNoTop9 = true := rfl

/-- Exact value $a_3^* = 3$ (Table 3). -/
theorem aStar_three : aStar 3 = 3 :=
  aStar_eq_of_dp (d := 3) (u := 13) (tFull := buildDP 2 3 5) (tNoTop := buildDP 1 3 5)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl

/-- Exact value $C_3 = 0$ (Table 3). -/
theorem cBase_three : cBase 3 = 0 := by rw [cBase_def, aStar_three]; rfl

/-- Exact value $a_4^* = 16$ (Table 3). -/
theorem aStar_four : aStar 4 = 16 :=
  aStar_eq_of_dp (d := 5) (u := 170) (tFull := buildDP 3 5 28) (tNoTop := buildDP 2 5 28)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl

/-- Exact value $C_4 = 1$ (Table 3). -/
theorem cBase_four : cBase 4 = 1 := by rw [cBase_def, aStar_four]; rfl

/-- Exact value $a_5^* = 31$ (Table 3). -/
theorem aStar_five : aStar 5 = 31 :=
  aStar_eq_of_dp (d := 7) (u := 343) (tFull := buildDP 4 7 81) (tNoTop := buildDP 3 7 81)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl

/-- Exact value $C_5 = 1$ (Table 3). -/
theorem cBase_five : cBase 5 = 1 := by rw [cBase_def, aStar_five]; rfl

/-- Exact value $a_6^* = 128$ (Table 3). -/
theorem aStar_six : aStar 6 = 128 :=
  aStar_eq_of_dp (d := 8) (u := 1343692) (tFull := buildDP 5 8 176) (tNoTop := buildDP 4 8 176)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl

/-- Exact value $C_6 = 5$ (Table 3). -/
theorem cBase_six : cBase 6 = 5 := by rw [cBase_def, aStar_six]; rfl

/-- Exact value $a_7^* = 191$ (Table 3). -/
theorem aStar_seven : aStar 7 = 191 :=
  aStar_eq_of_dp (d := 9) (u := 3980457) (tFull := buildDP 6 9 325) (tNoTop := buildDP 5 9 325)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl

/-- Exact value $C_7 = 5$ (Table 3). -/
theorem cBase_seven : cBase 7 = 5 := by rw [cBase_def, aStar_seven]; rfl

/-- Exact value $a_8^* = 324$ (Table 3). -/
theorem aStar_eight : aStar 8 = 324 :=
  aStar_eq_of_dp (d := 10) (u := 115043766) (tFull := buildDP 7 10 540)
    (tNoTop := buildDP 6 10 540) (by omega) (by omega) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl rfl rfl

/-- Exact value $C_8 = 6$ (Table 3). -/
theorem cBase_eight : cBase 8 = 6 := by rw [cBase_def, aStar_eight]; rfl

/-- Exact value $a_9^* = 368$ (Table 3). -/
theorem aStar_nine : aStar 9 = 368 :=
  aStar_eq_of_dp (d := 10) (u := 28099942) (tFull := dpFull9) (tNoTop := dpNoTop9)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    dpFull9_ok dpNoTop9_ok dpStrict9_ok rfl

/-- Exact value $C_9 = 5$ (Table 3). -/
theorem cBase_nine : cBase 9 = 5 := by rw [cBase_def, aStar_nine]; rfl

/-- Exact value $a_{10}^* = 561$ (Table 3). -/
theorem aStar_ten : aStar 10 = 561 :=
  aStar_eq_of_dp (d := 11) (u := 788888888) (tFull := dpFull10) (tNoTop := dpNoTop10)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    dpFull10_ok dpNoTop10_ok dpStrict10_ok rfl

/-- Exact value $C_{10} = 6$ (Table 3). -/
theorem cBase_ten : cBase 10 = 6 := by rw [cBase_def, aStar_ten]; rfl

/-- **Table 3** of Fox et al.: exact values of $(a_b^*, C_b)$ for all $3 \le b \le 10$. -/
theorem table3_aStar_cBase :
    (aStar 3 = 3 ∧ cBase 3 = 0) ∧
    (aStar 4 = 16 ∧ cBase 4 = 1) ∧
    (aStar 5 = 31 ∧ cBase 5 = 1) ∧
    (aStar 6 = 128 ∧ cBase 6 = 5) ∧
    (aStar 7 = 191 ∧ cBase 7 = 5) ∧
    (aStar 8 = 324 ∧ cBase 8 = 6) ∧
    (aStar 9 = 368 ∧ cBase 9 = 5) ∧
    (aStar 10 = 561 ∧ cBase 10 = 6) :=
  ⟨⟨aStar_three, cBase_three⟩, ⟨aStar_four, cBase_four⟩, ⟨aStar_five, cBase_five⟩,
   ⟨aStar_six, cBase_six⟩, ⟨aStar_seven, cBase_seven⟩, ⟨aStar_eight, cBase_eight⟩,
   ⟨aStar_nine, cBase_nine⟩, ⟨aStar_ten, cBase_ten⟩⟩

/-! ### Corollary 18: Periodicity of $\mathscr{S}_{2,10}(a)$ for $a > 486$ -/

/-- **Corollary 18** of Fox et al.: for $a > 486$, setting $q = \lfloor (a - 1)/81 \rfloor - 6$
and $a' = a - 81 q$, the set $\mathscr{S}_{2,10}(a)$ consists precisely of the elements of
$\mathscr{S}_{2,10}(a')$ with $q$ trailing $9$'s appended. -/
theorem minPreimage_ten_eq_append {a : ℕ} (ha : 486 < a) :
    let q := (a - 1) / 81 - 6
    let a' := a - 81 * q
    minPreimage 10 a =
      (fun w => w * 10 ^ q + 9 * repunitShift 0 10 q) '' minPreimage 10 a' := by
  have h := minPreimage_eq_append (b := 10) (a := a) (by omega) (by rw [cBase_ten]; omega)
  simpa [cBase_ten] using h

end

end Papers.arxiv_2409_09863
