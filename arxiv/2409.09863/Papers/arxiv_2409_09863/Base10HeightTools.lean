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

public import Papers.arxiv_2409_09863.Base10Tables
import Mathlib.Data.List.Sort

/-!
# Base-10 Elated Height Tools

This module provides reusable digit-equivalence, basic-number decomposition, $E_{2,10}$ upper-bound,
divisibility, digit-peeling, and modular-exponentiation tools for the high-height base-10
classification in `Base10Heights.lean`. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Private base-`b` digit and list helpers -/

private lemma ofDigits_append_base (b : ℕ) (u v : List ℕ) :
    Nat.ofDigits b (u ++ v) = Nat.ofDigits b u + b ^ u.length * Nat.ofDigits b v := by
  induction u with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']; ring

private lemma ofDigits_reverse_cons (b d : ℕ) (tl : List ℕ) :
    Nat.ofDigits b (d :: tl).reverse = d * b ^ tl.length + Nat.ofDigits b tl.reverse := by
  rw [List.reverse_cons, ofDigits_append_base, List.length_reverse]
  simp [Nat.ofDigits_singleton, mul_comm, add_comm]

private lemma ofDigits_reverse_append (u v : List ℕ) :
    Nat.ofDigits 10 (u ++ v).reverse =
      Nat.ofDigits 10 u.reverse * 10 ^ v.length + Nat.ofDigits 10 v.reverse := by
  rw [List.reverse_append, ofDigits_append_base, List.length_reverse]; ring

private lemma digitsBE_eq_cons_tail_local {b a : ℕ} (ha : 0 < a) :
    digitsBE b a = leadingDigit b a :: (digitsBE b a).tail := by
  rw [leadingDigit_eq_headD_digitsBE]
  cases h : digitsBE b a with
  | nil =>
    have hne : Nat.digits b a ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt ha)
    simp only [digitsBE_def, List.reverse_eq_nil_iff] at h
    exact absurd h hne
  | cons d ds => rfl

private lemma ofDigits_eq_leadingDigit_add {b x : ℕ} (hx : 0 < x) :
    x = leadingDigit b x * b ^ (digitsBE b x).tail.length +
      Nat.ofDigits b (digitsBE b x).tail.reverse := by
  have := Nat.ofDigits_digits b x
  rw [← List.reverse_reverse (Nat.digits b x), ← digitsBE_def,
    digitsBE_eq_cons_tail_local hx, ofDigits_reverse_cons] at this
  exact this.symm

private lemma ofDigits_reverse_le_of_perm_pairwise {b : ℕ} (hb : 2 ≤ b) :
    ∀ {A B : List ℕ}, A.Perm B → A.Pairwise (· ≤ ·) → (∀ d ∈ B, d < b) →
      Nat.ofDigits b A.reverse ≤ Nat.ofDigits b B.reverse := by
  intro A; induction A with
  | nil => intro B hperm _ _; rw [hperm.nil_eq]
  | cons a A' ih =>
    intro B hperm hpw hltB
    cases B with
    | nil => simp at hperm
    | cons d B' =>
      rw [ofDigits_reverse_cons, ofDigits_reverse_cons]
      have hlen : A'.length = B'.length := by
        have := hperm.length_eq; simp only [List.length_cons] at this; omega
      have hpw' := List.pairwise_cons.mp hpw
      have ha_le : a ≤ d := by
        rcases List.mem_cons.mp (hperm.symm.subset (List.mem_cons_self ..)) with rfl | hd'
        · exact le_rfl
        · exact hpw'.1 d hd'
      rcases eq_or_lt_of_le ha_le with rfl | hlt
      · rw [hlen]
        exact Nat.add_le_add_left
          (ih ((List.perm_cons a).mp hperm) hpw'.2 fun x hx => hltB x (List.mem_cons_of_mem a hx)) _
      · have hbound : Nat.ofDigits b A'.reverse < b ^ A'.length := by
          simpa [List.length_reverse] using
            Nat.ofDigits_lt_base_pow_length (b := b) (l := A'.reverse) (by omega)
              fun x hx => hltB x (hperm.subset (List.mem_cons_of_mem a (List.mem_reverse.mp hx)))
        have hmul : (a + 1) * b ^ A'.length ≤ d * b ^ A'.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at hmul; rw [← hlen]; omega

private lemma sum_sq_filter_ne_zero (L : List ℕ) :
    ((L.filter (fun d => !Nat.beq d 0)).map (· ^ 2)).sum = (L.map (· ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    cases d with
    | zero => simp [ih]
    | succ d => simp [Nat.beq, ih]

private lemma filter_eq_self_of_length_eq {α : Type*} {p : α → Bool} {L : List α}
    (hlen : (L.filter p).length = L.length) : L.filter p = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons] at hlen ⊢
      exact congrArg (x :: ·) (ih (by omega))
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
      have := List.length_filter_le p xs; omega

private lemma list_sum_sq_le_81 {L : List ℕ} (hL : ∀ d ∈ L, d < 10) :
    (L.map (· ^ 2)).sum ≤ L.length * 81 := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hd : d < 10 := hL d (List.mem_cons_self ..)
    have hds := ih (fun x hx => hL x (List.mem_cons_of_mem d hx))
    nlinarith

/-! ### `DigitEquiv` API -/

/-- Symmetry of base-10 digit equivalence. -/
theorem DigitEquiv.symm {x y : ℕ} (h : DigitEquiv x y) : DigitEquiv y x := by
  rcases (digitEquiv_iff x y).mp h with ⟨hx, hy, hlead, hperm⟩
  exact (digitEquiv_iff y x).mpr ⟨hy, hx, hlead.symm, hperm.symm⟩

/-- Transitivity of base-10 digit equivalence. -/
theorem DigitEquiv.trans {x y z : ℕ} (h1 : DigitEquiv x y) (h2 : DigitEquiv y z) :
    DigitEquiv x z := by
  rcases (digitEquiv_iff x y).mp h1 with ⟨hx, _, hlead1, hperm1⟩
  rcases (digitEquiv_iff y z).mp h2 with ⟨_, hz, hlead2, hperm2⟩
  exact (digitEquiv_iff x z).mpr ⟨hx, hz, hlead1.trans hlead2, hperm1.trans hperm2⟩

/-- Digit-equivalent numbers have the same base-10 happy value $S_{2,10}$. -/
theorem DigitEquiv.S₂_eq {x y : ℕ} (h : DigitEquiv x y) : S₂ 10 x = S₂ 10 y := by
  rcases (digitEquiv_iff x y).mp h with ⟨_, _, _, hperm⟩
  simp only [S₂_def]; exact (hperm.map (· ^ 2)).sum_eq

/-- Digit-equivalent numbers have the same base-10 elated value $E_{2,10}$. -/
theorem DigitEquiv.E₂_eq {x y : ℕ} (h : DigitEquiv x y) : E₂ 10 x = E₂ 10 y := by
  rcases (digitEquiv_iff x y).mp h with ⟨_, _, hlead, _⟩
  rw [E₂_def, E₂_def, hlead, h.S₂_eq]

/-- Digit-equivalent numbers have the same base-10 elated height. -/
theorem DigitEquiv.isElatedHeight_iff {x y k : ℕ} (h : DigitEquiv x y) :
    IsElatedHeight 10 x k ↔ IsElatedHeight 10 y k := by
  rcases (digitEquiv_iff x y).mp h with ⟨hx, hy, _, hperm⟩
  have h1 : x = 1 ↔ y = 1 := by
    have hdig1 : ∀ n, n = 1 ↔ Nat.digits 10 n = [1] := fun n =>
      ⟨fun hn => by subst hn; norm_num, fun hd => by
        have := Nat.ofDigits_digits 10 n; rw [hd] at this; simpa using this.symm⟩
    rw [hdig1 x, hdig1 y]
    exact ⟨fun hx1 => List.perm_singleton.mp (hx1 ▸ hperm.symm),
      fun hy1 => List.perm_singleton.mp (hy1 ▸ hperm)⟩
  cases k with
  | zero => rw [isElatedHeight_zero_iff, isElatedHeight_zero_iff]; exact h1
  | succ m =>
    rw [isElatedHeight_succ_iff, isElatedHeight_succ_iff, h.E₂_eq]
    exact ⟨fun ⟨_, hne, hm⟩ => ⟨hy, fun hy1 => hne (h1.mpr hy1), hm⟩,
      fun ⟨_, hne, hm⟩ => ⟨hx, fun hx1 => hne (h1.mp hx1), hm⟩⟩

/-- Digit-equivalent numbers are congruent modulo $9$. -/
theorem DigitEquiv.mod_nine_eq {x y : ℕ} (h : DigitEquiv x y) : x % 9 = y % 9 := by
  rcases (digitEquiv_iff x y).mp h with ⟨_, _, _, hperm⟩
  have hx : x ≡ (Nat.digits 10 x).sum [MOD 9] := Nat.modEq_digits_sum 9 10 (by omega) x
  have hy : y ≡ (Nat.digits 10 y).sum [MOD 9] := Nat.modEq_digits_sum 9 10 (by omega) y
  exact hx.trans (hperm.sum_eq ▸ hy.symm)

/-- If `DigitEquiv y z` and `z % 9 ≠ 0`, then `9` does not divide `y`. -/
theorem not_dvd_nine_of_digitEquiv {y z : ℕ} (h : DigitEquiv y z) (hz : z % 9 ≠ 0) : ¬ 9 ∣ y := by
  rw [Nat.dvd_iff_mod_eq_zero, h.mod_nine_eq]; exact hz

/-- Digit-equivalent numbers have permutations as their big-endian non-leading digit tails. -/
theorem DigitEquiv.digitsBE_tail_perm {x y : ℕ} (h : DigitEquiv x y) :
    (digitsBE 10 x).tail.Perm (digitsBE 10 y).tail := by
  rcases (digitEquiv_iff x y).mp h with ⟨hx, hy, hlead, hperm⟩
  have hBE : (digitsBE 10 x).Perm (digitsBE 10 y) := by
    simp only [digitsBE_def]
    exact (List.reverse_perm _).trans (hperm.trans (List.reverse_perm _).symm)
  rw [digitsBE_eq_cons_tail_local hx, digitsBE_eq_cons_tail_local hy, hlead] at hBE
  exact (List.perm_cons (leadingDigit 10 y)).mp hBE

/-- Every number `y` digit-equivalent to a basic number `z` satisfies `z ≤ y`. -/
theorem le_of_digitEquiv_isBasic {y z : ℕ} (h : DigitEquiv y z) (hz : IsBasic 10 z) : z ≤ y := by
  rcases (digitEquiv_iff y z).mp h with ⟨hy, hz0, hlead, _⟩
  have hpw : (digitsBE 10 z).tail.Pairwise (· ≤ ·) := ((isBasic_iff 10 z).mp hz).2.2
  have hperm : (digitsBE 10 z).tail.Perm (digitsBE 10 y).tail := h.digitsBE_tail_perm.symm
  have hlt : ∀ d ∈ (digitsBE 10 y).tail, d < 10 := fun d hd =>
    Nat.digits_lt_base (by omega) (List.mem_reverse.mp (List.mem_of_mem_tail hd))
  have hle_tail := ofDigits_reverse_le_of_perm_pairwise (b := 10) (by omega) hperm hpw hlt
  rw [ofDigits_eq_leadingDigit_add (b := 10) hz0, ofDigits_eq_leadingDigit_add (b := 10) hy,
    hlead, hperm.length_eq]
  exact Nat.add_le_add_left hle_tail _

/-! ### Reduction to basic numbers and `DigitEquiv` transfer -/

/-- Any base-10 elated number `y` of height `k ≥ 11` admits a basic number `y' ≤ y` of the same
height and leading digit, with no more digits, and digit-equivalent to `y` when lengths agree. -/
theorem exists_basic_le_of_height {k y : ℕ} (hk : 11 ≤ k) (hy : IsElatedHeight 10 y k) :
    ∃ y', IsBasic 10 y' ∧ IsElatedHeight 10 y' k ∧ y' ≤ y ∧
      leadingDigit 10 y' = leadingDigit 10 y ∧
      (Nat.digits 10 y').length ≤ (Nat.digits 10 y).length ∧
      ((Nat.digits 10 y').length = (Nat.digits 10 y).length → DigitEquiv y y') := by
  have hy0 : 0 < y := ((isElatedHeight_iff 10 y k).mp hy).1
  set d := leadingDigit 10 y
  set T := (digitsBE 10 y).tail
  have hD : digitsBE 10 y = d :: T := digitsBE_eq_cons_tail_local hy0
  have hd_pos : 0 < d := leadingDigit_pos hy0
  have hd_lt : d < 10 := leadingDigit_lt (by omega) hy0
  have hT_lt : ∀ t ∈ T, t < 10 := fun t ht =>
    Nat.digits_lt_base (by omega) (List.mem_reverse.mp (by rw [← digitsBE_def, hD]; simp [ht]))
  set Tnz := T.filter (fun t => !Nat.beq t 0)
  set Ts := Tnz.mergeSort (· ≤ ·)
  have hperm_s : Ts.Perm Tnz := List.mergeSort_perm Tnz (· ≤ ·)
  have hpw_s : Ts.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        rw [Bool.or_eq_true]
        rcases le_total a b with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h)) Tnz).imp fun h => of_decide_eq_true h
  have hTs_pos : ∀ t ∈ Ts, 0 < t := fun t ht => by
    have hmem := hperm_s.subset ht
    simp only [Tnz, List.mem_filter, Bool.not_eq_true'] at hmem
    cases t with
    | zero => simp [Nat.beq] at hmem
    | succ t => omega
  have hTs_lt : ∀ t ∈ Ts, t < 10 := fun t ht =>
    hT_lt t (List.mem_filter.mp (hperm_s.subset ht)).1
  set y' := Nat.ofDigits 10 (d :: Ts).reverse
  have hy'_dig : Nat.digits 10 y' = (d :: Ts).reverse :=
    Nat.digits_ofDigits 10 (by omega) (d :: Ts).reverse
      (fun t ht => by
        rcases List.mem_cons.mp (List.mem_reverse.mp ht) with rfl | ht'
        · exact hd_lt
        · exact hTs_lt t ht')
      (fun _ => by rw [List.getLast_reverse]; exact Nat.ne_of_gt hd_pos)
  have hy'_BE : digitsBE 10 y' = d :: Ts := by simp [digitsBE_def, hy'_dig]
  have hy'_eq : y' = d * 10 ^ Ts.length + Nat.ofDigits 10 Ts.reverse :=
    ofDigits_reverse_cons 10 d Ts
  have hy'_pos : 0 < y' := by
    have hmul : 0 < d * 10 ^ Ts.length := Nat.mul_pos hd_pos (pow_pos (by omega) _)
    omega
  have hy'_lead : leadingDigit 10 y' = d := by
    rw [leadingDigit_eq_headD_digitsBE, hy'_BE]; rfl
  have hS_eq : S₂ 10 y' = S₂ 10 y := by
    rw [S₂_eq_sum_digitsBE, S₂_eq_sum_digitsBE, hy'_BE, hD]
    simp only [List.map_cons, List.sum_cons]
    rw [(hperm_s.map (· ^ 2)).sum_eq, sum_sq_filter_ne_zero]
  have hE_eq : E₂ 10 y' = E₂ 10 y := by rw [E₂_def, E₂_def, hy'_lead, hS_eq]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hy'_ht : IsElatedHeight 10 y' (m + 1) := by
    have hy_s := isElatedHeight_succ_iff.mp hy
    have hne1 : y' ≠ 1 := fun h1 => by
      have hE1 : E₂ 10 y = 1 := by rw [← hE_eq, h1, E₂_one (by omega)]
      exact ((isElatedHeight_iff 10 (E₂ 10 y) m).mp hy_s.2.2).2.2 0 (by omega) (by simpa using hE1)
    exact isElatedHeight_succ_iff.mpr ⟨hy'_pos, hne1, hE_eq ▸ hy_s.2.2⟩
  have hy'_gt : 2187 < y' := lt_of_isElatedHeight_gt_ten hk hy'_ht
  have hy'_bas : IsBasic 10 y' := (isBasic_iff 10 y').mpr ⟨by omega, by
    simpa [hy'_BE] using hTs_pos, by simpa [hy'_BE] using hpw_s⟩
  have hlen_y : (Nat.digits 10 y).length = T.length + 1 := by
    have : (digitsBE 10 y).length = T.length + 1 := by rw [hD]; rfl
    simpa [digitsBE_def] using this
  have hlen_y' : (Nat.digits 10 y').length = Ts.length + 1 := by simp [hy'_dig]
  have hTs_le : Ts.length ≤ T.length := by rw [hperm_s.length_eq]; exact List.length_filter_le _ T
  have hy_eq : y = d * 10 ^ T.length + Nat.ofDigits 10 T.reverse := ofDigits_eq_leadingDigit_add hy0
  have hy'_le : y' ≤ y := by
    rcases eq_or_lt_of_le hTs_le with hlen_eq | hlen_lt
    · have hpermT : Ts.Perm T :=
        (filter_eq_self_of_length_eq (by rw [← hperm_s.length_eq, hlen_eq])) ▸ hperm_s
      rw [hy'_eq, hy_eq, hlen_eq]
      exact Nat.add_le_add_left
        (ofDigits_reverse_le_of_perm_pairwise (b := 10) (by omega) hpermT hpw_s hT_lt) _
    · have hlt_y' : y' < 10 ^ (Ts.length + 1) := by
        rw [← hlen_y']; exact Nat.lt_base_pow_length_digits (by omega)
      have hpow_le : 10 ^ (Ts.length + 1) ≤ 10 ^ T.length :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hdm : 10 ^ T.length ≤ d * 10 ^ T.length := Nat.le_mul_of_pos_left _ hd_pos
      omega
  refine ⟨y', hy'_bas, hy'_ht, hy'_le, hy'_lead, by omega, fun hlen_eq => ?_⟩
  have hpermT : Ts.Perm T :=
    (filter_eq_self_of_length_eq (by rw [← hperm_s.length_eq]; omega)) ▸ hperm_s
  refine (digitEquiv_iff y y').mpr ⟨hy0, hy'_pos, hy'_lead.symm, ?_⟩
  have hBE_perm : (digitsBE 10 y).Perm (digitsBE 10 y') := by
    rw [hD, hy'_BE]; exact hpermT.symm.cons d
  have hrev := (List.reverse_perm _).trans (hBE_perm.trans (List.reverse_perm _).symm)
  simpa [digitsBE_def] using hrev

/-- Lower bound `leadingDigit b x * b ^ ((Nat.digits b x).length - 1) ≤ x` for `x > 0`. -/
theorem leadingDigit_mul_pow_le {b x : ℕ} (hx : 0 < x) :
    leadingDigit b x * b ^ ((Nat.digits b x).length - 1) ≤ x := by
  have hlen : (digitsBE b x).tail.length = (Nat.digits b x).length - 1 := by
    simp [digitsBE_def]
  have hof := ofDigits_eq_leadingDigit_add (b := b) hx
  rw [hlen] at hof; omega

/-- If every basic base-10 height-`k` (`k ≥ 11`) number below `d₀ * 10 ^ M` has leading digit `d₀`
and length `M`, then every base-10 height-`k` number `y < d₀ * 10 ^ M` is digit-equivalent to some
such basic number. -/
theorem exists_basic_digitEquiv_of_lt {k y d₀ M : ℕ} (hk : 11 ≤ k)
    (hy : IsElatedHeight 10 y k) (hlt : y < d₀ * 10 ^ M)
    (hbasic : ∀ y', IsBasic 10 y' → IsElatedHeight 10 y' k → y' < d₀ * 10 ^ M →
      leadingDigit 10 y' = d₀ ∧ (Nat.digits 10 y').length = M) :
    ∃ y', IsBasic 10 y' ∧ IsElatedHeight 10 y' k ∧ y' < d₀ * 10 ^ M ∧ DigitEquiv y y' := by
  rcases exists_basic_le_of_height hk hy with ⟨y', hy'_bas, hy'_ht, hy'_le, hlead, hlen_le, heq⟩
  have hy'_lt : y' < d₀ * 10 ^ M := lt_of_le_of_lt hy'_le hlt
  rcases hbasic y' hy'_bas hy'_ht hy'_lt with ⟨hd0, hlenM⟩
  have hy_pos : 0 < y := ((isElatedHeight_iff 10 y k).mp hy).1
  have hlen_eq : (Nat.digits 10 y').length = (Nat.digits 10 y).length := by
    by_contra hne
    have hpow : 10 ^ M ≤ 10 ^ ((Nat.digits 10 y).length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlb := leadingDigit_mul_pow_le (b := 10) hy_pos
    rw [← hlead, hd0] at hlb
    have : d₀ * 10 ^ M ≤ y := le_trans (Nat.mul_le_mul_left d₀ hpow) hlb
    omega
  exact ⟨y', hy'_bas, hy'_ht, hy'_lt, heq hlen_eq⟩

/-! ### Basic-number decomposition, `E₂` bounds, and `minPreimage` membership -/

/-- General upper bound on $E_{2,10}(x)$ in terms of its leading digit and digit-length bound. -/
theorem E₂_ten_le_of_length_le {x L : ℕ} (hx : 0 < x) (hL : (Nat.digits 10 x).length ≤ L) :
    E₂ 10 x ≤ leadingDigit 10 x * (leadingDigit 10 x ^ 2 + (L - 1) * 81) := by
  have hD := digitsBE_eq_cons_tail_local (b := 10) hx
  have hlen : (digitsBE 10 x).tail.length = (Nat.digits 10 x).length - 1 := by
    simp [digitsBE_def]
  have hS : S₂ 10 x = leadingDigit 10 x ^ 2 + ((digitsBE 10 x).tail.map (· ^ 2)).sum := by
    rw [S₂_eq_sum_digitsBE, hD]; simp
  have hlt : ∀ d ∈ (digitsBE 10 x).tail, d < 10 := fun d hd =>
    Nat.digits_lt_base (by omega) (List.mem_reverse.mp (List.mem_of_mem_tail hd))
  rw [E₂_def, hS]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (le_trans (list_sum_sq_le_81 hlt) (Nat.mul_le_mul_right 81 (by omega))) _)

/-- If `0 < x < d₀ * 10 ^ M` with `d₀ ≤ 9` and `leadingDigit 10 x < d₀`, then
`E₂ 10 x ≤ (d₀ - 1) * ((d₀ - 1) ^ 2 + M * 81)`. -/
theorem E₂_ten_le_of_leadingDigit_lt {x d₀ M : ℕ} (hx : 0 < x) (hd₀ : d₀ ≤ 9)
    (hlt : x < d₀ * 10 ^ M) (hlead : leadingDigit 10 x < d₀) :
    E₂ 10 x ≤ (d₀ - 1) * ((d₀ - 1) ^ 2 + M * 81) := by
  have hx_pow : x < 10 ^ (M + 1) := by
    rw [pow_succ']
    have : d₀ * 10 ^ M ≤ 10 * 10 ^ M := Nat.mul_le_mul_right _ (by omega)
    omega
  have h1 := E₂_ten_le_of_length_le hx ((Nat.digits_length_le_iff (by omega) x).mpr hx_pow)
  have hd_le : leadingDigit 10 x ≤ d₀ - 1 := by omega
  have hsq : leadingDigit 10 x ^ 2 ≤ (d₀ - 1) ^ 2 := Nat.pow_le_pow_left hd_le 2
  exact le_trans h1 (Nat.mul_le_mul hd_le (by simpa using Nat.add_le_add_right hsq (M * 81)))

/-- If `0 < x < d₀ * 10 ^ M` and `d₀ ≤ leadingDigit 10 x`, then `(Nat.digits 10 x).length ≤ M`. -/
theorem digits_length_le_of_leadingDigit_ge {x d₀ M : ℕ} (hx : 0 < x)
    (hlt : x < d₀ * 10 ^ M) (hlead : d₀ ≤ leadingDigit 10 x) :
    (Nat.digits 10 x).length ≤ M := by
  by_contra hgt
  have hpow : 10 ^ M ≤ 10 ^ ((Nat.digits 10 x).length - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have : d₀ * 10 ^ M ≤ x := le_trans (Nat.mul_le_mul hlead hpow) (leadingDigit_mul_pow_le hx)
  omega

/-- Tail decomposition of a base-10 basic number `x` into its leading digit and fully basic tail. -/
theorem isBasic_ten_decomp {x : ℕ} (hbas : IsBasic 10 x) :
    ∃ x' L : ℕ, 1 ≤ L ∧ IsFullyBasic 10 x' ∧ (Nat.digits 10 x').length = L ∧
      (Nat.digits 10 x).length = L + 1 ∧ x = leadingDigit 10 x * 10 ^ L + x' ∧
      E₂ 10 x = leadingDigit 10 x * (leadingDigit 10 x ^ 2 + S₂ 10 x') := by
  rcases (isBasic_iff 10 x).mp hbas with ⟨hx10, hT_pos, hT_pw⟩
  have hx0 : 0 < x := by omega
  set d := leadingDigit 10 x
  set T := (digitsBE 10 x).tail
  have hD : digitsBE 10 x = d :: T := digitsBE_eq_cons_tail_local hx0
  have hT_ne : T ≠ [] := fun hnil => by
    have hlen1 : (Nat.digits 10 x).length = 1 := by
      have : (digitsBE 10 x).length = 1 := by rw [hD, hnil]; rfl
      simpa [digitsBE_def] using this
    have : x < 10 ^ 1 := by rw [← hlen1]; exact Nat.lt_base_pow_length_digits (by omega)
    omega
  have hT_lt : ∀ t ∈ T, t < 10 := fun t ht =>
    Nat.digits_lt_base (by omega) (List.mem_reverse.mp (by rw [← digitsBE_def, hD]; simp [ht]))
  set x' := Nat.ofDigits 10 T.reverse
  have hx'_dig : Nat.digits 10 x' = T.reverse :=
    Nat.digits_ofDigits 10 (by omega) T.reverse (fun t ht => hT_lt t (List.mem_reverse.mp ht))
      fun hne => by have := hT_pos _ (List.mem_reverse.mp (List.getLast_mem hne)); omega
  have hx'_pos : 0 < x' := by
    cases hTr : T.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hTr) hT_ne
    | cons a tl =>
      have ha : 0 < a := hT_pos a (List.mem_reverse.mp (by rw [hTr]; simp))
      dsimp only [x']; rw [hTr, Nat.ofDigits_cons]; omega
  have hx'_fb : IsFullyBasic 10 x' := (isFullyBasic_iff 10 x').mpr
    ⟨hx'_pos, by simpa [digitsBE_def, hx'_dig] using hT_pos,
      by simpa [digitsBE_def, hx'_dig] using hT_pw⟩
  set L := T.length
  have hx'_len : (Nat.digits 10 x').length = L := by simp [hx'_dig, L]
  have hx_len : (Nat.digits 10 x).length = L + 1 := by
    have : (digitsBE 10 x).length = L + 1 := by rw [hD]; rfl
    simpa [digitsBE_def] using this
  have hx_eq : x = d * 10 ^ L + x' := ofDigits_eq_leadingDigit_add hx0
  have hd_pos : 0 < d := leadingDigit_pos hx0
  have hd_lt : d < 10 := leadingDigit_lt (by omega) hx0
  have hx'_lt : x' < 10 ^ L := by
    simpa [hx'_len] using Nat.lt_base_pow_length_digits (b := 10) (m := x') (by omega)
  have hEx : E₂ 10 x = d * (d ^ 2 + S₂ 10 x') := by
    rw [hx_eq, E₂_mul_pow_add (by omega) hd_pos hx'_lt, E₂_of_lt hd_pos hd_lt,
      leadingDigit_of_lt hd_pos hd_lt]
    ring
  exact ⟨x', L, List.length_pos_iff.mpr hT_ne, hx'_fb, hx'_len, hx_len, hx_eq, hEx⟩

/-- If `x'` is a fully basic preimage of `a` whose digit length is at most that of some element
`u ∈ minPreimage b a`, then `x' ∈ minPreimage b a`. -/
theorem mem_minPreimage_of_length_le {b a x' u : ℕ}
    (hx' : IsFullyBasic b x') (hS : S₂ b x' = a)
    (hu : u ∈ minPreimage b a) (hlen : (Nat.digits b x').length ≤ (Nat.digits b u).length) :
    x' ∈ minPreimage b a := by
  rcases (mem_minPreimage_iff b a u).mp hu with ⟨_, _, hmin⟩
  exact (mem_minPreimage_iff b a x').mpr ⟨hx', hS, fun v hv hSv => le_trans hlen (hmin v hv hSv)⟩

/-- Boolean check that a list of natural numbers is nondecreasing. -/
@[expose] def isNondecr10 : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isNondecr10 (b :: rest)

/-- Fuel-bounded Boolean check that `u` is base-10 basic. -/
@[expose] def isBasicFuel10 (fuel u : ℕ) : Bool :=
  let ds := (digitsFuel 10 fuel u).reverse
  decide (10 < u) && ds.tail.all (fun x => decide (0 < x)) && isNondecr10 ds.tail

/-- Soundness of `isBasicFuel10` for numbers strictly below `10 ^ fuel`. -/
theorem isBasicFuel10_sound {fuel u : ℕ} (hu : u < 10 ^ fuel) (h : isBasicFuel10 fuel u = true) :
    IsBasic 10 u := by
  simp only [isBasicFuel10, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [digitsFuel_eq_digits (by omega) hu] at h
  refine (isBasic_iff 10 u).mpr ⟨h.1.1, fun d hd => h.1.2 d hd, ?_⟩
  have aux : ∀ L : List ℕ, isNondecr10 L = true → L.Pairwise (· ≤ ·) := by
    intro L; induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons a tl ih =>
      cases tl with
      | nil => intro _; exact List.pairwise_singleton _ a
      | cons b rest =>
        intro hnd
        simp only [isNondecr10, Bool.and_eq_true, decide_eq_true_eq] at hnd
        have hpw := ih hnd.2
        rw [List.pairwise_cons]
        exact ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hnd.1
          · exact le_trans hnd.1 ((List.pairwise_cons.mp hpw).1 x hx'), hpw⟩
  exact aux _ h.2

/-- If `p - 1` is base-10 basic, then `p * 10 ^ q - 1` is also base-10 basic. -/
theorem isBasic_ten_mul_pow_sub_one {p q : ℕ} (hp : IsBasic 10 (p - 1)) :
    IsBasic 10 (p * 10 ^ q - 1) := by
  rcases (isBasic_iff 10 (p - 1)).mp hp with ⟨hp10, hpos, hpw⟩
  have h1 : 1 ≤ 10 ^ q := Nat.one_le_pow q 10 (by omega)
  have hgt10 : 10 < p * 10 ^ q - 1 := by
    have : 12 ≤ p * 10 ^ q := le_trans (by omega : 12 ≤ p) (Nat.le_mul_of_pos_right p h1)
    omega
  have hdig := digits_mul_pow_sub_one (b := 10) (p := p) (q := q) (by omega) (by omega)
  have hBE : digitsBE 10 (p * 10 ^ q - 1) = digitsBE 10 (p - 1) ++ List.replicate q 9 := by
    simp [digitsBE_def, hdig]
  have hne : digitsBE 10 (p - 1) ≠ [] := by
    simp [digitsBE_def, Nat.digits_ne_nil_iff_ne_zero.mpr (by omega : p - 1 ≠ 0)]
  have htail : (digitsBE 10 (p * 10 ^ q - 1)).tail =
      (digitsBE 10 (p - 1)).tail ++ List.replicate q 9 := by
    rw [hBE]; cases hd : digitsBE 10 (p - 1) with | nil => exact absurd hd hne | cons a tl => rfl
  refine (isBasic_iff 10 (p * 10 ^ q - 1)).mpr ⟨hgt10, ?_, ?_⟩
  · rw [htail]; intro d hd
    rcases List.mem_append.mp hd with hd' | hd'
    · exact hpos d hd'
    · rw [List.mem_replicate] at hd'; omega
  · rw [htail, List.pairwise_append]
    refine ⟨hpw, List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb => ?_⟩
    rw [List.mem_replicate] at hb
    have ha_lt : a < 10 :=
      Nat.digits_lt_base (by omega) (List.mem_reverse.mp (List.mem_of_mem_tail ha))
    omega

/-- Residue of `p * 10 ^ q - 1` modulo $9$. -/
theorem mod_nine_mul_pow_sub_one {p q : ℕ} (hp : 1 ≤ p) : (p * 10 ^ q - 1) % 9 = (p - 1) % 9 := by
  have hpow : 10 ^ q % 9 = 1 := by
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ, Nat.mul_mod, ih]
  have h1 : 1 ≤ 10 ^ q := Nat.one_le_pow q 10 (by omega)
  have hde : p * 10 ^ q - 1 = (p - 1) * 10 ^ q + (10 ^ q - 1) := by
    zify [hp, h1, show 1 ≤ p * 10 ^ q from Nat.mul_pos hp h1]; ring
  have h9 : (10 ^ q - 1) % 9 = 0 := by omega
  rw [hde, Nat.add_mod, Nat.mul_mod, hpow, h9]; simp

/-! ### Divisibility, digit-peeling, and modular-exponentiation helpers -/

/-- If `rest` is a permutation of `[8, 8, 8] ++ List.replicate m 9` and `8` divides
`Nat.ofDigits 10 rest.reverse`, then `rest = List.replicate m 9 ++ [8, 8, 8]`. -/
theorem eq_replicate_nine_append_888_of_perm_dvd_eight {rest : List ℕ} {m : ℕ}
    (hperm : rest.Perm ([8, 8, 8] ++ List.replicate m 9))
    (hdvd : 8 ∣ Nat.ofDigits 10 rest.reverse) :
    rest = List.replicate m 9 ++ [8, 8, 8] := by
  have hlen : rest.reverse.length = m + 3 := by rw [List.length_reverse, hperm.length_eq]; simp
  have hmem89 : ∀ d ∈ rest.reverse, d = 8 ∨ d = 9 := fun d hd => by
    have hmem := hperm.subset (List.mem_reverse.mp hd)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hmem
    rcases hmem with (rfl | rfl | rfl) | ⟨_, rfl⟩ <;> tauto
  rcases hrev : rest.reverse with _ | ⟨c, _ | ⟨b, _ | ⟨a, tl⟩⟩⟩
  · rw [hrev] at hlen; simp at hlen
  · rw [hrev] at hlen; simp at hlen
  · rw [hrev] at hlen; simp at hlen
  · rw [hrev] at hdvd; simp only [Nat.ofDigits_cons] at hdvd
    have hc := hmem89 c (by rw [hrev]; simp)
    have hb := hmem89 b (by rw [hrev]; simp)
    have ha := hmem89 a (by rw [hrev]; simp)
    have hmod8 : (c + 10 * (b + 10 * a)) % 8 = 0 := by rcases hdvd with ⟨k, hk⟩; omega
    have hc8 : c = 8 := by rcases hc with rfl | rfl <;> omega
    have hb8 : b = 8 := by rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> omega
    have ha8 : a = 8 := by rcases ha with rfl | rfl <;> omega
    subst hc8; subst hb8; subst ha8
    have hperm_rev : (8 :: 8 :: 8 :: tl).Perm ([8, 8, 8] ++ List.replicate m 9) := by
      rw [← hrev]; exact (List.reverse_perm _).trans hperm
    simp only [List.cons_append, List.nil_append] at hperm_rev
    have htl_eq : tl = List.replicate m 9 :=
      List.perm_replicate.mp ((List.perm_cons 8).mp ((List.perm_cons 8).mp ((List.perm_cons 8).mp
        hperm_rev)))
    have hrest : rest = (8 :: 8 :: 8 :: tl).reverse := by
      have := congrArg List.reverse hrev; simpa using this
    rw [hrest, htl_eq]; simp

/-- If `y` has leading digit `8`, `8 ∣ y`, and its non-leading digits are a permutation of
`[8, 8, 8] ++ List.replicate m 9`, then `y = 8 * 10 ^ (m + 3) + (10 ^ m - 1) * 10 ^ 3 + 888`. -/
theorem digits_eq_of_perm_eight_nine_dvd_eight {y m : ℕ} (hy : 0 < y)
    (hlead : leadingDigit 10 y = 8) (hdvd : 8 ∣ y)
    (hperm : (digitsBE 10 y).tail.Perm ([8, 8, 8] ++ List.replicate m 9)) :
    y = 8 * 10 ^ (m + 3) + (10 ^ m - 1) * 10 ^ 3 + 888 := by
  have hlen : (digitsBE 10 y).tail.length = m + 3 := by rw [hperm.length_eq]; simp
  have hy_eq : y = 8 * 10 ^ (m + 3) + Nat.ofDigits 10 (digitsBE 10 y).tail.reverse := by
    have := ofDigits_eq_leadingDigit_add (b := 10) hy; rwa [hlead, hlen] at this
  have hdvd_tail : 8 ∣ Nat.ofDigits 10 (digitsBE 10 y).tail.reverse := by
    rcases hdvd with ⟨k, hk⟩; exact ⟨k - 10 ^ (m + 3), by rw [Nat.mul_sub_left_distrib]; omega⟩
  have htail := eq_replicate_nine_append_888_of_perm_dvd_eight hperm hdvd_tail
  rw [hy_eq, htail, ofDigits_reverse_append]
  have hrep : Nat.ofDigits 10 (List.replicate m 9).reverse = 10 ^ m - 1 := by
    rw [List.reverse_replicate, ← digits_pow_sub_one (b := 10) (by omega) m, Nat.ofDigits_digits]
  rw [hrep]
  simp only [List.length_cons, List.length_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_nil]; omega

/-- If every non-leading base-10 digit of `y` is odd and `10 ≤ y`, then `¬ 8 ∣ y`. -/
theorem not_dvd_eight_of_tail_odd {y : ℕ} (hy : 10 ≤ y)
    (hodd : ∀ d ∈ (digitsBE 10 y).tail, d % 2 = 1) : ¬ 8 ∣ y := by
  have hy0 : 0 < y := by omega
  have hD := digitsBE_eq_cons_tail_local (b := 10) hy0
  have hT_ne : (digitsBE 10 y).tail ≠ [] := fun hnil => by
    have hlen1 : (Nat.digits 10 y).length = 1 := by
      have : (digitsBE 10 y).length = 1 := by rw [hD, hnil]; rfl
      simpa [digitsBE_def] using this
    have : y < 10 ^ 1 := by rw [← hlen1]; exact Nat.lt_base_pow_length_digits (by omega)
    omega
  have hrev_eq : (digitsBE 10 y).tail.reverse ++ [leadingDigit 10 y] =
      (y % 10) :: Nat.digits 10 (y / 10) := by
    have h1 := congrArg List.reverse hD
    simp only [List.reverse_cons] at h1
    rw [digitsBE_def, List.reverse_reverse] at h1
    rw [digitsBE_def, ← h1, Nat.digits_def' (by omega) hy0]
  have hmod_mem : y % 10 ∈ (digitsBE 10 y).tail := by
    cases hTr : (digitsBE 10 y).tail.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hTr) hT_ne
    | cons a tl =>
      rw [hTr, List.cons_append, List.cons.injEq] at hrev_eq
      exact List.mem_reverse.mp (by rw [hTr, hrev_eq.1]; simp)
  have := hodd (y % 10) hmod_mem; omega

/-- If `(digitsBE 10 y).tail` is a permutation of `8 :: S` where every element of `S` is odd and
`S` is nonempty, then `¬ 8 ∣ y`. -/
theorem not_dvd_eight_of_tail_perm_single_eight {y : ℕ} {S : List ℕ}
    (hy : 0 < y) (hS_ne : S ≠ []) (hS_odd : ∀ d ∈ S, d % 2 = 1)
    (hperm : (digitsBE 10 y).tail.Perm (8 :: S)) : ¬ 8 ∣ y := by
  have hT_len : 2 ≤ (digitsBE 10 y).tail.length := by
    rw [hperm.length_eq, List.length_cons]
    have := List.length_pos_iff.mpr hS_ne; omega
  have hrev_len : 2 ≤ (digitsBE 10 y).tail.reverse.length := by simpa using hT_len
  rcases hrev : (digitsBE 10 y).tail.reverse with _ | ⟨c, _ | ⟨b, tl⟩⟩
  · rw [hrev] at hrev_len; simp at hrev_len
  · rw [hrev] at hrev_len; simp at hrev_len
  · have hy_eq : y = Nat.ofDigits 10 (c :: b :: tl) +
        leadingDigit 10 y * 10 ^ (digitsBE 10 y).tail.length := by
      have := ofDigits_eq_leadingDigit_add (b := 10) hy
      rw [hrev] at this; omega
    have hpow4 : 4 ∣ 10 ^ (digitsBE 10 y).tail.length := by
      have hr : (digitsBE 10 y).tail.length = ((digitsBE 10 y).tail.length - 2) + 2 := by omega
      rw [hr, pow_add]; exact dvd_mul_of_dvd_right (by norm_num : 4 ∣ 10 ^ 2) _
    intro hdvd8
    rcases hdvd8 with ⟨k, hk⟩
    rcases hpow4 with ⟨p, hp⟩
    have hy4 : y = c + 10 * b + 4 * (25 * Nat.ofDigits 10 tl + leadingDigit 10 y * p) := by
      conv_lhs => rw [hy_eq, hp]
      simp only [Nat.ofDigits_cons]; ring
    have hmod4 : (c + 10 * b) % 4 = 0 := by omega
    have hperm_cb : (c :: b :: tl).Perm (8 :: S) := by
      rw [← hrev]; exact (List.reverse_perm _).trans hperm
    have hc8 : c = 8 := by
      rcases List.mem_cons.mp (hperm_cb.subset (List.mem_cons_self ..)) with rfl | hcS
      · rfl
      · have := hS_odd c hcS; omega
    subst hc8
    have hb_odd : b % 2 = 1 :=
      hS_odd b (((List.perm_cons 8).mp hperm_cb).subset (List.mem_cons_self ..))
    omega

/-- Top-digit peeling lemma: if `L` is a permutation of `a :: S` with `a` minimal in `S`, and the
base-10 value of `pref ++ L` is strictly below `(ofDigitsBE pref * 10 + (a + 1)) * 10 ^ S.length`,
then `L` begins with `a` and its tail is a permutation of `S`. -/
theorem peel_head_of_perm_lt {pref L S : List ℕ} {a : ℕ}
    (hperm : L.Perm (a :: S)) (hmin : ∀ d ∈ S, a ≤ d)
    (hlt : Nat.ofDigits 10 (pref ++ L).reverse <
      (Nat.ofDigits 10 pref.reverse * 10 + (a + 1)) * 10 ^ S.length) :
    ∃ rest, L = a :: rest ∧ rest.Perm S := by
  cases L with
  | nil => simp at hperm
  | cons h rest =>
    have hlen : rest.length = S.length := by
      have := hperm.length_eq; simp only [List.length_cons] at this; omega
    have ha_le : a ≤ h := by
      rcases List.mem_cons.mp (hperm.subset (List.mem_cons_self ..)) with rfl | hS
      · exact le_rfl
      · exact hmin h hS
    have hval : Nat.ofDigits 10 (pref ++ h :: rest).reverse =
        (Nat.ofDigits 10 pref.reverse * 10 + h) * 10 ^ rest.length +
          Nat.ofDigits 10 rest.reverse := by
      rw [ofDigits_reverse_append, ofDigits_reverse_cons]
      simp only [List.length_cons, pow_succ]; ring
    have hh_eq : h = a := by
      by_contra hne
      have hpow : (Nat.ofDigits 10 pref.reverse * 10 + (a + 1)) * 10 ^ S.length ≤
          (Nat.ofDigits 10 pref.reverse * 10 + h) * 10 ^ rest.length := by
        rw [hlen]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    subst hh_eq
    exact ⟨rest, rfl, (List.perm_cons h).mp hperm⟩

/-- Uniqueness under small additive slack for numbers of the form
`(d₀ * 1000 + a * 100 + b * 10 + 9) * 10 ^ m - 1`: if `DigitEquiv y z` and `y ≤ z + C` with
`C < 8 * 10 ^ (m - 1)`, then `y = z`. -/
theorem eq_of_digitEquiv_four_prefix_nine_tail {y d₀ a b m C : ℕ}
    (hd₀_pos : 1 ≤ d₀) (hd₀_le : d₀ ≤ 9) (ha_pos : 1 ≤ a) (hab : a ≤ b) (hb8 : b ≤ 8)
    (hm : 1 ≤ m) (hC : C < 8 * 10 ^ (m - 1))
    (heq : DigitEquiv y ((d₀ * 1000 + a * 100 + b * 10 + 9) * 10 ^ m - 1))
    (hle : y ≤ (d₀ * 1000 + a * 100 + b * 10 + 9) * 10 ^ m - 1 + C) :
    y = (d₀ * 1000 + a * 100 + b * 10 + 9) * 10 ^ m - 1 := by
  set p := d₀ * 1000 + a * 100 + b * 10 + 9
  set z := p * 10 ^ m - 1
  have hz_dig : Nat.digits 10 z = List.replicate m 9 ++ [8, b, a, d₀] := by
    rw [digits_mul_pow_sub_one (b := 10) (by omega) (by omega : 2 ≤ p)]
    congr 1
    have hp1 : p - 1 = 8 + 10 * (b + 10 * (a + 10 * d₀)) := by omega
    rw [hp1, Nat.digits_add 10 (by omega) 8 _ (by omega) (Or.inl (by omega)),
      Nat.digits_add 10 (by omega) b _ (by omega) (Or.inl (by omega)),
      Nat.digits_add 10 (by omega) a d₀ (by omega) (Or.inl (by omega)),
      Nat.digits_of_lt 10 d₀ (by omega) (by omega)]
  have hz_BE : digitsBE 10 z = d₀ :: a :: b :: 8 :: List.replicate m 9 := by
    simp [digitsBE_def, hz_dig]
  have hy0 : 0 < y := ((digitEquiv_iff y z).mp heq).1
  have hy_lead : leadingDigit 10 y = d₀ := by
    rw [((digitEquiv_iff y z).mp heq).2.2.1, leadingDigit_eq_headD_digitsBE, hz_BE]; rfl
  have hT_perm : (digitsBE 10 y).tail.Perm (a :: b :: 8 :: List.replicate m 9) := by
    simpa [hz_BE] using heq.digitsBE_tail_perm
  have hy_of : Nat.ofDigits 10 ([d₀] ++ (digitsBE 10 y).tail).reverse = y := by
    rw [List.singleton_append, ← hy_lead, ← digitsBE_eq_cons_tail_local hy0,
      digitsBE_def, List.reverse_reverse, Nat.ofDigits_digits]
  have h10m : 10 ^ m = 10 * 10 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
  have hpm : 1 ≤ p * 10 ^ m := Nat.mul_pos (by omega) h1
  have hz1 : z + 1 = p * 10 ^ m := Nat.sub_add_cancel hpm
  have hC_lt : C < 10 ^ m := by omega
  have hlt1 : Nat.ofDigits 10 ([d₀] ++ (digitsBE 10 y).tail).reverse <
      (Nat.ofDigits 10 [d₀].reverse * 10 + (a + 1)) *
        10 ^ (b :: 8 :: List.replicate m 9).length := by
    rw [hy_of]
    simp only [List.reverse_singleton, Nat.ofDigits_singleton, List.length_cons,
      List.length_replicate]
    have hpow2 : 10 ^ (m + 2) = 100 * 10 ^ m := by rw [pow_add]; ring
    have hmul : (p + 1) * 10 ^ m ≤ (d₀ * 10 + (a + 1)) * 100 * 10 ^ m :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hpow2, ← mul_assoc]; rw [add_mul, one_mul] at hmul; omega
  rcases peel_head_of_perm_lt hT_perm (fun d hd => by
    simp only [List.mem_cons, List.mem_replicate] at hd
    rcases hd with rfl | rfl | ⟨_, rfl⟩ <;> omega) hlt1 with ⟨r1, hr1_eq, hr1_perm⟩
  have hlt2 : Nat.ofDigits 10 ([d₀, a] ++ r1).reverse <
      (Nat.ofDigits 10 [d₀, a].reverse * 10 + (b + 1)) * 10 ^ (8 :: List.replicate m 9).length := by
    have hrew : [d₀, a] ++ r1 = [d₀] ++ (digitsBE 10 y).tail := by rw [hr1_eq]; rfl
    rw [hrew, hy_of]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero, List.length_cons,
      List.length_replicate]
    have hpow1 : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [pow_succ']
    have hmul : (p + 1) * 10 ^ m ≤ ((a + 10 * d₀) * 10 + (b + 1)) * 10 * 10 ^ m :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hpow1, ← mul_assoc]; rw [add_mul, one_mul] at hmul; omega
  rcases peel_head_of_perm_lt hr1_perm (fun d hd => by
    simp only [List.mem_cons, List.mem_replicate] at hd
    rcases hd with rfl | ⟨_, rfl⟩ <;> omega) hlt2 with ⟨r2, hr2_eq, hr2_perm⟩
  cases r2 with
  | nil => simp at hr2_perm
  | cons t3 r3 =>
    have ht3_8 : t3 = 8 := by
      have ht3_mem := hr2_perm.subset (List.mem_cons_self ..)
      simp only [List.mem_cons, List.mem_replicate] at ht3_mem
      rcases ht3_mem with rfl | ⟨_, rfl⟩
      · rfl
      · exfalso
        have hr3_perm : r3.Perm (8 :: List.replicate (m - 1) 9) := by
          have hrep : List.replicate m 9 = 9 :: List.replicate (m - 1) 9 := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_succ]
          rw [hrep] at hr2_perm
          exact (List.perm_cons 9).mp (hr2_perm.trans (List.Perm.swap 9 8 _))
        cases r3 with
        | nil => simp at hr3_perm
        | cons t4 r4 =>
          have ht4_ge : 8 ≤ t4 := by
            have := hr3_perm.subset (List.mem_cons_self ..)
            simp only [List.mem_cons, List.mem_replicate] at this
            rcases this with rfl | ⟨_, rfl⟩ <;> omega
          have hr4_len : r4.length = m - 1 := by
            have := hr3_perm.length_eq
            simp only [List.length_cons, List.length_replicate] at this; omega
          have hy_eq : y = p * 10 ^ m + t4 * 10 ^ (m - 1) + Nat.ofDigits 10 r4.reverse := by
            have hrew : [d₀, a, b, 9] ++ t4 :: r4 = [d₀] ++ (digitsBE 10 y).tail := by
              rw [hr1_eq, hr2_eq]; rfl
            rw [← hy_of, ← hrew, ofDigits_reverse_append]
            have hlen_t4 : (t4 :: r4).length = m := by simp [hr4_len]; omega
            have hpref : Nat.ofDigits 10 [d₀, a, b, 9].reverse = p := by
              simp [Nat.ofDigits_cons, p]; ring
            rw [hlen_t4, hpref, ofDigits_reverse_cons, hr4_len]; ring
          have hmul : 8 * 10 ^ (m - 1) ≤ t4 * 10 ^ (m - 1) := Nat.mul_le_mul_right _ ht4_ge
          omega
    subst ht3_8
    have hr3_eq : r3 = List.replicate m 9 := List.perm_replicate.mp ((List.perm_cons 8).mp hr2_perm)
    have hy_BE : digitsBE 10 y = digitsBE 10 z := by
      rw [digitsBE_eq_cons_tail_local hy0, hy_lead, hr1_eq, hr2_eq, hr3_eq, hz_BE]
    have hy_dig : Nat.digits 10 y = Nat.digits 10 z := by
      have := congrArg List.reverse hy_BE; simpa [digitsBE_def] using this
    rw [← Nat.ofDigits_digits 10 y, hy_dig, Nat.ofDigits_digits 10 z]

/-- Modular exponent reduction: if `b ^ φ % M = 1`, then `b ^ e % M = b ^ (e % φ) % M`. -/
theorem mod_pow_of_pow_mod_one {b φ M : ℕ} (h : b ^ φ % M = 1) (e : ℕ) :
    b ^ e % M = b ^ (e % φ) % M := by
  have hdiv := (Nat.div_add_mod e φ).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h, one_pow]
  simp only [Nat.mod_mod, Nat.mod_mul_mod, one_mul]

end

end Papers.arxiv_2409_09863
