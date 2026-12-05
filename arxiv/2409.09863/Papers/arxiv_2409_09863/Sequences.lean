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

public import Papers.arxiv_2409_09863.Defs

/-!
# Sequences of Consecutive Elated Numbers

This module formalizes Section 3 of
Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot, *Elated Numbers* (`arXiv:2409.09863`), proved
directly under standard Lean axioms:

- **Theorem 6 (, Grundman–Teeple)**: `isGoodSet_iff` — a finite set of positive
  integers is $(2, b)$-good iff all its elements are congruent modulo $\gcd(2, b - 1)$.
- **Lemma 7**: `Egood_explicit` and `Egood` — every $(2, b)$-good set can be
  shifted uniformly into any $u \in U_{2,b}^E$ under iteration of $E_{2,b}$.
- **Theorem 8**: `exists_d_consecutive_elatedAttracted` (and
  `exists_d_consecutive_isElated`) — arbitrarily long $d$-consecutive sequences of $u$-attracted
  numbers for $E_{2,b}$, where $d = \gcd(2, b - 1)$.
- **Theorem 9**: `exists_consecutive_elatedAttracted_of_even` —
  arbitrarily long consecutive sequences of $u$-attracted numbers for $E_{2,b}$ when $u$ is even.
- **Corollary 10**: `exists_consecutive_not_isElated` — arbitrarily long consecutive sequences of
  non-$b$-elated numbers whenever $U_{2,b}^E \neq \{1\}$.
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Private arithmetic and iteration helpers -/

private lemma gcd_two_sub_one_of_even {b : ℕ} (hb : 2 ≤ b) (heven : Even b) :
    Nat.gcd 2 (b - 1) = 1 := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hodd : (k + k - 1) % 2 = 1 := by omega
  have hdvd : Nat.gcd 2 (k + k - 1) ∣ 2 := Nat.gcd_dvd_left 2 _
  have hdvd2 : Nat.gcd 2 (k + k - 1) ∣ k + k - 1 := Nat.gcd_dvd_right 2 _
  have hle : Nat.gcd 2 (k + k - 1) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < Nat.gcd 2 (k + k - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  by_contra hne
  have heq : Nat.gcd 2 (k + k - 1) = 2 := by omega
  rw [heq] at hdvd2
  omega

private lemma gcd_two_sub_one_of_odd {b : ℕ} (hb : 2 ≤ b) (hodd : Odd b) :
    Nat.gcd 2 (b - 1) = 2 := by
  rcases hodd with ⟨k, rfl⟩
  have h2 : 2 ∣ (2 * k + 1 - 1) := ⟨k, by omega⟩
  exact Nat.gcd_eq_left h2

private lemma iterate_S₂_modEq_two_of_odd {b a : ℕ} (hb : 3 ≤ b) (hodd : Odd b) (k : ℕ) :
    (S₂ b)^[k] a ≡ a [MOD 2] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (S₂_modEq_two_of_odd hb hodd).trans ih

private lemma repunitShift_modEq_two_of_odd {b r x : ℕ} (hb : 3 ≤ b) (hodd : Odd b) :
    repunitShift r b x ≡ x [MOD 2] := by
  have h := S₂_modEq_two_of_odd (a := repunitShift r b x) hb hodd
  rw [S₂_repunitShift (by omega)] at h
  exact h.symm

private lemma iterate_repunitShift_modEq_two_of_odd {b r x : ℕ} (hb : 3 ≤ b) (hodd : Odd b)
    (k : ℕ) : (repunitShift r b)^[k] x ≡ x [MOD 2] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (repunitShift_modEq_two_of_odd hb hodd).trans ih

private lemma lt_pow_of_ge_two {b n : ℕ} (hb : 2 ≤ b) : n < b ^ n :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb n)

private lemma S₂_of_lt' {b a : ℕ} (hab : a < b) : S₂ b a = a ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact S₂_of_lt ha hab

private lemma S₂_pow {b m : ℕ} (hb : 2 ≤ b) : S₂ b (b ^ m) = 1 := by
  have h := S₂_mul_pow_add (b := b) (x := 1) (y := 0) (s := m) hb (pow_pos (by omega) m)
  simpa [S₂_one hb] using h

private lemma S₂_mul_base {b c : ℕ} (hb : 2 ≤ b) : S₂ b (c * b) = S₂ b c := by
  have h := S₂_mul_pow_add (b := b) (x := c) (y := 0) (s := 1) hb (pow_pos (by omega) 1)
  simpa using h

private lemma S₂_repunitShift_add {b r x z : ℕ} (hb : 2 ≤ b) (hz : z < b ^ r) :
    S₂ b (repunitShift r b x + z) = x + S₂ b z := by
  rw [repunitShift_eq_pow_mul, mul_comm (b ^ r), S₂_mul_pow_add hb hz, S₂_repunitShift hb]

private lemma E₂_repunitShift_add {b r x z : ℕ} (hb : 2 ≤ b) (hx : 0 < x) (hz : z < b ^ r) :
    E₂ b (repunitShift r b x + z) = x + S₂ b z := by
  have hpos : 0 < repunitShift 0 b x := repunitShift_pos hb hx
  rw [repunitShift_eq_pow_mul, mul_comm (b ^ r), E₂_mul_pow_add hb hpos hz,
    E₂_repunitShift hb hx, leadingDigit_repunitShift hb hx, one_mul]

private lemma iterate_repunitShift_pos {b r x : ℕ} (hb : 2 ≤ b) (hx : 0 < x) (k : ℕ) :
    0 < (repunitShift r b)^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact repunitShift_pos hb ih

private lemma iterate_S₂_repunitShift_add {b r j x z : ℕ} (hb : 2 ≤ b)
    (hz : ∀ i < j, (S₂ b)^[i] z < b ^ r) :
    (S₂ b)^[j] ((repunitShift r b)^[j] x + z) = x + (S₂ b)^[j] z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    have hz0 : z < b ^ r := hz 0 (Nat.zero_lt_succ j)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (f := repunitShift r b),
      S₂_repunitShift_add hb hz0]
    have hstep := ih (z := S₂ b z) (fun i hi => by
      have h := hz (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h)
    rwa [Function.iterate_succ_apply (f := S₂ b)]

private lemma exists_pow_gt_iterate_S₂ {b : ℕ} (hb : 2 ≤ b) (z k : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ i ≤ k, (S₂ b)^[i] z < b ^ r := by
  induction k with
  | zero =>
    refine ⟨z + 1, by omega, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact lt_trans (by omega : z < z + 1) (lt_pow_of_ge_two hb)
  | succ k ih =>
    obtain ⟨r, hr, hk⟩ := ih
    refine ⟨max r ((S₂ b)^[k + 1] z + 1), le_trans hr (le_max_left _ _), fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact lt_of_lt_of_le
        (lt_trans (by omega : (S₂ b)^[k + 1] z < (S₂ b)^[k + 1] z + 1) (lt_pow_of_ge_two hb))
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    · exact lt_of_lt_of_le (hk i (by omega))
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

private lemma exists_pow_gt_finset_iterate_S₂ {b : ℕ} (hb : 2 ≤ b) (T : Finset ℕ) (n k : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ t ∈ T, ∀ i ≤ k, (S₂ b)^[i] (t + n) < b ^ r := by
  induction T using Finset.induction with
  | empty => exact ⟨1, le_rfl, fun _ ht => absurd ht (Finset.notMem_empty _)⟩
  | @insert x s _ ih =>
    obtain ⟨r₁, hr₁, h₁⟩ := ih
    obtain ⟨r₂, hr₂, h₂⟩ := exists_pow_gt_iterate_S₂ hb (x + n) k
    refine ⟨max r₁ r₂, le_trans hr₁ (le_max_left _ _), fun t ht i hi => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | hs
    · exact lt_of_lt_of_le (h₂ i hi) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    · exact lt_of_lt_of_le (h₁ t hs i hi) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

/-! ### Private Grundman–Teeple merging and steering helpers -/

private lemma exists_shift_eq_S₂_of_modEq {b u₁ u₂ : ℕ} (hb : 2 ≤ b)
    (hmod : u₁ ≡ u₂ [MOD b - 1]) :
    ∃ n₂ : ℕ, 0 < n₂ ∧ S₂ b (u₁ + n₂) = S₂ b (u₂ + n₂) := by
  have haux : ∀ A B : ℕ, A ≤ B → A ≡ B [MOD b - 1] →
      ∃ n₂ : ℕ, 0 < n₂ ∧ S₂ b (A + n₂) = S₂ b (B + n₂) := by
    intro A B hAB hm
    have hdvd : b - 1 ∣ B - A := by
      have h1 : A % (b - 1) = B % (b - 1) := hm
      have h2 := Nat.div_add_mod A (b - 1)
      have h3 := Nat.div_add_mod B (b - 1)
      refine ⟨B / (b - 1) - A / (b - 1), ?_⟩
      have hdiv : A / (b - 1) ≤ B / (b - 1) := Nat.div_le_div_right hAB
      rw [Nat.mul_sub]
      omega
    rcases hdvd with ⟨c, hc⟩
    have hB : B = A + c * (b - 1) := by
      rw [mul_comm] at hc; omega
    set t := max A (c * b) + 1
    have ht : max A (c * b) < b ^ t :=
      lt_trans (by omega : max A (c * b) < t) (lt_pow_of_ge_two hb)
    have hA_lt : A < b ^ t := lt_of_le_of_lt (le_max_left _ _) ht
    have hcb_lt : c * b < b ^ t := lt_of_le_of_lt (le_max_right _ _) ht
    have hc_lt : c < b ^ t := lt_of_le_of_lt (Nat.le_mul_of_pos_right c (by omega)) hcb_lt
    refine ⟨b ^ t + c - A, by omega, ?_⟩
    have h1 : A + (b ^ t + c - A) = 1 * b ^ t + c := by omega
    have h2 : B + (b ^ t + c - A) = 1 * b ^ t + c * b := by
      have hcb_eq : c * (b - 1) + c = c * b := by
        cases b with
        | zero => omega
        | succ b' => simp [Nat.mul_succ]
      omega
    rw [h1, h2, S₂_mul_pow_add hb hc_lt, S₂_mul_pow_add hb hcb_lt, S₂_mul_base hb]
  rcases le_total u₁ u₂ with hle | hle
  · exact haux u₁ u₂ hle hmod
  · obtain ⟨n₂, hn₂, heq⟩ := haux u₂ u₁ hle hmod.symm
    exact ⟨n₂, hn₂, heq.symm⟩

private lemma merge_pair_lt {b x y : ℕ} (hb : 2 ≤ b) (hx : 0 < x) (hxy : x < y)
    (hmod : x ≡ y [MOD Nat.gcd 2 (b - 1)]) :
    ∃ N k : ℕ, 0 < N ∧ 0 < k ∧ (S₂ b)^[k] (x + N) = (S₂ b)^[k] (y + N) := by
  set Δ := y - x
  have hΔ : 0 < Δ := by omega
  set s := y + 1
  have hy_lt : y < b ^ s := lt_trans (by omega : y < s) (lt_pow_of_ge_two hb)
  have hΔ_lt : Δ < b ^ s := by omega
  set R := S₂ b (b ^ s - Δ)
  have hex_a : ∃ a : ℕ, a < b - 1 ∧ 2 * a + 1 ≡ R [MOD b - 1] := by
    rcases Nat.even_or_odd b with heven | hodd
    · set a := ((R + (b - 2)) * (b / 2)) % (b - 1)
      refine ⟨a, Nat.mod_lt _ (by omega), ?_⟩
      have ha_mod : a ≡ (R + (b - 2)) * (b / 2) [MOD b - 1] := Nat.mod_modEq _ _
      have h2div : 2 * (b / 2) = b := by
        rcases heven with ⟨k, rfl⟩; omega
      have hb_mod : b ≡ 1 [MOD b - 1] := by
        rw [Nat.ModEq]
        nth_rw 1 [show b = (b - 1) + 1 by omega]
        rw [Nat.add_mod_left]
      have hstep1 : 2 * a + 1 ≡ 2 * ((R + (b - 2)) * (b / 2)) + 1 [MOD b - 1] :=
        (ha_mod.mul_left 2).add_right 1
      have hstep2 : 2 * ((R + (b - 2)) * (b / 2)) + 1 = (R + (b - 2)) * b + 1 := by
        calc 2 * ((R + (b - 2)) * (b / 2)) + 1
            = (R + (b - 2)) * (2 * (b / 2)) + 1 := by ring
          _ = (R + (b - 2)) * b + 1 := by rw [h2div]
      have hstep3 : (R + (b - 2)) * b + 1 ≡ (R + (b - 2)) * 1 + 1 [MOD b - 1] :=
        (hb_mod.mul_left (R + (b - 2))).add_right 1
      have hstep4 : (R + (b - 2)) * 1 + 1 = R + (b - 1) := by omega
      have hstep5 : R + (b - 1) ≡ R [MOD b - 1] := by
        rw [Nat.ModEq, Nat.add_mod_right]
      rw [hstep2] at hstep1
      rw [hstep4] at hstep3
      exact (hstep1.trans hstep3).trans hstep5
    · have hb3 : 3 ≤ b := by rcases hodd with ⟨k, rfl⟩; omega
      have hgcd : Nat.gcd 2 (b - 1) = 2 := gcd_two_sub_one_of_odd hb hodd
      rw [hgcd] at hmod
      have hΔ_even : Δ % 2 = 0 := by
        rw [Nat.ModEq] at hmod; omega
      have hpow_odd : (b ^ s) % 2 = 1 := by
        have hodd_pow : Odd (b ^ s) := hodd.pow
        rcases hodd_pow with ⟨k, hk⟩; omega
      have hsub_odd : (b ^ s - Δ) % 2 = 1 := by omega
      have hR_mod : R ≡ b ^ s - Δ [MOD 2] := S₂_modEq_two_of_odd hb3 hodd
      have hR_odd : R % 2 = 1 := by
        rw [Nat.ModEq] at hR_mod; omega
      have h2dvd : 2 ∣ b - 1 := by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
      have hmod_odd : (R % (b - 1)) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd R h2dvd, hR_odd]
      set a := (R % (b - 1)) / 2
      have hlt : R % (b - 1) < b - 1 := Nat.mod_lt R (by omega)
      refine ⟨a, by omega, ?_⟩
      have h2a : 2 * a + 1 = R % (b - 1) := by omega
      rw [h2a]
      exact Nat.mod_modEq R (b - 1)
  obtain ⟨a, ha_lt, ha_mod⟩ := hex_a
  set w := a * b ^ s + (b ^ s - Δ)
  have hx_lt_w : x < w := by
    have : x < b ^ s - Δ := by omega
    have : b ^ s - Δ ≤ w := Nat.le_add_left _ _
    omega
  set n₁ := w - x
  have hn₁ : 0 < n₁ := by omega
  have hxn₁ : x + n₁ = a * b ^ s + (b ^ s - Δ) := by omega
  have hyn₁ : y + n₁ = (a + 1) * b ^ s + 0 := by
    have h1 : y + n₁ = w + Δ := by omega
    rw [h1]
    dsimp only [w]
    have h2 : (b ^ s - Δ) + Δ = b ^ s := by omega
    calc a * b ^ s + (b ^ s - Δ) + Δ
        = a * b ^ s + ((b ^ s - Δ) + Δ) := by omega
      _ = a * b ^ s + b ^ s := by rw [h2]
      _ = (a + 1) * b ^ s + 0 := by ring
  have hS_x : S₂ b (x + n₁) = a ^ 2 + R := by
    rw [hxn₁, S₂_mul_pow_add hb (by omega : b ^ s - Δ < b ^ s), S₂_of_lt' (by omega)]
  have hS_y : S₂ b (y + n₁) = (a + 1) ^ 2 := by
    rw [hyn₁, S₂_mul_pow_add hb (pow_pos (by omega) s), S₂_of_lt (by omega) (by omega),
      S₂_zero, add_zero]
  have hS_mod : S₂ b (x + n₁) ≡ S₂ b (y + n₁) [MOD b - 1] := by
    rw [hS_x, hS_y]
    have hsq : (a + 1) ^ 2 = a ^ 2 + (2 * a + 1) := by ring
    rw [hsq]
    exact ha_mod.symm.add_left (a ^ 2)
  obtain ⟨n₂, hn₂, hmerge⟩ := exists_shift_eq_S₂_of_modEq hb hS_mod
  set r := y + n₁ + 1
  have hr_y : y + n₁ < b ^ r := lt_trans (by omega : y + n₁ < r) (lt_pow_of_ge_two hb)
  have hr_x : x + n₁ < b ^ r := by omega
  refine ⟨repunitShift r b n₂ + n₁, 2, by omega, by omega, ?_⟩
  have hx_eq : x + (repunitShift r b n₂ + n₁) = repunitShift r b n₂ + (x + n₁) := by omega
  have hy_eq : y + (repunitShift r b n₂ + n₁) = repunitShift r b n₂ + (y + n₁) := by omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
  rw [hx_eq, hy_eq, S₂_repunitShift_add hb hr_x, S₂_repunitShift_add hb hr_y,
    add_comm n₂ (S₂ b (x + n₁)), add_comm n₂ (S₂ b (y + n₁)), hmerge]

private lemma merge_pair {b x y : ℕ} (hb : 2 ≤ b) (hx : 0 < x) (hy : 0 < y)
    (hmod : x ≡ y [MOD Nat.gcd 2 (b - 1)]) :
    ∃ N k : ℕ, 0 < N ∧ 0 < k ∧ (S₂ b)^[k] (x + N) = (S₂ b)^[k] (y + N) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact merge_pair_lt hb hx hlt hmod
  · exact ⟨1, 1, by omega, by omega, rfl⟩
  · obtain ⟨N, k, hN, hk, heq⟩ := merge_pair_lt hb hy hgt hmod.symm
    exact ⟨N, k, hN, hk, heq.symm⟩

private lemma collapse_finset {b : ℕ} (hb : 2 ≤ b) (T : Finset ℕ) (hT : ∀ t ∈ T, 0 < t)
    (hmod : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD Nat.gcd 2 (b - 1)]) :
    ∃ n k v : ℕ, 0 < n ∧ 0 < k ∧ 0 < v ∧ ∀ t ∈ T, (S₂ b)^[k] (t + n) = v := by
  induction T using Finset.induction with
  | empty =>
    exact ⟨1, 1, 1, by omega, by omega, by omega, fun _ ht => absurd ht (Finset.notMem_empty _)⟩
  | @insert x s hxs ih =>
    have hx : 0 < x := hT x (Finset.mem_insert_self x s)
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · refine ⟨1, 1, S₂ b (x + 1), by omega, by omega, S₂_pos (by omega), ?_⟩
      intro t ht
      have htx : t = x := Finset.mem_singleton.mp ht
      subst htx
      simp
    · have hs_pos : ∀ t ∈ s, 0 < t := fun t ht => hT t (Finset.mem_insert_of_mem ht)
      have hs_mod : ∀ a ∈ s, ∀ c ∈ s, a ≡ c [MOD Nat.gcd 2 (b - 1)] := fun a ha c hc =>
        hmod a (Finset.mem_insert_of_mem ha) c (Finset.mem_insert_of_mem hc)
      obtain ⟨n₁, k₁, v₁, hn₁, hk₁, hv₁, h₁⟩ := ih hs_pos hs_mod
      set v₂ := (S₂ b)^[k₁] (x + n₁)
      have hv₂ : 0 < v₂ := iterate_S₂_pos (by omega) k₁
      have hv_mod : v₂ ≡ v₁ [MOD Nat.gcd 2 (b - 1)] := by
        rcases Nat.even_or_odd b with heven | hodd
        · rw [gcd_two_sub_one_of_even hb heven]; exact Nat.modEq_one
        · have hb3 : 3 ≤ b := by rcases hodd with ⟨k, rfl⟩; omega
          rw [gcd_two_sub_one_of_odd hb hodd]
          have hxy : x ≡ y [MOD 2] := by
            have h := hmod x (Finset.mem_insert_self x s) y (Finset.mem_insert_of_mem hy)
            rwa [gcd_two_sub_one_of_odd hb hodd] at h
          have hx_it : v₂ ≡ x + n₁ [MOD 2] := iterate_S₂_modEq_two_of_odd hb3 hodd k₁
          have hy_it : v₁ ≡ y + n₁ [MOD 2] := by
            rw [← h₁ y hy]
            exact iterate_S₂_modEq_two_of_odd hb3 hodd k₁
          exact (hx_it.trans (hxy.add_right n₁)).trans hy_it.symm
      obtain ⟨n₂, k₂, hn₂, hk₂, hmerge⟩ := merge_pair hb hv₂ hv₁ hv_mod
      obtain ⟨r, _, hr⟩ := exists_pow_gt_finset_iterate_S₂ hb (insert x s) n₁ k₁
      refine ⟨(repunitShift r b)^[k₁] n₂ + n₁, k₂ + k₁, (S₂ b)^[k₂] (v₁ + n₂),
        by omega, by omega, iterate_S₂_pos (by omega) k₂, ?_⟩
      intro t ht
      have ht_eq : t + ((repunitShift r b)^[k₁] n₂ + n₁) =
          (repunitShift r b)^[k₁] n₂ + (t + n₁) := by omega
      rw [ht_eq, Function.iterate_add_apply,
        iterate_S₂_repunitShift_add hb (fun i hi => hr t ht i (le_of_lt hi))]
      rcases Finset.mem_insert.mp ht with rfl | hts
      · rw [add_comm n₂ v₂, hmerge]
      · rw [h₁ t hts, add_comm n₂ v₁]

/-! ### Theorem 6 (, Grundman–Teeple) -/

/-- **Grundman–Teeple theorem**: for a fixed base $b \ge 2$ and $d = \gcd(2, b - 1)$, a finite
set $T$ of positive integers is $(2, b)$-good if and only if all elements of $T$ are congruent
modulo $d$. -/
theorem isGoodSet_iff {b : ℕ} (hb : 2 ≤ b) {T : Finset ℕ} (hT : ∀ t ∈ T, 0 < t) :
    IsGoodSet b T ↔ ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD Nat.gcd 2 (b - 1)] := by
  constructor
  · intro hgood x hx y hy
    rcases Nat.even_or_odd b with heven | hodd
    · rw [gcd_two_sub_one_of_even hb heven]
      exact Nat.modEq_one
    · have hb3 : 3 ≤ b := by rcases hodd with ⟨k, rfl⟩; omega
      rw [gcd_two_sub_one_of_odd hb hodd]
      rw [isGoodSet_def] at hgood
      obtain ⟨n, k, _, _, hk⟩ := hgood.2 1 (one_mem_happyCycles hb)
      have hx1 : x + n ≡ 1 [MOD 2] := by
        rw [← hk x hx]
        exact (iterate_S₂_modEq_two_of_odd hb3 hodd k).symm
      have hy1 : y + n ≡ 1 [MOD 2] := by
        rw [← hk y hy]
        exact (iterate_S₂_modEq_two_of_odd hb3 hodd k).symm
      have hxy : x + n ≡ y + n [MOD 2] := hx1.trans hy1.symm
      rw [Nat.ModEq] at hxy ⊢
      omega
  · intro hmod
    rw [isGoodSet_def]
    refine ⟨hT, ?_⟩
    intro u hu
    rw [mem_happyCycles_iff] at hu
    have hu_pos : 0 < u := hu.1
    obtain ⟨n, k, v, hn, hk, hv, hcol⟩ := collapse_finset hb T hT hmod
    -- Step 1: steer `v` to `1` via `b ^ m`.
    set m := S₂ b v + 1
    have hSv_lt : S₂ b v < b ^ m := lt_trans (by omega : S₂ b v < m) (lt_pow_of_ge_two hb)
    set c := b ^ m - S₂ b v
    obtain ⟨r₁, _, hr₁⟩ := exists_pow_gt_finset_iterate_S₂ hb T n k
    set n₁ := (repunitShift r₁ b)^[k + 1] c + n
    have hn₁ : 0 < n₁ := by omega
    have hto1 : ∀ t ∈ T, (S₂ b)^[k + 2] (t + n₁) = 1 := by
      intro t ht
      have hshift : t + n₁ = (repunitShift r₁ b)^[k + 1] c + (t + n) := by omega
      have hstep : (S₂ b)^[k + 1] (t + n₁) = b ^ m := by
        rw [hshift, iterate_S₂_repunitShift_add hb (fun i hi => hr₁ t ht i (by omega)),
          Function.iterate_succ_apply', hcol t ht]
        omega
      rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply', hstep, S₂_pow hb]
    -- Step 2: steer `1` to `u`.
    obtain ⟨r₂, _, hr₂⟩ := exists_pow_gt_finset_iterate_S₂ hb T n₁ (k + 2)
    set n₂ := (repunitShift r₂ b)^[k + 3] (u - 1) + n₁
    refine ⟨n₂, k + 3, by omega, by omega, ?_⟩
    intro t ht
    have hshift : t + n₂ = (repunitShift r₂ b)^[k + 3] (u - 1) + (t + n₁) := by omega
    rw [hshift, iterate_S₂_repunitShift_add hb (fun i hi => hr₂ t ht i (by omega)),
      show k + 3 = (k + 2) + 1 by omega, Function.iterate_succ_apply', hto1 t ht, S₂_one hb]
    omega

/-! ### Lemma 7 -/

/-- Explicit shifting construction for $(2, b)$-good sets under $E_{2,b}$: given $b \ge 2$,
$u > 0$, $n$, $k \ge 1$, and $r \ge 1$ such that $S_{2,b}^{k - 1}(t + n) = 1$ and
$S_{2,b}^i(t + n) < b^r$ for all $t \in T$ and $0 \le i \le k - 1$, setting
$m = R_{r,b}^{k - 1}(R_{r,b}(u) - 1) + n$ yields $E_{2,b}^k(t + m) = u$ for every $t \in T$. -/
theorem Egood_explicit {b u : ℕ} (hb : 2 ≤ b) (hu : 0 < u) {T : Finset ℕ}
    {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hS : ∀ t ∈ T, (S₂ b)^[k - 1] (t + n) = 1)
    (hbound : ∀ t ∈ T, ∀ i ≤ k - 1, (S₂ b)^[i] (t + n) < b ^ r) :
    ∀ t ∈ T,
      (E₂ b)^[k] (t + ((repunitShift r b)^[k - 1] (repunitShift r b u - 1) + n)) = u := by
  have hRu_ge : 2 ≤ repunitShift r b u := by
    have hpow : 2 ≤ b ^ r :=
      le_trans (by rw [pow_one]; omega : 2 ≤ b ^ 1) (Nat.pow_le_pow_right (by omega) hr)
    have h0 : 1 ≤ repunitShift 0 b u := repunitShift_pos hb hu
    rw [repunitShift_eq_pow_mul]
    nlinarith
  have hRu_sub_pos : 0 < repunitShift r b u - 1 := by omega
  intro t ht
  have hind : ∀ j ≤ k - 1,
      (E₂ b)^[j + 1] ((repunitShift r b)^[j] (repunitShift r b u - 1) +
        (S₂ b)^[k - 1 - j] (t + n)) = u := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.sub_zero]
      rw [hS t ht, show repunitShift r b u - 1 + 1 = repunitShift r b u by omega,
        E₂_repunitShift hb hu]
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (f := repunitShift r b)]
      have hx : 0 < (repunitShift r b)^[j] (repunitShift r b u - 1) :=
        iterate_repunitShift_pos hb hRu_sub_pos j
      have hz : (S₂ b)^[k - 1 - (j + 1)] (t + n) < b ^ r :=
        hbound t ht (k - 1 - (j + 1)) (by omega)
      rw [E₂_repunitShift_add hb hx hz, ← Function.iterate_succ_apply' (f := S₂ b),
        show (k - 1 - (j + 1)).succ = k - 1 - j by omega]
      exact ih (by omega)
  have hfin := hind (k - 1) le_rfl
  rw [Nat.sub_self, Function.iterate_zero, id_eq, show k - 1 + 1 = k by omega] at hfin
  have hcomm : t + ((repunitShift r b)^[k - 1] (repunitShift r b u - 1) + n) =
      (repunitShift r b)^[k - 1] (repunitShift r b u - 1) + (t + n) := by omega
  rw [hcomm]
  exact hfin

/-- For every base $b \ge 2$, $(2, b)$-good set $T$, and $u \in U_{2,b}^E$, there exist positive
integers $m$ and $k$ such that $E_{2,b}^k(t + m) = u$ for all $t \in T$. -/
theorem Egood {b : ℕ} (hb : 2 ≤ b) {T : Finset ℕ} (hT : IsGoodSet b T)
    {u : ℕ} (hu : u ∈ elatedCycles b) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ ∀ t ∈ T, (E₂ b)^[k] (t + m) = u := by
  rw [mem_elatedCycles_iff] at hu
  rw [isGoodSet_def] at hT
  obtain ⟨n, k₀, hn, _, hk₀⟩ := hT.2 1 (one_mem_happyCycles hb)
  obtain ⟨r, hr, hbound⟩ := exists_pow_gt_finset_iterate_S₂ hb T n k₀
  refine ⟨(repunitShift r b)^[k₀] (repunitShift r b u - 1) + n, k₀ + 1, by omega, by omega, ?_⟩
  exact Egood_explicit hb hu.1 (by omega) hr hk₀ hbound

/-! ### Theorem 8 -/

/-- For every base $b \ge 2$, $u \in U_{2,b}^E$, and length $L > 0$, there exists a positive
integer $a$ such that $a, a + d, \dots, a + (L - 1) d$ are all $u$-attracted for $E_{2,b}$,
where $d = \gcd(2, b - 1)$. -/
theorem exists_d_consecutive_elatedAttracted {b u L : ℕ} (hb : 2 ≤ b)
    (hu : u ∈ elatedCycles b) (_hL : 0 < L) :
    ∃ a : ℕ, 0 < a ∧ ∀ i < L, IsElatedAttracted b u (a + i * Nat.gcd 2 (b - 1)) := by
  set d := Nat.gcd 2 (b - 1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  set T : Finset ℕ := (Finset.range L).image (fun i => (i + 1) * d)
  have hT_pos : ∀ t ∈ T, 0 < t := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
    exact Nat.mul_pos (Nat.succ_pos i) hd
  have hT_mod : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD d] := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rw [Nat.ModEq, Nat.mul_mod_left, Nat.mul_mod_left]
  have hT_good : IsGoodSet b T := (isGoodSet_iff hb hT_pos).mpr hT_mod
  obtain ⟨m, k, hm, hk, hE⟩ := Egood hb hT_good hu
  refine ⟨d + m, by omega, ?_⟩
  intro i hi
  rw [isElatedAttracted_iff]
  refine ⟨by omega, k, hk, ?_⟩
  have hmem : (i + 1) * d ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have heq : d + m + i * d = (i + 1) * d + m := by ring
  rw [heq]
  exact hE _ hmem

/-- Setting $u = 1$ in `exists_d_consecutive_elatedAttracted` gives arbitrarily long
$d$-consecutive sequences of $b$-elated numbers, where $d = \gcd(2, b - 1)$. -/
theorem exists_d_consecutive_isElated {b L : ℕ} (hb : 2 ≤ b) (hL : 0 < L) :
    ∃ a : ℕ, 0 < a ∧ ∀ i < L, IsElated b (a + i * Nat.gcd 2 (b - 1)) := by
  obtain ⟨a, ha, h⟩ := exists_d_consecutive_elatedAttracted hb (one_mem_elatedCycles hb) hL
  exact ⟨a, ha, fun i hi => (isElated_iff_one_attracted hb).mpr (h i hi)⟩

/-! ### Theorem 9 -/

private def maxS₂ (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (maxS₂ b n) (S₂ b (n + 1))

private lemma le_maxS₂ {b h L : ℕ} (hh : 1 ≤ h) (hL : h ≤ L) : S₂ b h ≤ maxS₂ b L := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_or_lt_of_le hL with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

private lemma repunitShift_zero_add_one_le_pow {b m : ℕ} (hb : 2 ≤ b) :
    repunitShift 0 b m + 1 ≤ b ^ m := by
  have hmul := mul_repunitShift_zero_eq_pow_sub_one hb m
  have hle : repunitShift 0 b m ≤ (b - 1) * repunitShift 0 b m :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hpow : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
  omega

/-- For every base $b \ge 2$, even $u \in U_{2,b}^E$, and length $L > 0$, there exist $L$
consecutive positive integers that are all $u$-attracted for $E_{2,b}$. -/
theorem exists_consecutive_elatedAttracted_of_even {b u L : ℕ} (hb : 2 ≤ b)
    (hu : u ∈ elatedCycles b) (heven : Even u) (hL : 0 < L) :
    ∃ a : ℕ, 0 < a ∧ ∀ i < L, IsElatedAttracted b u (a + i) := by
  rcases Nat.even_or_odd b with hb_even | hb_odd
  · obtain ⟨a, ha, h⟩ := exists_d_consecutive_elatedAttracted hb hu hL
    rw [gcd_two_sub_one_of_even hb hb_even] at h
    exact ⟨a, ha, fun i hi => by simpa using h i hi⟩
  · have hb3 : 3 ≤ b := by rcases hb_odd with ⟨k, rfl⟩; omega
    have hu_pos : 0 < u := (mem_elatedCycles_iff b u).mp hu |>.1
    set M := 2 * maxS₂ b L
    set T : Finset ℕ := (Finset.range (M + 1)).image (fun j => 2 * j + 8)
    have hT_pos : ∀ t ∈ T, 0 < t := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
      omega
    have hT_mod : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD Nat.gcd 2 (b - 1)] := by
      intro x hx y hy
      rw [gcd_two_sub_one_of_odd hb hb_odd]
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [Nat.ModEq]
      omega
    have hT_good : IsGoodSet b T := (isGoodSet_iff hb hT_pos).mpr hT_mod
    rw [isGoodSet_def] at hT_good
    obtain ⟨n, k₀, hn, _, hk₀⟩ := hT_good.2 1 (one_mem_happyCycles hb)
    obtain ⟨r, hr, hbound⟩ := exists_pow_gt_finset_iterate_S₂ hb T n k₀
    set m := (repunitShift r b)^[k₀] (repunitShift r b u - 1) + n
    have hE : ∀ t ∈ T, (E₂ b)^[k₀ + 1] (t + m) = u :=
      Egood_explicit hb hu_pos (by omega) hr hk₀ hbound
    -- Parity: `n` is odd and `R_{r,b}^{k₀}(R_{r,b}(u) - 1)` is odd, hence `m` is even.
    have h8_mem : 8 ∈ T := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hn_odd : n % 2 = 1 := by
      have h1 := hk₀ 8 h8_mem
      have h2 := iterate_S₂_modEq_two_of_odd (a := 8 + n) hb3 hb_odd k₀
      rw [h1, Nat.ModEq] at h2
      omega
    have hRu_ge : 2 ≤ repunitShift r b u := by
      have hpow : 2 ≤ b ^ r :=
        le_trans (by rw [pow_one]; omega : 2 ≤ b ^ 1) (Nat.pow_le_pow_right (by omega) hr)
      have h0 : 1 ≤ repunitShift 0 b u := repunitShift_pos hb hu_pos
      rw [repunitShift_eq_pow_mul]
      nlinarith
    have hRu_even : repunitShift r b u % 2 = 0 := by
      have h := repunitShift_modEq_two_of_odd (r := r) (x := u) hb3 hb_odd
      rcases heven with ⟨q, hq⟩
      rw [Nat.ModEq] at h
      omega
    have hshift_odd : ((repunitShift r b)^[k₀] (repunitShift r b u - 1)) % 2 = 1 := by
      have h := iterate_repunitShift_modEq_two_of_odd (r := r) (x := repunitShift r b u - 1)
        hb3 hb_odd k₀
      rw [Nat.ModEq] at h
      omega
    have hm_even : m % 2 = 0 := by omega
    set m' := m / 2
    have hm_eq : 2 * m' = m := by omega
    set w := L + 1
    have hL_lt : L < b ^ w := lt_trans (by omega : L < w) (lt_pow_of_ge_two hb)
    set A := 2 * b ^ (m' + w) + repunitShift w b m'
    refine ⟨A + 1, by omega, ?_⟩
    intro i hi
    set h := i + 1
    have hh_pos : 1 ≤ h := by omega
    have hh_le : h ≤ L := by omega
    have hh_lt : h < b ^ w := lt_of_le_of_lt hh_le hL_lt
    have htail_lt : repunitShift w b m' + h < b ^ (m' + w) := by
      rw [repunitShift_eq_pow_mul]
      have h1 : b ^ w * repunitShift 0 b m' + h < b ^ w * (repunitShift 0 b m' + 1) := by
        rw [mul_add, mul_one]; omega
      have h2 : b ^ w * (repunitShift 0 b m' + 1) ≤ b ^ w * b ^ m' :=
        Nat.mul_le_mul_left (b ^ w) (repunitShift_zero_add_one_le_pow hb)
      rw [← pow_add, add_comm w m'] at h2
      exact lt_of_lt_of_le h1 h2
    have hAh_eq : A + 1 + i = 2 * b ^ (m' + w) + (repunitShift w b m' + h) := by
      dsimp only [A, h]; omega
    have hE1 : E₂ b (A + 1 + i) = (2 * S₂ b h + 8) + m := by
      rw [hAh_eq, E₂_mul_pow_add hb (by omega) htail_lt,
        E₂_of_lt (by omega) (by omega), leadingDigit_of_lt (by omega) (by omega),
        S₂_repunitShift_add hb hh_lt]
      omega
    have ht_mem : 2 * S₂ b h + 8 ∈ T := by
      refine Finset.mem_image.mpr ⟨S₂ b h, Finset.mem_range.mpr ?_, rfl⟩
      have hle : S₂ b h ≤ maxS₂ b L := le_maxS₂ hh_pos hh_le
      omega
    rw [isElatedAttracted_iff]
    refine ⟨by omega, k₀ + 2, by omega, ?_⟩
    rw [show k₀ + 2 = (k₀ + 1) + 1 by omega, Function.iterate_succ_apply, hE1]
    exact hE _ ht_mem

/-! ### Corollary 10 -/

private lemma iterate_E₂_one {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : (E₂ b)^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, E₂_one hb]

private lemma iterate_mul_fixed {f : ℕ → ℕ} {u p : ℕ} (hf : f^[p] u = u) (q : ℕ) :
    f^[q * p] u = u := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hf]

/-- If $u \in U_{2,b}^E$ with $u \neq 1$, then no $u$-attracted number for $E_{2,b}$ is
$b$-elated. -/
theorem not_isElated_of_elatedAttracted_ne_one {b u a : ℕ} (hb : 2 ≤ b)
    (hu : u ∈ elatedCycles b) (hu1 : u ≠ 1) (hatt : IsElatedAttracted b u a) :
    ¬ IsElated b a := by
  rw [mem_elatedCycles_iff] at hu
  rw [isElatedAttracted_iff] at hatt
  rw [isElated_iff]
  rintro ⟨_, m, hm⟩
  obtain ⟨_, p, hp, hpu⟩ := hu
  obtain ⟨_, k, _, hka⟩ := hatt
  have hle : m ≤ k + m * p := by
    have : m ≤ m * p := Nat.le_mul_of_pos_right m hp
    omega
  have h1 : (E₂ b)^[k + m * p] a = u := by
    rw [add_comm, Function.iterate_add_apply, hka, iterate_mul_fixed hpu m]
  have h2 : (E₂ b)^[k + m * p] a = 1 := by
    rw [show k + m * p = (k + m * p - m) + m by omega, Function.iterate_add_apply, hm,
      iterate_E₂_one hb]
  exact hu1 (h1.symm.trans h2)

/-- For every base $b \ge 2$ such that $U_{2,b}^E \neq \{1\}$, there exist arbitrarily long finite
sequences of consecutive positive integers that are not $b$-elated. -/
theorem exists_consecutive_not_isElated {b L : ℕ} (hb : 2 ≤ b)
    (hu : ∃ u ∈ elatedCycles b, u ≠ 1) (hL : 0 < L) :
    ∃ a : ℕ, 0 < a ∧ ∀ i < L, ¬ IsElated b (a + i) := by
  obtain ⟨u, hu_mem, hu1⟩ := hu
  rcases Nat.even_or_odd b with hb_even | hb_odd
  · obtain ⟨a, ha, h⟩ := exists_d_consecutive_elatedAttracted hb hu_mem hL
    rw [gcd_two_sub_one_of_even hb hb_even] at h
    refine ⟨a, ha, fun i hi => ?_⟩
    exact not_isElated_of_elatedAttracted_ne_one hb hu_mem hu1 (by simpa using h i hi)
  · rcases Nat.even_or_odd u with hu_even | hu_odd
    · obtain ⟨a, ha, h⟩ := exists_consecutive_elatedAttracted_of_even hb hu_mem hu_even hL
      exact ⟨a, ha, fun i hi => not_isElated_of_elatedAttracted_ne_one hb hu_mem hu1 (h i hi)⟩
    · have hb3 : 3 ≤ b := by rcases hb_odd with ⟨k, rfl⟩; omega
      obtain ⟨a, ha, h⟩ := exists_d_consecutive_elatedAttracted hb hu_mem hL
      rw [gcd_two_sub_one_of_odd hb hb_odd] at h
      have ha_odd : Odd a := by
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        have h0 := h 0 hL
        rw [zero_mul, add_zero, isElatedAttracted_iff] at h0
        obtain ⟨_, k, _, hka⟩ := h0
        have hev := even_iterate_E₂_of_even hb3 hb_odd hnot k
        rw [hka] at hev
        exact Nat.not_even_iff_odd.mpr hu_odd hev
      refine ⟨a, ha, fun i hi => ?_⟩
      rcases Nat.even_or_odd i with hi_even | hi_odd
      · rcases hi_even with ⟨j, rfl⟩
        have hj : j < L := by omega
        have hj_att := h j hj
        rw [show a + (j + j) = a + j * 2 by omega]
        exact not_isElated_of_elatedAttracted_ne_one hb hu_mem hu1 hj_att
      · intro hel
        have hodd_ai : Odd (a + i) := (IsElated.odd_and_odd_leadingDigit hb3 hb_odd hel).1
        rcases ha_odd with ⟨x, hx⟩
        rcases hi_odd with ⟨y, hy⟩
        rcases hodd_ai with ⟨z, hz⟩
        omega

end

end Papers.arxiv_2409_09863
