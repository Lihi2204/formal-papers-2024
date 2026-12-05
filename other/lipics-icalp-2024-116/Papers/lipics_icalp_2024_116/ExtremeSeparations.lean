module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Podolskii and Dmitrii Sluch,
   "One-Way Communication Complexity of Partial XOR Functions", lipics-icalp-2024-116, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.116. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_116.ExtremeCases

/-!
# Section 6 (Part 2): Large `NADT^⊕`, Small `D_cc^→`, and Non-Vacuity

This module formalizes Theorems 34–36 and joint non-vacuity witnesses:

- **Theorem 34** (`theorem34_nadt_ge_pred`): if `NADT^⊕(f) ≥ n - 1`, then
  `D_cc^→(F) = NADT^⊕(f)`.
- **Theorem 35** (`theorem35_nadt_n_sub_2`): for `n ≥ 3`, `D_cc^→(F_{n-3}) ≤ n - ⌊log₂(n+1)⌋`,
  `NADT^⊕(f_{n-3}) = n - 2`, and `undefCount (f_{n-3}) = n(n + 1) / 2` (plus boundary witness
  `theorem35_needs_n_ge_3` at `n = 2`).
- **Theorem 36** (`theorem36_oneWay_le_seven`): for `n ≥ 32`, `D_cc^→(F_7) ≤ 7` and
  `NADT^⊕(f_7) = 8`, proved via a self-contained algebraic proof that `RM(1, 5)` has covering
  radius at most `12` (`rm15_covering_code`).
- Joint non-vacuity witnesses for Theorems 19, 32, 33, 34.
-/

@[expose] public section

namespace Papers.lipics_icalp_2024_116

open Cslib Cslib.BitString

/-! ### 5. Theorem 34: `NADT^⊕(f) ≥ n - 1 → D_cc^→(F) = NADT^⊕(f)` -/

/-- **Theorem 34**: For any partial function `f : {0, 1}^n → {0, 1, ⊥}`,
if `NADT^⊕(f) ≥ n - 1`, then `D_cc^→(F) = NADT^⊕(f)`. -/
theorem theorem34_nadt_ge_pred {n : ℕ} {f : PartialBoolFun n}
    (hnadt : n - 1 ≤ nadtComplexity f) :
    oneWayComplexity f = nadtComplexity f := by
  classical
  have hle : oneWayComplexity f ≤ nadtComplexity f := oneWayComplexity_le_nadtComplexity f
  have hle_n : nadtComplexity f ≤ n := nadtComplexity_le_self f
  by_contra hne
  have hlt : oneWayComplexity f < nadtComplexity f := lt_of_le_of_ne hle hne
  set t := oneWayComplexity f
  obtain ⟨P, hP⟩ := exists_oneWayProtocol_of_oneWayComplexity f
  by_cases htop : nadtComplexity f = n
  · -- `t ≤ n - 1`, so `2^t < 2^n` forces a fiber of size `≥ 2`, giving a 1-dim good subspace.
    have hcard_lt : Fintype.card (BitString t) < Fintype.card (BitString n) := by
      simp only [Fintype.card_pi_const, Fintype.card_bool]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨x₀, x₁, hne_x, heq_a⟩ := Fintype.exists_ne_map_eq_of_card_lt P.alice hcard_lt
    let d : BitString n := x₀ + x₁
    have hd_ne : d ≠ 0 := by
      intro h0
      exact hne_x (by
        calc x₀ = x₀ + 0 := (add_zero x₀).symm
          _ = x₀ + d := by rw [h0]
          _ = x₁ := by dsimp [d]; rw [← add_assoc, bitString_add_self, zero_add])
    let L : Submodule Bool (BitString n) := Submodule.span Bool ({d} : Set (BitString n))
    have hL_good : ∀ v ∈ L, IsGoodShift P.alice v := by
      intro v hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      cases c
      · exact ⟨x₀, x₀, by rw [bitString_add_self]; exact (zero_smul Bool d).symm, rfl⟩
      · exact ⟨x₀, x₁, (one_smul Bool d).symm, heq_a⟩
    have hconst : ConstOnCosets f L := fun u v huv _ _ hfu hfv =>
      eq_of_isGoodShift hP (hL_good (u + v) huv) hfu hfv
    have hdim : Module.finrank Bool L = 1 := by
      rw [← finrank_submoduleZModIso (ι := Fin n)]
      have hspan : submoduleZModIso (Fin n) L =
          Submodule.span (ZMod 2) ({toZModSpace (Fin n) d} : Set (Fin n → ZMod 2)) := by
        apply le_antisymm
        · rw [← (submoduleZModIso (Fin n)).le_symm_apply]
          refine Submodule.span_le.mpr ?_
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          change d ∈ (submoduleZModIso (Fin n)).symm _
          rw [← toZModSpace_mem_submoduleZModIso, (submoduleZModIso (Fin n)).apply_symm_apply]
          exact Submodule.subset_span rfl
        · refine Submodule.span_le.mpr ?_
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          exact toZModSpace_mem_submoduleZModIso.mpr (Submodule.subset_span rfl)
      rw [hspan]
      refine finrank_span_singleton ?_
      intro h0
      rw [← map_zero (toZModSpace (Fin n))] at h0
      exact hd_ne ((toZModSpace (Fin n)).injective h0)
    have hle_pred := nadtComplexity_le_of_constOnCosets (p := n - 1) L (by omega) hconst
    omega
  · -- `nadtComplexity f = n - 1` and `t ≤ n - 2`, so `2 * 2^t < 2^n` forces a fiber of size `≥ 3`,
    -- giving a 2-dimensional subspace contained in `goodShifts P.alice`.
    have hnadt_eq : nadtComplexity f = n - 1 := by omega
    have ht_le : t ≤ n - 2 := by omega
    have hn2 : 2 ≤ n := by omega
    have hex3 : ∃ a : BitString t, 3 ≤ (Finset.univ.filter fun x => P.alice x = a).card := by
      by_contra hno
      push Not at hno
      have hsum := Finset.card_eq_sum_card_fiberwise (f := P.alice)
        (s := (Finset.univ : Finset (BitString n))) (t := (Finset.univ : Finset (BitString t)))
        (fun _ _ => Finset.mem_univ _)
      have hle2 : ∑ a : BitString t, (Finset.univ.filter fun x => P.alice x = a).card ≤
          ∑ _a : BitString t, 2 :=
        Finset.sum_le_sum fun a _ => by have := hno a; omega
      simp only [Finset.sum_const, card_bitString_univ, smul_eq_mul] at hle2
      rw [card_bitString_univ] at hsum
      have hpow : 2 ^ t * 2 < 2 ^ n := by
        have h1 : 2 ^ t * 2 = 2 ^ (t + 1) := by rw [pow_succ]
        rw [h1]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hle_tot : 2 ^ n ≤ 2 ^ t * 2 := hsum.le.trans hle2
      omega
    obtain ⟨a, ha3⟩ := hex3
    let S := Finset.univ.filter fun x : BitString n => P.alice x = a
    have hScard3 : 3 ≤ S.card := ha3
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h1 : 2 ≤ (S.erase x₀).card := by rw [Finset.card_erase_of_mem hx₀]; omega
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x₀).card)
    have h2 : 1 ≤ ((S.erase x₀).erase x₁).card := by
      rw [Finset.card_erase_of_mem hx₁]; omega
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase x₀).erase x₁).card)
    have hx₁S : x₁ ∈ S := Finset.mem_of_mem_erase hx₁
    have hx₂S : x₂ ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₂)
    have hne01 : x₀ ≠ x₁ := (Finset.ne_of_mem_erase hx₁).symm
    have hne02 : x₀ ≠ x₂ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₂)).symm
    have hne12 : x₁ ≠ x₂ := (Finset.ne_of_mem_erase hx₂).symm
    have ha0 : P.alice x₀ = a := (Finset.mem_filter.mp hx₀).2
    have ha1 : P.alice x₁ = a := (Finset.mem_filter.mp hx₁S).2
    have ha2 : P.alice x₂ = a := (Finset.mem_filter.mp hx₂S).2
    let d₁ : BitString n := x₀ + x₁
    let d₂ : BitString n := x₀ + x₂
    have hd1_ne : d₁ ≠ 0 := fun h0 => hne01 (by
      calc x₀ = x₀ + d₁ := by rw [h0, add_zero]
        _ = x₁ := by dsimp [d₁]; rw [← add_assoc, bitString_add_self, zero_add])
    have hd2_ne : d₂ ≠ 0 := fun h0 => hne02 (by
      calc x₀ = x₀ + d₂ := by rw [h0, add_zero]
        _ = x₂ := by dsimp [d₂]; rw [← add_assoc, bitString_add_self, zero_add])
    have hd12_ne : d₁ ≠ d₂ := fun heq => hne12 (add_left_cancel heq)
    have hd12_sum : d₁ + d₂ = x₁ + x₂ := by
      calc (x₀ + x₁) + (x₀ + x₂) = (x₀ + x₀) + (x₁ + x₂) := by abel
        _ = 0 + (x₁ + x₂) := by rw [bitString_add_self]
        _ = x₁ + x₂ := zero_add _
    let L : Submodule Bool (BitString n) :=
      Submodule.span Bool ({d₁, d₂} : Set (BitString n))
    have hL_good : ∀ v ∈ L, IsGoodShift P.alice v := by
      intro v hv
      rw [Submodule.mem_span_pair] at hv
      rcases hv with ⟨c₁, c₂, rfl⟩
      cases c₁ <;> cases c₂
      · exact ⟨x₀, x₀, by
          rw [bitString_add_self]; change 0 = (0 : Bool) • d₁ + (0 : Bool) • d₂; simp, rfl⟩
      · exact ⟨x₀, x₂, by
          change d₂ = (0 : Bool) • d₁ + (1 : Bool) • d₂; simp, ha0.trans ha2.symm⟩
      · exact ⟨x₀, x₁, by
          change d₁ = (1 : Bool) • d₁ + (0 : Bool) • d₂; simp, ha0.trans ha1.symm⟩
      · exact ⟨x₁, x₂, by
          change x₁ + x₂ = (1 : Bool) • d₁ + (1 : Bool) • d₂
          simpa using hd12_sum.symm, ha1.trans ha2.symm⟩
    have hconst : ConstOnCosets f L := fun u v huv _ _ hfu hfv =>
      eq_of_isGoodShift hP (hL_good (u + v) huv) hfu hfv
    -- Show `finrank Bool L = 2` since `L = {0, d₁, d₂, d₁ + d₂}` has 4 distinct elements.
    have hdim_eq2 : Module.finrank Bool L = 2 := by
      have hcard_L := card_filter_mem_submodule L
      let four : Finset (BitString n) := {0, d₁, d₂, d₁ + d₂}
      have heq_four : (Finset.univ.filter fun z : BitString n => z ∈ L) = four := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, four, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hz
          rw [Submodule.mem_span_pair] at hz
          rcases hz with ⟨c₁, c₂, rfl⟩
          cases c₁ <;> cases c₂
          · left; change (0 : Bool) • d₁ + (0 : Bool) • d₂ = 0; simp
          · right; right; left; change (0 : Bool) • d₁ + (1 : Bool) • d₂ = d₂; simp
          · right; left; change (1 : Bool) • d₁ + (0 : Bool) • d₂ = d₁; simp
          · right; right; right; change (1 : Bool) • d₁ + (1 : Bool) • d₂ = d₁ + d₂; simp
        · intro hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact L.zero_mem
          · exact Submodule.subset_span (Set.mem_insert d₁ _)
          · exact Submodule.subset_span (Set.mem_insert_of_mem d₁ (Set.mem_singleton d₂))
          · exact L.add_mem (Submodule.subset_span (Set.mem_insert d₁ _))
              (Submodule.subset_span (Set.mem_insert_of_mem d₁ (Set.mem_singleton d₂)))
      have hd12_ne0 : d₁ + d₂ ≠ 0 := fun h0 => hd12_ne (by
        calc d₁ = d₁ + (d₁ + d₂) := by rw [h0, add_zero]
          _ = d₂ := by rw [← add_assoc, bitString_add_self, zero_add])
      have hd1_ne_sum : d₁ ≠ d₁ + d₂ := fun heq => hd2_ne (by
        have := congrArg (d₁ + ·) heq
        simpa only [← add_assoc, bitString_add_self, zero_add] using this.symm)
      have hd2_ne_sum : d₂ ≠ d₁ + d₂ := fun heq => hd1_ne (by
        have := congrArg (· + d₂) heq
        simpa only [add_assoc, bitString_add_self, add_zero] using this.symm)
      have hfour_card : four.card = 4 := by
        simp [four, hd1_ne.symm, hd2_ne.symm, hd12_ne0.symm, hd12_ne, hd1_ne_sum, hd2_ne_sum]
      have hpow2 : 2 ^ Module.finrank Bool L = 2 ^ 2 := by
        rw [← hcard_L, heq_four, hfour_card]; norm_num
      exact Nat.pow_right_injective (by norm_num) hpow2
    have hle_n2 := nadtComplexity_le_of_constOnCosets (p := n - 2) L (by omega) hconst
    omega

/-! ### 6. Theorem 35: Largest Separating Value `NADT^⊕(f_{n-3}) = n - 2` -/

/-- Helper: transporting a covering code across an equality of lengths `n₁ = n₂`. -/
private lemma exists_coveringCode_cast {n₁ n₂ K R : ℕ} (h : n₁ = n₂)
    {C : Finset (BitString n₁)} (hC : IsCoveringCode n₁ K R C) :
    ∃ C' : Finset (BitString n₂), IsCoveringCode n₂ K R C' := by
  subst h; exact ⟨C, hC⟩

/-- **Theorem 35**: For every `n ≥ 3`:
1. `D_cc^→(F_{n-3}) ≤ n - ⌊log₂(n + 1)⌋` (hence `D_cc^→(F_{n-3}) ≤ n - Θ(log n)`),
2. `NADT^⊕(f_{n-3}) = n - 2`,
3. `undefCount (f_{n-3}) = n * (n + 1) / 2`. -/
theorem theorem35_nadt_n_sub_2 {n : ℕ} (hn : 3 ≤ n) :
    oneWayComplexity (fk n (n - 3)) ≤ n - Nat.log 2 (n + 1) ∧
    nadtComplexity (fk n (n - 3)) = n - 2 ∧
    undefCount (fk n (n - 3)) = n * (n + 1) / 2 := by
  have hk_lt : n - 3 < n := by omega
  have hpart2 : nadtComplexity (fk n (n - 3)) = n - 2 := by
    have h := (theorem26_fk_complexity hk_lt).1
    omega
  have hpart3 : undefCount (fk n (n - 3)) = n * (n + 1) / 2 := by
    have hadd := undefCount_fk_add hk_lt
    have hsum_all : hammingBallVol n n = 2 ^ n := by
      rw [hammingBallVol_eq_sum]; exact Nat.sum_range_choose n
    have hsplit : hammingBallVol n n =
        hammingBallVol n (n - 3) + n.choose (n - 2) + n.choose (n - 1) + n.choose n := by
      have h1 : n + 1 = ((n - 3 + 1) + 1) + 1 + 1 := by omega
      simp only [hammingBallVol_eq_sum]
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have ha : n - 3 + 1 = n - 2 := by omega
      have hb : n - 3 + 1 + 1 = n - 1 := by omega
      have hc : n - 3 + 1 + 1 + 1 = n := by omega
      rw [ha, hb, hc]
    have hc2 : n.choose (n - 2) = n * (n - 1) / 2 := by
      rw [Nat.choose_symm (by omega : 2 ≤ n), Nat.choose_two_right]
    have hc1 : n.choose (n - 1) = n := by
      rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
    have hc0 : n.choose n = 1 := Nat.choose_self n
    have hdiv : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
      have heven2 : 2 ∣ n * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have hmul : n * (n - 1) + 2 * n = n * (n + 1) := by
        cases n with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    omega
  have hpart1 : oneWayComplexity (fk n (n - 3)) ≤ n - Nat.log 2 (n + 1) := by
    let m := Nat.log 2 (n + 1)
    have hm_pow : 2 ^ m ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    have hm1 : 1 ≤ m := by
      have : 2 ^ 1 ≤ n + 1 := by omega
      exact Nat.le_log_of_pow_le (by norm_num) this
    let n₁ := 2 ^ m - 1
    let n₂ := n - n₁
    have hn₁_le : n₁ ≤ n := by dsimp [n₁]; omega
    have hn_eq : n₁ + n₂ = n := by omega
    have hpow_m_ge : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    have hham := theorem7_hamming_covering m
    have hK₁_eq : 2 ^ n₁ / (n₁ + 1) = 2 ^ (n₁ - m) := by
      have hn1_succ : n₁ + 1 = 2 ^ m := by dsimp [n₁]; omega
      have hm_le_n1 : m ≤ n₁ := by
        -- `m + 1 ≤ 2^m` for all `m : ℕ` (by `Nat.lt_two_pow_self`).
        have := Nat.lt_two_pow_self (n := m)
        dsimp [n₁]; omega
      rw [hn1_succ]
      conv_lhs => rw [show n₁ = (n₁ - m) + m by omega, pow_add]
      exact Nat.mul_div_cancel _ (by positivity)
    have hC₁ : IsCoveringCode n₁ (2 ^ (n₁ - m)) 1 (hammingCode m) := by
      have hcov := hham.2
      rwa [← hK₁_eq]
    have hC₂ : IsCoveringCode n₂ (2 ^ n₂) 0 (Finset.univ : Finset (BitString n₂)) := by
      refine ⟨by rw [card_bitString_univ], fun x => ⟨x, Finset.mem_univ x, by simp⟩⟩
    have hsum := lemma9_directSum_covering hC₁ hC₂
    have hcard_eq : 2 ^ (n₁ - m) * 2 ^ n₂ = 2 ^ (n - m) := by
      have hm_le_n1 : m ≤ n₁ := by
        have := Nat.lt_two_pow_self (n := m); dsimp [n₁]; omega
      rw [← pow_add]
      congr 1; omega
    have hrad_eq : 1 + 0 = (n - (n - 3) - 1) / 2 := by omega
    rw [hcard_eq, hrad_eq] at hsum
    obtain ⟨C, hC⟩ := exists_coveringCode_cast hn_eq hsum
    exact theorem28_covering_oneWay hk_lt hC
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Boundary witness for Theorem 35: at `n = 2`, `n - 3` truncates to `0` in `ℕ`, and
`NADT^⊕(f_0) = 1 ≠ 2 - 2` and `undefCount (f_0) = 2 ≠ 2 * 3 / 2`. -/
theorem theorem35_needs_n_ge_3 :
    nadtComplexity (fk 2 (2 - 3)) = 1 ∧ undefCount (fk 2 (2 - 3)) = 2 := by
  have hsub : 2 - 3 = 0 := rfl
  rw [hsub]
  have h1 := (theorem26_fk_complexity (n := 2) (k := 0) (by omega)).1
  have h2 := undefCount_fk_add (n := 2) (k := 0) (by omega)
  have hV : hammingBallVol 2 0 = 1 := hammingBallVol_zero 2
  exact ⟨h1, by omega⟩

/-! ### 7. Theorem 36: `RM(1, 5)` Covering Radius `≤ 12` and `D_cc^→(F_7) ≤ 7` -/

/-- Helper: if `u₁, u₂, u₃ : BitString 5` satisfy `u₁ ≠ 0`, `u₂ ≠ 0`, `u₃ ≠ 0`, pairwise distinct,
and `u₃ ≠ u₁ + u₂`, then the linear map `x ↦ (u₁·x, u₂·x, u₃·x)` is surjective onto
`Bool × Bool × Bool`. -/
private lemma exists_bitString5_dots_three {u₁ u₂ u₃ : BitString 5}
    (h1 : u₁ ≠ 0) (h2 : u₂ ≠ 0) (h3 : u₃ ≠ 0)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) (h123 : u₃ ≠ u₁ + u₂)
    (b₁ b₂ b₃ : Bool) :
    ∃ x : BitString 5, dotProduct u₁ x = b₁ ∧ dotProduct u₂ x = b₂ ∧ dotProduct u₃ x = b₃ := by
  classical
  let φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun v j =>
        let u := match j with | ⟨0, _⟩ => u₁ | ⟨1, _⟩ => u₂ | ⟨2, _⟩ => u₃
        ∑ i : Fin 5, (if u i then (1 : ZMod 2) else 0) * v i
      map_add' := fun v w => by
        funext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  -- Show `φ` is surjective by finding a nonzero linear functional vanishing on `range φ`.
  have hsurj : Function.Surjective φ := by
    by_contra hnsurj
    have hrk_lt : Module.finrank (ZMod 2) (LinearMap.range φ) < 3 := by
      have hle : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 3 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range φ)
      refine lt_of_le_of_ne hle fun heq => hnsurj ?_
      have htop : LinearMap.range φ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using heq)
      intro y
      have hy : y ∈ LinearMap.range φ := htop ▸ Submodule.mem_top
      exact hy
    obtain ⟨M, hM⟩ := Submodule.exists_isCompl (LinearMap.range φ)
    have hM_pos : 0 < Module.finrank (ZMod 2) M := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hM
      rw [Module.finrank_fin_fun] at hadd; omega
    obtain ⟨ψ, hψ_ne, hψ_zero⟩ : ∃ ψ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ψ ≠ 0 ∧ ∀ y ∈ LinearMap.range φ, ψ y = 0 := by
      obtain ⟨m, hmM, hm_ne⟩ : ∃ m ∈ M, m ≠ 0 := by
        by_contra hbot
        push Not at hbot
        have : M = ⊥ := eq_bot_iff.mpr fun x hx => hbot x hx
        rw [this, finrank_bot] at hM_pos; omega
      let q : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) ⧸ LinearMap.range φ :=
        (LinearMap.range φ).mkQ
      have hqm_ne : q m ≠ 0 := by
        intro h0
        have hmR : m ∈ LinearMap.range φ := (Submodule.Quotient.mk_eq_zero _).mp h0
        have := hM.disjoint.le_bot ⟨hmR, hmM⟩
        exact hm_ne (by simpa using this)
      let ι : ZMod 2 →ₗ[ZMod 2] (Fin 3 → ZMod 2) ⧸ LinearMap.range φ :=
        LinearMap.toSpanSingleton (ZMod 2) _ (q m)
      have hι_ker : LinearMap.ker ι = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro a b hab
        have hsub : (a - b) • q m = 0 := by
          have : a • q m = b • q m := hab
          rw [sub_smul, this, sub_self]
        rcases smul_eq_zero.mp hsub with hc | hq0
        · exact sub_eq_zero.mp hc
        · exact absurd hq0 hqm_ne
      obtain ⟨f, hf⟩ := ι.exists_leftInverse_of_injective hι_ker
      refine ⟨f.comp q, ?_, fun y hy => ?_⟩
      · intro h0
        have h1 : (f.comp q) m = 0 := by rw [h0]; rfl
        have h2 : f (q m) = 1 := by
          have := LinearMap.congr_fun hf 1
          simpa [ι] using this
        rw [LinearMap.comp_apply, h2] at h1
        exact one_ne_zero h1
      · have hq0 : q y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
        simp [hq0]
    let c0 : ZMod 2 := ψ (Pi.single 0 1)
    let c1 : ZMod 2 := ψ (Pi.single 1 1)
    let c2 : ZMod 2 := ψ (Pi.single 2 1)
    have hψ_eval : ∀ y : Fin 3 → ZMod 2, ψ y = c0 * y 0 + c1 * y 1 + c2 * y 2 := by
      intro y
      have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 := by
        funext j; fin_cases j <;> simp
      conv_lhs => rw [hy]
      simp only [map_add, map_smul, smul_eq_mul, c0, c1, c2]; ring
    have hc_ne : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨hc0, hc1, hc2⟩
      apply hψ_ne
      apply LinearMap.ext
      intro y
      rw [hψ_eval y, hc0, hc1, hc2]; simp
    -- Evaluate `ψ (φ (Pi.single i 1)) = 0` for each `i : Fin 5`.
    have hcomb : ∀ i : Fin 5,
        c0 * (if u₁ i then 1 else 0) + c1 * (if u₂ i then 1 else 0) +
          c2 * (if u₃ i then 1 else 0) = 0 := by
      intro i
      have h0 := hψ_zero (φ (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
      rw [hψ_eval] at h0
      have hφi : ∀ j : Fin 3, φ (Pi.single i 1) j =
          match j with
          | ⟨0, _⟩ => if u₁ i then 1 else 0
          | ⟨1, _⟩ => if u₂ i then 1 else 0
          | ⟨2, _⟩ => if u₃ i then 1 else 0 := by
        intro j
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · fin_cases j <;> simp
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      simpa only [hφi 0, hφi 1, hφi 2] using h0
    -- Case-split on the 7 nonzero triples `(c0, c1, c2) ∈ (ZMod 2)^3`!
    have hzmod_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c => by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hzmod_cases c0 with hc0 | hc0 <;>
    rcases hzmod_cases c1 with hc1 | hc1 <;>
    rcases hzmod_cases c2 with hc2 | hc2
    · rw [hc0, hc1, hc2] at hc_ne; exact absurd hc_ne (by simp)
    · apply h3; funext i; have hi := hcomb i; rw [hc0, hc1, hc2] at hi
      cases hu : u₃ i <;> simp [hu] at hi ⊢; rfl
    · apply h2; funext i; have hi := hcomb i; rw [hc0, hc1, hc2] at hi
      cases hu : u₂ i <;> simp [hu] at hi ⊢; rfl
    · apply h23; funext i; have hi := hcomb i; rw [hc0, hc1, hc2] at hi
      cases h₂ : u₂ i <;> cases h₃ : u₃ i <;> simp [h₂, h₃] at hi ⊢
    · apply h1; funext i; have hi := hcomb i; rw [hc0, hc1, hc2] at hi
      cases hu : u₁ i <;> simp [hu] at hi ⊢; rfl
    · apply h13; funext i; have hi := hcomb i; rw [hc0, hc1, hc2] at hi
      cases h₁ : u₁ i <;> cases h₃ : u₃ i <;> simp [h₁, h₃] at hi ⊢
    · apply h12; funext i; have hi := hcomb i; rw [hc0, hc1, hc2] at hi
      cases h₁ : u₁ i <;> cases h₂ : u₂ i <;> simp [h₁, h₂] at hi ⊢
    · apply h123; funext i; have hi := hcomb i; rw [hc0, hc1, hc2] at hi
      change u₃ i = xor (u₁ i) (u₂ i)
      cases h₁ : u₁ i <;> cases h₂ : u₂ i <;> cases h₃ : u₃ i <;>
        rw [h₁, h₂, h₃] at hi <;> first | rfl | exact absurd hi (by decide)
  let target : Fin 3 → ZMod 2 := fun j =>
    match j with
    | ⟨0, _⟩ => if b₁ then 1 else 0
    | ⟨1, _⟩ => if b₂ then 1 else 0
    | ⟨2, _⟩ => if b₃ then 1 else 0
  obtain ⟨v, hv⟩ := hsurj target
  let x : BitString 5 := (toZModSpace (Fin 5)).symm v
  have hconv : ∀ i : Fin 5, (if x i then (1 : ZMod 2) else 0) = v i := by
    intro i
    have hvi := congrFun ((toZModSpace (Fin 5)).apply_symm_apply v) i
    rw [toZModSpace_apply] at hvi
    change bitEquiv.symm (x i) = v i at hvi
    rw [← hvi]
    cases x i <;> rfl
  refine ⟨x, ?_, ?_, ?_⟩
  · have hv0 := congrFun hv 0
    have hdot := dotProduct_eq_zero_iff_zmod u₁ x
    have hsum :
        (∑ i : Fin 5, (if u₁ i then (1 : ZMod 2) else 0) * (if x i then (1 : ZMod 2) else 0)) =
        if b₁ then 1 else 0 := by
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, hconv, target] using hv0
    cases b₁
    · exact hdot.mpr (by simpa using hsum)
    · cases hdx : dotProduct u₁ x
      · have h0 := hdot.mp hdx; rw [hsum] at h0; exact absurd h0 (by decide)
      · rfl
  · have hv1 := congrFun hv 1
    have hdot := dotProduct_eq_zero_iff_zmod u₂ x
    have hsum :
        (∑ i : Fin 5, (if u₂ i then (1 : ZMod 2) else 0) * (if x i then (1 : ZMod 2) else 0)) =
        if b₂ then 1 else 0 := by
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, hconv, target] using hv1
    cases b₂
    · exact hdot.mpr (by simpa using hsum)
    · cases hdx : dotProduct u₂ x
      · have h0 := hdot.mp hdx; rw [hsum] at h0; exact absurd h0 (by decide)
      · rfl
  · have hv2 := congrFun hv 2
    have hdot := dotProduct_eq_zero_iff_zmod u₃ x
    have hsum :
        (∑ i : Fin 5, (if u₃ i then (1 : ZMod 2) else 0) * (if x i then (1 : ZMod 2) else 0)) =
        if b₃ then 1 else 0 := by
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, hconv, target] using hv2
    cases b₃
    · exact hdot.mpr (by simpa using hsum)
    · cases hdx : dotProduct u₃ x
      · have h0 := hdot.mp hdx; rw [hsum] at h0; exact absurd h0 (by decide)
      · rfl

/-- Helper: if `u₁, u₂ : BitString 5` satisfy `u₁ ≠ 0`, `u₂ ≠ 0`, `u₁ ≠ u₂`, then `x ↦ (u₁·x, u₂·x)`
is surjective onto `Bool × Bool`. -/
private lemma exists_bitString5_dots_two {u₁ u₂ : BitString 5}
    (h1 : u₁ ≠ 0) (h2 : u₂ ≠ 0) (h12 : u₁ ≠ u₂) (b₁ b₂ : Bool) :
    ∃ x : BitString 5, dotProduct u₁ x = b₁ ∧ dotProduct u₂ x = b₂ := by
  -- Pick `u₃ ∉ {0, u₁, u₂, u₁ + u₂}` (since `|BitString 5| = 32 > 4`).
  have hex : ∃ u₃ : BitString 5, u₃ ∉ ({0, u₁, u₂, u₁ + u₂} : Finset (BitString 5)) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (BitString 5)) ⊆ {0, u₁, u₂, u₁ + u₂} := fun x _ => hall x
    have hle := Finset.card_le_card hsub
    rw [card_bitString_univ] at hle
    have h4 : ({0, u₁, u₂, u₁ + u₂} : Finset (BitString 5)).card ≤ 4 := by
      calc ({0, u₁, u₂, u₁ + u₂} : Finset (BitString 5)).card
          ≤ ({u₁, u₂, u₁ + u₂} : Finset (BitString 5)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({u₂, u₁ + u₂} : Finset (BitString 5)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({u₁ + u₂} : Finset (BitString 5)).card + 1 + 1 + 1 := by
              have := Finset.card_insert_le u₂ {u₁ + u₂}; omega
        _ = 4 := by simp
    omega
  obtain ⟨u₃, hu₃⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₃
  rcases hu₃ with ⟨h30, h31, h32, h312⟩
  obtain ⟨x, hx1, hx2, _⟩ :=
    exists_bitString5_dots_three h1 h2 h30 h12 (Ne.symm h31) (Ne.symm h32) h312 b₁ b₂ false
  exact ⟨x, hx1, hx2⟩

/-- **Berlekamp–Welch covering radius bound for `RM(1, 5)`**: the first-order Reed–Muller code
of length `32` (`2^6 = 64` codewords) has covering radius at most `12`. -/
theorem rm15_covering_code :
    ∃ C : Finset (BitString 32), IsCoveringCode 32 (2 ^ 6) 12 C := by
  classical
  have hcard32 : Fintype.card (BitString 5) = 32 := by
    rw [Fintype.card_pi_const, Fintype.card_bool]; norm_num
  let e : BitString 5 ≃ Fin 32 := Fintype.equivFinOfCardEq hcard32
  let rmWord : BitString 5 × Bool → BitString 32 :=
    fun sc j => xor (dotProduct sc.1 (e.symm j)) sc.2
  let C : Finset (BitString 32) := Finset.univ.image rmWord
  refine ⟨C, ?_, ?_⟩
  · calc
      C.card ≤ (Finset.univ : Finset (BitString 5 × Bool)).card := Finset.card_image_le
      _ = 2 ^ 6 := by simp [Fintype.card_prod, hcard32]
  · intro y
    -- Define `g : BitString 5 → ℤ` with `g x = (-1)^{y (e x)}` and its Walsh transform `W`.
    let g : BitString 5 → ℤ := fun x => if y (e x) then -1 else 1
    let W : BitString 5 → ℤ := fun s => ∑ x : BitString 5, g x * whCharInt s x
    -- Distance formulas: `2 * dist(y, rmWord (s, false)) + W s = 32` and
    -- `2 * dist(y, rmWord (s, true)) - W s = 32`.
    have hdist_false : ∀ s : BitString 5,
        2 * (hammingDist y (rmWord (s, false)) : ℤ) + W s = 32 := by
      intro s
      have hdist_eq : (hammingDist y (rmWord (s, false)) : ℤ) =
          ∑ x : BitString 5, if y (e x) ≠ dotProduct s x then (1 : ℤ) else 0 := by
        rw [hammingDist]
        have hc : (Finset.univ.filter fun j : Fin 32 => y j ≠ rmWord (s, false) j).card =
            ∑ j : Fin 32, if y j ≠ rmWord (s, false) j then 1 else 0 := Finset.card_filter _ _
        rw [hc, Nat.cast_sum]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [rmWord]
      rw [hdist_eq, Finset.mul_sum]
      change (∑ x : BitString 5, 2 * if y (e x) ≠ dotProduct s x then (1 : ℤ) else 0) +
          ∑ x : BitString 5, g x * whCharInt s x = 32
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ x : BitString 5,
          (2 * if y (e x) ≠ dotProduct s x then (1 : ℤ) else 0) + g x * whCharInt s x = 1 := by
        intro x
        rw [whCharInt_apply]; dsimp only [g]
        cases y (e x) <;> cases dotProduct s x <;> decide
      simp_rw [hterm]
      simp
    have hdist_true : ∀ s : BitString 5,
        2 * (hammingDist y (rmWord (s, true)) : ℤ) - W s = 32 := by
      intro s
      have hdist_eq : (hammingDist y (rmWord (s, true)) : ℤ) =
          ∑ x : BitString 5, if y (e x) ≠ !(dotProduct s x) then (1 : ℤ) else 0 := by
        rw [hammingDist]
        have hc : (Finset.univ.filter fun j : Fin 32 => y j ≠ rmWord (s, true) j).card =
            ∑ j : Fin 32, if y j ≠ rmWord (s, true) j then 1 else 0 := Finset.card_filter _ _
        rw [hc, Nat.cast_sum]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [rmWord]
      rw [hdist_eq, Finset.mul_sum]
      change (∑ x : BitString 5, 2 * if y (e x) ≠ !(dotProduct s x) then (1 : ℤ) else 0) -
          ∑ x : BitString 5, g x * whCharInt s x = 32
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ x : BitString 5,
          (2 * if y (e x) ≠ !(dotProduct s x) then (1 : ℤ) else 0) - g x * whCharInt s x = 1 := by
        intro x
        rw [whCharInt_apply]; dsimp only [g]
        cases y (e x) <;> cases dotProduct s x <;> decide
      simp_rw [hterm]
      simp
    -- Show `∃ s, 8 ≤ |W s|` by contradiction.
    have hex_W : ∃ s : BitString 5, 8 ≤ |W s| := by
      by_contra hno
      push Not at hno
      -- Parseval: `∑ s, (W s)^2 = 1024`.
      have hparseval : ∑ s : BitString 5, (W s) ^ 2 = 1024 := by
        have hp := whInt_parseval g
        have hgx2 : ∑ x : BitString 5, (g x) ^ 2 = 32 := by
          have h1 : ∀ x : BitString 5, (g x) ^ 2 = 1 := fun x => by
            dsimp [g]; cases y (e x) <;> norm_num
          simp_rw [h1]; simp
        change ∑ s : BitString 5, (W s) ^ 2 = (2 ^ 5 : ℤ) * ∑ x : BitString 5, (g x) ^ 2 at hp
        rw [hgx2] at hp; norm_num at hp; exact hp
      -- Every `W s` is even, and `W s ≡ W 0 (mod 4)`.
      have hWeven : ∀ s : BitString 5, 2 ∣ W s := fun s => by
        have h := hdist_false s
        exact ⟨16 - (hammingDist y (rmWord (s, false)) : ℤ), by omega⟩
      have hWmod4 : ∀ s : BitString 5, 4 ∣ W s - W 0 := by
        intro s
        by_cases hs : s = 0
        · subst hs; simp
        · have hdiff : W s - W 0 =
              -2 * ∑ x ∈ Finset.univ.filter (fun x : BitString 5 => dotProduct s x =
                true), g x := by
            have h1 : W s - W 0 = ∑ x : BitString 5, g x * (whCharInt s x - 1) := by
              simp only [W, whCharInt_zero_left, mul_one, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [h1, Finset.mul_sum]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun x : BitString 5 => dotProduct s x = true)]
            have hzero : ∑ x ∈ Finset.univ.filter (fun x : BitString 5 => ¬ dotProduct s x = true),
                g x * (whCharInt s x - 1) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hfx : dotProduct s x = false := by
                cases hdx : dotProduct s x
                · rfl
                · exact absurd hdx (Finset.mem_filter.mp hx).2
              simp [whCharInt_of_false hfx]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun x hx => ?_
            simp [whCharInt_of_true (Finset.mem_filter.mp hx).2]; ring
          -- A sum of `16` terms in `{-1, 1}` is even!
          let H1 := Finset.univ.filter fun x : BitString 5 => dotProduct s x = true
          have hH1_card : H1.card = 16 := by
            simpa using card_not_hyperplane hs
          have hsum_even : 2 ∣ ∑ x ∈ H1, g x := by
            have hshift : ∑ x ∈ H1, (g x + 1) = (∑ x ∈ H1, g x) + 16 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, hH1_card]; norm_num
            have h2div : 2 ∣ ∑ x ∈ H1, (g x + 1) :=
              Finset.dvd_sum fun x _ => by dsimp [g]; cases y (e x) <;> norm_num
            rcases h2div with ⟨k, hk⟩
            exact ⟨k - 8, by omega⟩
          rcases hsum_even with ⟨k, hk⟩
          rw [hdiff, hk]
          exact ⟨-k, by ring⟩
      -- Case 1: `4 ∣ W 0` → every `|W s| ≤ 4`, contradicting `∑ (W s)^2 = 1024`.
      by_cases h4 : 4 ∣ W 0
      · have hle16 : ∀ s : BitString 5, (W s) ^ 2 ≤ 16 := by
          intro s
          have h4s : 4 ∣ W s := by
            rcases h4 with ⟨k0, hk0⟩
            rcases hWmod4 s with ⟨kd, hkd⟩
            exact ⟨k0 + kd, by omega⟩
          have hlt8 := hno s
          rcases h4s with ⟨k, hk⟩
          have hk_le : -1 ≤ k ∧ k ≤ 1 := by
            rw [hk, abs_lt] at hlt8; omega
          rw [hk]; nlinarith
        have hsum_le : ∑ s : BitString 5, (W s) ^ 2 ≤ 512 := by
          calc ∑ s : BitString 5, (W s) ^ 2 ≤ ∑ _s : BitString 5, (16 : ℤ) :=
                Finset.sum_le_sum fun s _ => hle16 s
            _ = 512 := by simp
        omega
      · -- Case 2: `W 0 ≡ 2 (mod 4)` → `a s := W s / 2 ∈ {-3, -1, 1, 3}` for every `s`.
        let a : BitString 5 → ℤ := fun s => W s / 2
        have hW_eq : ∀ s : BitString 5, W s = 2 * a s := fun s =>
          (Int.mul_ediv_cancel' (hWeven s)).symm
        have ha_odd : ∀ s : BitString 5, a s = -3 ∨ a s = -1 ∨ a s = 1 ∨ a s = 3 := by
          intro s
          have hlt8 := hno s
          have hnot4 : ¬ 4 ∣ W s := by
            intro h4s
            apply h4
            rcases h4s with ⟨ks, hks⟩
            rcases hWmod4 s with ⟨kd, hkd⟩
            exact ⟨ks - kd, by omega⟩
          have h2s := hW_eq s
          rw [h2s, abs_lt] at hlt8
          have ha_bounds : -3 ≤ a s ∧ a s ≤ 3 := by omega
          have hne_even : a s ≠ -2 ∧ a s ≠ 0 ∧ a s ≠ 2 := by
            refine ⟨fun h => hnot4 ⟨-1, by omega⟩, fun h => hnot4 ⟨0, by omega⟩,
              fun h => hnot4 ⟨1, by omega⟩⟩
          omega
        let S : Finset (BitString 5) := Finset.univ.filter fun s => |a s| = 1
        have ha_sq : ∀ s : BitString 5, (a s) ^ 2 = if s ∈ S then 1 else 9 := by
          intro s
          rcases ha_odd s with h | h | h | h <;> simp [S, h]
        have hparseval_a : ∑ s : BitString 5, (a s) ^ 2 = 256 := by
          have h1 : ∑ s : BitString 5, (W s) ^ 2 = 4 * ∑ s : BitString 5, (a s) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by rw [hW_eq s]; ring
          omega
        have hScard : S.card = 4 := by
          have hsum_a : ∑ s : BitString 5, (a s) ^ 2 =
              (S.card : ℤ) * 1 + (32 - (S.card : ℤ)) * 9 := by
            simp_rw [ha_sq]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
            have h1 : (Finset.univ.filter fun s : BitString 5 => s ∈ S) = S := by ext; simp
            have h2 : (Finset.univ.filter fun s : BitString 5 => s ∉ S).card + S.card = 32 := by
              have h := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (BitString 5))) (p := fun s => s ∈ S)
              rw [h1, card_bitString_univ] at h; omega
            rw [h1]
            have h2Z : ((Finset.univ.filter fun s : BitString 5 => s ∉ S).card : ℤ) =
                32 - (S.card : ℤ) := by omega
            simp only [nsmul_eq_mul, h2Z]
          omega
        -- Define `F x := ∑ s ∈ S, a s * whCharInt s x`.
        -- By Walsh inversion `∑ s, a s * whCharInt s x = 16 * g x`, and `3 ∣ a s` for `s ∉ S`,
        -- we get `3 ∣ F x - g x`, hence `F x ≠ 0` for every `x : BitString 5`!
        let F : BitString 5 → ℤ := fun x => ∑ s ∈ S, a s * whCharInt s x
        have hF_mod3 : ∀ x : BitString 5, 3 ∣ F x - g x := by
          intro x
          have hinv := whInt_inversion g x
          have hinv_a : ∑ s : BitString 5, a s * whCharInt s x = 16 * g x := by
            have h2 : ∑ s : BitString 5, W s * whCharInt s x =
                2 * ∑ s : BitString 5, a s * whCharInt s x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by rw [hW_eq s]; ring
            change ∑ s : BitString 5, W s * whCharInt s x = (2 ^ 5 : ℤ) * g x at hinv
            omega
          have hsplit : ∑ s : BitString 5, a s * whCharInt s x =
              F x + ∑ s ∈ Finset.univ \ S, a s * whCharInt s x := by
            have hu : (Finset.univ : Finset (BitString 5)) = S ∪ (Finset.univ \ S) :=
              (Finset.union_sdiff_of_subset (Finset.subset_univ S)).symm
            conv_lhs => rw [hu]
            rw [Finset.sum_union Finset.disjoint_sdiff]
          have h3div : 3 ∣ ∑ s ∈ Finset.univ \ S, a s * whCharInt s x := by
            refine Finset.dvd_sum fun s hs => ?_
            have hns : s ∉ S := (Finset.mem_sdiff.mp hs).2
            have h3a : 3 ∣ a s := by
              rcases ha_odd s with h | h | h | h
              · exact ⟨-1, by omega⟩
              · exact absurd (by simp [S, h]) hns
              · exact absurd (by simp [S, h]) hns
              · exact ⟨1, by omega⟩
            exact dvd_mul_of_dvd_left h3a _
          rcases h3div with ⟨k, hk⟩
          exact ⟨5 * g x - k, by linarith⟩
        have hF_ne0 : ∀ x : BitString 5, F x ≠ 0 := by
          intro x h0
          have h3 := hF_mod3 x
          rw [h0, zero_sub, dvd_neg] at h3
          dsimp only [g] at h3
          cases hy : y (e x) <;> simp [hy] at h3
        -- Enumerate the 4 distinct elements of `S = {s₁, s₂, s₃, s₄}`.
        obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let S1 := S.erase s₁
        have hS1_card : S1.card = 3 := by rw [Finset.card_erase_of_mem hs₁, hScard]
        obtain ⟨s₂, hs₂⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
        let S2 := S1.erase s₂
        have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem hs₂, hS1_card]
        obtain ⟨s₃, hs₃⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
        let S3 := S2.erase s₃
        have hS3_card : S3.card = 1 := by rw [Finset.card_erase_of_mem hs₃, hS2_card]
        obtain ⟨s₄, hS3_eq⟩ := Finset.card_eq_one.mp hS3_card
        have hs₄ : s₄ ∈ S3 := by rw [hS3_eq]; exact Finset.mem_singleton_self s₄
        have hs₂S : s₂ ∈ S := Finset.mem_of_mem_erase hs₂
        have hs₃S1 : s₃ ∈ S1 := Finset.mem_of_mem_erase hs₃
        have hs₃S : s₃ ∈ S := Finset.mem_of_mem_erase hs₃S1
        have hs₄S2 : s₄ ∈ S2 := Finset.mem_of_mem_erase hs₄
        have hs₄S1 : s₄ ∈ S1 := Finset.mem_of_mem_erase hs₄S2
        have hs₄S : s₄ ∈ S := Finset.mem_of_mem_erase hs₄S1
        have hne12 : s₁ ≠ s₂ := (Finset.ne_of_mem_erase hs₂).symm
        have hne13 : s₁ ≠ s₃ := (Finset.ne_of_mem_erase hs₃S1).symm
        have hne14 : s₁ ≠ s₄ := (Finset.ne_of_mem_erase hs₄S1).symm
        have hne23 : s₂ ≠ s₃ := (Finset.ne_of_mem_erase hs₃).symm
        have hne24 : s₂ ≠ s₄ := (Finset.ne_of_mem_erase hs₄S2).symm
        have hne34 : s₃ ≠ s₄ := (Finset.ne_of_mem_erase hs₄).symm
        have hF_expand : ∀ x : BitString 5,
            F x = a s₁ * whCharInt s₁ x + a s₂ * whCharInt s₂ x +
              a s₃ * whCharInt s₃ x + a s₄ * whCharInt s₄ x := by
          intro x
          dsimp only [F]
          rw [← Finset.add_sum_erase _ _ hs₁]
          change a s₁ * whCharInt s₁ x + ∑ s ∈ S1, a s * whCharInt s x = _
          rw [← Finset.add_sum_erase _ _ hs₂]
          change a s₁ * whCharInt s₁ x + (a s₂ * whCharInt s₂ x + ∑ s ∈ S2, a s * whCharInt s x) = _
          rw [← Finset.add_sum_erase _ _ hs₃]
          change a s₁ * whCharInt s₁ x + (a s₂ * whCharInt s₂ x +
            (a s₃ * whCharInt s₃ x + ∑ s ∈ S3, a s * whCharInt s x)) = _
          rw [hS3_eq, Finset.sum_singleton]; ring
        have haS : ∀ s ∈ S, a s = 1 ∨ a s = -1 := fun s hs => by
          have h1 : |a s| = 1 := (Finset.mem_filter.mp hs).2
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with h | h
          · exact Or.inl h
          · exact Or.inr h
        have ha1 := haS s₁ hs₁
        have ha2 := haS s₂ hs₂S
        have ha3 := haS s₃ hs₃S
        have ha4 := haS s₄ hs₄S
        let u₁ := s₁ + s₂
        let u₂ := s₁ + s₃
        let u₃ := s₁ + s₄
        have hu1_ne : u₁ ≠ 0 := fun h0 => hne12 (by
          change s₁ + s₂ = 0 at h0
          calc s₁ = s₁ + (s₁ + s₂) := by rw [h0, add_zero]
            _ = s₂ := by rw [← add_assoc, bitString_add_self, zero_add])
        have hu2_ne : u₂ ≠ 0 := fun h0 => hne13 (by
          change s₁ + s₃ = 0 at h0
          calc s₁ = s₁ + (s₁ + s₃) := by rw [h0, add_zero]
            _ = s₃ := by rw [← add_assoc, bitString_add_self, zero_add])
        have hu3_ne : u₃ ≠ 0 := fun h0 => hne14 (by
          change s₁ + s₄ = 0 at h0
          calc s₁ = s₁ + (s₁ + s₄) := by rw [h0, add_zero]
            _ = s₄ := by rw [← add_assoc, bitString_add_self, zero_add])
        have hu12 : u₁ ≠ u₂ := fun h => hne23 (add_left_cancel h)
        have hu13 : u₁ ≠ u₃ := fun h => hne24 (add_left_cancel h)
        have hu23 : u₂ ≠ u₃ := fun h => hne34 (add_left_cancel h)
        -- Step A: `u₃ = u₁ + u₂`, else `exists_bitString5_dots_three` forces `F x = 0`!
        have hu3_eq : u₃ = u₁ + u₂ := by
          by_contra hne_u3
          let b₁ : Bool := decide (a s₁ * a s₂ = -1)
          let b₂ : Bool := decide (a s₁ * a s₃ = 1)
          let b₃ : Bool := decide (a s₁ * a s₄ = 1)
          obtain ⟨x, hx1, hx2, hx3⟩ :=
            exists_bitString5_dots_three hu1_ne hu2_ne hu3_ne hu12 hu13 hu23 hne_u3 b₁ b₂ b₃
          have hmul : whCharInt s₁ x * F x = 0 := by
            rw [hF_expand x, mul_add, mul_add, mul_add]
            have h1 : whCharInt s₁ x * (a s₁ * whCharInt s₁ x) = a s₁ := by
              rw [show whCharInt s₁ x * (a s₁ * whCharInt s₁ x) =
                a s₁ * (whCharInt s₁ x * whCharInt s₁ x) by ring, whCharInt_mul_self, mul_one]
            have h2 : whCharInt s₁ x * (a s₂ * whCharInt s₂ x) = a s₂ * whCharInt u₁ x := by
              rw [show whCharInt s₁ x * (a s₂ * whCharInt s₂ x) =
                a s₂ * (whCharInt s₁ x * whCharInt s₂ x) by ring, ← whCharInt_add_left]
            have h3 : whCharInt s₁ x * (a s₃ * whCharInt s₃ x) = a s₃ * whCharInt u₂ x := by
              rw [show whCharInt s₁ x * (a s₃ * whCharInt s₃ x) =
                a s₃ * (whCharInt s₁ x * whCharInt s₃ x) by ring, ← whCharInt_add_left]
            have h4 : whCharInt s₁ x * (a s₄ * whCharInt s₄ x) = a s₄ * whCharInt u₃ x := by
              rw [show whCharInt s₁ x * (a s₄ * whCharInt s₄ x) =
                a s₄ * (whCharInt s₁ x * whCharInt s₄ x) by ring, ← whCharInt_add_left]
            rw [h1, h2, h3, h4]
            simp only [whCharInt_apply, hx1, hx2, hx3, b₁, b₂, b₃]
            rcases ha1 with h | h <;> rcases ha2 with h' | h' <;>
            rcases ha3 with h'' | h'' <;> rcases ha4 with h''' | h''' <;>
            simp [h, h', h'', h''']
          have hchi_ne : whCharInt s₁ x ≠ 0 := by
            rw [whCharInt_apply]; split_ifs <;> norm_num
          exact hF_ne0 x ((mul_eq_zero.mp hmul).resolve_left hchi_ne)
        -- Step B: `a s₁ * a s₂ * a s₃ * a s₄ = -1`, else `exists_bitString5_dots_two` forces `F x =
        -- 0`!
        have hprod_neg : a s₁ * a s₂ * a s₃ * a s₄ = -1 := by
          by_contra hne_neg
          have hprod_pos : a s₁ * a s₂ * a s₃ * a s₄ = 1 := by
            rcases ha1 with h | h <;> rcases ha2 with h' | h' <;>
            rcases ha3 with h'' | h'' <;> rcases ha4 with h''' | h''' <;>
            simp_all
          let b₁ : Bool := decide (a s₁ * a s₂ = 1)
          let b₂ : Bool := decide (a s₁ * a s₃ = 1)
          obtain ⟨x, hx1, hx2⟩ := exists_bitString5_dots_two hu1_ne hu2_ne hu12 b₁ b₂
          have hmul : whCharInt s₁ x * F x = 0 := by
            rw [hF_expand x, mul_add, mul_add, mul_add]
            have h1 : whCharInt s₁ x * (a s₁ * whCharInt s₁ x) = a s₁ := by
              rw [show whCharInt s₁ x * (a s₁ * whCharInt s₁ x) =
                a s₁ * (whCharInt s₁ x * whCharInt s₁ x) by ring, whCharInt_mul_self, mul_one]
            have h2 : whCharInt s₁ x * (a s₂ * whCharInt s₂ x) = a s₂ * whCharInt u₁ x := by
              rw [show whCharInt s₁ x * (a s₂ * whCharInt s₂ x) =
                a s₂ * (whCharInt s₁ x * whCharInt s₂ x) by ring, ← whCharInt_add_left]
            have h3 : whCharInt s₁ x * (a s₃ * whCharInt s₃ x) = a s₃ * whCharInt u₂ x := by
              rw [show whCharInt s₁ x * (a s₃ * whCharInt s₃ x) =
                a s₃ * (whCharInt s₁ x * whCharInt s₃ x) by ring, ← whCharInt_add_left]
            have h4 : whCharInt s₁ x * (a s₄ * whCharInt s₄ x) =
                a s₄ * (whCharInt u₁ x * whCharInt u₂ x) := by
              rw [show whCharInt s₁ x * (a s₄ * whCharInt s₄ x) =
                a s₄ * (whCharInt s₁ x * whCharInt s₄ x) by ring, ← whCharInt_add_left]
              change a s₄ * whCharInt u₃ x = _
              rw [hu3_eq, whCharInt_add_left]
            rw [h1, h2, h3, h4]
            simp only [whCharInt_apply, hx1, hx2, b₁, b₂]
            rcases ha1 with h | h <;> rcases ha2 with h' | h' <;>
            rcases ha3 with h'' | h'' <;> rcases ha4 with h''' | h''' <;>
            simp_all
          have hchi_ne : whCharInt s₁ x ≠ 0 := by
            rw [whCharInt_apply]; split_ifs <;> norm_num
          exact hF_ne0 x ((mul_eq_zero.mp hmul).resolve_left hchi_ne)
        -- Step C: For every `x`, `F x ∈ {-2, 2}`, and `3 ∣ F x - g x` forces `2 * g x = - F x`!
        have hF_pm2 : ∀ x : BitString 5, F x = 2 ∨ F x = -2 := by
          intro x
          have hmul : whCharInt s₁ x * F x =
              a s₁ + a s₂ * whCharInt u₁ x + a s₃ * whCharInt u₂ x +
                a s₄ * (whCharInt u₁ x * whCharInt u₂ x) := by
            rw [hF_expand x, mul_add, mul_add, mul_add]
            have h1 : whCharInt s₁ x * (a s₁ * whCharInt s₁ x) = a s₁ := by
              rw [show whCharInt s₁ x * (a s₁ * whCharInt s₁ x) =
                a s₁ * (whCharInt s₁ x * whCharInt s₁ x) by ring, whCharInt_mul_self, mul_one]
            have h2 : whCharInt s₁ x * (a s₂ * whCharInt s₂ x) = a s₂ * whCharInt u₁ x := by
              rw [show whCharInt s₁ x * (a s₂ * whCharInt s₂ x) =
                a s₂ * (whCharInt s₁ x * whCharInt s₂ x) by ring, ← whCharInt_add_left]
            have h3 : whCharInt s₁ x * (a s₃ * whCharInt s₃ x) = a s₃ * whCharInt u₂ x := by
              rw [show whCharInt s₁ x * (a s₃ * whCharInt s₃ x) =
                a s₃ * (whCharInt s₁ x * whCharInt s₃ x) by ring, ← whCharInt_add_left]
            have h4 : whCharInt s₁ x * (a s₄ * whCharInt s₄ x) =
                a s₄ * (whCharInt u₁ x * whCharInt u₂ x) := by
              rw [show whCharInt s₁ x * (a s₄ * whCharInt s₄ x) =
                a s₄ * (whCharInt s₁ x * whCharInt s₄ x) by ring, ← whCharInt_add_left]
              change a s₄ * whCharInt u₃ x = _
              rw [hu3_eq, whCharInt_add_left]
            rw [h1, h2, h3, h4]
          have hsq_eq : (F x) ^ 2 = 4 := by
            have hc1 : (whCharInt s₁ x) ^ 2 = 1 := by rw [sq, whCharInt_mul_self]
            have hu1_sq : (whCharInt u₁ x) ^ 2 = 1 := by rw [sq, whCharInt_mul_self]
            have hu2_sq : (whCharInt u₂ x) ^ 2 = 1 := by rw [sq, whCharInt_mul_self]
            have h1 : (whCharInt s₁ x * F x) ^ 2 = (F x) ^ 2 := by rw [mul_pow, hc1, one_mul]
            rw [← h1, hmul]
            have ha1_sq : (a s₁) ^ 2 = 1 := by rcases ha1 with h | h <;> simp [h]
            have ha2_sq : (a s₂) ^ 2 = 1 := by rcases ha2 with h | h <;> simp [h]
            have ha3_sq : (a s₃) ^ 2 = 1 := by rcases ha3 with h | h <;> simp [h]
            have ha4_sq : (a s₄) ^ 2 = 1 := by rcases ha4 with h | h <;> simp [h]
            -- Expand `(a₁ + a₂ u + a₃ v + a₄ u v)^2`: all cross-terms cancel since `a₁ a₂ a₃ a₄ =
            -- -1`!
            have hcross : a s₁ * a s₄ + a s₂ * a s₃ = 0 := by
              have h := congrArg (· * (a s₂ * a s₃)) hprod_neg
              have hL : a s₁ * a s₂ * a s₃ * a s₄ * (a s₂ * a s₃) =
                  a s₁ * a s₄ * ((a s₂) ^ 2 * (a s₃) ^ 2) := by ring
              rw [hL, ha2_sq, ha3_sq, mul_one, mul_one] at h
              linarith
            have hcross2 : a s₁ * a s₂ + a s₃ * a s₄ = 0 := by
              have h := congrArg (· * (a s₃ * a s₄)) hprod_neg
              have hL : a s₁ * a s₂ * a s₃ * a s₄ * (a s₃ * a s₄) =
                  a s₁ * a s₂ * ((a s₃) ^ 2 * (a s₄) ^ 2) := by ring
              rw [hL, ha3_sq, ha4_sq, mul_one, mul_one] at h
              linarith
            have hcross3 : a s₁ * a s₃ + a s₂ * a s₄ = 0 := by
              have h := congrArg (· * (a s₂ * a s₄)) hprod_neg
              have hL : a s₁ * a s₂ * a s₃ * a s₄ * (a s₂ * a s₄) =
                  a s₁ * a s₃ * ((a s₂) ^ 2 * (a s₄) ^ 2) := by ring
              rw [hL, ha2_sq, ha4_sq, mul_one, mul_one] at h
              linarith
            calc (a s₁ + a s₂ * whCharInt u₁ x + a s₃ * whCharInt u₂ x +
                    a s₄ * (whCharInt u₁ x * whCharInt u₂ x)) ^ 2
                = (a s₁) ^ 2 + (a s₂) ^ 2 * (whCharInt u₁ x) ^ 2 +
                  (a s₃) ^ 2 * (whCharInt u₂ x) ^ 2 +
                  (a s₄) ^ 2 * (whCharInt u₁ x) ^ 2 * (whCharInt u₂ x) ^ 2 +
                  2 * (a s₁ * a s₂ + a s₃ * a s₄ * (whCharInt u₂ x) ^ 2) * whCharInt u₁ x +
                  2 * (a s₁ * a s₃ + a s₂ * a s₄ * (whCharInt u₁ x) ^ 2) * whCharInt u₂ x +
                  2 * (a s₁ * a s₄ + a s₂ * a s₃) * (whCharInt u₁ x * whCharInt u₂ x) := by ring
              _ = 4 := by
                  simp only [ha1_sq, ha2_sq, ha3_sq, ha4_sq, hu1_sq, hu2_sq, mul_one,
                    hcross, hcross2, hcross3]
                  ring
          have hsub0 : (F x - 2) * (F x + 2) = 0 := by linarith
          rcases mul_eq_zero.mp hsub0 with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        have h2g_eq : ∀ x : BitString 5, 2 * g x = - F x := by
          intro x
          have h3 := hF_mod3 x
          rcases hF_pm2 x with hF | hF <;> dsimp only [g] at h3 ⊢ <;>
          cases hy : y (e x) <;> simp [hF, hy] at h3 ⊢
        -- Step D: Take inner product with `whCharInt s₁` to reach `4 * a s₁ = -32 * a s₁`!
        have hinner : ∑ x : BitString 5, (2 * g x) * whCharInt s₁ x =
            ∑ x : BitString 5, (- F x) * whCharInt s₁ x :=
          Finset.sum_congr rfl fun x _ => by rw [h2g_eq x]
        have hLHS : ∑ x : BitString 5, (2 * g x) * whCharInt s₁ x = 4 * a s₁ := by
          have : ∑ x : BitString 5, (2 * g x) * whCharInt s₁ x = 2 * W s₁ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [this, hW_eq s₁]; ring
        have hRHS : ∑ x : BitString 5, (- F x) * whCharInt s₁ x = -32 * a s₁ := by
          have h1 : ∑ x : BitString 5, (- F x) * whCharInt s₁ x =
              - ∑ s ∈ S, a s * ∑ x : BitString 5, whCharInt (s + s₁) x := by
            have h2 : ∑ x : BitString 5, -(F x * whCharInt s₁ x) =
                - ∑ x : BitString 5, ∑ s ∈ S, a s * whCharInt (s + s₁) x := by
              rw [Finset.sum_neg_distrib]; congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [F]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => by rw [whCharInt_add_left]; ring
            calc ∑ x : BitString 5, (- F x) * whCharInt s₁ x
                = ∑ x : BitString 5, -(F x * whCharInt s₁ x) :=
                  Finset.sum_congr rfl fun x _ => by ring
              _ = - ∑ x : BitString 5, ∑ s ∈ S, a s * whCharInt (s + s₁) x := h2
              _ = - ∑ s ∈ S, ∑ x : BitString 5, a s * whCharInt (s + s₁) x := by
                  rw [Finset.sum_comm]
              _ = - ∑ s ∈ S, a s * ∑ x : BitString 5, whCharInt (s + s₁) x := by
                  simp_rw [← Finset.mul_sum]
          rw [h1]
          have h2 : ∑ s ∈ S, a s * ∑ x : BitString 5, whCharInt (s + s₁) x = 32 * a s₁ := by
            rw [Finset.sum_eq_single s₁]
            · rw [bitString_add_self, sum_whCharInt]; simp; ring
            · intro s _ hsne
              have hne0 : s + s₁ ≠ 0 := fun h0 => hsne (by
                calc s = (s + s₁) + s₁ := by rw [add_assoc, bitString_add_self, add_zero]
                  _ = 0 + s₁ := by rw [h0]
                  _ = s₁ := zero_add s₁)
              rw [sum_whCharInt]; simp [hne0]
            · intro h; exact absurd hs₁ h
          rw [h2]; ring
        rw [hLHS, hRHS] at hinner
        rcases ha1 with h | h <;> omega
    obtain ⟨s, hs⟩ := hex_W
    rcases le_or_gt 0 (W s) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hs
      refine ⟨rmWord (s, false), Finset.mem_image.mpr ⟨(s, false), Finset.mem_univ _, rfl⟩, ?_⟩
      have hd := hdist_false s
      omega
    · rw [abs_of_neg hneg] at hs
      refine ⟨rmWord (s, true), Finset.mem_image.mpr ⟨(s, true), Finset.mem_univ _, rfl⟩, ?_⟩
      have hd := hdist_true s
      omega

/-- **Theorem 36**: For every `n ≥ 32`, `D_cc^→(F_7) ≤ 7` whereas `NADT^⊕(f_7) = 8`. -/
theorem theorem36_oneWay_le_seven {n : ℕ} (hn : 32 ≤ n) :
    oneWayComplexity (fk n 7) ≤ 7 ∧ nadtComplexity (fk n 7) = 8 := by
  have hk_lt : 7 < n := by omega
  have hnadt : nadtComplexity (fk n 7) = 8 := (theorem26_fk_complexity hk_lt).1
  refine ⟨?_, hnadt⟩
  obtain ⟨C₁, hC₁⟩ := rm15_covering_code
  -- Antipodal code `{0, 1}` of length `m := n - 32` has size `≤ 2` and covering radius `m / 2`.
  let m := n - 32
  let C₂ : Finset (BitString m) := {0, fun _ => true}
  have hC₂ : IsCoveringCode m 2 (m / 2) C₂ := by
    refine ⟨?_, fun x => ?_⟩
    · calc C₂.card ≤ ({fun _ => true} : Finset (BitString m)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    · by_cases hw : BitString.weight x ≤ m / 2
      · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
        have hd : hammingDist x 0 = BitString.weight x := by
          rw [hammingDist, BitString.weight]
          congr 1; refine Finset.filter_congr fun i _ => ?_
          change x i ≠ false ↔ x i = true
          cases x i <;> decide
        omega
      · refine ⟨fun _ => true, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        have hd : hammingDist x (fun _ => true) + BitString.weight x = m := by
          have h1 : hammingDist x (fun _ => true) =
              (Finset.univ.filter fun i : Fin m => ¬ (x i = true)).card := rfl
          rw [h1, BitString.weight, add_comm, Finset.card_filter_add_card_filter_not,
            Finset.card_univ, Fintype.card_fin]
        omega
  have hsum := lemma9_directSum_covering hC₁ hC₂
  have hK_eq : 2 ^ 6 * 2 = 2 ^ 7 := by norm_num
  have hR_eq : 12 + m / 2 = (n - 7 - 1) / 2 := by dsimp [m]; omega
  rw [hK_eq, hR_eq] at hsum
  obtain ⟨C, hC⟩ := exists_coveringCode_cast (by dsimp [m]; omega : 32 + m = n) hsum
  exact theorem28_covering_oneWay hk_lt hC

/-! ### 8. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for **Theorem 19** (`n = 3, t = 1`, `undefCount = 0 < C(3, 0) = 1`):
the first-coordinate projection satisfies `D_cc^→ = 1` and `NADT^⊕ = 1`. -/
theorem theorem19_nonvacuous :
    let f : PartialBoolFun 3 := fun x => some (x 0)
    oneWayComplexity f = 1 ∧
    undefCount f < Nat.choose (3 - 1 + 1) ((3 - 1) / 2 - 1) ∧
    nadtComplexity f = 1 := by
  intro f
  have hundef : undefCount f = 0 := undefCount_eq_zero_of_ne_none fun x => by simp [f]
  have hcc_le : oneWayComplexity f ≤ 1 := by
    let P : OneWayProtocol 3 1 :=
      { alice := fun x _ => x 0
        bob := fun a y => xor (a 0) (y 0) }
    exact oneWayComplexity_le P fun x y v hv => by
      have hfx : v = (x + y) 0 := Option.some.inj hv.symm
      rw [hfx]; rfl
  have hcc_pos : 0 < oneWayComplexity f := by
    by_contra h0
    have h0' : oneWayComplexity f = 0 := by omega
    have hexP : ∃ P : OneWayProtocol 3 0, P.Computes f :=
      h0' ▸ exists_oneWayProtocol_of_oneWayComplexity f
    obtain ⟨P, hP⟩ := hexP
    have h1 := hP 0 0 false (by simp [xorFun_apply, f]; rfl)
    have h2 := hP (fun _ => true) 0 true (by simp [xorFun_apply, f])
    have ha : P.alice 0 = P.alice (fun _ => true) := funext fun i => Fin.elim0 i
    rw [ha] at h1
    exact Bool.false_ne_true (h1.symm.trans h2)
  have hcc : oneWayComplexity f = 1 := by omega
  have hchoose : undefCount f < Nat.choose (3 - 1 + 1) ((3 - 1) / 2 - 1) := by
    rw [hundef]; decide
  exact ⟨hcc, hchoose, theorem19_nadt_eq_oneWay hcc hchoose⟩

/-- Joint non-vacuity witness for **Theorem 32**: concrete partial function on 3 bits with
`D_cc^→(F) = 1` and `NADT^⊕(f) = 1`. -/
theorem theorem32_nonvacuous :
    ∃ f : PartialBoolFun 3, oneWayComplexity f = 1 ∧ nadtComplexity f = 1 :=
  ⟨fun x => some (x 0), theorem19_nonvacuous.1, theorem32_oneWay_eq_one theorem19_nonvacuous.1⟩

/-- Joint non-vacuity witness for **Theorem 33**: `f x = some (x 0 && x 1)` on 4 bits has
`D_cc^→(F) = 2`, `undefCount f = 0 < 2^(4 - 3)`, and `NADT^⊕(f) = 2`. -/
theorem theorem33_nonvacuous :
    let f : PartialBoolFun 4 := fun x => some (x 0 && x 1)
    oneWayComplexity f = 2 ∧ undefCount f < 2 ^ (4 - 3) ∧ nadtComplexity f = 2 := by
  classical
  intro f
  have hundef : undefCount f = 0 := undefCount_eq_zero_of_ne_none fun x => by simp [f]
  have hcc_le : oneWayComplexity f ≤ 2 := by
    let P : OneWayProtocol 4 2 :=
      { alice := fun x i => if i.1 = 0 then x 0 else x 1
        bob := fun a y => xor (a 0) (y 0) && xor (a 1) (y 1) }
    exact oneWayComplexity_le P fun x y v hv => by
      have hfx : v = ((x + y) 0 && (x + y) 1) := Option.some.inj hv.symm
      rw [hfx]; rfl
  have hnadt_gt1 : 1 < nadtComplexity f := by
    by_contra hle1
    push Not at hle1
    obtain ⟨P, hP⟩ := exists_nadtProtocol_of_nadtComplexity f
    have ⟨K, hdim, hconst⟩ :=
      (exists_nadtProtocol_iff_exists_subspace (p := nadtComplexity f) f).mp ⟨P, hP⟩
    have hcard : 2 ^ 3 ≤ (Finset.univ.filter fun x : BitString 4 => x ∈ K).card := by
      rw [card_filter_mem_submodule]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    let Z : Finset (BitString 4) := Finset.univ.filter fun x => x 0 = false ∧ x 1 = false
    have hZ_card : Z.card = 4 := by decide
    have hex : ∃ w ∈ K, w 0 = true ∨ w 1 = true := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ.filter fun x : BitString 4 => x ∈ K) ⊆ Z := by
        intro x hx
        have hxK := (Finset.mem_filter.mp hx).2
        have h01 := hno x hxK
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · cases hx0 : x 0 <;> simp_all
        · cases hx1 : x 1 <;> simp_all
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hwK, hw01⟩ := hex
    let x11 : BitString 4 := fun _ => true
    have hx11 : f x11 = some true := by simp [f, x11]
    have hxw : f (x11 + w) = some false := by
      rcases hw01 with h0 | h1'
      · change some (xor true (w 0) && xor true (w 1)) = some false
        rw [h0]; simp
      · change some (xor true (w 0) && xor true (w 1)) = some false
        rw [h1']; simp
    have hsum : (x11 + w) + x11 ∈ K := by
      have : (x11 + w) + x11 = w := by rw [add_comm x11 w, add_assoc, bitString_add_self, add_zero]
      rwa [this]
    exact Bool.false_ne_true (hconst (x11 + w) x11 hsum false true hxw hx11)
  have hcc_gt1 : 1 < oneWayComplexity f := by
    by_contra hle1
    push Not at hle1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hexP : ∃ P : OneWayProtocol 4 0, P.Computes f :=
        h0 ▸ exists_oneWayProtocol_of_oneWayComplexity f
      obtain ⟨P, hP⟩ := hexP
      have ha := hP 0 0 false (by simp [xorFun_apply, f]; rfl)
      have hb := hP (fun _ => true) 0 true (by simp [xorFun_apply, f])
      have heq : P.alice 0 = P.alice (fun _ => true) := funext fun i => Fin.elim0 i
      rw [heq] at ha; exact Bool.false_ne_true (ha.symm.trans hb)
    · have := theorem32_oneWay_eq_one h1; omega
  have hcc : oneWayComplexity f = 2 := by omega
  have hundef_lt : undefCount f < 2 ^ (4 - 3) := by omega
  exact ⟨hcc, hundef_lt, theorem33_oneWay_eq_two hcc hundef_lt⟩

/-- Joint non-vacuity witness for **Theorem 34**: at `n = 4`, `f_3` has `NADT^⊕(f_3) = 4 ≥ 3`
and `D_cc^→(F_3) = 4`. -/
theorem theorem34_nonvacuous :
    4 - 1 ≤ nadtComplexity (fk 4 3) ∧
    oneWayComplexity (fk 4 3) = 4 ∧
    nadtComplexity (fk 4 3) = 4 := by
  have h := (theorem26_fk_complexity (n := 4) (k := 3) (by omega)).1
  have heq := theorem34_nadt_ge_pred (f := fk 4 3) (by omega)
  exact ⟨by omega, by omega, h⟩

end Papers.lipics_icalp_2024_116
