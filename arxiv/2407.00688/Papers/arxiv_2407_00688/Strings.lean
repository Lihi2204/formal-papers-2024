module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil
   Immerman, Phokion Kolaitis, Jonathan Lenchner, Rik Sengupta, "On the Number of Quantifiers
   Needed to Define Boolean Functions", arXiv:2407.00688, https://arxiv.org/abs/2407.00688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00688.StringDefs
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card

/-!
# Binary Strings: Upper Bounds via Parallel Play and Permutation Splitting

This module formalizes all upper bounds of Section 5 and Appendix B of
*On the Number of Quantifiers Needed to Define Boolean Functions* (`arXiv:2407.00688`):

## Main results

- `one_vs_one_upper` (Proposition `prop:one-vs-one-n`, Upper Bound): any two distinct `n`-bit
  strings are separated by a sentence with a strictly alternating prefix ending in `∀` of length
  at most `log₂ n + 6`.
- `stirling_lemma` (Lemma `lem:stirling`): for `f(n) → ∞` and `t ≥ 2`, eventually
  `⌈log_t f(n)⌉! ≥ f(n)`.
- `one_vs_all_upper` (Theorem `thm:one-vs-all-n`): separating one `n`-bit string from all others
  in `(1 + ε) log₂ n + O_ε(1)` quantifiers with the exact `∀ ∃* (alt)` prefix structure.
- `poly_many_vs_all_general` and `poly_many_vs_all_upper` (Theorem `thm:3+epsilon-upper`):
  separating polynomially many `n`-bit strings from all others in `(1 + ε) log₂ n + O_{k,ε}(1)`
  quantifiers.
- `claim_realr` (Claim `claim:realr`) and `all_vs_all_upper` (Theorem `thm:all-vs-all upper bound`):
  separating any two disjoint sets of `n`-bit strings in `(1 + ε) n / log₂ n + O_ε(1)` quantifiers.
-/

public section

namespace Papers.arxiv_2407_00688

open FirstOrder Language Filter

/-! ### Elementary factorial and logarithm bounds -/

/-- Elementary lower bound `(m / e)^m ≤ m!` for all `m : ℕ` (proved from the Taylor partial sum
of `exp m`). -/
theorem div_exp_pow_le_factorial (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self m))
  have hexp : ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp m :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
    calc (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m := hterm.trans hexp
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

theorem nat_clog_le_logb_add_one {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) :
    (Nat.clog t m : ℝ) ≤ Real.logb t m + 1 := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hpos : 1 ≤ Nat.clog t m := by
      have : 0 < Nat.clog t m := Nat.clog_pos (by omega) (by omega)
      omega
    have hlt : t ^ (Nat.clog t m - 1) < m := by
      by_contra h
      have hle : Nat.clog t m ≤ Nat.clog t m - 1 :=
        (Nat.clog_le_iff_le_pow (by omega)).2 (not_lt.1 h)
      omega
    have hlt' : ((t : ℝ) ^ (Nat.clog t m - 1)) < (m : ℝ) := by exact_mod_cast hlt
    have hlog : ((Nat.clog t m - 1 : ℕ) : ℝ) ≤ Real.logb t m := by
      rw [Real.le_logb_iff_rpow_le (by exact_mod_cast (by omega : 1 < t)) (by positivity),
        Real.rpow_natCast]
      exact hlt'.le
    rw [Nat.cast_sub hpos, Nat.cast_one] at hlog
    linarith

theorem nat_clog_eq_ceil_logb {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) :
    Nat.clog t m = ⌈Real.logb t m⌉₊ := by
  have ht1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have hm0 : (0 : ℝ) < m := by positivity
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by omega)]
    have hle : Real.logb t m ≤ (⌈Real.logb t m⌉₊ : ℝ) := Nat.le_ceil _
    rw [Real.logb_le_iff_le_rpow ht1 hm0, Real.rpow_natCast] at hle
    exact_mod_cast hle
  · rw [Nat.ceil_le, Real.logb_le_iff_le_rpow ht1 hm0, Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by omega) m

/-- **Lemma `lem:stirling`** (Section 5 & Appendix B): if `f(n) → ∞` and `t ≥ 2`, then there exists
`N` such that `⌈log_t(f(n))⌉! ≥ f(n)` for all `n ≥ N`. -/
theorem stirling_lemma {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N : ℕ, ∀ n ≥ N, f n ≤ (⌈Real.logb t (f n)⌉₊).factorial := by
  let M : ℕ := 3 * t
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually (eventually_ge_atTop (max 1 (t ^ M))))
  refine ⟨N, fun n hn => ?_⟩
  have hfn1 : 1 ≤ f n := le_trans (le_max_left _ _) (hN n hn)
  have hfnM : t ^ M ≤ f n := le_trans (le_max_right _ _) (hN n hn)
  rw [← nat_clog_eq_ceil_logb ht hfn1]
  let m := Nat.clog t (f n)
  have hmM : M ≤ m := by
    by_contra hlt
    have hle : m ≤ M - 1 := by omega
    have h1 : f n ≤ t ^ m := Nat.le_pow_clog (by omega) (f n)
    have h2 : t ^ m ≤ t ^ (M - 1) := Nat.pow_le_pow_right (by omega) hle
    have hM1 : 1 ≤ M := by omega
    have h3 : t ^ (M - 1) < t ^ M :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have htm : (t : ℝ) ≤ (m : ℝ) / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]
    have hmM' : (3 * t : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have hreal : (f n : ℝ) ≤ (m.factorial : ℝ) := by
    calc (f n : ℝ) ≤ (t : ℝ) ^ m := by exact_mod_cast Nat.le_pow_clog (by omega) (f n)
      _ ≤ ((m : ℝ) / Real.exp 1) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg t) htm m
      _ ≤ (m.factorial : ℝ) := div_exp_pow_le_factorial m
  exact_mod_cast hreal

/-! ### Proposition `prop:one-vs-one-n` (Upper Bound) -/

/-- `List.replicate k .ex` is a sublist of `altEndingAll (2 * k)`. -/
private theorem replicate_ex_sublist_altEndingAll (k : ℕ) :
    List.Sublist (List.replicate k .ex) (altEndingAll (2 * k)) := by
  induction k with
  | zero => exact .slnil
  | succ k ih =>
    rw [List.replicate_succ, Nat.mul_succ]
    have h2 : altEndingAll (2 * k + 2) = .ex :: .all :: altEndingAll (2 * k) := by
      rw [altEndingAll_succ_odd (by omega), altEndingAll_succ_even (by omega)]
    rw [h2]
    exact .cons_cons Quantifier.ex (.cons Quantifier.all ih)

/-- **Proposition `prop:one-vs-one-n` (Upper Bound)**: for every `n ≥ 1` and any two distinct
`n`-bit strings `w ≠ w'`, there is a separating sentence with a strictly alternating quantifier
prefix ending in `∀` of length `Nat.log 2 n + 6 ≤ log₂ n + 6`. -/
theorem one_vs_one_upper {n : ℕ} (hn : 1 ≤ n) {w w' : Cslib.BitString n} (hne : w ≠ w') :
    ∃ φ : stringLang.Sentence,
      HasPrefix (altEndingAll (Nat.log 2 n + 6)) φ ∧
      IsAlternating (altEndingAll (Nat.log 2 n + 6)) ∧
      Separates φ {stringBoard hn w} {stringBoard hn w'} ∧
      (quantifierCount φ : ℝ) ≤ Real.logb 2 n + 6 := by
  have hex_diff : ∃ i : Fin n, w i ≠ w' i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex_diff
  have hwin : SpoilerWinsWithPattern stringLang (altEndingAll (Nat.log 2 n + 6))
      {stringBoard hn w} {stringBoard hn w'} := by
    by_cases hi0 : i.val = 0
    · -- `i = min`: 1 existential move on `i` already breaks all matches.
      have h1 : SpoilerWinsWithPattern stringLang [.ex] {stringBoard hn w} {stringBoard hn w'} := by
        rw [spoilerWinsWithPattern_ex_iff]
        refine ⟨fun A => A.2.symm ▸ i, ?_⟩
        rw [spoilerWinsWithPattern_nil_iff]
        rintro _ ⟨A, rfl⟩ B' hB' hm
        obtain ⟨B, rfl, j, rfl⟩ := mem_obliviousExtend_iff.1 hB'
        let cMin : stringLang.Constants := OrdConst.min
        have hminA : (A.1.addPebble (A.2.symm ▸ i)).evalAtom (.inl (Fin.last 0)) =
            (A.1.addPebble (A.2.symm ▸ i)).evalAtom (.inr cMin) := by
          cases A with
          | mk X hX =>
            dsimp only at hX ⊢
            subst hX
            change (((stringBoard hn w).addPebble i).evalAtom (.inl (Fin.last 0)) : Fin n) =
              (((stringBoard hn w).addPebble i).evalAtom (.inr cMin) : Fin n)
            rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inr]
            exact Fin.ext hi0
        have hminB := (hm.eq_iff (.inl (Fin.last 0)) (.inr cMin)).1 hminA
        rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inr] at hminB
        have hj0 : (j : Fin n) = i :=
          Fin.ext (by rw [hi0]; exact congrArg Fin.val hminB)
        have hbit := hm.strBit_iff (.inl (Fin.last 0))
        have hAbit : StrBit (A.1.addPebble (A.2.symm ▸ i))
            ((A.1.addPebble (A.2.symm ▸ i)).evalAtom (.inl (Fin.last 0))) ↔ w i = true := by
          cases A with
          | mk X hX =>
            dsimp only at hX ⊢
            subst hX
            rw [PebbledStructure.evalAtom_inl]
            rfl
        have hBbit : StrBit ((stringBoard hn w').addPebble j)
            (((stringBoard hn w').addPebble j).evalAtom (.inl (Fin.last 0))) ↔ w' i = true := by
          rw [PebbledStructure.evalAtom_inl]
          change w' j = true ↔ w' i = true
          rw [hj0]
        have hiff : w i = true ↔ w' i = true := hAbit.symm.trans (hbit.trans hBbit)
        apply hi
        cases hw1 : w i <;> cases hw2 : w' i <;> simp_all
      exact h1.of_sublist ((show List.Sublist [.ex] (altEndingAll 2) from
        .cons_cons Quantifier.ex (.cons Quantifier.all .slnil)).trans
        (altEndingAll_sublist_of_le (by omega)))
    · have hi_pos : 1 ≤ i.val := by omega
      have hq_bound : qStar i.val + 2 ≤ Nat.log 2 n + 4 := by
        have h1 : qStar i.val ≤ Nat.log 2 i.val + 2 := by
          have := (qStar_le_minQR_add_one hi_pos).1
          rw [minQR_eq hi_pos] at this
          exact (min_le_left _ _).trans (by omega)
        have h2 : Nat.log 2 i.val ≤ Nat.log 2 n := Nat.log_mono_right i.isLt.le
        omega
      let kpat : ℕ := if (qStar i.val + 2) % 2 = 1 then qStar i.val + 2 else qStar i.val + 3
      have hk_odd : kpat % 2 = 1 := by simp only [kpat]; split_ifs <;> omega
      have hk_le : kpat + 1 ≤ Nat.log 2 n + 6 := by simp only [kpat]; split_ifs <;> omega
      suffices h1 : SpoilerWinsWithPattern stringLang (.ex :: altEndingAll kpat)
          {stringBoard hn w} {stringBoard hn w'} by
        have heq : .ex :: altEndingAll kpat = altEndingAll (kpat + 1) :=
          (altEndingAll_succ_odd hk_odd).symm
        rw [heq] at h1
        exact h1.of_sublist (altEndingAll_sublist_of_le hk_le)
      rw [spoilerWinsWithPattern_ex_iff]
      refine ⟨fun A => A.2.symm ▸ i, ?_⟩
      let 𝒜₁ : Set (PebbledStructure.{0, 0, 0} stringLang 1) :=
        { A' | ∃ A : ({stringBoard hn w} : Set _), A' = A.1.addPebble (A.2.symm ▸ i) }
      let ℬ₁' : Set (PebbledStructure.{0, 0, 0} stringLang 1) :=
        { B' | ∃ j : Fin n, 1 ≤ j.val ∧ j ≠ i ∧ B' = (stringBoard hn w').addPebble j }
      refine spoilerWinsWithPattern_filter_right (ℬ' := ℬ₁') ?_ ?_
      · rintro B' hB' hnot _ ⟨A, rfl⟩ hm
        obtain ⟨B, rfl, j, rfl⟩ := mem_obliviousExtend_iff.1 hB'
        by_cases hj0 : j.val = 0
        · let cMin : stringLang.Constants := OrdConst.min
          have hminB : ((stringBoard hn w').addPebble j).evalAtom (.inl (Fin.last 0)) =
              ((stringBoard hn w').addPebble j).evalAtom (.inr cMin) := by
            rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inr]
            exact Fin.ext hj0
          have hminA := (hm.eq_iff (.inl (Fin.last 0)) (.inr cMin)).2 hminB
          cases A with
          | mk X hX =>
            dsimp only at hX hminA
            subst hX
            change (((stringBoard hn w).addPebble i).evalAtom (.inl (Fin.last 0)) : Fin n) =
              (((stringBoard hn w).addPebble i).evalAtom (.inr cMin) : Fin n) at hminA
            rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inr] at hminA
            have := congrArg Fin.val hminA
            change i.val = 0 at this
            omega
        · by_cases hji : j = i
          · have hbit := hm.strBit_iff (.inl (Fin.last 0))
            have hAbit : StrBit (A.1.addPebble (A.2.symm ▸ i))
                ((A.1.addPebble (A.2.symm ▸ i)).evalAtom (.inl (Fin.last 0))) ↔ w i = true := by
              cases A with
              | mk X hX =>
                dsimp only at hX ⊢
                subst hX
                rw [PebbledStructure.evalAtom_inl]; rfl
            have hBbit : StrBit ((stringBoard hn w').addPebble j)
                (((stringBoard hn w').addPebble j).evalAtom (.inl (Fin.last 0))) ↔
                w' i = true := by
              rw [PebbledStructure.evalAtom_inl]
              change w' j = true ↔ w' i = true
              rw [hji]
            have hiff : w i = true ↔ w' i = true := hAbit.symm.trans (hbit.trans hBbit)
            apply hi
            cases hw1 : w i <;> cases hw2 : w' i <;> simp_all
          · exact hnot ⟨j, by omega, hji, rfl⟩
      · have hq_le_kpat : qStar i.val + 2 ≤ kpat := by simp only [kpat]; split_ifs <;> omega
        refine (spoilerWinsWithPattern_of_forgetBit ?_).of_sublist
          (altEndingAll_sublist_of_le hq_le_kpat)
        refine alternation_interval_one_vs_all hi_pos (.inr .min) (.inl 0) _ _ ?_ ?_
        · rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
          cases A with
          | mk X hX =>
            dsimp only at hX ⊢
            subst hX
            exact hasIntervalLen_forgetBit_prefix hn w (Fin.snoc Fin.elim0 i) 0
        · rintro _ ⟨_, ⟨j, hj1, hjne, rfl⟩, rfl⟩
          refine ⟨j.val, hj1, fun heq => hjne (Fin.ext heq), ?_⟩
          exact hasIntervalLen_forgetBit_prefix hn w' (Fin.snoc Fin.elim0 j) 0
  obtain ⟨φ, hpre, hsep⟩ :=
    (spoilerWinsWithPattern_iff_exists_hasPrefix (L := stringLang)).1 hwin
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  refine ⟨φ, hpre, altEndingAll_isAlternating _, hsep, ?_⟩
  rw [hpre.quantifierCount_eq, altEndingAll_length]
  push_cast
  linarith

/-! ### Theorem `thm:one-vs-all-n` (One vs. All, pebbled & unpebbled) -/

/-- Pebbled One-vs-All winning strategy with a uniform pattern independent of `w` and of the
pre-existing pebbles `a`: for every `ε > 0`, there exist `N(ε)` and `t(ε) ≥ 3` such that for all
`n ≥ N(ε)`, any `k`-pebbled board on `w` is separated from any `k`-pebbled boards on strings
`w' ≠ w` using `.all :: List.replicate (Nat.clog t n) .ex ++ altEndingAll (Nat.log 2 n + 4)`. -/
theorem one_vs_all_pebbled_large {ε : ℝ} (hε : 0 < ε) :
    ∃ t N : ℕ, 3 ≤ t ∧ 1 / ε ≤ Real.logb 2 t ∧
      ∀ {n : ℕ} (hn : 1 ≤ n), N ≤ n →
        Nat.clog t n ≤ n ∧
        (Nat.clog t n : ℝ) ≤ ε * Real.logb 2 n + 1 ∧
        ∀ {k : ℕ} (w : Cslib.BitString n) (a : Fin k → Fin n)
          (ℬ : Set (PebbledStructure.{0, 0, 0} stringLang k)),
          (∀ B ∈ ℬ, ∃ (w' : Cslib.BitString n) (b : Fin k → Fin n),
            w' ≠ w ∧ B = stringPebbled hn w' b) →
          SpoilerWinsWithPattern stringLang
            (.all :: (List.replicate (Nat.clog t n) .ex ++ altEndingAll (Nat.log 2 n + 4)))
            {stringPebbled hn w a} ℬ := by
  let t : ℕ := max 3 ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have ht3 : 3 ≤ t := le_max_left _ _
  have ht_rpow : (2 : ℝ) ^ (1 / ε) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
  have ht_log : 1 / ε ≤ Real.logb 2 t := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact ht_rpow
  obtain ⟨N₀, hN₀⟩ := stirling_lemma (f := id) tendsto_id (by omega : 2 ≤ t)
  refine ⟨t, max 2 N₀, ht3, ht_log, fun {n} hn hN => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hN
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right _ _) hN
  have hfact : n ≤ (Nat.clog t n).factorial := by
    simpa only [id_eq, nat_clog_eq_ceil_logb (by omega : 2 ≤ t) hn] using hN₀ n hnN₀
  have hmn : Nat.clog t n ≤ n := by
    rw [Nat.clog_le_iff_le_pow (by omega)]
    calc n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
      _ ≤ t ^ n := Nat.pow_le_pow_left (by omega) n
  have hm_bound : (Nat.clog t n : ℝ) ≤ ε * Real.logb 2 n + 1 := by
    have h1 := nat_clog_le_logb_add_one (by omega : 2 ≤ t) hn
    have hlogt_pos : 0 < Real.logb 2 t := lt_of_lt_of_le (by positivity) ht_log
    have hlogb_eq : Real.logb t n = Real.logb 2 n / Real.logb 2 t := by
      simp only [Real.logb]
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      field_simp
    have h2 : Real.logb 2 n / Real.logb 2 t ≤ ε * Real.logb 2 n := by
      have hlogn_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      rw [div_le_iff₀ hlogt_pos]
      have hmul : 1 ≤ ε * Real.logb 2 t := by
        have := mul_le_mul_of_nonneg_left ht_log hε.le
        rwa [mul_one_div_cancel hε.ne'] at this
      nlinarith
    linarith
  refine ⟨hmn, hm_bound, fun {k} w a ℬ hℬ => ?_⟩
  rw [spoilerWinsWithPattern_all_iff]
  have hdiff : ∀ B : ℬ, ∃ i : Fin n,
      (hℬ B.1 B.2).choose i ≠ w i := fun B => by
    by_contra hall
    push Not at hall
    exact (hℬ B.1 B.2).choose_spec.choose_spec.1 (funext hall)
  let move₁ : ∀ B : ℬ, B.1.carrier := fun B =>
    (hℬ B.1 B.2).choose_spec.choose_spec.2.symm ▸ (hdiff B).choose
  refine ⟨move₁, ?_⟩
  let 𝒜₁ : Set (PebbledStructure.{0, 0, 0} stringLang (k + 1)) :=
    obliviousExtend {stringPebbled hn w a}
  let ℬ₁ : Set (PebbledStructure.{0, 0, 0} stringLang (k + 1)) :=
    { B' | ∃ B : ℬ, B' = B.1.addPebble (move₁ B) }
  have h𝒜₁ : ∀ A' ∈ 𝒜₁, ∃ j : Fin n, A' = stringPebbled hn w (Fin.snoc a j) := by
    rintro A' hA'
    obtain ⟨A, rfl, j, rfl⟩ := mem_obliviousExtend_iff.1 hA'
    exact ⟨j, rfl⟩
  have h𝒜₁_str : ∀ A' ∈ 𝒜₁, ∃ (u : Cslib.BitString n) (c : Fin (k + 1) → Fin n),
      A' = stringPebbled hn u c := fun A' hA' =>
    let ⟨j, hj⟩ := h𝒜₁ A' hA'; ⟨w, Fin.snoc a j, hj⟩
  have hcard_perm : Fintype.card (Fin n) ≤ Fintype.card (Equiv.Perm (Fin (Nat.clog t n))) := by
    simpa [Fintype.card_perm] using hfact
  obtain ⟨emb_n⟩ := Function.Embedding.nonempty_of_card_le hcard_perm
  let toFin : 𝒜₁ ↪ Fin n :=
    ⟨fun A' => (h𝒜₁ A'.1 A'.2).choose, fun A₁ A₂ heq => by
      change (h𝒜₁ A₁.1 A₁.2).choose = (h𝒜₁ A₂.1 A₂.2).choose at heq
      ext
      rw [(h𝒜₁ A₁.1 A₁.2).choose_spec, (h𝒜₁ A₂.1 A₂.2).choose_spec, heq]⟩
  let π : 𝒜₁ ↪ Equiv.Perm (Fin (Nat.clog t n)) := toFin.trans emb_n
  refine split_by_permutations hn hmn h𝒜₁_str π ?_
  intro A' u c hA'eq fA
  obtain ⟨j, hj⟩ := h𝒜₁ A'.1 A'.2
  have hpeb_eq : c (Fin.last k) = j ∧ u = w := by
    obtain ⟨hu, hpeb⟩ := (stringPebbled_eq_iff hn).1 (hA'eq.symm.trans hj)
    exact ⟨by rw [hpeb, Fin.snoc_last], hu⟩
  let ℬsub := { B'' | (∃ B' ∈ ℬ₁, ∃ g : Fin (Nat.clog t n) → B'.carrier,
      B'' = addPebbles B' g) ∧ MatchingPair (addPebbles (stringPebbled hn u c) fA) B'' }
  have hℬsub_props : ∀ B'' ∈ ℬsub, ∃ (w' : Cslib.BitString n)
      (d : Fin (k + 1 + Nat.clog t n) → Fin n),
      B'' = stringPebbled hn w' d ∧
      d (Fin.castAdd (Nat.clog t n) (Fin.last k)) ≠ j ∧
      (j.val = 0 → False) ∧
      (1 ≤ j.val → 1 ≤ (d (Fin.castAdd (Nat.clog t n) (Fin.last k))).val) := by
    rintro B'' ⟨⟨B', ⟨B, rfl⟩, g, rfl⟩, hm⟩
    let w' := (hℬ B.1 B.2).choose
    let b := (hℬ B.1 B.2).choose_spec.choose
    have hBeq : B.1 = stringPebbled hn w' b := (hℬ B.1 B.2).choose_spec.choose_spec.2
    let i := (hdiff B).choose
    have hi : w' i ≠ w i := (hdiff B).choose_spec
    have hpebB : ∀ (X : PebbledStructure.{0, 0, 0} stringLang k) (hX : X = stringPebbled hn w' b)
        (g' : Fin (Nat.clog t n) → (X.addPebble (hX.symm ▸ i)).carrier),
        ∃ d : Fin (k + 1 + Nat.clog t n) → Fin n,
          addPebbles (X.addPebble (hX.symm ▸ i)) g' = stringPebbled hn w' d ∧
          d (Fin.castAdd (Nat.clog t n) (Fin.last k)) = i := by
      intro X hX g'
      subst hX
      refine ⟨Fin.append (Fin.snoc b i) g', rfl, ?_⟩
      simp [Fin.append, Fin.addCases]
    obtain ⟨d, hdeq, hdi⟩ := hpebB B.1 hBeq g
    have hB''eq : addPebbles (B.1.addPebble (move₁ B)) g = stringPebbled hn w' d := hdeq
    rw [hB''eq] at hm
    have hAbit : StrBit (addPebbles (stringPebbled hn u c) fA)
        ((addPebbles (stringPebbled hn u c) fA).evalAtom
          (.inl (Fin.castAdd (Nat.clog t n) (Fin.last k)))) ↔ w j = true := by
      let xA : Fin n := (addPebbles (stringPebbled hn u c) fA).evalAtom
        (.inl (Fin.castAdd (Nat.clog t n) (Fin.last k)))
      change u xA = true ↔ w j = true
      have hxA : xA = c (Fin.last k) :=
        evalAtom_addPebbles_stringPebbled_left hn u c fA (Fin.last k)
      rw [hxA, hpeb_eq.1, hpeb_eq.2]
    have hBbit : StrBit (stringPebbled hn w' d)
        ((stringPebbled hn w' d).evalAtom
          (.inl (Fin.castAdd (Nat.clog t n) (Fin.last k)))) ↔ w' i = true := by
      rw [PebbledStructure.evalAtom_inl]
      change w' (d (Fin.castAdd (Nat.clog t n) (Fin.last k))) = true ↔ w' i = true
      rw [hdi]
    have hbit_iff : w j = true ↔ w' i = true :=
      hAbit.symm.trans ((hm.strBit_iff _).trans hBbit)
    have hij : i ≠ j := by
      intro heq
      subst heq
      apply hi
      cases h1 : w i <;> cases h2 : w' i <;> simp_all
    have hmin_iff : j.val = 0 ↔ i.val = 0 := by
      let cMin : stringLang.Constants := OrdConst.min
      have heq := hm.eq_iff (.inl (Fin.castAdd (Nat.clog t n) (Fin.last k))) (.inr cMin)
      have hL : (addPebbles (stringPebbled hn u c) fA).evalAtom
            (.inl (Fin.castAdd (Nat.clog t n) (Fin.last k))) =
          (addPebbles (stringPebbled hn u c) fA).evalAtom (.inr cMin) ↔ j.val = 0 := by
        let x1 : Fin n := (addPebbles (stringPebbled hn u c) fA).evalAtom
          (.inl (Fin.castAdd (Nat.clog t n) (Fin.last k)))
        let x2 : Fin n := (addPebbles (stringPebbled hn u c) fA).evalAtom (.inr cMin)
        change x1 = x2 ↔ j.val = 0
        have hx1 : x1 = c (Fin.last k) :=
          evalAtom_addPebbles_stringPebbled_left hn u c fA (Fin.last k)
        have hx2 : x2 = ⟨0, hn⟩ := evalAtom_addPebbles_stringPebbled_min hn u c fA
        rw [hx1, hx2, hpeb_eq.1, Fin.ext_iff]
      have hR : (stringPebbled hn w' d).evalAtom
            (.inl (Fin.castAdd (Nat.clog t n) (Fin.last k))) =
          (stringPebbled hn w' d).evalAtom (.inr cMin) ↔ i.val = 0 := by
        rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inr]
        change d (Fin.castAdd (Nat.clog t n) (Fin.last k)) = ⟨0, hn⟩ ↔ i.val = 0
        rw [hdi, Fin.ext_iff]
      exact hL.symm.trans (heq.trans hR)
    refine ⟨w', d, hB''eq, by rwa [hdi], fun hj0 => ?_, fun hj1 => ?_⟩
    · exact hij (Fin.ext (by omega))
    · rw [hdi]; omega
  by_cases hj0 : j.val = 0
  · have hnil : SpoilerWinsWithPattern stringLang []
        {addPebbles (stringPebbled hn u c) fA} ℬsub := by
      rw [spoilerWinsWithPattern_nil_iff]
      intro _ _ B'' hB'' _
      obtain ⟨_, _, _, _, hbot, _⟩ := hℬsub_props B'' hB''
      exact hbot hj0
    exact hnil.of_sublist (List.nil_sublist _)
  · have hj1 : 1 ≤ j.val := by omega
    have hqle : qStar j.val + 2 ≤ Nat.log 2 n + 4 := by
      have h1 : qStar j.val ≤ Nat.log 2 j.val + 2 := by
        have := (qStar_le_minQR_add_one hj1).1
        rw [minQR_eq hj1] at this
        exact (min_le_left _ _).trans (by omega)
      have h2 : Nat.log 2 j.val ≤ Nat.log 2 n := Nat.log_mono_right j.isLt.le
      omega
    refine (spoilerWinsWithPattern_of_forgetBit ?_).of_sublist
      (altEndingAll_sublist_of_le hqle)
    refine alternation_interval_one_vs_all hj1 (.inr .min)
      (.inl (Fin.castAdd (Nat.clog t n) (Fin.last k))) _ _ ?_ ?_
    · rintro _ ⟨_, rfl, rfl⟩
      have heq_sp : addPebbles (stringPebbled hn u c) fA =
          stringPebbled hn u (Fin.append c fA) := rfl
      rw [heq_sp]
      have hlen := hasIntervalLen_forgetBit_prefix hn u (Fin.append c fA)
        (Fin.castAdd (Nat.clog t n) (Fin.last k))
      have hval : (Fin.append c fA (Fin.castAdd (Nat.clog t n) (Fin.last k))).val = j.val := by
        simp [Fin.append, Fin.addCases, hpeb_eq.1]
      rwa [hval] at hlen
    · rintro _ ⟨B'', hB'', rfl⟩
      obtain ⟨w', d, rfl, hne_j, _, hd1⟩ := hℬsub_props B'' hB''
      exact ⟨(d (Fin.castAdd (Nat.clog t n) (Fin.last k))).val, hd1 hj1,
        fun heq => hne_j (Fin.ext heq),
        hasIntervalLen_forgetBit_prefix hn w' d (Fin.castAdd (Nat.clog t n) (Fin.last k))⟩

/-- **Theorem `thm:one-vs-all-n` (One vs. All)**: for every `ε > 0`, there is a constant `C`
depending only on `ε` such that for all `n ≥ 1` and every `n`-bit string `w`, there is a prenex
sentence `φ` separating `{w}` from `{0, 1}^n \ {w}` with at most `(1 + ε) log₂ n + C` quantifiers,
whose prefix starts with `∀`, followed by `m ≤ ε log₂ n + 1` existential quantifiers, followed by
a strictly alternating prefix of length at most `log₂ n + C`. -/
theorem one_vs_all_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {n : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n),
      ∃ (m r : ℕ) (φ : stringLang.Sentence),
        HasPrefix (.all :: (List.replicate m .ex ++ altEndingAll r)) φ ∧
        IsAlternating (altEndingAll r) ∧
        Separates φ {stringBoard hn w} (stringBoardSet hn { w' | w' ≠ w }) ∧
        (m : ℝ) ≤ ε * Real.logb 2 n + 1 ∧
        (r : ℝ) ≤ Real.logb 2 n + C ∧
        (quantifierCount φ : ℝ) ≤ (1 + ε) * Real.logb 2 n + C := by
  obtain ⟨t, N, _, _, hlarge⟩ := one_vs_all_pebbled_large hε
  refine ⟨max 6 (2 * (N : ℝ) + 1), fun {n} hn w => ?_⟩
  have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  by_cases hN : N ≤ n
  · obtain ⟨_, hm_le, hwin_fn⟩ := hlarge hn hN
    have hwin := hwin_fn w Fin.elim0 (stringBoardSet hn { w' | w' ≠ w })
      (by rintro _ ⟨w', hw', rfl⟩; exact ⟨w', Fin.elim0, hw', rfl⟩)
    obtain ⟨φ, hpre, hsep⟩ :=
      (spoilerWinsWithPattern_iff_exists_hasPrefix (L := stringLang)).1 hwin
    have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    refine ⟨Nat.clog t n, Nat.log 2 n + 4, φ, hpre, altEndingAll_isAlternating _, hsep, hm_le,
      ?_, ?_⟩
    · have hmax : (6 : ℝ) ≤ max 6 (2 * (N : ℝ) + 1) := le_max_left _ _
      push_cast; linarith
    · rw [hpre.quantifierCount_eq]
      simp only [List.length_cons, List.length_append, List.length_replicate, altEndingAll_length]
      have hmax : (6 : ℝ) ≤ max 6 (2 * (N : ℝ) + 1) := le_max_left _ _
      push_cast; linarith
  · -- Small `n < N`: embed `List.replicate n .ex` into `.all :: altEndingAll (2 * n)`.
    have htriv : SpoilerWinsWithPattern stringLang (List.replicate n .ex)
        {stringBoard hn w} (stringBoardSet hn { w' | w' ≠ w }) := by
      have heq : ({stringBoard hn w} : Set _) = stringBoardSet hn {w} :=
        (stringBoardSet_singleton hn w).symm
      rw [heq]
      exact string_trivial_upper hn {w} { w' | w' ≠ w }
        (Set.disjoint_left.2 fun _ hw hne => hne hw)
    have hwin : SpoilerWinsWithPattern stringLang (.all :: (List.replicate 0 .ex ++
        altEndingAll (2 * n))) {stringBoard hn w} (stringBoardSet hn { w' | w' ≠ w }) := by
      simp only [List.replicate_zero, List.nil_append]
      exact htriv.of_sublist ((replicate_ex_sublist_altEndingAll n).cons Quantifier.all)
    obtain ⟨φ, hpre, hsep⟩ :=
      (spoilerWinsWithPattern_iff_exists_hasPrefix (L := stringLang)).1 hwin
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n ≤ N)
    have hmax : 2 * (N : ℝ) + 1 ≤ max 6 (2 * (N : ℝ) + 1) := le_max_right _ _
    refine ⟨0, 2 * n, φ, hpre, altEndingAll_isAlternating _, hsep, ?_, ?_, ?_⟩
    · simp only [Nat.cast_zero]; nlinarith
    · push_cast; linarith
    · rw [hpre.quantifierCount_eq]
      simp only [List.length_cons, List.length_append, List.length_replicate, altEndingAll_length]
      push_cast; nlinarith

/-! ### Theorem `thm:3+epsilon-upper` (Polynomially Many vs. All) -/

/-- General polynomial-sparsity upper bound (used for both Theorem `thm:3+epsilon-upper` and
Theorem B): for any polynomial bound `c * n^k` (`c ≥ 1`) and `ε > 0`, there is `C` depending only
on `c, k, ε` such that every `A ⊆ {0, 1}^n` with `|A| ≤ c * n^k` is separated from its complement
by a sentence with at most `(1 + ε) log₂ n + C` quantifiers. -/
theorem poly_many_vs_all_general {c k : ℕ} (hc : 1 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {n : ℕ} (hn : 1 ≤ n) (S : Set (Cslib.BitString n)),
      S.ncard ≤ c * n ^ k →
      ∃ φ : stringLang.Sentence,
        Separates φ (stringBoardSet hn S) (stringBoardSet hn Sᶜ) ∧
        (quantifierCount φ : ℝ) ≤ (1 + ε) * Real.logb 2 n + C := by
  obtain ⟨t₁, N₁, _, _, hlarge₁⟩ := one_vs_all_pebbled_large (ε := ε / 2) (by linarith)
  let t : ℕ := max 4 ⌈(2 : ℝ) ^ ((2 * (k : ℝ) + 1) / ε)⌉₊
  have ht4 : 4 ≤ t := le_max_left _ _
  have ht_rpow : (2 : ℝ) ^ ((2 * (k : ℝ) + 1) / ε) ≤ (t : ℝ) := by
    have hmax : ⌈(2 : ℝ) ^ ((2 * (k : ℝ) + 1) / ε)⌉₊ ≤ t := le_max_right 4 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hmax)
  have ht_log : (2 * (k : ℝ) + 1) / ε ≤ Real.logb 2 t := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact ht_rpow
  have ht_log_pos : 0 < Real.logb 2 t := lt_of_lt_of_le (by positivity) ht_log
  let M : ℕ := 3 * t
  let N₀ : ℕ := max (max N₁ M) 2
  let C : ℝ := max (N₀ : ℝ) ((M : ℝ) + Real.logb 2 c / Real.logb 2 t + 7)
  refine ⟨C, fun {n} hn S hScard => ?_⟩
  have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  by_cases hN : N₀ ≤ n
  · have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hnM : M ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hN
    obtain ⟨_, hm₁_le, hwin₁⟩ := hlarge₁ hn hnN₁
    let m : ℕ := max M (Nat.clog t S.ncard)
    have hS_le_2n : S.ncard ≤ 2 ^ n := by
      calc S.ncard ≤ (Set.univ : Set (Cslib.BitString n)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
        _ = 2 ^ n := ncard_univ_bitString n
    have hmn : m ≤ n := by
      refine max_le hnM ?_
      rw [Nat.clog_le_iff_le_pow (by omega)]
      calc S.ncard ≤ 2 ^ n := hS_le_2n
        _ ≤ t ^ n := Nat.pow_le_pow_left (by omega) n
    have hfact : S.ncard ≤ m.factorial := by
      have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have htm : (t : ℝ) ≤ (m : ℝ) / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]
        have hmM' : (3 * t : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left M _)
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        nlinarith
      have hreal : (S.ncard : ℝ) ≤ (m.factorial : ℝ) := by
        calc (S.ncard : ℝ) ≤ (t : ℝ) ^ (Nat.clog t S.ncard) := by
              exact_mod_cast Nat.le_pow_clog (by omega) S.ncard
          _ ≤ (t : ℝ) ^ m := by
              exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t)) (le_max_right _ _)
          _ ≤ ((m : ℝ) / Real.exp 1) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg t) htm m
          _ ≤ (m.factorial : ℝ) := div_exp_pow_le_factorial m
      exact_mod_cast hreal
    let 𝒜 := stringBoardSet hn S
    let ℬ := stringBoardSet hn Sᶜ
    have hfin𝒜 : 𝒜.Finite := (Set.toFinite S).image (stringBoard hn)
    have h𝒜_card : 𝒜.ncard ≤ m.factorial := by
      calc 𝒜.ncard ≤ S.ncard := Set.ncard_image_le (Set.toFinite S)
        _ ≤ m.factorial := hfact
    let _ : Fintype 𝒜 := hfin𝒜.fintype
    have hcard_emb : Fintype.card 𝒜 ≤ Fintype.card (Equiv.Perm (Fin m)) := by
      rw [Fintype.card_perm, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact h𝒜_card
    obtain ⟨π⟩ := Function.Embedding.nonempty_of_card_le hcard_emb
    let P₁ : List Quantifier :=
      .all :: (List.replicate (Nat.clog t₁ n) .ex ++ altEndingAll (Nat.log 2 n + 4))
    have hwin : SpoilerWinsWithPattern stringLang (List.replicate m .ex ++ P₁) 𝒜 ℬ := by
      refine split_by_permutations hn hmn
        (by rintro _ ⟨w, _, rfl⟩; exact ⟨w, Fin.elim0, rfl⟩) π ?_
      intro A w a hAeq fA
      have hpeb_eq : addPebbles (stringPebbled hn w a) fA =
          stringPebbled hn w (Fin.append a fA) := rfl
      rw [hpeb_eq]
      have hwS : w ∈ S := by
        obtain ⟨u, huS, huEq⟩ := A.2
        have ha0 : a = Fin.elim0 := funext fun i => i.elim0
        subst ha0
        have : u = w := stringBoard_injective hn (huEq.trans hAeq)
        rwa [← this]
      refine hwin₁ w (Fin.append a fA) _ ?_
      rintro _ ⟨⟨_, ⟨w', hw'c, rfl⟩, g, rfl⟩, _⟩
      exact ⟨w', Fin.append Fin.elim0 g, fun heq => hw'c (heq ▸ hwS), rfl⟩
    obtain ⟨φ, hpre, hsep⟩ :=
      (spoilerWinsWithPattern_iff_exists_hasPrefix (L := stringLang)).1 hwin
    refine ⟨φ, hsep, ?_⟩
    rw [hpre.quantifierCount_eq]
    simp only [P₁, List.length_append, List.length_replicate, List.length_cons, altEndingAll_length]
    have hlog_nat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hm_real : (m : ℝ) ≤ (M : ℝ) + (ε / 2) * Real.logb 2 n +
        Real.logb 2 c / Real.logb 2 t + 1 := by
      have hclog_le : (Nat.clog t S.ncard : ℝ) ≤ (Nat.clog t (c * n ^ k) : ℝ) := by
        exact_mod_cast Nat.clog_mono_right t hScard
      have hcnk_pos : 1 ≤ c * n ^ k := Nat.mul_pos hc (Nat.pos_of_ne_zero (by positivity))
      have hclog_log := nat_clog_le_logb_add_one (by omega : 2 ≤ t) hcnk_pos
      have hlog_split : Real.logb t (c * n ^ k : ℕ) =
          (Real.logb 2 c + (k : ℝ) * Real.logb 2 n) / Real.logb 2 t := by
        push_cast
        have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        have hlogt : Real.log t ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < t)))
        simp only [Real.logb]
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        field_simp
      have hk_eps : (k : ℝ) * Real.logb 2 n / Real.logb 2 t ≤ (ε / 2) * Real.logb 2 n := by
        rw [div_le_iff₀ ht_log_pos]
        have h1 : (k : ℝ) ≤ (ε / 2) * Real.logb 2 t := by
          have hmul := mul_le_mul_of_nonneg_left ht_log (by linarith : 0 ≤ ε / 2)
          have hdiv : ε / 2 * ((2 * (k : ℝ) + 1) / ε) = (k : ℝ) + 1 / 2 := by
            field_simp
          linarith
        nlinarith
      have hmax_le : (m : ℝ) ≤ (M : ℝ) + (Nat.clog t S.ncard : ℝ) := by
        exact_mod_cast (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _) :
          max M (Nat.clog t S.ncard) ≤ M + Nat.clog t S.ncard)
      have hlog_div : (Real.logb 2 c + (k : ℝ) * Real.logb 2 n) / Real.logb 2 t =
          Real.logb 2 c / Real.logb 2 t + (k : ℝ) * Real.logb 2 n / Real.logb 2 t :=
        add_div _ _ _
      linarith
    have hC_ge : (M : ℝ) + Real.logb 2 c / Real.logb 2 t + 7 ≤ C := le_max_right _ _
    push_cast
    linarith
  · -- Small `n < N₀`: use the trivial `≤ n` upper bound.
    have htriv := string_trivial_upper hn S Sᶜ disjoint_compl_right
    obtain ⟨φ, hpre, hsep⟩ :=
      (spoilerWinsWithPattern_iff_exists_hasPrefix (L := stringLang)).1 htriv
    refine ⟨φ, hsep, ?_⟩
    rw [hpre.quantifierCount_eq, List.length_replicate]
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : n ≤ N₀)
    have hC_ge : (N₀ : ℝ) ≤ C := le_max_left _ _
    nlinarith

/-- **Theorem `thm:3+epsilon-upper` (Polynomially Many vs. All)**: let `f : ℕ → ℕ` satisfy
`f(n) → ∞` and `f(n) = O(n^k)` (`∃ c, ∀ n ≥ 1, f n ≤ c * n^k`). Then for every `ε > 0`, there is
a constant `C` (independent of `n`) such that for all `n ≥ 1` and any set `S` of `f(n)` `n`-bit
strings, there is a separating sentence for `(S, Sᶜ)` with at most `(1 + ε) log₂ n + C`
quantifiers. -/
theorem poly_many_vs_all_upper {f : ℕ → ℕ} {k : ℕ}
    (_hf_top : Tendsto f atTop atTop) (hf_poly : ∃ c : ℕ, ∀ n ≥ 1, f n ≤ c * n ^ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {n : ℕ} (hn : 1 ≤ n) (S : Set (Cslib.BitString n)),
      S.ncard = f n →
      ∃ φ : stringLang.Sentence,
        Separates φ (stringBoardSet hn S) (stringBoardSet hn Sᶜ) ∧
        (quantifierCount φ : ℝ) ≤ (1 + ε) * Real.logb 2 n + C := by
  obtain ⟨c, hc⟩ := hf_poly
  obtain ⟨C, hC⟩ := poly_many_vs_all_general (c := max 1 c) (k := k) (le_max_left _ _) hε
  refine ⟨C, fun {n} hn S hcard => hC hn S ?_⟩
  rw [hcard]
  exact (hc n hn).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

/-! ### Claim `claim:realr` and Theorem `thm:all-vs-all upper bound` -/

/-- **Claim `claim:realr`** (Appendix B): for every real `r > 2`, there is `N_r` such that for all
`n ≥ N_r`, `m := ⌈n / log_r(n)⌉` satisfies `m ≤ n` and `2^n ≤ m!`. -/
theorem claim_realr {r : ℝ} (hr : 2 < r) :
    ∃ N : ℕ, ∀ n ≥ N,
      let m := ⌈(n : ℝ) / Real.logb r n⌉₊
      m ≤ n ∧ 2 ^ n ≤ m.factorial := by
  have hr1 : 1 < r := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < Real.log r := Real.log_lt_log (by norm_num) hr
  let α : ℝ := Real.log 2 / Real.log r
  have hα_pos : 0 < α := div_pos hlog2_pos hlogr_pos
  have hα_lt : α < 1 := (div_lt_one hlogr_pos).2 hlog2_lt
  have h1α : 0 < 1 - α := sub_pos.2 hα_lt
  have hlo := (isLittleO_log_rpow_atTop h1α).bound (show 0 < Real.log r / Real.exp 1 by positivity)
  have hlo_nat : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤ (Real.log r / Real.exp 1) * ‖(n : ℝ) ^ (1 - α)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  have hr2_nat : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < Real.logb r n := by
    have htend : Tendsto (fun n : ℕ => Real.logb r n) atTop atTop := by
      have : (fun n : ℕ => Real.logb r n) = fun n : ℕ => Real.log (n : ℝ) / Real.log r := by
        funext n; rfl
      rw [this]
      exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlogr_pos
    exact htend.eventually (eventually_gt_atTop 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlo_nat.and hr2_nat).and (eventually_ge_atTop 4))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hlog_bound, hlogr_gt2⟩, hn4⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlogb_pos : 0 < Real.logb r n := by linarith
  let m := ⌈(n : ℝ) / Real.logb r n⌉₊
  have hm_ge : (n : ℝ) / Real.logb r n ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (div_pos hn_pos hlogb_pos) hm_ge
  constructor
  · have hlt : (n : ℝ) / Real.logb r n ≤ (n : ℝ) := by
      rw [div_le_iff₀ hlogb_pos]; nlinarith
    exact Nat.ceil_le.2 hlt
  · have hbound : Real.log (n : ℝ) ≤ (Real.log r / Real.exp 1) * (n : ℝ) ^ (1 - α) := by
      have h1 : ‖Real.log (n : ℝ)‖ = Real.log (n : ℝ) := Real.norm_of_nonneg hlogn_pos.le
      have h2 : ‖(n : ℝ) ^ (1 - α)‖ = (n : ℝ) ^ (1 - α) := Real.norm_of_nonneg (by positivity)
      rwa [h1, h2] at hlog_bound
    have hrpow_le : (n : ℝ) ^ α ≤ (m : ℝ) / Real.exp 1 := by
      have hdiv_eq : (n : ℝ) / Real.logb r n = (n : ℝ) * Real.log r / Real.log (n : ℝ) := by
        simp only [Real.logb, div_div_eq_mul_div]
      have h1 : (n : ℝ) ^ α ≤ ((n : ℝ) / Real.logb r n) / Real.exp 1 := by
        rw [hdiv_eq, div_div, le_div_iff₀ (mul_pos hlogn_pos (Real.exp_pos 1))]
        have hmul : (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; simp
        have hstep := mul_le_mul_of_nonneg_left hbound
          (by positivity : 0 ≤ (n : ℝ) ^ α * Real.exp 1)
        calc (n : ℝ) ^ α * (Real.log (n : ℝ) * Real.exp 1)
            = (n : ℝ) ^ α * Real.exp 1 * Real.log (n : ℝ) := by ring
          _ ≤ (n : ℝ) ^ α * Real.exp 1 * ((Real.log r / Real.exp 1) * (n : ℝ) ^ (1 - α)) := hstep
          _ = (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) * Real.log r := by
              have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
              field_simp
          _ = (n : ℝ) * Real.log r := by rw [hmul]
      exact h1.trans (div_le_div_of_nonneg_right hm_ge (Real.exp_pos 1).le)
    have hlog_ge : Real.log 2 * Real.logb r n ≤ Real.log ((m : ℝ) / Real.exp 1) := by
      have h1 := Real.log_le_log (by positivity) hrpow_le
      rw [Real.log_rpow hn_pos] at h1
      have hEq : α * Real.log (n : ℝ) = Real.log 2 * Real.logb r n := by
        simp only [α, Real.logb]; ring
      rwa [hEq] at h1
    have hprod : (n : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) := by
      calc (n : ℝ) * Real.log 2
          = ((n : ℝ) / Real.logb r n) * (Real.log 2 * Real.logb r n) := by
              have hne : Real.logb r n ≠ 0 := hlogb_pos.ne'
              field_simp
        _ ≤ (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) :=
            mul_le_mul hm_ge hlog_ge (by positivity) hm_pos.le
    have hexp_le : (2 : ℝ) ^ n ≤ ((m : ℝ) / Real.exp 1) ^ m := by
      have h1 := Real.exp_le_exp.2 hprod
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num),
        Real.exp_nat_mul, Real.exp_log (div_pos hm_pos (Real.exp_pos 1))] at h1
      exact h1
    exact_mod_cast hexp_le.trans (div_exp_pow_le_factorial m)

/-- **Theorem `thm:all-vs-all upper bound` (Arbitrary vs. Arbitrary — Upper Bound)**: for every
`ε > 0`, there is a constant `C` depending only on `ε` such that for all `n ≥ 2` and any two
disjoint sets `S, T ⊆ {0, 1}^n`, there is a separating sentence with at most
`(1 + ε) * n / log₂ n + C` quantifiers (and for `n = 1`, at most `1` quantifier). -/
theorem all_vs_all_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {n : ℕ} (hn : 1 ≤ n) (S T : Set (Cslib.BitString n)),
      Disjoint S T →
      ∃ φ : stringLang.Sentence,
        Separates φ (stringBoardSet hn S) (stringBoardSet hn T) ∧
        (quantifierCount φ : ℝ) ≤ (1 + ε) * ((n : ℝ) / Real.logb 2 n) + C := by
  let r : ℝ := (2 : ℝ) ^ (1 + ε / 4)
  have hr : 2 < r := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) < 1 + ε / 4)
  have hlog2r : Real.logb 2 r = 1 + ε / 4 := by
    simp only [r, Real.logb, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  obtain ⟨N_r, hN_r⟩ := claim_realr hr
  obtain ⟨t₁, N₁, _, _, hlarge₁⟩ := one_vs_all_pebbled_large (ε := ε / 2) (by linarith)
  -- Show `(1 + ε/2) log₂ n + 7 ≤ (3ε/4) n / log₂ n` eventually via `log n = o(n^(1/2))`.
  have hlo_half := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < Real.log 2 * Real.sqrt (ε / (4 * (1 + ε))) by positivity)
  have hlo_nat : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤
        (Real.log 2 * Real.sqrt (ε / (4 * (1 + ε)))) * ‖(n : ℝ) ^ ((1 : ℝ) / 2)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo_half
  have hlog_gt : ∀ᶠ n : ℕ in atTop, (14 : ℝ) / ε < Real.logb 2 n := by
    have htend : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop := by
      have : (fun n : ℕ => Real.logb 2 n) = fun n : ℕ => Real.log (n : ℝ) / Real.log 2 := by
        funext n; rfl
      rw [this]
      exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num))
    exact htend.eventually (eventually_gt_atTop (14 / ε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((hlo_nat.and hlog_gt).and (eventually_ge_atTop 4))
  let N₀ : ℕ := max (max N_r N₁) N₂
  refine ⟨max 7 (N₀ : ℝ), fun {n} hn S T hdisj => ?_⟩
  by_cases hN : N₀ ≤ n
  · have hn_r : N_r ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hN
    obtain ⟨hm_le_n, h2n_le_fact⟩ := hN_r n hn_r
    obtain ⟨_, hm₁_le, hwin₁⟩ := hlarge₁ hn hn₁
    obtain ⟨⟨hlog_bd, hlog_gt14⟩, hn4⟩ := hN₂ n hn₂
    let m : ℕ := ⌈(n : ℝ) / Real.logb r n⌉₊
    let 𝒜 := stringBoardSet hn S
    let ℬ := stringBoardSet hn T
    have hfin𝒜 : 𝒜.Finite := (Set.toFinite S).image (stringBoard hn)
    have h𝒜_card : 𝒜.ncard ≤ m.factorial := by
      calc 𝒜.ncard ≤ S.ncard := Set.ncard_image_le (Set.toFinite S)
        _ ≤ (Set.univ : Set (Cslib.BitString n)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
        _ = 2 ^ n := ncard_univ_bitString n
        _ ≤ m.factorial := h2n_le_fact
    let _ : Fintype 𝒜 := hfin𝒜.fintype
    have hcard_emb : Fintype.card 𝒜 ≤ Fintype.card (Equiv.Perm (Fin m)) := by
      rw [Fintype.card_perm, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact h𝒜_card
    obtain ⟨π⟩ := Function.Embedding.nonempty_of_card_le hcard_emb
    let P₁ : List Quantifier :=
      .all :: (List.replicate (Nat.clog t₁ n) .ex ++ altEndingAll (Nat.log 2 n + 4))
    have hwin : SpoilerWinsWithPattern stringLang (List.replicate m .ex ++ P₁) 𝒜 ℬ := by
      refine split_by_permutations hn hm_le_n
        (by rintro _ ⟨w, _, rfl⟩; exact ⟨w, Fin.elim0, rfl⟩) π ?_
      intro A w a hAeq fA
      have hpeb_eq : addPebbles (stringPebbled hn w a) fA =
          stringPebbled hn w (Fin.append a fA) := rfl
      rw [hpeb_eq]
      have hwS : w ∈ S := by
        obtain ⟨u, huS, huEq⟩ := A.2
        have ha0 : a = Fin.elim0 := funext fun i => i.elim0
        subst ha0
        have : u = w := stringBoard_injective hn (huEq.trans hAeq)
        rwa [← this]
      refine hwin₁ w (Fin.append a fA) _ ?_
      rintro _ ⟨⟨_, ⟨w', hw'T, rfl⟩, g, rfl⟩, _⟩
      exact ⟨w', Fin.append Fin.elim0 g, fun heq =>
        Set.disjoint_left.1 hdisj hwS (heq ▸ hw'T), rfl⟩
    obtain ⟨φ, hpre, hsep⟩ :=
      (spoilerWinsWithPattern_iff_exists_hasPrefix (L := stringLang)).1 hwin
    refine ⟨φ, hsep, ?_⟩
    rw [hpre.quantifierCount_eq]
    simp only [P₁, List.length_append, List.length_replicate, List.length_cons, altEndingAll_length]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb2_pos : 0 < Real.logb 2 n := div_pos hlogn_pos hlog2_pos
    have hlog_nat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlogr_eq : Real.logb r n = Real.logb 2 n / (1 + ε / 4) := by
      rw [← hlog2r]
      simp only [Real.logb]
      have hlogr_ne : Real.log r ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
      field_simp
    have hm_real : (m : ℝ) ≤ (1 + ε / 4) * ((n : ℝ) / Real.logb 2 n) + 1 := by
      have hlogr_pos : 0 < Real.logb r n := by rw [hlogr_eq]; positivity
      have hceil : (m : ℝ) < (n : ℝ) / Real.logb r n + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hlogr_pos.le)
      rw [hlogr_eq] at hceil
      have heq : (n : ℝ) / (Real.logb 2 n / (1 + ε / 4)) =
          (1 + ε / 4) * ((n : ℝ) / Real.logb 2 n) := by field_simp
      linarith
    have hsq : (Real.logb 2 n) ^ 2 ≤ (ε / (4 * (1 + ε))) * (n : ℝ) := by
      have h1 : ‖Real.log (n : ℝ)‖ = Real.log (n : ℝ) := Real.norm_of_nonneg hlogn_pos.le
      have h2 : ‖(n : ℝ) ^ ((1 : ℝ) / 2)‖ = (n : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.norm_of_nonneg (by positivity)
      rw [h1, h2] at hlog_bd
      have hdiv : Real.logb 2 n ≤ Real.sqrt (ε / (4 * (1 + ε))) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        simp only [Real.logb]
        rw [div_le_iff₀ hlog2_pos]
        linarith
      have hsq' := pow_le_pow_left₀ hlogb2_pos.le hdiv 2
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((n : ℝ) ^ _),
        ← Real.rpow_mul (by positivity)] at hsq'
      norm_num at hsq'
      exact hsq'
    have htail : (1 + ε / 2) * Real.logb 2 n ≤ (3 * ε / 4) * ((n : ℝ) / Real.logb 2 n) := by
      rw [show (3 * ε / 4) * ((n : ℝ) / Real.logb 2 n) =
        ((3 * ε / 4) * (n : ℝ)) / Real.logb 2 n by ring, le_div_iff₀ hlogb2_pos]
      have hcoef : (1 + ε / 2) * (ε / (4 * (1 + ε))) ≤ 3 * ε / 4 := by
        have h1 : 1 + ε / 2 ≤ 3 * (1 + ε) := by linarith
        have hpos : 0 < 4 * (1 + ε) := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
      calc (1 + ε / 2) * Real.logb 2 n * Real.logb 2 n
          = (1 + ε / 2) * (Real.logb 2 n) ^ 2 := by ring
        _ ≤ (1 + ε / 2) * ((ε / (4 * (1 + ε))) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = ((1 + ε / 2) * (ε / (4 * (1 + ε)))) * (n : ℝ) := by ring
        _ ≤ (3 * ε / 4) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hC7 : (7 : ℝ) ≤ max 7 (N₀ : ℝ) := le_max_left _ _
    push_cast
    linarith
  · -- Small `n < N₀`: use the trivial `≤ n` upper bound (`n / log₂ n ≥ 0` even at `n = 1`!).
    have htriv := string_trivial_upper hn S T hdisj
    obtain ⟨φ, hpre, hsep⟩ :=
      (spoilerWinsWithPattern_iff_exists_hasPrefix (L := stringLang)).1 htriv
    refine ⟨φ, hsep, ?_⟩
    rw [hpre.quantifierCount_eq, List.length_replicate]
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : n ≤ N₀)
    have hC_ge : (N₀ : ℝ) ≤ max 7 (N₀ : ℝ) := le_max_right _ _
    have hnonneg : 0 ≤ (1 + ε) * ((n : ℝ) / Real.logb 2 n) := by
      have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      positivity
    linarith

end Papers.arxiv_2407_00688
