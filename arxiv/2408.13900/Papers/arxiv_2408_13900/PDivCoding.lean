module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Gitin, "Undecidability of expansions of
   Laurent series fields by cyclic discrete subgroups", arXiv:2408.13900 (v1),
   https://arxiv.org/abs/2408.13900v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13900.Defs
public import PaperLib.ModelTheory.Decidability.PDivisibility
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Coding of `p`-Divisibility via Artin–Schreier Equations in `LaurentSeries`

This module formalizes the Artin–Schreier coding of `Nat.PDvd p n m` (`n |_p m`) inside
`LaurentSeries F` and subrings thereof for Leo Gitin, *Undecidability of expansions of Laurent
series fields by cyclic discrete subgroups* (`arXiv:2408.13900v1`), proved under standard Lean
axioms.

## Source correspondence

- Lemma 2 (`lem:p_div_coding`, `main.tex`, lines 119–142):
  `pDvd_iff_exists_artinSchreier_of_not_dvd`.
- Remark 3 (`rem:power_of_alpha`, `main.tex`, lines 144–150):
  `pDvd_mul_pow_iff`, `pDvd_coding_of_eq_pow_prime_pow`, and
  `pDvd_iff_exists_artinSchreier_of_eq_pow_prime_pow`.
- Lemma 6 (`lem:v-hat_t_of_powers`, `main.tex`, lines 183–202):
  `pOmitVal_pow_of_not_mem_range_frobenius` and `pOmitVal_pow_of_pos_order`.
- Lemma 7 (`lem:p_div_coding2`, `main.tex`, lines 204–245):
  `pOmitVal_inv_ne_top_of_not_mem_range_frobenius`, `order_add_pOmitVal_inv_pos`, and
  `pDvd_iff_exists_artinSchreier_of_dvd`.
- Proposition 8 (`cor:p_div_coding_final`, `main.tex`, lines 251–266):
  `exists_eq_pow_prime_pow_not_mem_range_frobenius` and `exists_pDvd_coding_param`.
- Remark 10 (`rem:generalise`, `main.tex`, lines 278–280) denominator-cleared coding:
  `exists_cleared_artinSchreier_of_pDvd` and `exists_pDvd_coding_param_subring_cleared`.
-/

public section

namespace Papers.arxiv_2408_13900

open scoped Papers.arxiv_2408_13900

/-! ### 1. Private Arithmetic and Order Helpers -/

private lemma ne_zero_of_pos_order {R : Type*} [Zero R] {x : LaurentSeries R} (hx : 0 < x.order) :
    x ≠ 0 := by rintro rfl; simp at hx

private lemma order_inv_of_ne_zero {F : Type*} [Field F] {x : LaurentSeries F} (hx : x ≠ 0) :
    x⁻¹.order = -x.order := by
  have hmul : (x * x⁻¹).order = x.order + x⁻¹.order := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at hmul
  linarith

private lemma order_zpow_of_ne_zero {F : Type*} [Field F] {x : LaurentSeries F} (hx : x ≠ 0)
    (z : ℤ) :
    (x ^ z).order = z * x.order := by
  cases z with
  | ofNat n => simp [HahnSeries.order_pow]
  | negSucc n =>
    rw [zpow_negSucc, order_inv_of_ne_zero (pow_ne_zero (n + 1) hx), HahnSeries.order_pow,
      nsmul_eq_mul, Int.negSucc_eq]
    push_cast; ring

private lemma orderTop_zpow_of_ne_zero {F : Type*} [Field F] {x : LaurentSeries F} (hx : x ≠ 0)
    (z : ℤ) :
    (x ^ z).orderTop = ((z * x.order : ℤ) : WithTop ℤ) := by
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (zpow_ne_zero z hx), order_zpow_of_ne_zero hx z]

private lemma orderTop_sub_neg_nat_mul_of_lt {F : Type*} [Field F] {α : LaurentSeries F}
    (hα_pos : 0 < α.order) {a b N : ℕ} (hba : b < a) (hN : 0 < N) :
    (α ^ (-(a * N : ℤ)) - α ^ (-(b * N : ℤ))).orderTop =
      ((-((a * N : ℕ) : ℤ) * α.order : ℤ) : WithTop ℤ) := by
  have hα_ne : α ≠ 0 := ne_zero_of_pos_order hα_pos
  have hmul : (b : ℤ) * (N : ℤ) < (a : ℤ) * (N : ℤ) := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_right hba hN
  have hlt : (α ^ (-(a * N : ℤ))).orderTop < (α ^ (-(b * N : ℤ))).orderTop := by
    rw [orderTop_zpow_of_ne_zero hα_ne, orderTop_zpow_of_ne_zero hα_ne, WithTop.coe_lt_coe]
    nlinarith
  rw [HahnSeries.orderTop_sub hlt, orderTop_zpow_of_ne_zero hα_ne]
  push_cast; rfl

private lemma order_neg_of_artinSchreier_order_neg {p : ℕ} {F : Type*} [Field F] [Fact p.Prime]
    {d : LaurentSeries F} (hne : d ^ p - d ≠ 0) (hord : (d ^ p - d).order < 0) :
    d.order < 0 := by
  have hp : p.Prime := Fact.out
  by_contra hle
  push Not at hle
  rcases eq_or_ne d 0 with rfl | hd0
  · exact hne (by simp [hp.ne_zero])
  · have hd_top : (0 : WithTop ℤ) ≤ d.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hd0]
      exact WithTop.coe_le_coe.mpr hle
    have hdp_top : (0 : WithTop ℤ) ≤ (d ^ p).orderTop :=
      le_trans (by simpa [nsmul_zero] using nsmul_le_nsmul_right hd_top p)
        HahnSeries.orderTop_nsmul_le_orderTop_pow
    have hsub_top : (0 : WithTop ℤ) ≤ (d ^ p - d).orderTop :=
      le_trans (le_min hdp_top hd_top) HahnSeries.min_orderTop_le_orderTop_sub
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at hsub_top
    have hsub_ord : (0 : ℤ) ≤ (d ^ p - d).order := WithTop.coe_le_coe.mp (by simpa using hsub_top)
    linarith

private lemma exists_ordCompl_pDvd {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    ∃ m₀ k : ℕ, 0 < m₀ ∧ ¬ p ∣ m₀ ∧ m = m₀ * p ^ k ∧ Nat.PDvd p m₀ m := by
  obtain ⟨k, m₀, hm₀_ndvd, hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_eq; omega
  exact ⟨m₀, k, hm₀_pos, hm₀_ndvd, by linarith, Nat.pDvd_iff.mpr ⟨k, by linarith⟩⟩

private lemma pDvd_of_eq_mul_pow_le {p m n k_m k_n c : ℕ} (hp : p.Prime) (hc : 0 < c)
    (hm : m = c * p ^ k_m) (hn : n = c * p ^ k_n) (hle : n ≤ m) :
    Nat.PDvd p n m := by
  have hpow_le : p ^ k_n ≤ p ^ k_m :=
    Nat.le_of_mul_le_mul_left (by rw [← hn, ← hm]; exact hle) hc
  have hk_le : k_n ≤ k_m := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  refine Nat.pDvd_iff.mpr ⟨k_m - k_n, ?_⟩
  rw [hm, hn, mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk_le]

private lemma lt_orderTop_sum {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentSeries R) (c : ℤ) (hf : ∀ i ∈ s, (c : WithTop ℤ) < (f i).orderTop) :
    (c : WithTop ℤ) < (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))) HahnSeries.min_orderTop_le_orderTop_add

/-! ### 2. Forward Artin–Schreier Coding Helpers -/

/-- Forward coding lemma: if `n |_p m`, then `n ≤ m` and `α ^ (-(m * N)) - α ^ (-(n * N))` lies
in the image of the Artin–Schreier map `a ↦ a ^ p - a` in `LaurentSeries F`. -/
theorem exists_artinSchreier_of_pDvd {p : ℕ} {F : Type*} [Field F] [CharP F p] [Fact p.Prime]
    {α : LaurentSeries F} {m n N : ℕ} (h : Nat.PDvd p n m) :
    n ≤ m ∧ ∃ a : LaurentSeries F, α ^ (-(m * N : ℤ)) - α ^ (-(n * N : ℤ)) = a ^ p - a := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, rfl⟩ := Nat.pDvd_iff.mp h
  refine ⟨Nat.le_mul_of_pos_right n (Nat.pow_pos hp.pos), ?_⟩
  let f : ℕ → LaurentSeries F := fun j ↦ α ^ (-((n * p ^ j * N : ℕ) : ℤ))
  refine ⟨∑ j ∈ Finset.range k, f j, ?_⟩
  have hpow : (∑ j ∈ Finset.range k, f j) ^ p = ∑ j ∈ Finset.range k, f (j + 1) := by
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]; rw [← zpow_natCast, ← zpow_mul]
    congr 1; rw [pow_succ]; ring
  rw [hpow, ← Finset.sum_sub_distrib, Finset.sum_range_sub f k]
  dsimp [f]; simp

/-- Denominator-cleared forward coding lemma for Remark 10 in any commutative ring `R` of prime
characteristic `p`. -/
theorem exists_cleared_artinSchreier_of_pDvd {p : ℕ} {R : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] {α : R} {m n N : ℕ} (h : Nat.PDvd p n m) :
    n ≤ m ∧ ∃ z ∈ nonnegPowersSet α, ∃ b : R,
      z ^ p * (α ^ (n * N) - α ^ (m * N)) =
        α ^ (m * N) * α ^ (n * N) * (b ^ p - b * z ^ (p - 1)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, rfl⟩ := Nat.pDvd_iff.mp h
  refine ⟨Nat.le_mul_of_pos_right n (Nat.pow_pos hp.pos), ?_⟩
  rcases k with _ | k'
  · exact ⟨1, mem_nonnegPowersSet_iff.mpr ⟨0, by simp⟩, 0, by simp [hp.ne_zero]⟩
  · let z : R := α ^ (n * p ^ k' * N)
    let b : R := ∑ j ∈ Finset.range (k' + 1), α ^ (n * N * (p ^ k' - p ^ j))
    refine ⟨z, mem_nonnegPowersSet_iff.mpr ⟨n * p ^ k' * N, rfl⟩, b, ?_⟩
    let g : ℕ → R := fun j ↦ α ^ (n * N * (p ^ (k' + 1) - p ^ j))
    have hbp : b ^ p = ∑ j ∈ Finset.range (k' + 1), g (j + 1) := by
      dsimp [b]; rw [sum_pow_char]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpow_le : p ^ j ≤ p ^ k' :=
        Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      dsimp [g]; rw [← pow_mul]; congr 1
      have hmul : (p ^ k' - p ^ j) * p = p ^ (k' + 1) - p ^ (j + 1) := by
        rw [Nat.sub_mul, ← pow_succ, ← pow_succ]
      rw [mul_assoc (n * N), hmul]
    have hbz : b * z ^ (p - 1) = ∑ j ∈ Finset.range (k' + 1), g j := by
      dsimp [b, z]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpow_le : p ^ j ≤ p ^ k' :=
        Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hpk_le : p ^ k' ≤ p ^ (k' + 1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hp.pos
      dsimp [g]; rw [← pow_mul, ← pow_add]; congr 1
      have hsub : p ^ k' * (p - 1) = p ^ (k' + 1) - p ^ k' := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
      have hexp : n * p ^ k' * N * (p - 1) = n * N * (p ^ (k' + 1) - p ^ k') := by
        calc n * p ^ k' * N * (p - 1) = n * N * (p ^ k' * (p - 1)) := by ring
          _ = n * N * (p ^ (k' + 1) - p ^ k') := by rw [hsub]
      rw [hexp, ← Nat.mul_add, add_comm (p ^ k' - p ^ j), Nat.sub_add_sub_cancel hpk_le hpow_le]
    have htel : b ^ p - b * z ^ (p - 1) = 1 - α ^ (n * N * (p ^ (k' + 1) - 1)) := by
      rw [hbp, hbz, ← Finset.sum_sub_distrib, Finset.sum_range_sub g (k' + 1)]
      dsimp [g]; simp
    have hzp : z ^ p = α ^ (n * p ^ (k' + 1) * N) := by
      dsimp [z]; rw [← pow_mul]; congr 1; rw [pow_succ]; ring
    have hmN : α ^ (n * p ^ (k' + 1) * N) = α ^ (n * N) * α ^ (n * N * (p ^ (k' + 1) - 1)) := by
      rw [← pow_add]; congr 1
      have h1 : 1 ≤ p ^ (k' + 1) := Nat.one_le_pow (k' + 1) p hp.pos
      calc n * p ^ (k' + 1) * N = n * N * (1 + (p ^ (k' + 1) - 1)) := by
            rw [Nat.add_sub_of_le h1]; ring
        _ = n * N + n * N * (p ^ (k' + 1) - 1) := by ring
    rw [htel, hzp]
    calc α ^ (n * p ^ (k' + 1) * N) * (α ^ (n * N) - α ^ (n * p ^ (k' + 1) * N))
        = α ^ (n * p ^ (k' + 1) * N) * α ^ (n * N) - α ^ (n * p ^ (k' + 1) * N) *
            (α ^ (n * N) * α ^ (n * N * (p ^ (k' + 1) - 1))) := by rw [← hmN]; ring
      _ = α ^ (n * p ^ (k' + 1) * N) * α ^ (n * N) *
            (1 - α ^ (n * N * (p ^ (k' + 1) - 1))) := by ring

private lemma pDvd_of_artinSchreier_reduction {p : ℕ} {F : Type*} [Field F] [CharP F p]
    [Fact p.Prime] {α : LaurentSeries F} {m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m)
    {a : LaurentSeries F} (ha : α ^ (-(m * N : ℤ)) - α ^ (-(n * N : ℤ)) = a ^ p - a)
    (habs : ∀ m₀ n₀ : ℕ, 0 < m₀ → 0 < n₀ → ¬ p ∣ m₀ → ¬ p ∣ n₀ → n₀ < m₀ →
      ∀ d : LaurentSeries F, α ^ (-(m₀ * N : ℤ)) - α ^ (-(n₀ * N : ℤ)) = d ^ p - d → False) :
    Nat.PDvd p n m := by
  have hp : p.Prime := Fact.out
  obtain ⟨m₀, k_m, hm₀_pos, hm₀_ndvd, hm_eq, hm₀_pdvd⟩ := exists_ordCompl_pDvd hp hm
  obtain ⟨n₀, k_n, hn₀_pos, hn₀_ndvd, hn_eq, hn₀_pdvd⟩ := exists_ordCompl_pDvd hp hn
  obtain ⟨_, b, hb⟩ := exists_artinSchreier_of_pDvd (α := α) (N := N) hm₀_pdvd
  obtain ⟨_, c, hc⟩ := exists_artinSchreier_of_pDvd (α := α) (N := N) hn₀_pdvd
  let d : LaurentSeries F := a - b + c
  have hd_eq : α ^ (-(m₀ * N : ℤ)) - α ^ (-(n₀ * N : ℤ)) = d ^ p - d := by
    dsimp [d]
    rw [← artinSchreierMap_apply (p := p), map_add, map_sub, artinSchreierMap_apply,
      artinSchreierMap_apply, artinSchreierMap_apply, ← ha, ← hb, ← hc]
    abel
  by_cases hmn₀ : m₀ = n₀
  · exact pDvd_of_eq_mul_pow_le hp (hmn₀ ▸ hn₀_pos) hm_eq (hmn₀ ▸ hn_eq) hnm
  · exfalso
    rcases lt_or_gt_of_ne hmn₀ with hlt | hgt
    · have hd_neg_eq : α ^ (-(n₀ * N : ℤ)) - α ^ (-(m₀ * N : ℤ)) = (-d) ^ p - (-d) := by
        rw [← artinSchreierMap_apply (p := p) (-d), map_neg, artinSchreierMap_apply, ← hd_eq,
          neg_sub]
      exact habs n₀ m₀ hn₀_pos hm₀_pos hn₀_ndvd hm₀_ndvd hlt (-d) hd_neg_eq
    · exact habs m₀ n₀ hm₀_pos hn₀_pos hm₀_ndvd hn₀_ndvd hgt d hd_eq

/-! ### 3. Lemma 2 and Remark 3 -/

/-- **Lemma 2** (`lem:p_div_coding`): when `0 < α.order` and `¬ (p : ℤ) ∣ α.order`,
`p`-divisibility `n |_p m` for positive `m, n` is characterized by `n ≤ m` together with
solvability of `α ^ (-m) - α ^ (-n) = a ^ p - a`. -/
theorem pDvd_iff_exists_artinSchreier_of_not_dvd {p : ℕ} {F : Type*} [Field F] [CharP F p]
    [Fact p.Prime] {α : LaurentSeries F} (hα_pos : 0 < α.order) (hndvd : ¬ (p : ℤ) ∣ α.order)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.PDvd p n m ↔
      n ≤ m ∧ ∃ a : LaurentSeries F, α ^ (-(m : ℤ)) - α ^ (-(n : ℤ)) = a ^ p - a := by
  have hp : p.Prime := Fact.out
  constructor
  · intro h
    simpa using exists_artinSchreier_of_pDvd (α := α) (N := 1) h
  · rintro ⟨hnm, a, ha⟩
    refine pDvd_of_artinSchreier_reduction (N := 1) hm hn hnm (by simpa using ha)
      fun m₀ n₀ hm₀_pos _ hm₀_ndvd _ hlt d hd_eq ↦ ?_
    have hdiff_top : (d ^ p - d).orderTop = ((-((m₀ : ℤ) * α.order) : ℤ) : WithTop ℤ) := by
      rw [← hd_eq]
      simpa using orderTop_sub_neg_nat_mul_of_lt (N := 1) hα_pos hlt Nat.one_pos
    have hne : d ^ p - d ≠ 0 := by
      rw [← HahnSeries.orderTop_ne_top, hdiff_top]
      exact WithTop.coe_ne_top
    have hdiff_ord : (d ^ p - d).order = -(m₀ : ℤ) * α.order := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at hdiff_top
      simpa [neg_mul] using WithTop.coe_eq_coe.mp hdiff_top
    have hdiff_neg : (d ^ p - d).order < 0 := by
      rw [hdiff_ord]
      have hm₀_z : (0 : ℤ) < m₀ := by exact_mod_cast hm₀_pos
      nlinarith
    have hd_neg : d.order < 0 := order_neg_of_artinSchreier_order_neg hne hdiff_neg
    have hdvd_diff : (p : ℤ) ∣ (d ^ p - d).order := dvd_artinSchreier_order_of_neg hd_neg
    rw [hdiff_ord, neg_mul] at hdvd_diff
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_mul.mp (dvd_neg.mp hdvd_diff) with hm₀_dvd | hα_dvd
    · exact hm₀_ndvd (Int.natCast_dvd_natCast.mp hm₀_dvd)
    · exact hndvd hα_dvd

/-- Multiplication by `p ^ k` preserves and reflects `Nat.PDvd p`. -/
theorem pDvd_mul_pow_iff {p : ℕ} (hp : 0 < p) (n m k : ℕ) :
    Nat.PDvd p (n * p ^ k) (m * p ^ k) ↔ Nat.PDvd p n m := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Nat.pDvd_iff.mp h
    exact Nat.pDvd_iff.mpr ⟨j, Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp) (by rw [hj]; ring)⟩
  · intro h
    obtain ⟨j, rfl⟩ := Nat.pDvd_iff.mp h
    exact Nat.pDvd_iff.mpr ⟨j, by ring⟩

/-- **Remark 3** (general transfer): if `α = β ^ p ^ k` and `β` codes `Nat.PDvd p` with parameter
`N`, then `α` also codes `Nat.PDvd p` with parameter `N`. -/
theorem pDvd_coding_of_eq_pow_prime_pow {p : ℕ} {F : Type*} [Field F] [Fact p.Prime]
    {α β : LaurentSeries F} {k N : ℕ} (hk : α = β ^ p ^ k)
    (hβ : ∀ m n : ℕ, 0 < m → 0 < n → (Nat.PDvd p n m ↔
      n ≤ m ∧ ∃ a : LaurentSeries F, β ^ (-(m * N : ℤ)) - β ^ (-(n * N : ℤ)) = a ^ p - a)) :
    ∀ m n : ℕ, 0 < m → 0 < n → (Nat.PDvd p n m ↔
      n ≤ m ∧ ∃ a : LaurentSeries F, α ^ (-(m * N : ℤ)) - α ^ (-(n * N : ℤ)) = a ^ p - a) := by
  have hp : p.Prime := Fact.out
  intro m n hm hn
  have hpk : 0 < p ^ k := Nat.pow_pos hp.pos
  have hcod := hβ (m * p ^ k) (n * p ^ k) (Nat.mul_pos hm hpk) (Nat.mul_pos hn hpk)
  have heq_m : α ^ (-(m * N : ℤ)) = β ^ (-((m * p ^ k : ℕ) * N : ℤ)) := by
    rw [hk, ← zpow_natCast β (p ^ k), ← zpow_mul]; congr 1; push_cast; ring
  have heq_n : α ^ (-(n * N : ℤ)) = β ^ (-((n * p ^ k : ℕ) * N : ℤ)) := by
    rw [hk, ← zpow_natCast β (p ^ k), ← zpow_mul]; congr 1; push_cast; ring
  have hle_iff : n * p ^ k ≤ m * p ^ k ↔ n ≤ m :=
    ⟨fun h ↦ Nat.le_of_mul_le_mul_right h hpk, fun h ↦ Nat.mul_le_mul_right _ h⟩
  rw [heq_m, heq_n, ← pDvd_mul_pow_iff hp.pos n m k]
  simpa [hle_iff] using hcod

/-- **Remark 3** (`rem:power_of_alpha`): coding of `Nat.PDvd p` with parameter `N = 1` still
holds when `α = β ^ p ^ k` with `0 < β.order` and `¬ (p : ℤ) ∣ β.order`. -/
theorem pDvd_iff_exists_artinSchreier_of_eq_pow_prime_pow {p : ℕ} {F : Type*} [Field F]
    [CharP F p] [Fact p.Prime] {α β : LaurentSeries F} {k : ℕ} (hk : α = β ^ p ^ k)
    (hβ_pos : 0 < β.order) (hndvd : ¬ (p : ℤ) ∣ β.order) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.PDvd p n m ↔
      n ≤ m ∧ ∃ a : LaurentSeries F, α ^ (-(m : ℤ)) - α ^ (-(n : ℤ)) = a ^ p - a := by
  have h := pDvd_coding_of_eq_pow_prime_pow (N := 1) hk
    (fun m' n' hm' hn' ↦ by
      simpa [Nat.cast_one, mul_one] using
        pDvd_iff_exists_artinSchreier_of_not_dvd hβ_pos hndvd hm' hn')
    m n hm hn
  simpa [Nat.cast_one, mul_one] using h

/-! ### 4. Lemma 6 (`lem:v-hat_t_of_powers`) -/

/-- General form of **Lemma 6** (`lem:v-hat_t_of_powers`), valid for every nonzero `α` (not
necessarily of positive `t`-adic order) with `(p : ℤ) ∣ α.order` and `α ∉ range frobenius`. -/
theorem pOmitVal_pow_of_not_mem_range_frobenius {p : ℕ} {F : Type*} [Field F] [CharP F p]
    [Fact p.Prime] [PerfectField F] {α : LaurentSeries F} (hα_ne : α ≠ 0)
    (hdvd_ord : (p : ℤ) ∣ α.order) (hnot_frob : α ∉ Set.range (frobenius (LaurentSeries F) p))
    {N : ℕ} (hndvd_N : ¬ p ∣ N) :
    pOmitVal p (α ^ N) = ((((N : ℤ) - 1) * α.order : ℤ) : WithTop ℤ) + pOmitVal p α := by
  have hN0 : N ≠ 0 := fun h0 ↦ hndvd_N (h0 ▸ dvd_zero p)
  have hpOmit_ne : pOmitVal p α ≠ ⊤ :=
    (pOmitVal_eq_top_iff_mem_range_frobenius α).not.mpr hnot_frob
  obtain ⟨D, hD_sym⟩ := WithTop.ne_top_iff_exists.mp hpOmit_ne
  have hD : pOmitVal p α = (D : WithTop ℤ) := hD_sym.symm
  have hD_ndvd : ¬ (p : ℤ) ∣ D := (pOmitVal_eq_coe_iff.mp hD).1.2
  have hord_lt_D : α.order < D := by
    have htop := orderTop_lt_pOmitVal_of_dvd_order hα_ne hdvd_ord
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hα_ne, hD, WithTop.coe_lt_coe] at htop
    exact htop
  let β : LaurentSeries F := pMulPart p α
  let γ : LaurentSeries F := pNonMulPart p α
  have hα_decomp : α = γ + β := by rw [add_comm]; exact eq_pMulPart_add_pNonMulPart p α
  obtain ⟨hβ_ne, hβ_ord⟩ := order_pMulPart_eq_of_dvd hα_ne hdvd_ord
  have hβ_frob : β ∈ Set.range (frobenius (LaurentSeries F) p) :=
    (pOmitVal_eq_top_iff_mem_range_frobenius β).mp (pOmitVal_pMulPart p α)
  have hγ_top : γ.orderTop = (D : WithTop ℤ) := by rw [orderTop_pNonMulPart, hD]
  let term : ℕ → LaurentSeries F :=
    fun k ↦ γ ^ k * β ^ (N - k) * (N.choose k : LaurentSeries F)
  have hbin : α ^ N = ∑ k ∈ Finset.range (N + 1), term k := by rw [hα_decomp, add_pow]
  have hsplit : α ^ N = (∑ i ∈ Finset.range (N - 1), term (i + 2)) + term 1 + term 0 := by
    rw [hbin, show N + 1 = (N - 1) + 1 + 1 by omega, Finset.sum_range_succ',
      Finset.sum_range_succ']
  have hterm0 : pOmitVal p (term 0) = ⊤ := by
    apply (pOmitVal_eq_top_iff_mem_range_frobenius (term 0)).mpr
    obtain ⟨y, hy⟩ := hβ_frob
    refine ⟨y ^ N, ?_⟩
    change (y ^ N) ^ p = term 0
    dsimp [term]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    rw [← pow_mul, mul_comm N p, pow_mul]
    exact congrArg (· ^ N) hy
  let E : ℤ := ((N : ℤ) - 1) * α.order + D
  have hE_ndvd : ¬ (p : ℤ) ∣ E := fun hdvd ↦
    hD_ndvd ((Int.dvd_iff_dvd_of_dvd_add hdvd).mp (dvd_mul_of_dvd_right hdvd_ord _))
  have hNF_ne : (N : F) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff F p N]
  have hN_top : (N : LaurentSeries F).orderTop = 0 := by
    rw [← HahnSeries.single_zero_natCast]; exact HahnSeries.orderTop_single hNF_ne
  have hterm1_top : (term 1).orderTop = (E : WithTop ℤ) := by
    dsimp [term]; simp only [pow_one, Nat.choose_one_right]
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hγ_top, hN_top, add_zero,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero (N - 1) hβ_ne),
      HahnSeries.order_pow, nsmul_eq_mul, hβ_ord, ← WithTop.coe_add]
    congr 1
    have hsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    rw [hsub]; dsimp [E]; ring
  have hterm1_ne : term 1 ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, hterm1_top]; exact WithTop.coe_ne_top
  have hterm1_ord : (term 1).order = E := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hterm1_ne] at hterm1_top
    exact WithTop.coe_eq_coe.mp hterm1_top
  have hterm1_pOmit : pOmitVal p (term 1) = (E : WithTop ℤ) := by
    rw [pOmitVal_eq_orderTop_of_not_dvd_order hterm1_ne (hterm1_ord ▸ hE_ndvd), hterm1_top]
  have htail_lt : (E : WithTop ℤ) < (∑ i ∈ Finset.range (N - 1), term (i + 2)).orderTop := by
    refine lt_orderTop_sum (Finset.range (N - 1)) (fun i ↦ term (i + 2)) E fun i hi ↦ ?_
    have hi_lt : i < N - 1 := Finset.mem_range.mp hi
    let k : ℕ := i + 2
    have hc_nonneg : (0 : WithTop ℤ) ≤ ((N.choose k : ℕ) : LaurentSeries F).orderTop := by
      by_cases hc0 : ((N.choose k : ℕ) : F) = 0
      · have hzero : ((N.choose k : ℕ) : LaurentSeries F) = 0 := by
          rw [← HahnSeries.single_zero_natCast, hc0]; simp
        rw [hzero, HahnSeries.orderTop_zero]; exact le_top
      · rw [← HahnSeries.single_zero_natCast, HahnSeries.orderTop_single hc0]; exact le_rfl
    have hβ_top : (β ^ (N - k)).orderTop = ((((N : ℤ) - k) * α.order : ℤ) : WithTop ℤ) := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero (N - k) hβ_ne),
        HahnSeries.order_pow, nsmul_eq_mul, hβ_ord, show ((N - k : ℕ) : ℤ) = (N : ℤ) - k by omega]
    have hγk_ge : (((k : ℤ) * D : ℤ) : WithTop ℤ) ≤ (γ ^ k).orderTop := by
      have h1 : k • (D : WithTop ℤ) ≤ (γ ^ k).orderTop := by
        simpa [hγ_top] using (HahnSeries.orderTop_nsmul_le_orderTop_pow (x := γ) (n := k))
      rwa [← WithTop.coe_nsmul, nsmul_eq_mul] at h1
    have hterm_ge : (((k : ℤ) * D + ((N : ℤ) - k) * α.order : ℤ) : WithTop ℤ) ≤
        (term k).orderTop := by
      dsimp [term]
      rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hβ_top]
      calc (((k : ℤ) * D + ((N : ℤ) - k) * α.order : ℤ) : WithTop ℤ)
          = (((k : ℤ) * D : ℤ) : WithTop ℤ) + ((((N : ℤ) - k) * α.order : ℤ) : WithTop ℤ) + 0 :=
            by rw [← WithTop.coe_add, add_zero]
        _ ≤ (γ ^ k).orderTop + ((((N : ℤ) - k) * α.order : ℤ) : WithTop ℤ) +
              ((N.choose k : ℕ) : LaurentSeries F).orderTop := by gcongr
    refine lt_of_lt_of_le ?_ hterm_ge
    rw [WithTop.coe_lt_coe]
    have hk_gt1 : (1 : ℤ) < k := by exact_mod_cast (by omega : 2 ≤ k)
    dsimp [E]; nlinarith
  have htail_pOmit :
      pOmitVal p (term 1) < pOmitVal p (∑ i ∈ Finset.range (N - 1), term (i + 2)) := by
    rw [hterm1_pOmit]
    exact lt_of_lt_of_le htail_lt (orderTop_le_pOmitVal _)
  rw [hsplit, pOmitVal_add_of_eq_top_right hterm0, add_comm,
    pOmitVal_add_eq_left_of_lt htail_pOmit, hterm1_pOmit, hD, ← WithTop.coe_add]

/-- **Lemma 6** (`lem:v-hat_t_of_powers`): specialization to `0 < α.order`. -/
theorem pOmitVal_pow_of_pos_order {p : ℕ} {F : Type*} [Field F] [CharP F p] [Fact p.Prime]
    [PerfectField F] {α : LaurentSeries F} (hα_pos : 0 < α.order) (hdvd_ord : (p : ℤ) ∣ α.order)
    (hnot_frob : α ∉ Set.range (frobenius (LaurentSeries F) p)) {N : ℕ} (hndvd_N : ¬ p ∣ N) :
    pOmitVal p (α ^ N) = ((((N : ℤ) - 1) * α.order : ℤ) : WithTop ℤ) + pOmitVal p α :=
  pOmitVal_pow_of_not_mem_range_frobenius (ne_zero_of_pos_order hα_pos) hdvd_ord hnot_frob hndvd_N

/-! ### 5. Lemma 7 (`lem:p_div_coding2`) -/

/-- If `α` is not a `p`-th power in `LaurentSeries F` over a perfect field `F`, then
`pOmitVal p α⁻¹ ≠ ⊤`. -/
theorem pOmitVal_inv_ne_top_of_not_mem_range_frobenius {p : ℕ} {F : Type*} [Field F] [CharP F p]
    [Fact p.Prime] [PerfectField F] {α : LaurentSeries F}
    (hnot_frob : α ∉ Set.range (frobenius (LaurentSeries F) p)) :
    pOmitVal p α⁻¹ ≠ ⊤ := by
  rw [ne_eq, pOmitVal_eq_top_iff_mem_range_frobenius]
  rintro ⟨y, hy⟩
  apply hnot_frob
  refine ⟨y⁻¹, ?_⟩
  change (y⁻¹) ^ p = α
  have hy_eq : y ^ p = α⁻¹ := hy
  rw [inv_pow, hy_eq, inv_inv]

/-- When `(p : ℤ) ∣ α.order` and `pOmitVal p α⁻¹ = D`, we have `0 < α.order + D`. -/
theorem order_add_pOmitVal_inv_pos {p : ℕ} {F : Type*} [Field F] {α : LaurentSeries F}
    (hdvd_ord : (p : ℤ) ∣ α.order) {D : ℤ} (hD : pOmitVal p α⁻¹ = (D : WithTop ℤ)) :
    0 < α.order + D := by
  have hinv_ne : α⁻¹ ≠ 0 := fun h0 ↦ by rw [h0, pOmitVal_zero] at hD; exact WithTop.top_ne_coe hD
  have hα_ne : α ≠ 0 := fun h0 ↦ hinv_ne (by simp [h0])
  have hinv_ord : (α⁻¹).order = -α.order := order_inv_of_ne_zero hα_ne
  have hdvd_inv : (p : ℤ) ∣ (α⁻¹).order := by rw [hinv_ord]; exact dvd_neg.mpr hdvd_ord
  have hlt := orderTop_lt_pOmitVal_of_dvd_order hinv_ne hdvd_inv
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hinv_ne, hinv_ord, hD, WithTop.coe_lt_coe] at hlt
  linarith

private lemma lemma7_absurd_of_lt {p : ℕ} {F : Type*} [Field F] [CharP F p] [Fact p.Prime]
    [PerfectField F] {α : LaurentSeries F} (hα_pos : 0 < α.order)
    (hdvd_ord : (p : ℤ) ∣ α.order) (hnot_frob : α ∉ Set.range (frobenius (LaurentSeries F) p))
    {D : ℤ} (hD : pOmitVal p α⁻¹ = (D : WithTop ℤ)) {N : ℕ} (hN_pos : 0 < N)
    (hN_gt : (D : ℚ) / (α.order : ℚ) + 1 < (N : ℚ)) (hN_ndvd : ¬ p ∣ N)
    {m₀ n₀ : ℕ} (hn₀_pos : 0 < n₀) (hlt : n₀ < m₀) (hm₀_ndvd : ¬ p ∣ m₀)
    {d : LaurentSeries F} (hd_eq : α ^ (-(m₀ * N : ℤ)) - α ^ (-(n₀ * N : ℤ)) = d ^ p - d) :
    False := by
  have hp : p.Prime := Fact.out
  have hα_ne : α ≠ 0 := ne_zero_of_pos_order hα_pos
  have hinv_ne : α⁻¹ ≠ 0 := inv_ne_zero hα_ne
  have hinv_ord : (α⁻¹).order = -α.order := order_inv_of_ne_zero hα_ne
  have hinv_dvd : (p : ℤ) ∣ (α⁻¹).order := by rw [hinv_ord]; exact dvd_neg.mpr hdvd_ord
  have hinv_not_frob : α⁻¹ ∉ Set.range (frobenius (LaurentSeries F) p) := by
    rintro ⟨y, hy⟩
    apply hnot_frob
    refine ⟨y⁻¹, ?_⟩
    change (y⁻¹) ^ p = α
    have hy_eq : y ^ p = α⁻¹ := hy
    rw [inv_pow, hy_eq, inv_inv]
  have hmN_ndvd : ¬ p ∣ m₀ * N := fun h ↦ (hp.dvd_mul.mp h).elim hm₀_ndvd hN_ndvd
  have hpOmit_m : pOmitVal p (α ^ (-(m₀ * N : ℤ))) =
      ((-(((m₀ * N : ℕ) : ℤ) - 1) * α.order + D : ℤ) : WithTop ℤ) := by
    have hz : α ^ (-(m₀ * N : ℤ)) = (α⁻¹) ^ (m₀ * N) := by
      rw [← Nat.cast_mul, zpow_neg, zpow_natCast, inv_pow]
    rw [hz, pOmitVal_pow_of_not_mem_range_frobenius hinv_ne hinv_dvd hinv_not_frob hmN_ndvd,
      hinv_ord, hD, ← WithTop.coe_add]
    congr 1; push_cast; ring
  have hCD_lt : α.order + D < (N : ℤ) * α.order := by
    have hC_q : (0 : ℚ) < (α.order : ℚ) := by exact_mod_cast hα_pos
    have hmul := mul_lt_mul_of_pos_right hN_gt hC_q
    rw [add_mul, div_mul_cancel₀ _ hC_q.ne', one_mul] at hmul
    exact_mod_cast (show (α.order : ℚ) + (D : ℚ) < (N : ℚ) * (α.order : ℚ) by linarith)
  have hlt_pow : pOmitVal p (α ^ (-(m₀ * N : ℤ))) < pOmitVal p (α ^ (-(n₀ * N : ℤ))) := by
    have hord_n : (α ^ (-(n₀ * N : ℤ))).orderTop =
        ((-((n₀ * N : ℕ) : ℤ) * α.order : ℤ) : WithTop ℤ) := by
      rw [orderTop_zpow_of_ne_zero hα_ne]; push_cast; rfl
    refine lt_of_lt_of_le ?_ (orderTop_le_pOmitVal _)
    rw [hpOmit_m, hord_n, WithTop.coe_lt_coe]
    have hdiff_ge : (N : ℤ) ≤ ((m₀ * N : ℕ) : ℤ) - ((n₀ * N : ℕ) : ℤ) := by
      have : n₀ + 1 ≤ m₀ := hlt
      have : n₀ * N + N ≤ m₀ * N := by nlinarith
      omega
    have h1 : (N : ℤ) * α.order ≤ (((m₀ * N : ℕ) : ℤ) - ((n₀ * N : ℕ) : ℤ)) * α.order :=
      mul_le_mul_of_nonneg_right hdiff_ge hα_pos.le
    linarith
  have hpOmit_lhs : pOmitVal p (α ^ (-(m₀ * N : ℤ)) - α ^ (-(n₀ * N : ℤ))) =
      ((-(((m₀ * N : ℕ) : ℤ) - 1) * α.order + D : ℤ) : WithTop ℤ) := by
    rw [pOmitVal_sub_eq_left_of_lt hlt_pow, hpOmit_m]
  have hord_top : (d ^ p - d).orderTop = ((-((m₀ * N : ℕ) : ℤ) * α.order : ℤ) : WithTop ℤ) := by
    rw [← hd_eq]; exact orderTop_sub_neg_nat_mul_of_lt hα_pos hlt hN_pos
  have hne : d ^ p - d ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, hord_top]; exact WithTop.coe_ne_top
  have hord_eq : (d ^ p - d).order = -((m₀ * N : ℕ) : ℤ) * α.order := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at hord_top
    exact WithTop.coe_eq_coe.mp hord_top
  have hord_neg : (d ^ p - d).order < 0 := by
    rw [hord_eq]
    have hmN_pos : (0 : ℤ) < (m₀ * N : ℕ) := by
      exact_mod_cast Nat.mul_pos (lt_trans hn₀_pos hlt) hN_pos
    nlinarith
  have hd_neg : d.order < 0 := order_neg_of_artinSchreier_order_neg hne hord_neg
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hd_neg
  have hdp_eq : (p : ℤ) * d.order = -((m₀ * N : ℕ) : ℤ) * α.order := by
    rw [← (artinSchreier_order_of_neg hd_neg).2, hord_eq]
  have hd_le :
      (d.order : WithTop ℤ) ≤ ((-(((m₀ * N : ℕ) : ℤ) - 1) * α.order + D : ℤ) : WithTop ℤ) := by
    calc (d.order : WithTop ℤ) = d.orderTop := HahnSeries.order_eq_orderTop_of_ne_zero hd_ne
      _ ≤ pOmitVal p d := orderTop_le_pOmitVal d
      _ = pOmitVal p (d ^ p - d) := (pOmitVal_artinSchreier d).symm
      _ = pOmitVal p (α ^ (-(m₀ * N : ℤ)) - α ^ (-(n₀ * N : ℤ))) := by rw [hd_eq]
      _ = ((-(((m₀ * N : ℕ) : ℤ) - 1) * α.order + D : ℤ) : WithTop ℤ) := hpOmit_lhs
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hineq1 : (p : ℤ) * d.order ≤ (p : ℤ) * (-(((m₀ * N : ℕ) : ℤ) - 1) * α.order + D) :=
    mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp hd_le) hp_pos.le
  rw [hdp_eq] at hineq1
  have hineq2 : ((p : ℤ) - 1) * (m₀ : ℤ) * (N : ℤ) * α.order ≤ (p : ℤ) * (α.order + D) := by
    push_cast at hineq1; linarith
  have hp_le_mul : (p : ℤ) ≤ (m₀ : ℤ) * ((p : ℤ) - 1) := by
    rcases eq_or_ne p 2 with rfl | hp_ne2
    · have : m₀ ≠ 2 := fun h2 ↦ by subst h2; exact hm₀_ndvd (dvd_refl 2)
      omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have h1 : (p : ℤ) ≤ 2 * ((p : ℤ) - 1) := by omega
      have h2 : (2 : ℤ) * ((p : ℤ) - 1) ≤ (m₀ : ℤ) * ((p : ℤ) - 1) := by
        have : (2 : ℤ) ≤ m₀ := by exact_mod_cast (by omega : 2 ≤ m₀)
        nlinarith
      exact le_trans h1 h2
  have hNC_nonneg : 0 ≤ (N : ℤ) * α.order := by
    have : (0 : ℤ) < N := by exact_mod_cast hN_pos
    nlinarith
  have hineq3 : (p : ℤ) * ((N : ℤ) * α.order) ≤ ((p : ℤ) - 1) * (m₀ : ℤ) * (N : ℤ) * α.order := by
    have h := mul_le_mul_of_nonneg_right hp_le_mul hNC_nonneg
    linarith [h]
  have hineq4 : (p : ℤ) * (α.order + D) < (p : ℤ) * ((N : ℤ) * α.order) :=
    mul_lt_mul_of_pos_left hCD_lt hp_pos
  linarith

/-- **Lemma 7** (`lem:p_div_coding2`): when `0 < α.order`, `(p : ℤ) ∣ α.order`, and
`α ∉ range frobenius`, any `N > 0` with `N > D / α.order + 1` and `¬ p ∣ N` yields a coding of
`n |_p m` for positive `m, n`. -/
theorem pDvd_iff_exists_artinSchreier_of_dvd {p : ℕ} {F : Type*} [Field F] [CharP F p]
    [Fact p.Prime] [PerfectField F] {α : LaurentSeries F} (hα_pos : 0 < α.order)
    (hdvd_ord : (p : ℤ) ∣ α.order) (hnot_frob : α ∉ Set.range (frobenius (LaurentSeries F) p))
    {D : ℤ} (hD : pOmitVal p α⁻¹ = (D : WithTop ℤ)) {N : ℕ} (hN_pos : 0 < N)
    (hN_gt : (D : ℚ) / (α.order : ℚ) + 1 < (N : ℚ)) (hN_ndvd : ¬ p ∣ N)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.PDvd p n m ↔
      n ≤ m ∧ ∃ a : LaurentSeries F, α ^ (-(m * N : ℤ)) - α ^ (-(n * N : ℤ)) = a ^ p - a := by
  constructor
  · exact exists_artinSchreier_of_pDvd
  · rintro ⟨hnm, a, ha⟩
    refine pDvd_of_artinSchreier_reduction hm hn hnm ha
      fun m₀ n₀ _ hn₀_pos hm₀_ndvd _ hlt d hd_eq ↦ ?_
    exact lemma7_absurd_of_lt hα_pos hdvd_ord hnot_frob hD hN_pos hN_gt hN_ndvd
      hn₀_pos hlt hm₀_ndvd hd_eq

/-! ### 6. Proposition 8 and Intermediate-Ring Extension -/

/-- Every element `α : LaurentSeries F` with `0 < α.order` decomposes as `α = β ^ (p ^ k)` with
`0 < β.order` and `β ∉ Set.range (frobenius (LaurentSeries F) p)`. -/
theorem exists_eq_pow_prime_pow_not_mem_range_frobenius {p : ℕ} {F : Type*} [Field F] [CharP F p]
    [Fact p.Prime] {α : LaurentSeries F} (hα_pos : 0 < α.order) :
    ∃ (k : ℕ) (β : LaurentSeries F),
      0 < β.order ∧ α = β ^ p ^ k ∧ β ∉ Set.range (frobenius (LaurentSeries F) p) := by
  have hp : p.Prime := Fact.out
  suffices h : ∀ n : ℕ, ∀ α : LaurentSeries F, 0 < α.order → α.order.toNat = n →
      ∃ (k : ℕ) (β : LaurentSeries F),
        0 < β.order ∧ α = β ^ p ^ k ∧ β ∉ Set.range (frobenius (LaurentSeries F) p) from
    h α.order.toNat α hα_pos rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hα_pos hn
    by_cases hfrob : α ∈ Set.range (frobenius (LaurentSeries F) p)
    · obtain ⟨γ, hγ⟩ := hfrob
      have hγ_pow : γ ^ p = α := hγ
      have hγ_ord_mul : α.order = (p : ℤ) * γ.order := by
        rw [← hγ_pow, HahnSeries.order_pow, nsmul_eq_mul]
      have hγ_pos : 0 < γ.order := by
        have : (0 : ℤ) < p := by exact_mod_cast hp.pos
        nlinarith
      have hγ_nat_lt : γ.order.toNat < n := by
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        have : γ.order < α.order := by nlinarith
        rw [← hn]; omega
      obtain ⟨k, β, hβ_pos, hγ_eq, hβ_not⟩ := ih γ.order.toNat hγ_nat_lt γ hγ_pos rfl
      refine ⟨k + 1, β, hβ_pos, ?_, hβ_not⟩
      rw [← hγ_pow, hγ_eq, ← pow_mul, pow_succ]
    · exact ⟨0, α, hα_pos, by simp, hfrob⟩

/-- **Proposition 8** (`cor:p_div_coding_final`): for any `α : LaurentSeries F` over a perfect
field `F` of prime characteristic `p` (in particular any finite field) with `0 < α.order`, there
exists a parameter `N > 0` coding `n |_p m`. -/
theorem exists_pDvd_coding_param {p : ℕ} {F : Type*} [Field F] [CharP F p] [Fact p.Prime]
    [PerfectField F] {α : LaurentSeries F} (hα_pos : 0 < α.order) :
    ∃ N : ℕ, 0 < N ∧ ∀ m n : ℕ, 0 < m → 0 < n → (Nat.PDvd p n m ↔
      n ≤ m ∧ ∃ a : LaurentSeries F, α ^ (-(m * N : ℤ)) - α ^ (-(n * N : ℤ)) = a ^ p - a) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, β, hβ_pos, hα_eq, hβ_not⟩ := exists_eq_pow_prime_pow_not_mem_range_frobenius hα_pos
  by_cases hdvd : (p : ℤ) ∣ β.order
  · have hpOmit_ne : pOmitVal p β⁻¹ ≠ ⊤ :=
      pOmitVal_inv_ne_top_of_not_mem_range_frobenius hβ_not
    obtain ⟨D, hD_sym⟩ := WithTop.ne_top_iff_exists.mp hpOmit_ne
    have hD : pOmitVal p β⁻¹ = (D : WithTop ℤ) := hD_sym.symm
    let N : ℕ := p * (D.natAbs + 2) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_ndvd : ¬ p ∣ N := fun h ↦
      hp.not_dvd_one ((Nat.dvd_add_right ⟨D.natAbs + 2, rfl⟩).mp h)
    have hN_gt : (D : ℚ) / (β.order : ℚ) + 1 < (N : ℚ) := by
      have hC_ge1 : (1 : ℚ) ≤ (β.order : ℚ) := by exact_mod_cast hβ_pos
      have hD_le : (D : ℚ) ≤ (D.natAbs : ℚ) :=
        Int.cast_le.mpr (Int.le_natAbs : D ≤ (D.natAbs : ℤ))
      have hdiv_le : (D : ℚ) / (β.order : ℚ) ≤ (D.natAbs : ℚ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [show (0 : ℚ) ≤ (D.natAbs : ℚ) from Nat.cast_nonneg _]
      have hN_ge : (D.natAbs : ℚ) + 2 ≤ (N : ℚ) := by
        have hnat : D.natAbs + 2 ≤ N := by
          have : D.natAbs + 2 ≤ p * (D.natAbs + 2) := by
            simpa using Nat.mul_le_mul_right (D.natAbs + 2) hp.pos
          omega
        exact_mod_cast hnat
      linarith
    refine ⟨N, hN_pos, pDvd_coding_of_eq_pow_prime_pow hα_eq fun m n hm hn ↦ ?_⟩
    exact pDvd_iff_exists_artinSchreier_of_dvd hβ_pos hdvd hβ_not hD hN_pos hN_gt hN_ndvd hm hn
  · refine ⟨1, Nat.one_pos, fun m n hm hn ↦ ?_⟩
    simpa using pDvd_iff_exists_artinSchreier_of_eq_pow_prime_pow hα_eq hβ_pos hdvd hm hn

/-- **Remark 10** (`rem:generalise`) denominator-cleared coding for an arbitrary subring
`R ≤ LaurentSeries K` over any field `K` of prime characteristic `p`. -/
theorem exists_pDvd_coding_param_subring_cleared {p : ℕ} {K : Type*} [Field K] [CharP K p]
    [Fact p.Prime] (R : Subring (LaurentSeries K)) (α : R)
    (hα : 0 < (α : LaurentSeries K).order) :
    ∃ N : ℕ, 0 < N ∧ ∀ m n : ℕ, 0 < m → 0 < n → (Nat.PDvd p n m ↔
      n ≤ m ∧ ∃ z ∈ nonnegPowersSet α, ∃ b : R,
        z ^ p * (α ^ (n * N) - α ^ (m * N)) =
          α ^ (m * N) * α ^ (n * N) * (b ^ p - b * z ^ (p - 1))) := by
  have hp : p.Prime := Fact.out
  have : CharP R p := RingHom.charP R.subtype Subtype.coe_injective p
  let f : K →+* PerfectClosure K p := PerfectClosure.of K p
  let φ : R →+* LaurentSeries (PerfectClosure K p) := (HahnSeries.mapRingHom f).comp R.subtype
  have hα'_ord : (φ α).order = (α : LaurentSeries K).order := by
    change (HahnSeries.mapRingHom f (α : LaurentSeries K)).order = _
    rw [HahnSeries.mapRingHom_apply, HahnSeries.order_map_of_injective _ (RingHom.injective f)]
  have hα'_pos : 0 < (φ α).order := hα'_ord ▸ hα
  have hα'_ne : φ α ≠ 0 := ne_zero_of_pos_order hα'_pos
  obtain ⟨N, hN_pos, hN_cod⟩ := exists_pDvd_coding_param (p := p) hα'_pos
  refine ⟨N, hN_pos, fun m n hm hn ↦ ⟨exists_cleared_artinSchreier_of_pDvd, ?_⟩⟩
  rintro ⟨hnm, z, hz, b, hb_eq⟩
  obtain ⟨e, rfl⟩ := mem_nonnegPowersSet_iff.mp hz
  refine (hN_cod m n hm hn).mpr ⟨hnm, φ b / φ α ^ e, ?_⟩
  have hφ_eq := congrArg φ hb_eq
  simp only [map_mul, map_sub, map_pow] at hφ_eq
  set α' : LaurentSeries (PerfectClosure K p) := φ α
  set z' : LaurentSeries (PerfectClosure K p) := α' ^ e
  set b' : LaurentSeries (PerfectClosure K p) := φ b
  have hz'_ne : z' ≠ 0 := pow_ne_zero e hα'_ne
  have hm_ne : α' ^ (m * N) ≠ 0 := pow_ne_zero (m * N) hα'_ne
  have hn_ne : α' ^ (n * N) ≠ 0 := pow_ne_zero (n * N) hα'_ne
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero p hz'_ne) (mul_ne_zero hm_ne hn_ne))
  have hm_inv : α' ^ (-(m * N : ℤ)) * α' ^ (m * N) = 1 := by
    rw [← Nat.cast_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ hm_ne]
  have hn_inv : α' ^ (-(n * N : ℤ)) * α' ^ (n * N) = 1 := by
    rw [← Nat.cast_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ hn_ne]
  have hzp_div : (b' / z') ^ p * z' ^ p = b' ^ p := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero p hz'_ne)]
  have hz_div : (b' / z') * z' ^ p = b' * z' ^ (p - 1) := by
    rw [show z' ^ p = z' * z' ^ (p - 1) by rw [← pow_succ', Nat.sub_add_cancel hp.pos],
      ← mul_assoc, div_mul_cancel₀ _ hz'_ne]
  calc (α' ^ (-(m * N : ℤ)) - α' ^ (-(n * N : ℤ))) * (z' ^ p * (α' ^ (m * N) * α' ^ (n * N)))
      = z' ^ p * ((α' ^ (-(m * N : ℤ)) * α' ^ (m * N)) * α' ^ (n * N) -
          (α' ^ (-(n * N : ℤ)) * α' ^ (n * N)) * α' ^ (m * N)) := by ring
    _ = z' ^ p * (α' ^ (n * N) - α' ^ (m * N)) := by rw [hm_inv, hn_inv, one_mul, one_mul]
    _ = α' ^ (m * N) * α' ^ (n * N) * (b' ^ p - b' * z' ^ (p - 1)) := hφ_eq
    _ = α' ^ (m * N) * α' ^ (n * N) * ((b' / z') ^ p * z' ^ p - (b' / z') * z' ^ p) := by
        rw [hzp_div, hz_div]
    _ = ((b' / z') ^ p - b' / z') * (z' ^ p * (α' ^ (m * N) * α' ^ (n * N))) := by ring

end Papers.arxiv_2408_13900

end
