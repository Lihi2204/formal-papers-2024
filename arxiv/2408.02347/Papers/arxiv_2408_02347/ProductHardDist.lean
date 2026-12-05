module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs
public import Papers.arxiv_2408_02347.BinomUniformity

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paired Hard Distribution Family and Distance from Product Distributions (Lemma 5.2)

This file defines the paired anti-product distributions `ν_b` (`pairDist`) and `hardProductDist`
from Section 5 of `arXiv:2408.02347` and proves Lemma 5.2 (`lemma:sqrt-N-far-from-product`):
every draw from the hard family is strictly `(ε / 640)`-far from every product distribution over
`{0, 1}^n` for `n ≥ 420` and `0 < ε ≤ 1`.

## Main definitions

* `Papers.arxiv_2408_02347.pairDist`: pair distribution `ν_b` over `Bool × Bool` (`b ∈ {0, ±1}`).
* `Papers.arxiv_2408_02347.pairSplitEquiv`: equivalence decomposing `Fin n → Bool` into `n / 2`
  disjoint pairs plus `n % 2` trailing bits.
* `Papers.arxiv_2408_02347.pairedDist`, `Papers.arxiv_2408_02347.hardProductDist`:
  paired product-of-pairs distributions over `{0, 1}^n`.

## Main results

* `Papers.arxiv_2408_02347.pairedDist_zero`: setting every pair bias to `0` yields `unifBits n`.
* `Papers.arxiv_2408_02347.sqrt_n_far_from_product`: Lemma 5.2 (`lemma:sqrt-N-far-from-product`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib

/-! ### Pair distribution `ν_b` and paired hard family `hardProductDist` -/

private theorem pairWeight_nonneg {b : ℤ} (hb : b = 0 ∨ b = 1 ∨ b = -1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (xy : Bool × Bool) :
    0 ≤ if xy.1 = xy.2 then 1 / 4 + (b : ℝ) * δ else 1 / 4 - (b : ℝ) * δ := by
  rcases hb with rfl | rfl | rfl <;> split_ifs <;> push_cast <;> linarith

private theorem pairWeight_pos {b : ℤ} (hb : b = 0 ∨ b = 1 ∨ b = -1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 4) (xy : Bool × Bool) :
    0 < if xy.1 = xy.2 then 1 / 4 + (b : ℝ) * δ else 1 / 4 - (b : ℝ) * δ := by
  rcases hb with rfl | rfl | rfl <;> split_ifs <;> push_cast <;> linarith

/-- Pair distribution `ν_b` over `Bool × Bool` with bias `b ∈ {0, +1, -1}` and magnitude `δ`
(`main.tex:621-628`): `ν_b(00) = ν_b(11) = 1/4 + b δ`, `ν_b(01) = ν_b(10) = 1/4 - b δ`. -/
noncomputable def pairDist (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun xy : Bool × Bool =>
      ENNReal.ofReal (if xy.1 = xy.2 then 1 / 4 + (b : ℝ) * δ else 1 / 4 - (b : ℝ) * δ))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun xy _ => pairWeight_nonneg hb hδ0 hδ xy)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      norm_num)

/-- Pointwise `ENNReal` mass of `pairDist`. -/
theorem pairDist_apply (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (xy : Bool × Bool) :
    pairDist b hb δ hδ0 hδ xy =
      ENNReal.ofReal (if xy.1 = xy.2 then 1 / 4 + (b : ℝ) * δ else 1 / 4 - (b : ℝ) * δ) := by
  rfl

/-- Pointwise real mass of `pairDist`. -/
theorem pairDist_toReal (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (xy : Bool × Bool) :
    (pairDist b hb δ hδ0 hδ xy).toReal =
      if xy.1 = xy.2 then 1 / 4 + (b : ℝ) * δ else 1 / 4 - (b : ℝ) * δ := by
  rw [pairDist_apply, ENNReal.toReal_ofReal (pairWeight_nonneg hb hδ0 hδ xy)]

/-- When `δ < 1 / 4`, `pairDist` has full support on `Bool × Bool`. -/
theorem pairDist_mem_support (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 4) (xy : Bool × Bool) :
    xy ∈ (pairDist b hb δ hδ0 hδ.le).support := by
  rw [PMF.mem_support_iff, pairDist_apply]
  exact (ENNReal.ofReal_pos.mpr (pairWeight_pos hb hδ0 hδ xy)).ne'

private theorem pairDist_fst_marginal (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) :
    (pairDist b hb δ hδ0 hδ).map Prod.fst =
      bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ := by
  refine Cslib.Probability.PMF.ext_bool ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply]
  simp only [↓reduceIte, Bool.true_eq_false, add_zero, pairDist_apply]
  rw [← ENNReal.ofReal_add (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)
    (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)]
  congr 1; ring

private theorem pairDist_snd_marginal (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) :
    (pairDist b hb δ hδ0 hδ).map Prod.snd =
      bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ := by
  refine Cslib.Probability.PMF.ext_bool ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply]
  simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, add_zero, pairDist_apply]
  rw [← ENNReal.ofReal_add (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)
    (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)]
  congr 1; ring

private theorem pairDist_xor_marginal (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) :
    (pairDist b hb δ hδ0 hδ).map (fun xy => Bool.xor xy.1 xy.2) =
      bernoulliPMF (1 / 2 - 2 * (b : ℝ) * δ)
        (by rcases hb with rfl | rfl | rfl <;> push_cast <;> exact ⟨by linarith, by linarith⟩) := by
  refine Cslib.Probability.PMF.ext_bool ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply]
  simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true, add_zero, zero_add, pairDist_apply]
  rw [← ENNReal.ofReal_add (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)
    (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)]
  congr 1; ring

/-- Equivalence splitting `Fin n → Bool` into `n / 2` disjoint consecutive pairs plus `n % 2`
trailing bits. -/
def pairSplitEquiv (n : ℕ) :
    ((Fin (n / 2) → Bool × Bool) × (Fin (n % 2) → Bool)) ≃ (Fin n → Bool) where
  toFun p i :=
    if h : i.val / 2 < n / 2 then
      if i.val % 2 = 0 then (p.1 ⟨i.val / 2, h⟩).1 else (p.1 ⟨i.val / 2, h⟩).2
    else
      p.2 ⟨0, by omega⟩
  invFun x :=
    (fun j => (x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩),
     fun r => x ⟨2 * (n / 2) + r.val, by omega⟩)
  left_inv := by
    rintro ⟨ps, rem⟩
    ext j
    · have h2 : (2 * j.val) % 2 = 0 := by omega
      simp [h2]
    · have h3 : (2 * j.val + 1) / 2 = j.val := by omega
      simp [h3]
    · have hj_lt := j.isLt
      have hj0 : j = ⟨0, by omega⟩ := by ext; omega
      simp [hj0]
  right_inv := by
    intro x
    funext i
    dsimp only
    by_cases h : i.val / 2 < n / 2
    · rw [dite_eq_left h]
      by_cases he : i.val % 2 = 0
      · rw [ite_eq_left he]; congr 1; ext; dsimp only; omega
      · rw [ite_eq_right he]; congr 1; ext; dsimp only; omega
    · rw [dite_eq_right h]; congr 1; ext; dsimp only; omega

@[simp]
theorem pairSplitEquiv_apply_even (n : ℕ)
    (p : (Fin (n / 2) → Bool × Bool) × (Fin (n % 2) → Bool)) (j : Fin (n / 2)) :
    pairSplitEquiv n p ⟨2 * j.val, by omega⟩ = (p.1 j).1 := by
  dsimp only [pairSplitEquiv]
  have h2 : (2 * j.val) % 2 = 0 := by omega
  simp [h2]

@[simp]
theorem pairSplitEquiv_apply_odd (n : ℕ)
    (p : (Fin (n / 2) → Bool × Bool) × (Fin (n % 2) → Bool)) (j : Fin (n / 2)) :
    pairSplitEquiv n p ⟨2 * j.val + 1, by omega⟩ = (p.1 j).2 := by
  dsimp only [pairSplitEquiv]
  have h1 : (2 * j.val + 1) / 2 = j.val := by omega
  simp [h1]

@[simp]
theorem pairSplitEquiv_apply_rem (n : ℕ)
    (p : (Fin (n / 2) → Bool × Bool) × (Fin (n % 2) → Bool)) (r : Fin (n % 2)) :
    pairSplitEquiv n p ⟨2 * (n / 2) + r.val, by omega⟩ = p.2 r := by
  dsimp only [pairSplitEquiv]
  have hr_lt := r.isLt
  have hr0 : r = ⟨0, by omega⟩ := by ext; omega
  simp [hr0]

@[simp]
theorem pairSplitEquiv_symm_fst (n : ℕ) (x : Fin n → Bool) (j : Fin (n / 2)) :
    ((pairSplitEquiv n).symm x).1 j =
      (x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩) := by
  rfl

@[simp]
theorem pairSplitEquiv_symm_snd (n : ℕ) (x : Fin n → Bool) (r : Fin (n % 2)) :
    ((pairSplitEquiv n).symm x).2 r = x ⟨2 * (n / 2) + r.val, by omega⟩ := by
  rfl

/-- Paired distribution over `{0, 1}^n` whose `j`-th pair `(2j, 2j+1)` follows `pairDist (bs j) δ`,
with an independent uniform last bit when `n` is odd (`main.tex:630`). -/
noncomputable def pairedDist (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (bs : Fin (n / 2) → ℤ) (hbs : ∀ j, bs j = 0 ∨ bs j = 1 ∨ bs j = -1) :
    PMF (Fin n → Bool) :=
  ((productDist fun j => pairDist (bs j) (hbs j) δ hδ0 hδ).bind fun ps =>
    (unifBits (n % 2)).map fun rem => pairSplitEquiv n (ps, rem))

/-- Explicit bind formula for `pairedDist`. -/
theorem pairedDist_eq_bind (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (bs : Fin (n / 2) → ℤ) (hbs : ∀ j, bs j = 0 ∨ bs j = 1 ∨ bs j = -1) :
    pairedDist n δ hδ0 hδ bs hbs =
      (productDist fun j => pairDist (bs j) (hbs j) δ hδ0 hδ).bind fun ps =>
        (unifBits (n % 2)).map fun rem => pairSplitEquiv n (ps, rem) := by
  rfl

/-- Pointwise mass formula for `pairedDist`. -/
theorem pairedDist_apply (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (bs : Fin (n / 2) → ℤ) (hbs : ∀ j, bs j = 0 ∨ bs j = 1 ∨ bs j = -1) (x : Fin n → Bool) :
    pairedDist n δ hδ0 hδ bs hbs x =
      (∏ j : Fin (n / 2), pairDist (bs j) (hbs j) δ hδ0 hδ
        (x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩)) *
      ((2 : ENNReal) ^ (n % 2))⁻¹ := by
  unfold pairedDist
  set ps0 : Fin (n / 2) → Bool × Bool := ((pairSplitEquiv n).symm x).1
  set rem0 : Fin (n % 2) → Bool := ((pairSplitEquiv n).symm x).2
  rw [PMF.bind_apply, tsum_eq_single ps0]
  · rw [productDist_eq_pi, Cslib.Probability.PMF.pi_apply, PMF.map_apply, tsum_eq_single rem0]
    · have hEq : pairSplitEquiv n (ps0, rem0) = x := (pairSplitEquiv n).apply_symm_apply x
      rw [hEq, ite_eq_left rfl, unifBits_apply]
      rfl
    · intro rem hne
      refine ite_eq_right fun h => hne ?_
      have h2 := (pairSplitEquiv n).injective
        (h.symm.trans ((pairSplitEquiv n).apply_symm_apply x).symm)
      exact (Prod.mk.inj h2).2
  · intro ps hne
    have h0 : ((unifBits (n % 2)).map fun rem => pairSplitEquiv n (ps, rem)) x = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro rem
      refine ite_eq_right fun h => hne ?_
      have h2 := (pairSplitEquiv n).injective
        (h.symm.trans ((pairSplitEquiv n).apply_symm_apply x).symm)
      exact (Prod.mk.inj h2).1
    simp [h0]

/-- Setting every pair bias to `0` recovers the uniform distribution `unifBits n`. -/
theorem pairedDist_zero (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) :
    pairedDist n δ hδ0 hδ (fun _ => 0) (fun _ => Or.inl rfl) = unifBits n := by
  ext x
  rw [pairedDist_apply, unifBits_apply]
  have hpair : ∀ j : Fin (n / 2),
      pairDist 0 (Or.inl rfl) δ hδ0 hδ
        (x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩) = ((2 : ENNReal) ^ 2)⁻¹ := by
    intro j
    rw [pairDist_apply]
    simp only [Int.cast_zero, zero_mul, add_zero, sub_zero, ite_self]
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]
    norm_num
  simp_rw [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.inv_pow, ← pow_mul, ← ENNReal.mul_inv (Or.inl (by positivity))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ← pow_add,
    show 2 * (n / 2) + n % 2 = n by omega]

/-- Hard non-product distribution `μ_b` drawn from `𝒩` in Section 5 (`main.tex:630`):
pair `j` follows `ν_{sign(b_j)}` with bias `ε / √n`. -/
noncomputable def hardProductDist (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε / Real.sqrt n ≤ 1 / 4) (b : Fin (n / 2) → Bool) : PMF (Fin n → Bool) :=
  pairedDist n (ε / Real.sqrt n) (by positivity) hε
    (fun j => if b j then 1 else -1)
    (fun j => by cases b j <;> simp)

/-- Equation lemma relating `hardProductDist` to `pairedDist`. -/
theorem hardProductDist_eq_pairedDist (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε / Real.sqrt n ≤ 1 / 4) (b : Fin (n / 2) → Bool) :
    hardProductDist n ε hε0 hε b =
      pairedDist n (ε / Real.sqrt n) (by positivity) hε
        (fun j => if b j then 1 else -1) (fun j => by cases b j <;> simp) := by
  rfl

/-! ### Subadditivity of TV distance for product distributions and Lemma 5.2 -/

private theorem tvDist_productDist_le_sum : ∀ {k : ℕ} (p q : Fin k → PMF Bool),
    tvDist (productDist p) (productDist q) ≤ ∑ i : Fin k, tvDist (p i) (q i)
  | 0, p, q => by
    have heq : productDist p = productDist q := by
      ext x; simp [productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
    rw [heq, tvDist_eq_zero_iff.mpr rfl]
    simp
  | k + 1, p, q => by
    let consB : Bool → (Fin k → Bool) → (Fin (k + 1) → Bool) := fun a t => Fin.cons a t
    have hsplit : ∀ r : Fin (k + 1) → PMF Bool,
        productDist r = (r 0).bind fun a => (productDist (fun j => r j.succ)).map (consB a) := by
      intro r
      ext x
      rw [productDist_eq_pi, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ, PMF.bind_apply,
        tsum_eq_single (x 0)]
      · rw [PMF.map_apply, tsum_eq_single (Fin.tail x)]
        · rw [show consB (x 0) (Fin.tail x) = x from Fin.cons_self_tail x, ite_eq_left rfl,
            productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
          rfl
        · intro t ht
          exact ite_eq_right fun h => ht (by
            have h' : Fin.tail x = Fin.tail (consB (x 0) t) := congrArg Fin.tail h
            simpa [consB] using h'.symm)
      · intro a ha
        have h0 : ((productDist fun j => r j.succ).map (consB a)) x = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          exact fun t => ite_eq_right fun h => ha (by
            have h' : x 0 = consB a t 0 := congrFun h 0
            simpa [consB] using h'.symm)
        simp [h0]
    let mid : PMF (Fin (k + 1) → Bool) :=
      (q 0).bind fun a => (productDist (fun j => p j.succ)).map (consB a)
    have h1 : tvDist (productDist p) mid ≤ tvDist (p 0) (q 0) := by
      rw [hsplit p]
      exact tvDist_bind_le (p 0) (q 0) (fun a => (productDist (fun j => p j.succ)).map (consB a))
    have hcomm : ∀ (r : Fin k → PMF Bool),
        ((q 0).bind fun a => (productDist r).map (consB a)) =
          (productDist r).bind fun t => (q 0).map (fun a => consB a t) := by
      intro r
      change ((q 0).bind fun a => (productDist r).bind fun t => PMF.pure (consB a t)) =
        (productDist r).bind fun t => (q 0).bind fun a => PMF.pure (consB a t)
      exact PMF.bind_comm (q 0) (productDist r) (fun a t => PMF.pure (consB a t))
    have h2 : tvDist mid (productDist q) ≤
        tvDist (productDist (fun j => p j.succ)) (productDist (fun j => q j.succ)) := by
      rw [show mid = (productDist (fun j => p j.succ)).bind fun t =>
          (q 0).map (fun a => consB a t) from hcomm _,
        hsplit q, hcomm _]
      exact tvDist_bind_le _ _ (fun t => (q 0).map (fun a => consB a t))
    have ih := tvDist_productDist_le_sum (fun j => p j.succ) (fun j => q j.succ)
    have htri := tvDist_triangle (productDist p) mid (productDist q)
    rw [Fin.sum_univ_succ]
    linarith

private theorem tvDist_bool_bernoulli_half (μ : PMF Bool) :
    tvDist μ (bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩) =
      |(μ true).toReal - 1 / 2| := by
  rw [tvDist_eq_sum, Fintype.sum_bool, bernoulliPMF_true_toReal, bernoulliPMF_false_toReal,
    Cslib.Probability.PMF.toReal_false_eq_one_sub μ]
  have h : |(1 - (μ true).toReal) - (1 - 1 / 2)| = |(μ true).toReal - 1 / 2| := by
    rw [show (1 - (μ true).toReal) - (1 - 1 / 2) = -((μ true).toReal - 1 / 2) by ring, abs_neg]
  rw [h]; ring

/-- Projecting `productDist μs` along an injective index map `idx : Fin m → Fin n` and applying
a coordinate map `f : α → Bool` yields `productDist (fun r => (μs (idx r)).map f)`. -/
private theorem productDist_map_inj_fn {n m : ℕ} {α : Type} [Finite α]
    (μs : Fin n → PMF α) (idx : Fin m → Fin n) (hinj : Function.Injective idx)
    (f : α → Bool) :
    (productDist μs).map (fun x r => f (x (idx r))) =
      productDist (fun r => (μs (idx r)).map f) := by
  classical
  let := Fintype.ofFinite α
  ext y
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
  let g : Fin n → α → ENNReal := fun i a =>
    if h : ∃ r : Fin m, idx r = i then
      if f a = y h.choose then μs i a else 0
    else
      μs i a
  trans (∑ x : Fin n → α, ∏ i : Fin n, g i (x i))
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hy : y = fun r => f (x (idx r))
    · rw [ite_eq_left hy]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [g]
      by_cases hex : ∃ r : Fin m, idx r = i
      · rw [dite_eq_left hex]
        have hEq : f (x i) = y hex.choose := by simp [hy, hex.choose_spec]
        rw [ite_eq_left hEq]
      · rw [dite_eq_right hex]
    · rw [ite_eq_right hy]
      symm
      have hne : ∃ r : Fin m, f (x (idx r)) ≠ y r := by
        by_contra hall; push Not at hall
        exact hy (funext fun r => (hall r).symm)
      obtain ⟨r, hr⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ (idx r)) ?_
      dsimp only [g]
      have hex : ∃ r' : Fin m, idx r' = idx r := ⟨r, rfl⟩
      rw [dite_eq_left hex]
      have hch : hex.choose = r := hinj hex.choose_spec
      rw [hch, ite_eq_right hr]
  calc ∑ x : Fin n → α, ∏ i : Fin n, g i (x i)
    _ = ∏ i : Fin n, ∑ a : α, g i a := (Fintype.prod_sum g).symm
    _ = ∏ i ∈ Finset.univ.image idx, ∑ a : α, g i a := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hnot : ¬∃ r : Fin m, idx r = i := by
          rintro ⟨r, rfl⟩; exact hi (Finset.mem_image_of_mem idx (Finset.mem_univ r))
        have hgi : ∀ a : α, g i a = μs i a := fun a => by simp [g, hnot]
        simp_rw [hgi]
        have hts := PMF.tsum_coe (μs i); rwa [tsum_fintype] at hts
    _ = ∏ r : Fin m, ∑ a : α, g (idx r) a := by
        rw [Finset.prod_image (fun r₁ _ r₂ _ h => hinj h)]
    _ = ∏ r : Fin m, ((μs (idx r)).map f) (y r) := by
        refine Finset.prod_congr rfl fun r _ => ?_
        have hex : ∃ r' : Fin m, idx r' = idx r := ⟨r, rfl⟩
        have hch : hex.choose = r := hinj hex.choose_spec
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [g]
        rw [dite_eq_left hex, hch]
        by_cases heq : f a = y r
        · rw [ite_eq_left heq, ite_eq_left heq.symm]
        · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]

/-- Projecting `productDist μs` along an injective index map `idx : Fin m → Fin n` gives
`productDist (fun r => μs (idx r))`. -/
private theorem productDist_map_subcoords {n m : ℕ} (μs : Fin n → PMF Bool)
    (idx : Fin m → Fin n) (hinj : Function.Injective idx) :
    (productDist μs).map (fun x r => x (idx r)) = productDist (fun r => μs (idx r)) := by
  simpa [PMF.map_id] using productDist_map_inj_fn μs idx hinj id

/-- Mapping a paired distribution over disjoint pair indices `idx : Fin m → Fin (n / 2)` by a
pair-level function `f : Bool × Bool → Bool` produces `productDist` of the mapped pair laws. -/
private theorem pairedDist_map_pairs {n m : ℕ} (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (bs : Fin (n / 2) → ℤ) (hbs : ∀ j, bs j = 0 ∨ bs j = 1 ∨ bs j = -1)
    (idx : Fin m → Fin (n / 2)) (hinj : Function.Injective idx)
    (f : Bool × Bool → Bool) :
    (pairedDist n δ hδ0 hδ bs hbs).map
        (fun x r => f (x ⟨2 * (idx r).val, by omega⟩, x ⟨2 * (idx r).val + 1, by omega⟩)) =
      productDist (fun r => (pairDist (bs (idx r)) (hbs (idx r)) δ hδ0 hδ).map f) := by
  have hcomp :
      (pairedDist n δ hδ0 hδ bs hbs).map
        (fun x r => f (x ⟨2 * (idx r).val, by omega⟩, x ⟨2 * (idx r).val + 1, by omega⟩)) =
      (productDist fun j => pairDist (bs j) (hbs j) δ hδ0 hδ).map
        (fun ps r => f (ps (idx r))) := by
    unfold pairedDist
    rw [PMF.map_bind]
    have hinner : ∀ ps : Fin (n / 2) → Bool × Bool,
        ((unifBits (n % 2)).map (fun rem => pairSplitEquiv n (ps, rem))).map
          (fun x r => f (x ⟨2 * (idx r).val, by omega⟩, x ⟨2 * (idx r).val + 1, by omega⟩)) =
        PMF.pure (fun r => f (ps (idx r))) := by
      intro ps
      rw [PMF.map_comp]
      have hconst : ((fun x r => f (x ⟨2 * (idx r).val, by omega⟩,
            x ⟨2 * (idx r).val + 1, by omega⟩)) ∘ fun rem => pairSplitEquiv n (ps, rem)) =
          Function.const _ (fun r => f (ps (idx r))) := by
        funext rem r
        simp [pairSplitEquiv_apply_even, pairSplitEquiv_apply_odd]
      rw [hconst, PMF.map_const]
    simp_rw [hinner]
    rfl
  rw [hcomp]
  exact productDist_map_inj_fn (fun j => pairDist (bs j) (hbs j) δ hδ0 hδ) idx hinj f

/-- Mapping a product distribution `productDist μs` by pair XOR on disjoint pairs
`idx : Fin m → Fin (n / 2)` yields a product distribution of independent bit XORs. -/
private theorem productDist_map_pairXor {n m : ℕ} (μs : Fin n → PMF Bool)
    (idx : Fin m → Fin (n / 2)) (hinj : Function.Injective idx) :
    (productDist μs).map
        (fun x r => Bool.xor (x ⟨2 * (idx r).val, by omega⟩) (x ⟨2 * (idx r).val + 1, by omega⟩)) =
      productDist (fun r =>
        (μs ⟨2 * (idx r).val, by omega⟩).bind fun a =>
          (μs ⟨2 * (idx r).val + 1, by omega⟩).map fun c => Bool.xor a c) := by
  classical
  let μpair : Fin (n / 2) → PMF (Bool × Bool) := fun j =>
    (μs ⟨2 * j.val, by omega⟩).bind fun a => (μs ⟨2 * j.val + 1, by omega⟩).map fun c => (a, c)
  have hprod_eq : productDist μs =
      (productDist μpair).bind fun ps =>
        (productDist fun r : Fin (n % 2) => μs ⟨2 * (n / 2) + r.val, by omega⟩).map
          fun rem => pairSplitEquiv n (ps, rem) := by
    ext x
    set ps0 := ((pairSplitEquiv n).symm x).1
    set rem0 := ((pairSplitEquiv n).symm x).2
    rw [PMF.bind_apply, tsum_eq_single ps0]
    · rw [PMF.map_apply, tsum_eq_single rem0]
      · have hEq : pairSplitEquiv n (ps0, rem0) = x := (pairSplitEquiv n).apply_symm_apply x
        rw [hEq, ite_eq_left rfl, productDist_eq_pi, productDist_eq_pi, productDist_eq_pi,
          Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
          Cslib.Probability.PMF.pi_apply]
        have hpair_apply : ∀ j : Fin (n / 2),
            μpair j (ps0 j) =
              μs ⟨2 * j.val, by omega⟩ (x ⟨2 * j.val, by omega⟩) *
                μs ⟨2 * j.val + 1, by omega⟩ (x ⟨2 * j.val + 1, by omega⟩) := by
          intro j
          dsimp only [μpair, ps0, pairSplitEquiv]
          rw [PMF.bind_apply, tsum_eq_single (x ⟨2 * j.val, by omega⟩)]
          · rw [PMF.map_apply, tsum_eq_single (x ⟨2 * j.val + 1, by omega⟩)]
            · simp
            · intro c hc; exact ite_eq_right fun h => hc (Prod.mk.inj h).2.symm
          · intro a ha
            have h0 : ((μs ⟨2 * j.val + 1, by omega⟩).map (a, ·))
                (x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩) = 0 := by
              rw [PMF.map_apply, tsum_eq_zero_iff]
              exact fun c => ite_eq_right fun h => ha (Prod.mk.inj h).1.symm
            simp [h0]
        simp_rw [hpair_apply]
        have hrem_apply : ∀ r : Fin (n % 2),
            μs ⟨2 * (n / 2) + r.val, by omega⟩ (rem0 r) =
              μs ⟨2 * (n / 2) + r.val, by omega⟩ (x ⟨2 * (n / 2) + r.val, by omega⟩) :=
          fun _ => rfl
        simp_rw [hrem_apply]
        have hpair_prod : (∏ j : Fin (n / 2),
            μs ⟨2 * j.val, by omega⟩ (x ⟨2 * j.val, by omega⟩) *
              μs ⟨2 * j.val + 1, by omega⟩ (x ⟨2 * j.val + 1, by omega⟩)) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 2 * (n / 2)), μs i (x i) := by
          rw [Finset.prod_mul_distrib]
          have heven : (∏ j : Fin (n / 2), μs ⟨2 * j.val, by omega⟩ (x ⟨2 * j.val, by omega⟩)) =
              ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 2 * (n / 2) ∧ i.val % 2 = 0),
                μs i (x i) := by
            refine Finset.prod_bij (fun j _ => ⟨2 * j.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro j _; simp
            · intro j₁ _ j₂ _ h; ext; have hv := congrArg Fin.val h; dsimp only at hv; omega
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
            · intro _ _; rfl
          have hodd : (∏ j : Fin (n / 2),
              μs ⟨2 * j.val + 1, by omega⟩ (x ⟨2 * j.val + 1, by omega⟩)) =
              ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 2 * (n / 2) ∧ i.val % 2 ≠ 0),
                μs i (x i) := by
            refine Finset.prod_bij (fun j _ => ⟨2 * j.val + 1, by omega⟩) ?_ ?_ ?_ ?_
            · intro j _; simp; omega
            · intro j₁ _ j₂ _ h; ext; have hv := congrArg Fin.val h; dsimp only at hv; omega
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
            · intro _ _; rfl
          rw [heven, hodd, ← Finset.prod_union]
          · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]; tauto
          · rw [Finset.disjoint_left]
            intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact h2.2 h1.2
        have hrem_prod : (∏ r : Fin (n % 2),
            μs ⟨2 * (n / 2) + r.val, by omega⟩ (x ⟨2 * (n / 2) + r.val, by omega⟩)) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * (n / 2)), μs i (x i) := by
          refine Finset.prod_bij (fun r _ => ⟨2 * (n / 2) + r.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro r _; simp
          · intro r₁ _ r₂ _ h; ext; have hv := congrArg Fin.val h; dsimp only at hv; omega
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val - 2 * (n / 2), by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
          · intro _ _; rfl
        rw [hpair_prod, hrem_prod, Finset.prod_filter_mul_prod_filter_not]
      · intro rem hne
        refine ite_eq_right fun h => hne ?_
        have h2 := (pairSplitEquiv n).injective
          (h.symm.trans ((pairSplitEquiv n).apply_symm_apply x).symm)
        exact (Prod.mk.inj h2).2
    · intro ps hne
      have h0 : ((productDist fun r : Fin (n % 2) =>
          μs ⟨2 * (n / 2) + r.val, by omega⟩).map fun rem => pairSplitEquiv n (ps, rem)) x = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro rem
        refine ite_eq_right fun h => hne ?_
        have h2 := (pairSplitEquiv n).injective
          (h.symm.trans ((pairSplitEquiv n).apply_symm_apply x).symm)
        exact (Prod.mk.inj h2).1
      simp [h0]
  rw [hprod_eq, PMF.map_bind]
  have hinner : ∀ ps : Fin (n / 2) → Bool × Bool,
      ((productDist fun r : Fin (n % 2) => μs ⟨2 * (n / 2) + r.val, by omega⟩).map
        fun rem => pairSplitEquiv n (ps, rem)).map
        (fun x r => Bool.xor (x ⟨2 * (idx r).val, by omega⟩)
          (x ⟨2 * (idx r).val + 1, by omega⟩)) =
      PMF.pure (fun r => Bool.xor (ps (idx r)).1 (ps (idx r)).2) := by
    intro ps
    rw [PMF.map_comp]
    have hconst : ((fun x r => Bool.xor (x ⟨2 * (idx r).val, by omega⟩)
          (x ⟨2 * (idx r).val + 1, by omega⟩)) ∘ fun rem => pairSplitEquiv n (ps, rem)) =
        Function.const _ (fun r => Bool.xor (ps (idx r)).1 (ps (idx r)).2) := by
      funext rem r
      dsimp only [Function.comp_apply, Function.const_apply, pairSplitEquiv]
      have h2 : (2 * (idx r).val) % 2 = 0 := by omega
      have h5 : (2 * (idx r).val + 1) / 2 = (idx r).val := by omega
      have h6 : (2 * (idx r).val) / 2 = (idx r).val := by omega
      simp [h2, h5, h6]
    rw [hconst, PMF.map_const]
  simp_rw [hinner]
  change (productDist μpair).map (fun ps r => Bool.xor (ps (idx r)).1 (ps (idx r)).2) = _
  rw [productDist_map_inj_fn μpair idx hinj (fun ab => Bool.xor ab.1 ab.2)]
  congr 1; funext r
  dsimp only [μpair]
  rw [PMF.map_bind]
  congr 1; funext a
  rw [PMF.map_comp]; rfl

private theorem xor_bernoulli_bias (μ₁ μ₂ : PMF Bool) :
    (((μ₁.bind fun a => μ₂.map fun c => Bool.xor a c) true).toReal - 1 / 2) =
      -2 * (((μ₁ true).toReal - 1 / 2) * ((μ₂ true).toReal - 1 / 2)) := by
  rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  have hmap_true : ((μ₂.map (Bool.xor true)) true).toReal = 1 - (μ₂ true).toReal := by
    have h1 : (μ₂.map (Bool.xor true)) true = μ₂ false := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
    rw [h1, Cslib.Probability.PMF.toReal_false_eq_one_sub μ₂]
  have hmap_false : ((μ₂.map (Bool.xor false)) true).toReal = (μ₂ true).toReal := by
    have h1 : (μ₂.map (Bool.xor false)) true = μ₂ true := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
    rw [h1]
  rw [hmap_true, hmap_false, Cslib.Probability.PMF.toReal_false_eq_one_sub μ₁]
  ring

/-- **Lemma 5.2** (`lemma:sqrt-N-far-from-product`, `main.tex:634, 745-791`):
for `n ≥ 420`, `0 < ε ≤ 1`, and every sign vector `b : Fin (n / 2) → Bool`, the distribution
`hardProductDist n ε ... b` is strictly `(ε / 640)`-far from every product distribution over
`{0, 1}^n`. -/
theorem sqrt_n_far_from_product {n : ℕ} (hn : 420 ≤ n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (b : Fin (n / 2) → Bool) {τ : PMF (Fin n → Bool)}
    (hτ : τ ∈ ProductProperty n (fun _ => Bool)) :
    have hδ_le : ε / Real.sqrt n ≤ 1 / 4 := by
      have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 400 ≤ n by omega)
      have h20 : (20 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      rw [div_le_iff₀ (by positivity)]; linarith
    ε / 640 < tvDist (hardProductDist n ε hε_pos.le hδ_le b) τ := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h20 : (20 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 400 ≤ n by omega)
    linarith
  have hδ_le : ε / Real.sqrt n ≤ 1 / 4 := by rw [div_le_iff₀ hsqn_pos]; linarith
  obtain ⟨μs, rfl⟩ := mem_productProperty_iff.mp hτ
  let t : ℝ := ε / (15 * Real.sqrt n)
  have ht_pos : 0 < t := by positivity
  let I0 : Finset (Fin (n / 2)) := Finset.univ.filter fun j =>
    t < |((μs ⟨2 * j.val, by omega⟩) true).toReal - 1 / 2|
  let I1 : Finset (Fin (n / 2)) := Finset.univ.filter fun j =>
    t < |((μs ⟨2 * j.val + 1, by omega⟩) true).toReal - 1 / 2|
  let I2 : Finset (Fin (n / 2)) := Finset.univ \ (I0 ∪ I1)
  have hcard_ge : n / 2 ≤ I0.card + I1.card + I2.card := by
    have hsub : (Finset.univ : Finset (Fin (n / 2))) ⊆ I0 ∪ I1 ∪ I2 := by
      intro j _; by_cases h : j ∈ I0 ∪ I1 <;> simp [I2]
    calc n / 2 = (Finset.univ : Finset (Fin (n / 2))).card := by simp
      _ ≤ (I0 ∪ I1 ∪ I2).card := Finset.card_le_card hsub
      _ ≤ (I0 ∪ I1).card + I2.card := Finset.card_union_le _ _
      _ ≤ I0.card + I1.card + I2.card := by linarith [Finset.card_union_le I0 I1]
  have hcases : (70 ≤ I0.card ∧ n / 2 ≤ 3 * I0.card) ∨
      (70 ≤ I1.card ∧ n / 2 ≤ 3 * I1.card) ∨
      (70 ≤ I2.card ∧ n / 2 ≤ 3 * I2.card) := by
    omega
  have hsqrt_ratio : ∀ {m : ℕ}, 70 ≤ m → n / 2 ≤ 3 * m → (n : ℝ) ≤ 7 * (m : ℝ) := by
    intro m hm h3m
    have hnat : n ≤ 7 * m := by omega
    exact_mod_cast hnat
  rcases hcases with ⟨hI0_70, hI0_3⟩ | ⟨hI1_70, hI1_3⟩ | ⟨hI2_70, hI2_3⟩
  · -- Case I: |I0| ≥ 70 and 3 |I0| ≥ n / 2
    let e : Fin I0.card ≃ I0 := (Fintype.equivFinOfCardEq (Fintype.card_coe I0)).symm
    let idxPair : Fin I0.card → Fin (n / 2) := fun r => (e r).val
    have hinjPair : Function.Injective idxPair := fun r₁ r₂ h => e.injective (Subtype.ext h)
    let idxBit : Fin I0.card → Fin n := fun r => ⟨2 * (idxPair r).val, by omega⟩
    have hinjBit : Function.Injective idxBit := fun r₁ r₂ h =>
      hinjPair (by ext; have hv := congrArg Fin.val h; dsimp only [idxBit] at hv; omega)
    let proj : (Fin n → Bool) → (Fin I0.card → Bool) := fun x r => x (idxBit r)
    have hμ_proj : (hardProductDist n ε hε_pos.le hδ_le b).map proj = unifBits I0.card := by
      have h1 := pairedDist_map_pairs (ε / Real.sqrt n) (by positivity) hδ_le
        (fun j => if b j then 1 else -1) (fun j => by cases b j <;> simp) idxPair hinjPair Prod.fst
      change (hardProductDist n ε hε_pos.le hδ_le b).map proj = _ at h1
      rw [h1, unifBits_eq_productDist]
      congr 1; funext r; exact pairDist_fst_marginal _ _ _ _ _
    have hτ_proj : (productDist μs).map proj = productDist (fun r => μs (idxBit r)) :=
      productDist_map_subcoords μs idxBit hinjBit
    have hm_le : I0.card ≤ n := le_trans (by simpa using Finset.card_le_univ I0) (by omega)
    have ht_lt : t < 1 / (4 * Real.sqrt I0.card) := by
      have hm_pos : (0 : ℝ) < (I0.card : ℝ) := by exact_mod_cast (show 0 < I0.card by omega)
      have hsq_le : Real.sqrt I0.card ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hm_le)
      rw [lt_div_iff₀ (by positivity)]
      dsimp only [t]
      have hmul : ε / (15 * Real.sqrt n) * (4 * Real.sqrt I0.card) ≤ 4 / 15 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hbias : ∀ r : Fin I0.card,
        t ≤ |((coordMarginal (productDist fun r => μs (idxBit r)) r) true).toReal - 1 / 2| := by
      intro r
      rw [coordMarginal_productDist]
      exact le_of_lt (Finset.mem_filter.mp (e r).property).2
    have hlb := marginal_ratio_to_dtv hI0_70 ht_pos ht_lt (mem_productProperty_iff.mpr ⟨_, rfl⟩)
      hbias
    have hdp := tvDist_map_le (hardProductDist n ε hε_pos.le hδ_le b) (productDist μs) proj
    rw [hμ_proj, hτ_proj, tvDist_comm] at hdp
    have h7 : (n : ℝ) ≤ 7 * (I0.card : ℝ) := hsqrt_ratio hI0_70 hI0_3
    have hsq7 : Real.sqrt n ≤ Real.sqrt 7 * Real.sqrt I0.card := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h7
    have hsq7_lt : Real.sqrt 7 < 640 / 240 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq_pos : 0 < Real.sqrt I0.card :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < I0.card by omega))
    have hcoeff : 240 * Real.sqrt n < 640 * Real.sqrt I0.card := by nlinarith
    have hstep : ε / 640 < (1 / 16 : ℝ) * t * Real.sqrt I0.card := by
      have h1 : (1 / 16 : ℝ) * t * Real.sqrt I0.card =
          ε * Real.sqrt I0.card / (240 * Real.sqrt n) := by dsimp only [t]; ring
      rw [h1, div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  · -- Case II: |I1| ≥ 70 and 3 |I1| ≥ n / 2
    let e : Fin I1.card ≃ I1 := (Fintype.equivFinOfCardEq (Fintype.card_coe I1)).symm
    let idxPair : Fin I1.card → Fin (n / 2) := fun r => (e r).val
    have hinjPair : Function.Injective idxPair := fun r₁ r₂ h => e.injective (Subtype.ext h)
    let idxBit : Fin I1.card → Fin n := fun r => ⟨2 * (idxPair r).val + 1, by omega⟩
    have hinjBit : Function.Injective idxBit := fun r₁ r₂ h =>
      hinjPair (by ext; have hv := congrArg Fin.val h; dsimp only [idxBit] at hv; omega)
    let proj : (Fin n → Bool) → (Fin I1.card → Bool) := fun x r => x (idxBit r)
    have hμ_proj : (hardProductDist n ε hε_pos.le hδ_le b).map proj = unifBits I1.card := by
      have h1 := pairedDist_map_pairs (ε / Real.sqrt n) (by positivity) hδ_le
        (fun j => if b j then 1 else -1) (fun j => by cases b j <;> simp) idxPair hinjPair Prod.snd
      change (hardProductDist n ε hε_pos.le hδ_le b).map proj = _ at h1
      rw [h1, unifBits_eq_productDist]
      congr 1; funext r; exact pairDist_snd_marginal _ _ _ _ _
    have hτ_proj : (productDist μs).map proj = productDist (fun r => μs (idxBit r)) :=
      productDist_map_subcoords μs idxBit hinjBit
    have hm_le : I1.card ≤ n := le_trans (by simpa using Finset.card_le_univ I1) (by omega)
    have ht_lt : t < 1 / (4 * Real.sqrt I1.card) := by
      have hm_pos : (0 : ℝ) < (I1.card : ℝ) := by exact_mod_cast (show 0 < I1.card by omega)
      have hsq_le : Real.sqrt I1.card ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hm_le)
      rw [lt_div_iff₀ (by positivity)]
      dsimp only [t]
      have hmul : ε / (15 * Real.sqrt n) * (4 * Real.sqrt I1.card) ≤ 4 / 15 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hbias : ∀ r : Fin I1.card,
        t ≤ |((coordMarginal (productDist fun r => μs (idxBit r)) r) true).toReal - 1 / 2| := by
      intro r
      rw [coordMarginal_productDist]
      exact le_of_lt (Finset.mem_filter.mp (e r).property).2
    have hlb := marginal_ratio_to_dtv hI1_70 ht_pos ht_lt (mem_productProperty_iff.mpr ⟨_, rfl⟩)
      hbias
    have hdp := tvDist_map_le (hardProductDist n ε hε_pos.le hδ_le b) (productDist μs) proj
    rw [hμ_proj, hτ_proj, tvDist_comm] at hdp
    have h7 : (n : ℝ) ≤ 7 * (I1.card : ℝ) := hsqrt_ratio hI1_70 hI1_3
    have hsq7 : Real.sqrt n ≤ Real.sqrt 7 * Real.sqrt I1.card := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h7
    have hsq7_lt : Real.sqrt 7 < 640 / 240 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq_pos : 0 < Real.sqrt I1.card :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < I1.card by omega))
    have hcoeff : 240 * Real.sqrt n < 640 * Real.sqrt I1.card := by nlinarith
    have hstep : ε / 640 < (1 / 16 : ℝ) * t * Real.sqrt I1.card := by
      have h1 : (1 / 16 : ℝ) * t * Real.sqrt I1.card =
          ε * Real.sqrt I1.card / (240 * Real.sqrt n) := by dsimp only [t]; ring
      rw [h1, div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  · -- Case III: |I2| ≥ 70 and 3 |I2| ≥ n / 2
    let e : Fin I2.card ≃ I2 := (Fintype.equivFinOfCardEq (Fintype.card_coe I2)).symm
    let idxPair : Fin I2.card → Fin (n / 2) := fun r => (e r).val
    have hinjPair : Function.Injective idxPair := fun r₁ r₂ h => e.injective (Subtype.ext h)
    let projXor : (Fin n → Bool) → (Fin I2.card → Bool) := fun x r =>
      Bool.xor (x ⟨2 * (idxPair r).val, by omega⟩) (x ⟨2 * (idxPair r).val + 1, by omega⟩)
    have hμ_proj : (hardProductDist n ε hε_pos.le hδ_le b).map projXor =
        productDist (fun r =>
          (pairDist (if b (idxPair r) then 1 else -1) (by cases b (idxPair r) <;> simp)
            (ε / Real.sqrt n) (by positivity) hδ_le).map (fun ab => Bool.xor ab.1 ab.2)) :=
      pairedDist_map_pairs (ε / Real.sqrt n) (by positivity) hδ_le
        (fun j => if b j then 1 else -1) (fun j => by cases b j <;> simp) idxPair hinjPair
        (fun ab => Bool.xor ab.1 ab.2)
    have hτ_proj : (productDist μs).map projXor =
        productDist (fun r =>
          (μs ⟨2 * (idxPair r).val, by omega⟩).bind fun a =>
            (μs ⟨2 * (idxPair r).val + 1, by omega⟩).map fun c => Bool.xor a c) :=
      productDist_map_pairXor μs idxPair hinjPair
    have hm_le_half : 2 * I2.card ≤ n := by
      have := Finset.card_le_univ I2
      simp only [Fintype.card_fin] at this
      omega
    have hm_pos : (0 : ℝ) < (I2.card : ℝ) := by exact_mod_cast (show 0 < I2.card by omega)
    have hτ_close : tvDist ((productDist μs).map projXor) (unifBits I2.card) ≤ ε / 225 := by
      rw [hτ_proj, unifBits_eq_productDist]
      calc tvDist _ _ ≤ ∑ r : Fin I2.card,
            tvDist ((μs ⟨2 * (idxPair r).val, by omega⟩).bind fun a =>
                (μs ⟨2 * (idxPair r).val + 1, by omega⟩).map fun c => Bool.xor a c)
              (bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩) :=
            tvDist_productDist_le_sum _ _
        _ ≤ ∑ _r : Fin I2.card, (2 * ε ^ 2 / (225 * (n : ℝ))) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [tvDist_bool_bernoulli_half, xor_bernoulli_bias, abs_mul, abs_mul,
              show |(-2 : ℝ)| = 2 by norm_num]
            have hmem2 : idxPair r ∈ I2 := (e r).property
            have hnot0 : idxPair r ∉ I0 := fun hc =>
              (Finset.mem_sdiff.mp hmem2).2 (Finset.mem_union_left _ hc)
            have hnot1 : idxPair r ∉ I1 := fun hc =>
              (Finset.mem_sdiff.mp hmem2).2 (Finset.mem_union_right _ hc)
            have hb0 : |((μs ⟨2 * (idxPair r).val, by omega⟩) true).toReal - 1 / 2| ≤ t := by
              simpa [I0] using hnot0
            have hb1 : |((μs ⟨2 * (idxPair r).val + 1, by omega⟩) true).toReal - 1 / 2| ≤ t := by
              simpa [I1] using hnot1
            have hprod : |((μs ⟨2 * (idxPair r).val, by omega⟩) true).toReal - 1 / 2| *
                |((μs ⟨2 * (idxPair r).val + 1, by omega⟩) true).toReal - 1 / 2| ≤ t ^ 2 := by
              rw [sq]; exact mul_le_mul hb0 hb1 (abs_nonneg _) (le_of_lt ht_pos)
            have ht2 : 2 * t ^ 2 = 2 * ε ^ 2 / (225 * (n : ℝ)) := by
              dsimp only [t]
              rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
              ring
            linarith
        _ = (I2.card : ℝ) * (2 * ε ^ 2 / (225 * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((n : ℝ) / 2) * (2 * ε ^ 2 / (225 * (n : ℝ))) := by
            have hmR : (I2.card : ℝ) ≤ (n : ℝ) / 2 := by
              have : (2 : ℝ) * (I2.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_half
              linarith
            exact mul_le_mul_of_nonneg_right hmR (by positivity)
        _ = ε ^ 2 / 225 := by field_simp
        _ ≤ ε / 225 := by nlinarith
    let δ3 : ℝ := ε / (3 * Real.sqrt n)
    have hδ3_pos : 0 < δ3 := by positivity
    have hδ3_lt : δ3 < 1 / (4 * Real.sqrt I2.card) := by
      rw [lt_div_iff₀ (by positivity)]
      have hsq : (δ3 * (4 * Real.sqrt I2.card)) ^ 2 < 1 ^ 2 := by
        have hcalc : (δ3 * (4 * Real.sqrt I2.card)) ^ 2 =
            16 * ε ^ 2 * (I2.card : ℝ) / (9 * (n : ℝ)) := by
          dsimp only [δ3]
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos),
            Real.sq_sqrt (le_of_lt hm_pos)]
          ring
        rw [hcalc, div_lt_iff₀ (by positivity)]
        have hmR : 2 * (I2.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_half
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have h16 : 16 * ε ^ 2 * (I2.card : ℝ) ≤ 16 * (I2.card : ℝ) := by nlinarith
        linarith
      nlinarith [show 0 ≤ δ3 * (4 * Real.sqrt I2.card) by positivity]
    have hμ_bias : ∀ r : Fin I2.card,
        δ3 ≤ |((coordMarginal ((hardProductDist n ε hε_pos.le hδ_le b).map projXor) r)
          true).toReal - 1 / 2| := by
      intro r
      rw [hμ_proj, coordMarginal_productDist, pairDist_xor_marginal, bernoulliPMF_true_toReal]
      cases b (idxPair r)
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rw [show 1 / 2 - 2 * -1 * (ε / Real.sqrt n) - 1 / 2 = 2 * (ε / Real.sqrt n) by ring,
          abs_of_pos (by positivity)]
        dsimp only [δ3]
        have : 0 < ε / Real.sqrt n := by positivity
        linarith [show ε / (3 * Real.sqrt n) = (1 / 3 : ℝ) * (ε / Real.sqrt n) by ring]
      · simp only [↓reduceIte, Int.cast_one]
        rw [show 1 / 2 - 2 * 1 * (ε / Real.sqrt n) - 1 / 2 = -(2 * (ε / Real.sqrt n)) by ring,
          abs_neg, abs_of_pos (by positivity)]
        dsimp only [δ3]
        have : 0 < ε / Real.sqrt n := by positivity
        linarith [show ε / (3 * Real.sqrt n) = (1 / 3 : ℝ) * (ε / Real.sqrt n) by ring]
    have hμ_prod : (hardProductDist n ε hε_pos.le hδ_le b).map projXor ∈
        ProductProperty I2.card (fun _ => Bool) :=
      mem_productProperty_iff.mpr ⟨_, hμ_proj⟩
    have hμ_far := marginal_ratio_to_dtv hI2_70 hδ3_pos hδ3_lt hμ_prod hμ_bias
    have h7 : (n : ℝ) ≤ 7 * (I2.card : ℝ) := hsqrt_ratio hI2_70 hI2_3
    have hsq7 : Real.sqrt n ≤ Real.sqrt 7 * Real.sqrt I2.card := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h7
    have hsq7_lt : Real.sqrt 7 < 128 / 48 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq_pos : 0 < Real.sqrt I2.card := Real.sqrt_pos.mpr hm_pos
    have hcoeff : 48 * Real.sqrt n < 128 * Real.sqrt I2.card := by nlinarith
    have hμ_128 : ε / 128 <
        tvDist ((hardProductDist n ε hε_pos.le hδ_le b).map projXor) (unifBits I2.card) := by
      have h1 : (1 / 16 : ℝ) * δ3 * Real.sqrt I2.card =
          ε * Real.sqrt I2.card / (48 * Real.sqrt n) := by dsimp only [δ3]; ring
      have h2 : ε / 128 < ε * Real.sqrt I2.card / (48 * Real.sqrt n) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
    have hdp := tvDist_map_le (hardProductDist n ε hε_pos.le hδ_le b) (productDist μs) projXor
    have htri := tvDist_triangle
      ((hardProductDist n ε hε_pos.le hδ_le b).map projXor)
      ((productDist μs).map projXor) (unifBits I2.card)
    linarith

end Papers.arxiv_2408_02347
