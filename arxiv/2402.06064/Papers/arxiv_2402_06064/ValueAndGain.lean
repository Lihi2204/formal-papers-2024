module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Pusceddu, Massimo Bartoletti,
   "Formalizing Automated Market Makers in the Lean 4 Theorem Prover", arXiv:2402.06064,
   https://arxiv.org/abs/2402.06064. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Compare
public import Papers.arxiv_2402_06064.Transactions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automated Market Makers: Value Expansion, Swap Gain, and Rate Comparison

Formalization of Lemmas 2, 3, and 4 from Section 3 of Daniele Pusceddu and Massimo Bartoletti,
*Formalizing Automated Market Makers in the Lean 4 Theorem Prover* (`arXiv:2402.06064`,
`main.tex`).

## Main results

- `value_expansion_atomic`, `value_expansion_minted`: Lemma 2 (Value expansion, `th:valueexp`,
  `main.tex:549–559`): separating a single token's contribution from atomic and minted wallet
  values via `W₀.drain` and `W₁.drain`.
- `swap_gain`: Lemma 3 (Gain of a swap, `th:swapgain`, `main.tex:564–571`): exact formula for a
  user's economic gain after executing a swap transaction.
- `swap_rate_vs_exchange_rate`: Lemma 4 (Swap rate *vs.* exchange rate, `th:swapvsexch`,
  `main.tex:584–592`): order comparison (`cmp`) between a non-LP trader's swap gain and zero
  versus the swap rate and oracle exchange rate, together with the three sign equivalences
  (`main.tex:578–580`).
-/

public section

namespace Papers.arxiv_2402_06064

open scoped NNReal

/-! ### Lemma 2 (`th:valueexp`): Value expansion for atomic and minted wallets -/

/-- **Lemma 2, Part 1** (Value expansion for atomic wallets, `th:valueexp`, `main.tex:549–554`):
for any atomic wallet `w₀`, price oracle `o₀`, and token `τ₀`,
`value(w₀, o₀) = w₀(τ₀) · o₀(τ₀) + value(drain₀(w₀, τ₀), o₀)`. -/
theorem value_expansion_atomic (w₀ : W₀) (o₀ : T → PosReal) (τ₀ : T) :
    w₀.value o₀ = w₀.get τ₀ * (o₀ τ₀ : ℝ≥0) + (w₀.drain τ₀).value o₀ := by
  rw [W₀.value_eq_sum, W₀.value_eq_sum, W₀.bal_drain, W₀.get_eq_bal]
  exact finsupp_sum_eq_add_erase w₀.bal τ₀ (fun τ x ↦ x * (o₀ τ : ℝ≥0)) (zero_mul _)

/-- Adding `x` units of token `τ` to an atomic wallet increases its value by `x * o τ`. -/
theorem W₀.value_add (w₀ : W₀) (o : T → PosReal) (τ : T) (x : ℝ≥0) :
    (w₀.add τ x).value o = w₀.value o + x * (o τ : ℝ≥0) := by
  rw [value_expansion_atomic (w₀.add τ x) o τ, value_expansion_atomic w₀ o τ,
    W₀.get_add_self, W₀.drain_add]
  ring

/-- Subtracting `x` units of token `τ` from an atomic wallet decreases its value by `x * o τ`. -/
theorem W₀.value_sub_add (w₀ : W₀) (o : T → PosReal) (τ : T) (x : ℝ≥0) (hx : x ≤ w₀.get τ) :
    (w₀.sub τ x hx).value o + x * (o τ : ℝ≥0) = w₀.value o := by
  rw [value_expansion_atomic (w₀.sub τ x hx) o τ, value_expansion_atomic w₀ o τ,
    W₀.get_sub_self, W₀.drain_sub]
  have hsub : (w₀.get τ - x) * (o τ : ℝ≥0) + x * (o τ : ℝ≥0) = w₀.get τ * (o τ : ℝ≥0) := by
    rw [← add_mul, tsub_add_cancel_of_le hx]
  calc (w₀.get τ - x) * (o τ : ℝ≥0) + (w₀.drain τ).value o + x * (o τ : ℝ≥0)
      = ((w₀.get τ - x) * (o τ : ℝ≥0) + x * (o τ : ℝ≥0)) + (w₀.drain τ).value o := by ring
    _ = w₀.get τ * (o τ : ℝ≥0) + (w₀.drain τ).value o := by rw [hsub]

private theorem W₁.u_drain (w₁ : W₁) (τ₀ τ₁ : T) :
    (w₁.drain τ₀ τ₁).u = (w₁.u.erase (τ₀, τ₁)).erase (τ₁, τ₀) := by
  ext p
  rcases p with ⟨a, b⟩
  rw [W₁.u_apply, W₁.get_drain]
  by_cases h2 : (a, b) = (τ₁, τ₀)
  · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    simp
  · rw [Finsupp.erase_ne h2]
    by_cases h1 : (a, b) = (τ₀, τ₁)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      simp
    · rw [Finsupp.erase_ne h1, W₁.u_apply]
      have hcond : ¬((a = τ₀ ∧ b = τ₁) ∨ (a = τ₁ ∧ b = τ₀)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 rfl
        · exact h2 rfl
      simp [hcond]

/-- **Lemma 2, Part 2** (Value expansion for minted wallets, `th:valueexp`, `main.tex:555–559`):
for any minted wallet `w₁` and price function `o₁ : T → T → ℝ≥0` symmetric on `(τ₀, τ₁)`
(`o₁ τ₀ τ₁ = o₁ τ₁ τ₀`),
`value(w₁, o₁) = w₁(τ₀, τ₁) · o₁(τ₀, τ₁) + value(drain₁(w₁, τ₀, τ₁), o₁)`. -/
theorem value_expansion_minted (w₁ : W₁) (o₁ : T → T → ℝ≥0) (τ₀ τ₁ : T)
    (hsymm : o₁ τ₀ τ₁ = o₁ τ₁ τ₀) :
    w₁.value o₁ = w₁.get τ₀ τ₁ * o₁ τ₀ τ₁ + (w₁.drain τ₀ τ₁).value o₁ := by
  by_cases heq : τ₀ = τ₁
  · subst heq
    have hdrain : (w₁.drain τ₀ τ₀).u = w₁.u := by
      apply Finsupp.ext
      rintro ⟨a, b⟩
      rw [W₁.u_apply, W₁.get_drain, W₁.u_apply]
      dsimp only
      split_ifs with h
      · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
      · rfl
    rw [w₁.get_self, zero_mul, zero_add, W₁.value_eq_sum, W₁.value_eq_sum, hdrain]
  · rw [W₁.value_eq_sum, W₁.value_eq_sum, W₁.u_drain]
    set f : T × T → ℝ≥0 → ℝ≥0 := fun p x ↦ x * o₁ p.1 p.2
    have hne_pair : (τ₁, τ₀) ≠ (τ₀, τ₁) := fun h ↦ heq (Prod.mk.inj h).1.symm
    have h1 := finsupp_sum_eq_add_erase w₁.u (τ₀, τ₁) f (zero_mul _)
    have h2 := finsupp_sum_eq_add_erase (w₁.u.erase (τ₀, τ₁)) (τ₁, τ₀) f (zero_mul _)
    rw [h1, h2, Finsupp.erase_ne hne_pair, W₁.u_apply, W₁.u_apply]
    change (w₁.get τ₀ τ₁ * o₁ τ₀ τ₁ +
        (w₁.get τ₁ τ₀ * o₁ τ₁ τ₀ + ((w₁.u.erase (τ₀, τ₁)).erase (τ₁, τ₀)).sum f)) / 2 =
      w₁.get τ₀ τ₁ * o₁ τ₀ τ₁ + ((w₁.u.erase (τ₀, τ₁)).erase (τ₁, τ₀)).sum f / 2
    rw [w₁.get_comm τ₁ τ₀, ← hsymm]
    have htwo : (2 : ℝ≥0) ≠ 0 := two_ne_zero
    field_simp [htwo]
    ring

/-- If two minted-token price functions agree on every pair other than `(τ₀, τ₁)` and `(τ₁, τ₀)`,
then `drain₁(w₁, τ₀, τ₁)` has the same value under both price functions. -/
theorem W₁.value_drain_congr (w₁ : W₁) (τ₀ τ₁ : T) {o o' : T → T → ℝ≥0}
    (hagree : ∀ u v : T, ¬((u = τ₀ ∧ v = τ₁) ∨ (u = τ₁ ∧ v = τ₀)) → o u v = o' u v) :
    (w₁.drain τ₀ τ₁).value o = (w₁.drain τ₀ τ₁).value o' := by
  rw [W₁.value_eq_sum, W₁.value_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hnz : (w₁.drain τ₀ τ₁).get p.1 p.2 ≠ 0 := by
    rw [← W₁.u_apply]
    exact Finsupp.mem_support_iff.mp hp
  have hnot : ¬((p.1 = τ₀ ∧ p.2 = τ₁) ∨ (p.1 = τ₁ ∧ p.2 = τ₀)) := by
    intro hc
    apply hnz
    rw [W₁.get_drain, ite_eq_left_iff]
    exact fun h ↦ (h hc).elim
  dsimp only
  rw [hagree p.1 p.2 hnot]

/-! ### Lemma 3 (`th:swapgain`): Gain of a swap -/

/-- **Lemma 3** (Gain of a swap, `th:swapgain`, `main.tex:564–571`):
for any valid swap transaction `sw : Swap sx s a τ₀ τ₁ x` and atomic price oracle `o`,
`gain(a, o, s, apply sw) = (sw.y · o(τ₁) - x · o(τ₀)) · (1 - (s.mints a τ₀ τ₁) / mintsupply)`. -/
theorem swap_gain {sx : SX} {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap sx s a τ₀ τ₁ x) (o : T → PosReal) :
    a.gain o s sw.apply =
      (((sw.y : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) - ((x : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ)) *
        (1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ)) := by
  -- Step 1: Decompose gain into atomic-wallet difference and minted-wallet difference.
  rw [A.gain_eq, Γ.networth_eq, Γ.networth_eq]
  push_cast
  -- Step 2: Evaluate the atomic-wallet value difference.
  have hatom_nn :
      (sw.apply.atoms.wallet a).value o + (x : ℝ≥0) * (o τ₀ : ℝ≥0) =
        (s.atoms.wallet a).value o + (sw.y : ℝ≥0) * (o τ₁ : ℝ≥0) := by
    rw [sw.apply_atoms_wallet_self, W₀.value_add]
    have hsub := W₀.value_sub_add (s.atoms.wallet a) o τ₀ x
      (by rw [← S₀.get_eq_wallet_get]; exact sw.enough)
    calc ((s.atoms.wallet a).sub τ₀ x _).value o + (sw.y : ℝ≥0) * (o τ₁ : ℝ≥0) +
          (x : ℝ≥0) * (o τ₀ : ℝ≥0)
        = (((s.atoms.wallet a).sub τ₀ x _).value o + (x : ℝ≥0) * (o τ₀ : ℝ≥0)) +
          (sw.y : ℝ≥0) * (o τ₁ : ℝ≥0) := by ring
      _ = (s.atoms.wallet a).value o + (sw.y : ℝ≥0) * (o τ₁ : ℝ≥0) := by rw [hsub]
  have hatom :
      ((sw.apply.atoms.wallet a).value o : ℝ) - ((s.atoms.wallet a).value o : ℝ) =
        ((sw.y : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) - ((x : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ) := by
    have h := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) hatom_nn
    push_cast at h
    linarith
  -- Step 3: Evaluate the minted-wallet value difference via Lemma 2 (`value_expansion_minted`).
  have hmints_w : sw.apply.mints.wallet a = s.mints.wallet a := by
    rw [sw.apply_mints]
  have hval_new := value_expansion_minted (s.mints.wallet a) (sw.apply.mintedprice o) τ₀ τ₁
    (sw.apply.mintedprice_comm o τ₀ τ₁)
  have hval_old := value_expansion_minted (s.mints.wallet a) (s.mintedprice o) τ₀ τ₁
    (s.mintedprice_comm o τ₀ τ₁)
  have hdrain_eq :
      ((s.mints.wallet a).drain τ₀ τ₁).value (sw.apply.mintedprice o) =
        ((s.mints.wallet a).drain τ₀ τ₁).value (s.mintedprice o) :=
    W₁.value_drain_congr (s.mints.wallet a) τ₀ τ₁ fun u v huv ↦
      sw.apply_mintedprice_eq_of_ne o huv
  have hmint_diff :
      ((sw.apply.mints.wallet a).value (sw.apply.mintedprice o) : ℝ) -
        ((s.mints.wallet a).value (s.mintedprice o) : ℝ) =
      (s.mints.get a τ₀ τ₁ : ℝ) *
        ((sw.apply.mintedprice o τ₀ τ₁ : ℝ) - (s.mintedprice o τ₀ τ₁ : ℝ)) := by
    rw [hmints_w, hval_new, hval_old, hdrain_eq, ← S₁.get_eq_wallet_get]
    push_cast
    ring
  have hcombine :
      (((sw.apply.atoms.wallet a).value o : ℝ) +
          ((sw.apply.mints.wallet a).value (sw.apply.mintedprice o) : ℝ)) -
        (((s.atoms.wallet a).value o : ℝ) + ((s.mints.wallet a).value (s.mintedprice o) : ℝ)) =
      (((sw.y : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) - ((x : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ)) +
        (s.mints.get a τ₀ τ₁ : ℝ) *
          ((sw.apply.mintedprice o τ₀ τ₁ : ℝ) - (s.mintedprice o τ₀ τ₁ : ℝ)) := by
    linarith [hatom, hmint_diff]
  rw [hcombine]
  -- Step 4: Simplify the minted-price difference (splitting on zero vs. nonzero minted supply).
  by_cases hM : s.mintsupply τ₀ τ₁ = 0
  · have hm_le : s.mints.get a τ₀ τ₁ ≤ 0 := by
      rw [← hM, Γ.mintsupply_eq]
      exact s.mints.get_le_supply a τ₀ τ₁
    have hm0 : s.mints.get a τ₀ τ₁ = 0 := le_antisymm hm_le zero_le
    simp [hm0, hM]
  · have hM_real : (s.mintsupply τ₀ τ₁ : ℝ) ≠ 0 := by
      exact_mod_cast hM
    have hex_new : sw.apply.amms.init τ₀ τ₁ := (sw.apply_amms_init τ₀ τ₁).mpr sw.exi
    have hp_new :
        (sw.apply.mintedprice o τ₀ τ₁ : ℝ) =
          ((((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x : ℝ≥0) : ℝ)) * ((o τ₀ : ℝ≥0) : ℝ) +
            (((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) - ((sw.y : ℝ≥0) : ℝ)) * ((o τ₁ : ℝ≥0) : ℝ)) /
          (s.mintsupply τ₀ τ₁ : ℝ) := by
      rw [sw.apply.mintedprice_of_init o hex_new, sw.apply_mints, ← Γ.mintsupply_eq]
      push_cast
      rw [sw.apply_r₀_real, sw.apply_r₁_real]
    have hp_old :
        (s.mintedprice o τ₀ τ₁ : ℝ) =
          (((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ) +
            ((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ)) /
          (s.mintsupply τ₀ τ₁ : ℝ) := by
      rw [s.mintedprice_of_init o sw.exi, ← Γ.mintsupply_eq]
      push_cast
      rfl
    rw [hp_new, hp_old]
    field_simp [hM_real]
    ring

/-! ### Lemma 4 (`th:swapvsexch`): Swap rate vs. exchange rate -/

/-- For a non-LP trader (`s.mints.get a τ₀ τ₁ = 0`), swap gain equals
`x · o(τ₁) · (sx(x, r₀, r₁) - o(τ₀) / o(τ₁))`. -/
theorem swap_gain_of_no_mints {sx : SX} {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap sx s a τ₀ τ₁ x) (o : T → PosReal) (hm : s.mints.get a τ₀ τ₁ = 0) :
    a.gain o s sw.apply =
      ((x : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) *
        (((sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi) : ℝ≥0) : ℝ) -
          ((o τ₀ : ℝ≥0) : ℝ) / ((o τ₁ : ℝ≥0) : ℝ)) := by
  rw [swap_gain sw o, hm]
  simp only [NNReal.coe_zero, zero_div, sub_zero, mul_one]
  rw [sw.y_eq]
  push_cast
  have ho1 : ((o τ₁ : ℝ≥0) : ℝ) ≠ 0 := (o τ₁).real_ne_zero
  field_simp [ho1]

/-- Sign equivalence (`main.tex:578`): for a non-LP trader, swap gain is negative iff the swap
rate is strictly below the oracle exchange rate `o(τ₀) / o(τ₁)`. -/
theorem swap_gain_lt_zero_iff {sx : SX} {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap sx s a τ₀ τ₁ x) (o : T → PosReal) (hm : s.mints.get a τ₀ τ₁ = 0) :
    a.gain o s sw.apply < 0 ↔
      sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi) < o τ₀ / o τ₁ := by
  rw [swap_gain_of_no_mints sw o hm, ← PosReal.coe_lt_coe, PosReal.coe_div, ← NNReal.coe_lt_coe]
  push_cast
  have hpos : (0 : ℝ) < ((x : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) :=
    mul_pos x.real_pos (o τ₁).real_pos
  rw [mul_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨hpos, sub_neg.mpr hlt⟩

/-- Sign equivalence (`main.tex:579`): for a non-LP trader, swap gain is zero iff the swap rate
equals the oracle exchange rate `o(τ₀) / o(τ₁)`. -/
theorem swap_gain_eq_zero_iff {sx : SX} {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap sx s a τ₀ τ₁ x) (o : T → PosReal) (hm : s.mints.get a τ₀ τ₁ = 0) :
    a.gain o s sw.apply = 0 ↔
      sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi) = o τ₀ / o τ₁ := by
  rw [swap_gain_of_no_mints sw o hm, ← PosReal.coe_inj, PosReal.coe_div, ← NNReal.coe_inj]
  push_cast
  have hne : ((x : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) ≠ 0 :=
    mul_ne_zero x.real_ne_zero (o τ₁).real_ne_zero
  rw [mul_eq_zero, or_iff_right hne, sub_eq_zero]

/-- Sign equivalence (`main.tex:580`): for a non-LP trader, swap gain is positive iff the swap
rate is strictly above the oracle exchange rate `o(τ₀) / o(τ₁)`. -/
theorem swap_gain_gt_zero_iff {sx : SX} {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap sx s a τ₀ τ₁ x) (o : T → PosReal) (hm : s.mints.get a τ₀ τ₁ = 0) :
    0 < a.gain o s sw.apply ↔
      o τ₀ / o τ₁ < sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi) := by
  rw [swap_gain_of_no_mints sw o hm, ← PosReal.coe_lt_coe, PosReal.coe_div, ← NNReal.coe_lt_coe]
  push_cast
  have hpos : (0 : ℝ) < ((x : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) :=
    mul_pos x.real_pos (o τ₁).real_pos
  rw [mul_pos_iff]
  constructor
  · rintro (⟨_, hsub⟩ | ⟨hneg, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨hpos, sub_pos.mpr hlt⟩

/-- **Lemma 4** (Swap rate *vs.* exchange rate, `th:swapvsexch`, `main.tex:584–592`):
if user `a` holds no minted tokens for the pair `(τ₀, τ₁)` (`s.mints.get a τ₀ τ₁ = 0`), then
`cmp (a.gain o s sw.apply) 0 = cmp (sx x r₀ r₁) (o τ₀ / o τ₁)`. -/
theorem swap_rate_vs_exchange_rate {sx : SX} {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap sx s a τ₀ τ₁ x) (o : T → PosReal) (hm : s.mints.get a τ₀ τ₁ = 0) :
    cmp (a.gain o s sw.apply) 0 =
      cmp (sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi)) (o τ₀ / o τ₁) := by
  rcases lt_trichotomy (a.gain o s sw.apply) 0 with hlt | heq | hgt
  · have h1 : cmp (a.gain o s sw.apply) 0 = Ordering.lt := (cmp_eq_lt_iff _ _).mpr hlt
    have h2 : cmp (sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi)) (o τ₀ / o τ₁) =
        Ordering.lt := (cmp_eq_lt_iff _ _).mpr ((swap_gain_lt_zero_iff sw o hm).mp hlt)
    rw [h1, h2]
  · have h1 : cmp (a.gain o s sw.apply) 0 = Ordering.eq := (cmp_eq_eq_iff _ _).mpr heq
    have h2 : cmp (sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi)) (o τ₀ / o τ₁) =
        Ordering.eq := (cmp_eq_eq_iff _ _).mpr ((swap_gain_eq_zero_iff sw o hm).mp heq)
    rw [h1, h2]
  · have h1 : cmp (a.gain o s sw.apply) 0 = Ordering.gt := (cmp_eq_gt_iff _ _).mpr hgt
    have h2 : cmp (sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi)) (o τ₀ / o τ₁) =
        Ordering.gt := (cmp_eq_gt_iff _ _).mpr ((swap_gain_gt_zero_iff sw o hm).mp hgt)
    rw [h1, h2]

end Papers.arxiv_2402_06064
