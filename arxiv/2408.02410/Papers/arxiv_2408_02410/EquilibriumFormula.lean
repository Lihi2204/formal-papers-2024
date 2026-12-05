module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Equilibrium Formulas and Finite-Population Comparative Statics

Closed-form subgame-perfect Nash equilibrium offer and expected payoff formulas, positivity and
interval bounds, $2 \times 2$ evaluation, and exact finite-population comparative statics in
proposer count `K` and responder count `L` for the Multi-Proposer-Multi-Responder Ultimatum Game
(`arXiv:2408.02410v1`).

## Main declarations

- **Closed-form equilibrium formulas**:
  `Papers.arxiv_2408_02410.equilibriumOfferDenom`,
  `Papers.arxiv_2408_02410.equilibriumOffer`,
  `Papers.arxiv_2408_02410.equilibriumProposerPayoff`,
  `Papers.arxiv_2408_02410.equilibriumResponderPayoff`,
  `Papers.arxiv_2408_02410.equilibriumOffer_mem_Ioo`,
  `Papers.arxiv_2408_02410.equilibriumProposerPayoff_mem_Ioo`,
  `Papers.arxiv_2408_02410.equilibriumResponderPayoff_mem_Ioo`,
  `Papers.arxiv_2408_02410.equilibriumOffer_two_two`,
  `Papers.arxiv_2408_02410.equilibriumProposerPayoff_two_two`,
  `Papers.arxiv_2408_02410.equilibriumResponderPayoff_two_two`,
  `Papers.arxiv_2408_02410.equilibrium_surplus_eq`.
- **Finite-population comparative statics**:
  `Papers.arxiv_2408_02410.equilibriumOffer_strictAnti_right`,
  `Papers.arxiv_2408_02410.equilibriumOffer_strictMono_left`,
  `Papers.arxiv_2408_02410.equilibriumProposerPayoff_strictMono_right`,
  `Papers.arxiv_2408_02410.equilibriumProposerPayoff_strictAnti_left`,
  `Papers.arxiv_2408_02410.equilibriumResponderPayoff_strictAnti_right`,
  `Papers.arxiv_2408_02410.equilibriumResponderPayoff_strictMono_left`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2408.02410v1`):
- `eq:final_Nash` (`lines 347–353`) and `eq:exp_payoffs_final` (`lines 355–361`):
  `equilibriumOfferDenom`, `equilibriumOffer`, `equilibriumProposerPayoff`,
  `equilibriumResponderPayoff`, interval bounds `∈ (0, 1)`, and `2 × 2` evaluation
  (`lines 229–235`).
- Comparative statics (`lines 363–365`): `equilibriumOffer_strictAnti_right`,
  `equilibriumOffer_strictMono_left`, and corresponding payoff monotonicity theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

/-! ### Closed-Form Equilibrium Formulas and Algebraic Identities -/

/-- The denominator `K^(L+1) - (K-1)^(L-1) * ((K-1)*K + L)` appearing in the closed-form
symmetric subgame-perfect Nash equilibrium offer for `K` proposers and `L` responders. -/
noncomputable def equilibriumOfferDenom (K L : ℕ) : ℝ :=
  (K : ℝ) ^ (L + 1) - ((K : ℝ) - 1) ^ (L - 1) * (((K : ℝ) - 1) * (K : ℝ) + (L : ℝ))

/-- Definitional equality for `equilibriumOfferDenom`. -/
theorem equilibriumOfferDenom_def (K L : ℕ) :
    equilibriumOfferDenom K L =
      (K : ℝ) ^ (L + 1) - ((K : ℝ) - 1) ^ (L - 1) * (((K : ℝ) - 1) * (K : ℝ) + (L : ℝ)) :=
  rfl

/-- The closed-form symmetric subgame-perfect Nash equilibrium offer `s*` for `K` proposers and
`L` responders. -/
noncomputable def equilibriumOffer (K L : ℕ) : ℝ :=
  (L : ℝ) * ((K : ℝ) - 1) ^ L / equilibriumOfferDenom K L

/-- Definitional equality for `equilibriumOffer`. -/
theorem equilibriumOffer_def (K L : ℕ) :
    equilibriumOffer K L = (L : ℝ) * ((K : ℝ) - 1) ^ L / equilibriumOfferDenom K L :=
  rfl

/-- The expected equilibrium payoff `Π_P` of each proposer under the symmetric equilibrium offer
`equilibriumOffer K L` for `K` proposers and `L` responders. -/
noncomputable def equilibriumProposerPayoff (K L : ℕ) : ℝ :=
  (1 - equilibriumOffer K L) * (1 - (1 - 1 / (K : ℝ)) ^ L)

/-- Definitional equality for `equilibriumProposerPayoff`. -/
theorem equilibriumProposerPayoff_def (K L : ℕ) :
    equilibriumProposerPayoff K L =
      (1 - equilibriumOffer K L) * (1 - (1 - 1 / (K : ℝ)) ^ L) :=
  rfl

/-- The expected equilibrium payoff `Π_R` of each responder under the symmetric equilibrium offer
`equilibriumOffer K L` for `K` proposers and `L` responders. -/
noncomputable def equilibriumResponderPayoff (K L : ℕ) : ℝ :=
  equilibriumOffer K L * ((K : ℝ) / (L : ℝ)) * (1 - (1 - 1 / (K : ℝ)) ^ L)

/-- Definitional equality for `equilibriumResponderPayoff`. -/
theorem equilibriumResponderPayoff_def (K L : ℕ) :
    equilibriumResponderPayoff K L =
      equilibriumOffer K L * ((K : ℝ) / (L : ℝ)) * (1 - (1 - 1 / (K : ℝ)) ^ L) :=
  rfl

private lemma equilibrium_inv_sum_identity (x : ℝ) (hx : 0 < x) (L : ℕ) :
    (∑ m ∈ Finset.Icc 1 L, (1 + x) ^ m) =
      (1 + x) * ((1 + x) ^ L - 1) / x := by
  have hx0 : x ≠ 0 := hx.ne'
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    field_simp [hx0]
    ring

private lemma equilibriumOfferDenom_eq_sum {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    equilibriumOfferDenom K L =
      ((K : ℝ) - 1) ^ L *
        (∑ m ∈ Finset.Icc 1 L, (1 + 1 / ((K : ℝ) - 1)) ^ m - (L : ℝ) / ((K : ℝ) - 1)) := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := hK1.ne'
  have hx : (0 : ℝ) < 1 / ((K : ℝ) - 1) := one_div_pos.mpr hK1
  rw [equilibriumOfferDenom_def, equilibrium_inv_sum_identity _ hx L]
  have hL1 : L = (L - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ L)).symm
  have h1x : 1 + 1 / ((K : ℝ) - 1) = (K : ℝ) / ((K : ℝ) - 1) := by
    field_simp [hK1_ne]
    ring
  rw [h1x, hL1]
  simp only [Nat.add_sub_cancel]
  rw [div_pow]
  field_simp [hK1_ne]
  ring

private lemma pow_one_add_sub_one_add_mul_pos {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    1 + (m : ℝ) * x < (1 + x) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.cast_ofNat]
    nlinarith [sq_pos_of_pos hx]
  | succ k hk ih =>
    have h1x : 0 < 1 + x := by linarith
    calc
      1 + ((k + 1 : ℕ) : ℝ) * x
        = 1 + (k : ℝ) * x + x := by push_cast; ring
      _ < (1 + (k : ℝ) * x) * (1 + x) := by
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        nlinarith [mul_pos hk0 (sq_pos_of_pos hx)]
      _ < (1 + x) ^ k * (1 + x) := mul_lt_mul_of_pos_right ih h1x
      _ = (1 + x) ^ (k + 1) := (pow_succ (1 + x) k).symm

/-- For `K ≥ 2` and `L ≥ 2`, the denominator `equilibriumOfferDenom K L` strictly exceeds the
numerator `L * (K - 1)^L` (and in particular is strictly positive). -/
theorem equilibriumOffer_num_lt_denom {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    (L : ℝ) * ((K : ℝ) - 1) ^ L < equilibriumOfferDenom K L := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hx : (0 : ℝ) < 1 / ((K : ℝ) - 1) := one_div_pos.mpr hK1
  rw [equilibriumOfferDenom_eq_sum hK hL]
  have hsum : (L : ℝ) + (L : ℝ) / ((K : ℝ) - 1) <
      ∑ m ∈ Finset.Icc 1 L, (1 + 1 / ((K : ℝ) - 1)) ^ m := by
    have hmem2 : (2 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, hL⟩
    have hle : ∀ m ∈ Finset.Icc 1 L, 1 + (m : ℝ) * (1 / ((K : ℝ) - 1)) ≤
        (1 + 1 / ((K : ℝ) - 1)) ^ m := by
      intro m hm
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).1 with h1 | h2
      · subst h1; simp
      · exact (pow_one_add_sub_one_add_mul_pos hx h2).le
    have hlt2 : 1 + (2 : ℝ) * (1 / ((K : ℝ) - 1)) < (1 + 1 / ((K : ℝ) - 1)) ^ 2 := by
      simpa using pow_one_add_sub_one_add_mul_pos hx (le_refl 2)
    have hsum_lt :
        ∑ m ∈ Finset.Icc 1 L, (1 + (m : ℝ) * (1 / ((K : ℝ) - 1))) <
          ∑ m ∈ Finset.Icc 1 L, (1 + 1 / ((K : ℝ) - 1)) ^ m :=
      Finset.sum_lt_sum hle ⟨2, hmem2, hlt2⟩
    have hlin : (L : ℝ) + (L : ℝ) / ((K : ℝ) - 1) ≤
        ∑ m ∈ Finset.Icc 1 L, (1 + (m : ℝ) * (1 / ((K : ℝ) - 1))) := by
      have hcard : (Finset.Icc 1 L).card = L := by simp
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
        ← Finset.sum_mul]
      have h2sum : (L : ℝ) ≤ ∑ m ∈ Finset.Icc 1 L, (m : ℝ) := by
        have h1 : ∀ m ∈ Finset.Icc 1 L, (1 : ℝ) ≤ (m : ℝ) := fun m hm ↦ by
          exact_mod_cast (Finset.mem_Icc.mp hm).1
        calc
          (L : ℝ) = ∑ _m ∈ Finset.Icc 1 L, (1 : ℝ) := by simp [hcard]
          _ ≤ ∑ m ∈ Finset.Icc 1 L, (m : ℝ) := Finset.sum_le_sum h1
      have hdiv : (L : ℝ) / ((K : ℝ) - 1) = (L : ℝ) * (1 / ((K : ℝ) - 1)) := by ring
      rw [hdiv]
      gcongr
    exact hlin.trans_lt hsum_lt
  have hpow : 0 < ((K : ℝ) - 1) ^ L := pow_pos hK1 L
  calc
    (L : ℝ) * ((K : ℝ) - 1) ^ L
      = ((K : ℝ) - 1) ^ L * (L : ℝ) := by ring
    _ < ((K : ℝ) - 1) ^ L *
        (∑ m ∈ Finset.Icc 1 L, (1 + 1 / ((K : ℝ) - 1)) ^ m - (L : ℝ) / ((K : ℝ) - 1)) := by
      gcongr
      linarith

/-- For `K ≥ 2` and `L ≥ 2`, the denominator `equilibriumOfferDenom K L` is strictly positive. -/
theorem equilibriumOfferDenom_pos {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    0 < equilibriumOfferDenom K L := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  exact (mul_pos hL0 (pow_pos hK1 L)).trans (equilibriumOffer_num_lt_denom hK hL)

/-- For `K ≥ 2` and `L ≥ 2`, the closed-form equilibrium offer `equilibriumOffer K L` lies strictly
between `0` and `1`. -/
theorem equilibriumOffer_mem_Ioo {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    equilibriumOffer K L ∈ Set.Ioo 0 1 := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hnum : 0 < (L : ℝ) * ((K : ℝ) - 1) ^ L := mul_pos hL0 (pow_pos hK1 L)
  have hden : 0 < equilibriumOfferDenom K L := equilibriumOfferDenom_pos hK hL
  refine ⟨div_pos hnum hden, ?_⟩
  rw [equilibriumOffer_def, div_lt_one hden]
  exact equilibriumOffer_num_lt_denom hK hL

private lemma one_sub_inv_mem_Ioo {K : ℕ} (hK : 2 ≤ K) :
    1 - 1 / (K : ℝ) ∈ Set.Ioo 0 1 := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  refine ⟨?_, ?_⟩
  · rw [sub_pos, div_lt_one hKpos]
    linarith
  · linarith [one_div_pos.mpr hKpos]

private lemma one_sub_pow_mem_Ioo {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    1 - (1 - 1 / (K : ℝ)) ^ L ∈ Set.Ioo 0 1 := by
  obtain ⟨hu0, hu1⟩ := one_sub_inv_mem_Ioo hK
  have hpow_pos : 0 < (1 - 1 / (K : ℝ)) ^ L := pow_pos hu0 L
  have hpow_lt : (1 - 1 / (K : ℝ)) ^ L < 1 := pow_lt_one₀ hu0.le hu1 (by omega)
  exact ⟨by linarith, by linarith⟩

private lemma responder_match_factor_eq_avg {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    ((K : ℝ) / (L : ℝ)) * (1 - (1 - 1 / (K : ℝ)) ^ L) =
      (∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j) / (L : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hgeom : (1 - (1 - 1 / (K : ℝ))) * ∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j =
      1 - (1 - 1 / (K : ℝ)) ^ L := by
    have hmul := geom_sum_mul_neg (1 - 1 / (K : ℝ)) L
    linarith
  have h1u : 1 - (1 - 1 / (K : ℝ)) = 1 / (K : ℝ) := by ring
  rw [h1u] at hgeom
  rw [← hgeom]
  field_simp [hKpos.ne', hLpos.ne']

/-- For `K ≥ 2` and `L ≥ 2`, the equilibrium expected proposer payoff lies strictly in `(0, 1)`. -/
theorem equilibriumProposerPayoff_mem_Ioo {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    equilibriumProposerPayoff K L ∈ Set.Ioo 0 1 := by
  obtain ⟨hs0, hs1⟩ := equilibriumOffer_mem_Ioo hK hL
  obtain ⟨hq0, hq1⟩ := one_sub_pow_mem_Ioo hK hL
  rw [equilibriumProposerPayoff_def]
  refine ⟨mul_pos (sub_pos.mpr hs1) hq0, ?_⟩
  have h1s_lt : 1 - equilibriumOffer K L < 1 := by linarith
  calc
    (1 - equilibriumOffer K L) * (1 - (1 - 1 / (K : ℝ)) ^ L)
      < 1 * (1 - (1 - 1 / (K : ℝ)) ^ L) := mul_lt_mul_of_pos_right h1s_lt hq0
    _ = 1 - (1 - 1 / (K : ℝ)) ^ L := one_mul _
    _ < 1 := hq1

/-- For `K ≥ 2` and `L ≥ 2`, the equilibrium expected responder payoff lies strictly in `(0, 1)`. -/
theorem equilibriumResponderPayoff_mem_Ioo {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    equilibriumResponderPayoff K L ∈ Set.Ioo 0 1 := by
  obtain ⟨hs0, hs1⟩ := equilibriumOffer_mem_Ioo hK hL
  obtain ⟨hu0, hu1⟩ := one_sub_inv_mem_Ioo hK
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  rw [equilibriumResponderPayoff_def, mul_assoc, responder_match_factor_eq_avg hK hL]
  have hsum_pos : 0 < ∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j :=
    Finset.sum_pos (fun j _ ↦ pow_pos hu0 j) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum_le : ∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j ≤ (L : ℝ) := by
    calc
      ∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j
        ≤ ∑ _j ∈ Finset.range L, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ ↦ pow_le_one₀ hu0.le hu1.le)
      _ = (L : ℝ) := by simp
  have havg_pos : 0 < (∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j) / (L : ℝ) :=
    div_pos hsum_pos hLpos
  have havg_le : (∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j) / (L : ℝ) ≤ 1 :=
    (div_le_one hLpos).mpr hsum_le
  refine ⟨mul_pos hs0 havg_pos, ?_⟩
  calc
    equilibriumOffer K L * ((∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j) / (L : ℝ))
      < 1 * ((∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j) / (L : ℝ)) :=
        mul_lt_mul_of_pos_right hs1 havg_pos
    _ = (∑ j ∈ Finset.range L, (1 - 1 / (K : ℝ)) ^ j) / (L : ℝ) := one_mul _
    _ ≤ 1 := havg_le

/-- Total expected surplus identity for `K` proposers and `L` responders (`K, L ≥ 1`):
`K * Π_P + L * Π_R = K * (1 - (1 - 1 / K) ^ L)`. -/
theorem equilibrium_surplus_eq {K L : ℕ} (hL : 1 ≤ L) :
    (K : ℝ) * equilibriumProposerPayoff K L + (L : ℝ) * equilibriumResponderPayoff K L =
      (K : ℝ) * (1 - (1 - 1 / (K : ℝ)) ^ L) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [equilibriumProposerPayoff_def, equilibriumResponderPayoff_def]
  field_simp [hL0]
  ring

/-- In the 2-proposer, 2-responder case, the closed-form equilibrium offer equals `1 / 2`. -/
@[simp]
theorem equilibriumOffer_two_two : equilibriumOffer 2 2 = 1 / 2 := by
  rw [equilibriumOffer_def, equilibriumOfferDenom_def]
  norm_num

/-- In the 2-proposer, 2-responder case, the expected equilibrium proposer payoff equals `3 / 8`. -/
@[simp]
theorem equilibriumProposerPayoff_two_two : equilibriumProposerPayoff 2 2 = 3 / 8 := by
  rw [equilibriumProposerPayoff_def, equilibriumOffer_two_two]
  norm_num

/-- In the 2-proposer, 2-responder case, the expected equilibrium responder payoff equals
`3 / 8`. -/
@[simp]
theorem equilibriumResponderPayoff_two_two : equilibriumResponderPayoff 2 2 = 3 / 8 := by
  rw [equilibriumResponderPayoff_def, equilibriumOffer_two_two]
  norm_num

/-! ### Finite-Population Comparative Statics -/

private noncomputable def invOfferAux (x : ℝ) (L : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 L, (1 + x) ^ m) / (L : ℝ) - x

private lemma inv_equilibriumOffer_eq_invOfferAux {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    (equilibriumOffer K L)⁻¹ = invOfferAux (1 / ((K : ℝ) - 1)) L := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hpow : ((K : ℝ) - 1) ^ L ≠ 0 := (pow_pos hK1 L).ne'
  rw [equilibriumOffer_def, inv_div, equilibriumOfferDenom_eq_sum hK hL, invOfferAux]
  field_simp [hpow, hL0.ne']

private lemma invOfferAux_strictMono_right (K : ℕ) (hK : 2 ≤ K) :
    StrictMono (fun n ↦ invOfferAux (1 / ((K : ℝ) - 1)) (n + 2)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hx : 0 < 1 / ((K : ℝ) - 1) := one_div_pos.mpr hK1
  have h1x : 1 < 1 + 1 / ((K : ℝ) - 1) := by linarith
  set r : ℝ := 1 + 1 / ((K : ℝ) - 1)
  set N : ℕ := n + 2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast (by omega : 0 < N + 1)
  dsimp [invOfferAux]
  rw [sub_lt_sub_iff_right]
  change (∑ m ∈ Finset.Icc 1 N, r ^ m) / (N : ℝ) <
      (∑ m ∈ Finset.Icc 1 (N + 1), r ^ m) / ((N + 1 : ℕ) : ℝ)
  rw [div_lt_div_iff₀ hNpos hN1pos, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hsum_lt : ∑ m ∈ Finset.Icc 1 N, r ^ m < (N : ℝ) * r ^ (N + 1) := by
    have hlt_all : ∀ m ∈ Finset.Icc 1 N, r ^ m < r ^ (N + 1) := fun m hm ↦
      pow_lt_pow_right₀ h1x (by have := (Finset.mem_Icc.mp hm).2; omega)
    have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
    calc
      ∑ m ∈ Finset.Icc 1 N, r ^ m < ∑ _m ∈ Finset.Icc 1 N, r ^ (N + 1) :=
        Finset.sum_lt_sum_of_nonempty hne hlt_all
      _ = (N : ℝ) * r ^ (N + 1) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  linarith

private lemma pow_one_add_sub_ge_mul {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    ∀ m : ℕ, 1 ≤ m → (m : ℝ) * (x₂ - x₁) ≤ (1 + x₂) ^ m - (1 + x₁) ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, one_mul, pow_one]
    linarith
  | succ k hk ih =>
    have h1x₁ : 1 ≤ 1 + x₁ := by linarith
    have h1x₂ : 1 ≤ 1 + x₂ := by linarith
    have hpow_ge : 1 ≤ (1 + x₂) ^ k := one_le_pow₀ h1x₂
    calc
      ((k + 1 : ℕ) : ℝ) * (x₂ - x₁)
        = (k : ℝ) * (x₂ - x₁) * 1 + (x₂ - x₁) * 1 := by push_cast; ring
      _ ≤ (k : ℝ) * (x₂ - x₁) * (1 + x₁) + (x₂ - x₁) * (1 + x₂) ^ k := by
        have hdx : 0 ≤ x₂ - x₁ := by linarith
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hm1 : (k : ℝ) * (x₂ - x₁) * 1 ≤ (k : ℝ) * (x₂ - x₁) * (1 + x₁) :=
          mul_le_mul_of_nonneg_left h1x₁ (mul_nonneg hk0 hdx)
        have hm2 : (x₂ - x₁) * 1 ≤ (x₂ - x₁) * (1 + x₂) ^ k :=
          mul_le_mul_of_nonneg_left hpow_ge hdx
        linarith
      _ ≤ ((1 + x₂) ^ k - (1 + x₁) ^ k) * (1 + x₁) + (x₂ - x₁) * (1 + x₂) ^ k := by
        have hm3 : (k : ℝ) * (x₂ - x₁) * (1 + x₁) ≤ ((1 + x₂) ^ k - (1 + x₁) ^ k) * (1 + x₁) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        linarith
      _ = (1 + x₂) ^ (k + 1) - (1 + x₁) ^ (k + 1) := by
        rw [pow_succ, pow_succ]
        ring

private lemma invOfferAux_strictMono_x {L : ℕ} (hL : 2 ≤ L) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx : x₁ < x₂) : invOfferAux x₁ L < invOfferAux x₂ L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx
  dsimp [invOfferAux]
  rw [← sub_pos]
  have hsplit : (∑ m ∈ Finset.Icc 1 L, (1 + x₂) ^ m) / (L : ℝ) - x₂ -
      ((∑ m ∈ Finset.Icc 1 L, (1 + x₁) ^ m) / (L : ℝ) - x₁) =
      (∑ m ∈ Finset.Icc 1 L, ((1 + x₂) ^ m - (1 + x₁) ^ m)) / (L : ℝ) - (x₂ - x₁) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsplit, sub_pos, lt_div_iff₀ hLpos]
  have hsum_ge :
      ∑ m ∈ Finset.Icc 1 L, (m : ℝ) * (x₂ - x₁) ≤
        ∑ m ∈ Finset.Icc 1 L, ((1 + x₂) ^ m - (1 + x₁) ^ m) :=
    Finset.sum_le_sum fun m hm ↦ pow_one_add_sub_ge_mul hx₁ hx m (Finset.mem_Icc.mp hm).1
  have hL_lt : (L : ℝ) < ∑ m ∈ Finset.Icc 1 L, (m : ℝ) := by
    have h2 : (2 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, hL⟩
    have h1le : ∀ m ∈ Finset.Icc 1 L, (1 : ℝ) ≤ (m : ℝ) := fun m hm ↦ by
      exact_mod_cast (Finset.mem_Icc.mp hm).1
    have h1lt2 : (1 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
    calc
      (L : ℝ) = ∑ _m ∈ Finset.Icc 1 L, (1 : ℝ) := by simp
      _ < ∑ m ∈ Finset.Icc 1 L, (m : ℝ) := Finset.sum_lt_sum h1le ⟨2, h2, h1lt2⟩
  calc
    (x₂ - x₁) * (L : ℝ)
      < (x₂ - x₁) * ∑ m ∈ Finset.Icc 1 L, (m : ℝ) := mul_lt_mul_of_pos_left hL_lt hdx
    _ = ∑ m ∈ Finset.Icc 1 L, (m : ℝ) * (x₂ - x₁) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 L, ((1 + x₂) ^ m - (1 + x₁) ^ m) := hsum_ge

/-- For fixed proposer count `K ≥ 2`, the closed-form equilibrium offer `equilibriumOffer K L` is
strictly decreasing as responder count `L ≥ 2` increases (`n ↦ equilibriumOffer K (n + 2)`). -/
theorem equilibriumOffer_strictAnti_right {K : ℕ} (hK : 2 ≤ K) :
    StrictAnti (fun n ↦ equilibriumOffer K (n + 2)) := by
  intro n m hnm
  have hn : 2 ≤ n + 2 := by omega
  have hm : 2 ≤ m + 2 := by omega
  have hpos_m : 0 < equilibriumOffer K (m + 2) := (equilibriumOffer_mem_Ioo hK hm).1
  have hinv : (equilibriumOffer K (n + 2))⁻¹ < (equilibriumOffer K (m + 2))⁻¹ := by
    rw [inv_equilibriumOffer_eq_invOfferAux hK hn, inv_equilibriumOffer_eq_invOfferAux hK hm]
    exact invOfferAux_strictMono_right K hK hnm
  exact (inv_lt_inv₀ (equilibriumOffer_mem_Ioo hK hn).1 hpos_m).mp hinv

/-- For fixed responder count `L ≥ 2`, the closed-form equilibrium offer `equilibriumOffer K L` is
strictly increasing as proposer count `K ≥ 2` increases (`n ↦ equilibriumOffer (n + 2) L`). -/
theorem equilibriumOffer_strictMono_left {L : ℕ} (hL : 2 ≤ L) :
    StrictMono (fun n ↦ equilibriumOffer (n + 2) L) := by
  intro n m hnm
  have hn : 2 ≤ n + 2 := by omega
  have hm : 2 ≤ m + 2 := by omega
  have hn1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast hn
    linarith
  have hm1 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast hm
    linarith
  have hx_lt : 1 / (((m + 2 : ℕ) : ℝ) - 1) < 1 / (((n + 2 : ℕ) : ℝ) - 1) := by
    refine one_div_lt_one_div_of_lt hn1 ?_
    have hlt : ((n + 2 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 < m + 2)
    linarith
  have hpos_n : 0 < equilibriumOffer (n + 2) L := (equilibriumOffer_mem_Ioo hn hL).1
  have hinv : (equilibriumOffer (m + 2) L)⁻¹ < (equilibriumOffer (n + 2) L)⁻¹ := by
    rw [inv_equilibriumOffer_eq_invOfferAux hn hL, inv_equilibriumOffer_eq_invOfferAux hm hL]
    exact invOfferAux_strictMono_x hL (one_div_pos.mpr hm1) hx_lt
  exact (inv_lt_inv₀ (equilibriumOffer_mem_Ioo hm hL).1 hpos_n).mp hinv

private lemma one_sub_pow_strictMono_right {K : ℕ} (hK : 2 ≤ K) :
    StrictMono (fun n ↦ 1 - (1 - 1 / (K : ℝ)) ^ (n + 2)) := by
  intro n m hnm
  obtain ⟨hu0, hu1⟩ := one_sub_inv_mem_Ioo hK
  have hpow : (1 - 1 / (K : ℝ)) ^ (m + 2) < (1 - 1 / (K : ℝ)) ^ (n + 2) :=
    pow_lt_pow_right_of_lt_one₀ hu0 hu1 (by omega)
  linarith

private lemma one_sub_pow_strictAnti_left {L : ℕ} (hL : 2 ≤ L) :
    StrictAnti (fun n ↦ 1 - (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ L) := by
  intro n m hnm
  have hn : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
  have hKpos : (0 : ℝ) < (n + 2 : ℕ) := by linarith
  have hlt_K : ((n + 2 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 < m + 2)
  have h1u : 1 - 1 / ((n + 2 : ℕ) : ℝ) < 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
    linarith [one_div_lt_one_div_of_lt hKpos hlt_K]
  have hu0 : 0 ≤ 1 - 1 / ((n + 2 : ℕ) : ℝ) := (one_sub_inv_mem_Ioo (by omega : 2 ≤ n + 2)).1.le
  have hpow : (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ L < (1 - 1 / ((m + 2 : ℕ) : ℝ)) ^ L :=
    pow_lt_pow_left₀ h1u hu0 (by omega)
  linarith

private lemma responderMatchAvg_strictAnti_right {K : ℕ} (hK : 2 ≤ K) :
    StrictAnti (fun n ↦
      ((K : ℝ) / ((n + 2 : ℕ) : ℝ)) * (1 - (1 - 1 / (K : ℝ)) ^ (n + 2))) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  set N : ℕ := n + 2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast (by omega : 0 < N + 1)
  obtain ⟨hu0, hu1⟩ := one_sub_inv_mem_Ioo hK
  set u : ℝ := 1 - 1 / (K : ℝ)
  have h1 : ((K : ℝ) / ((N + 1 : ℕ) : ℝ)) * (1 - u ^ (N + 1)) =
      (∑ j ∈ Finset.range (N + 1), u ^ j) / ((N + 1 : ℕ) : ℝ) :=
    responder_match_factor_eq_avg hK (by omega)
  have h2 : ((K : ℝ) / (N : ℝ)) * (1 - u ^ N) =
      (∑ j ∈ Finset.range N, u ^ j) / (N : ℝ) :=
    responder_match_factor_eq_avg hK (by omega)
  change ((K : ℝ) / ((N + 1 : ℕ) : ℝ)) * (1 - u ^ (N + 1)) < ((K : ℝ) / (N : ℝ)) * (1 - u ^ N)
  rw [h1, h2, div_lt_div_iff₀ hN1pos hNpos, Finset.sum_range_succ]
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hlt_all : ∀ j ∈ Finset.range N, u ^ N < u ^ j := fun j hj ↦
    pow_lt_pow_right_of_lt_one₀ hu0 hu1 (Finset.mem_range.mp hj)
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum_gt : (N : ℝ) * u ^ N < ∑ j ∈ Finset.range N, u ^ j := by
    calc
      (N : ℝ) * u ^ N = ∑ _j ∈ Finset.range N, u ^ N := by simp
      _ < ∑ j ∈ Finset.range N, u ^ j := Finset.sum_lt_sum_of_nonempty hne hlt_all
  linarith

private lemma responderMatchAvg_strictMono_left {L : ℕ} (hL : 2 ≤ L) :
    StrictMono (fun n ↦
      (((n + 2 : ℕ) : ℝ) / (L : ℝ)) * (1 - (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ L)) := by
  intro n m hnm
  have hn : 2 ≤ n + 2 := by omega
  have hm : 2 ≤ m + 2 := by omega
  dsimp only
  rw [responder_match_factor_eq_avg hn hL, responder_match_factor_eq_avg hm hL]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  rw [div_lt_div_iff_of_pos_right hLpos]
  have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := by exact_mod_cast (by omega : 0 < n + 2)
  have hlt_K : ((n + 2 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 < m + 2)
  have hu_lt : 1 - 1 / ((n + 2 : ℕ) : ℝ) < 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
    linarith [one_div_lt_one_div_of_lt hn_pos hlt_K]
  have hu_nn : 0 ≤ 1 - 1 / ((n + 2 : ℕ) : ℝ) := (one_sub_inv_mem_Ioo hn).1.le
  have hle : ∀ j ∈ Finset.range L,
      (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ j ≤ (1 - 1 / ((m + 2 : ℕ) : ℝ)) ^ j := fun j _ ↦
    pow_le_pow_left₀ hu_nn hu_lt.le j
  have h1mem : (1 : ℕ) ∈ Finset.range L := Finset.mem_range.mpr (by omega)
  have h1lt : (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ 1 < (1 - 1 / ((m + 2 : ℕ) : ℝ)) ^ 1 := by
    simpa using hu_lt
  exact Finset.sum_lt_sum hle ⟨1, h1mem, h1lt⟩

/-- For fixed proposer count `K ≥ 2`, the expected equilibrium proposer payoff is strictly
increasing as responder count `L ≥ 2` increases (`n ↦ equilibriumProposerPayoff K (n + 2)`). -/
theorem equilibriumProposerPayoff_strictMono_right {K : ℕ} (hK : 2 ≤ K) :
    StrictMono (fun n ↦ equilibriumProposerPayoff K (n + 2)) := by
  intro n m hnm
  dsimp only
  rw [equilibriumProposerPayoff_def, equilibriumProposerPayoff_def]
  have hn : 2 ≤ n + 2 := by omega
  have hm : 2 ≤ m + 2 := by omega
  have h1s : 1 - equilibriumOffer K (n + 2) < 1 - equilibriumOffer K (m + 2) :=
    sub_lt_sub_left (equilibriumOffer_strictAnti_right hK hnm) 1
  have hq : 1 - (1 - 1 / (K : ℝ)) ^ (n + 2) < 1 - (1 - 1 / (K : ℝ)) ^ (m + 2) :=
    one_sub_pow_strictMono_right hK hnm
  have h1s_pos : 0 < 1 - equilibriumOffer K (n + 2) :=
    sub_pos.mpr (equilibriumOffer_mem_Ioo hK hn).2
  exact mul_lt_mul'' h1s hq h1s_pos.le (one_sub_pow_mem_Ioo hK hn).1.le

/-- For fixed responder count `L ≥ 2`, the expected equilibrium proposer payoff is strictly
decreasing as proposer count `K ≥ 2` increases (`n ↦ equilibriumProposerPayoff (n + 2) L`). -/
theorem equilibriumProposerPayoff_strictAnti_left {L : ℕ} (hL : 2 ≤ L) :
    StrictAnti (fun n ↦ equilibriumProposerPayoff (n + 2) L) := by
  intro n m hnm
  dsimp only
  rw [equilibriumProposerPayoff_def, equilibriumProposerPayoff_def]
  have hm : 2 ≤ m + 2 := by omega
  have h1s : 1 - equilibriumOffer (m + 2) L < 1 - equilibriumOffer (n + 2) L :=
    sub_lt_sub_left (equilibriumOffer_strictMono_left hL hnm) 1
  have hq : 1 - (1 - 1 / ((m + 2 : ℕ) : ℝ)) ^ L < 1 - (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ L :=
    one_sub_pow_strictAnti_left hL hnm
  have h1s_pos : 0 < 1 - equilibriumOffer (m + 2) L :=
    sub_pos.mpr (equilibriumOffer_mem_Ioo hm hL).2
  have hq_pos : 0 < 1 - (1 - 1 / ((m + 2 : ℕ) : ℝ)) ^ L :=
    (one_sub_pow_mem_Ioo hm hL).1
  exact mul_lt_mul'' h1s hq h1s_pos.le hq_pos.le

/-- For fixed proposer count `K ≥ 2`, the expected equilibrium responder payoff is strictly
decreasing as responder count `L ≥ 2` increases (`n ↦ equilibriumResponderPayoff K (n + 2)`). -/
theorem equilibriumResponderPayoff_strictAnti_right {K : ℕ} (hK : 2 ≤ K) :
    StrictAnti (fun n ↦ equilibriumResponderPayoff K (n + 2)) := by
  intro n m hnm
  dsimp only
  rw [equilibriumResponderPayoff_def, equilibriumResponderPayoff_def]
  have hm : 2 ≤ m + 2 := by omega
  have hs : equilibriumOffer K (m + 2) < equilibriumOffer K (n + 2) :=
    equilibriumOffer_strictAnti_right hK hnm
  have hf : ((K : ℝ) / ((m + 2 : ℕ) : ℝ)) * (1 - (1 - 1 / (K : ℝ)) ^ (m + 2)) <
      ((K : ℝ) / ((n + 2 : ℕ) : ℝ)) * (1 - (1 - 1 / (K : ℝ)) ^ (n + 2)) :=
    responderMatchAvg_strictAnti_right hK hnm
  have hs_pos : 0 < equilibriumOffer K (m + 2) := (equilibriumOffer_mem_Ioo hK hm).1
  have hf_pos : 0 < ((K : ℝ) / ((m + 2 : ℕ) : ℝ)) * (1 - (1 - 1 / (K : ℝ)) ^ (m + 2)) := by
    rw [responder_match_factor_eq_avg hK hm]
    have hLpos : (0 : ℝ) < (m + 2 : ℕ) := by exact_mod_cast (by omega : 0 < m + 2)
    have hsum : 0 < ∑ j ∈ Finset.range (m + 2), (1 - 1 / (K : ℝ)) ^ j :=
      Finset.sum_pos (fun j _ ↦ pow_pos (one_sub_inv_mem_Ioo hK).1 j)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact div_pos hsum hLpos
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul'' hs hf hs_pos.le hf_pos.le

/-- For fixed responder count `L ≥ 2`, the expected equilibrium responder payoff is strictly
increasing as proposer count `K ≥ 2` increases (`n ↦ equilibriumResponderPayoff (n + 2) L`). -/
theorem equilibriumResponderPayoff_strictMono_left {L : ℕ} (hL : 2 ≤ L) :
    StrictMono (fun n ↦ equilibriumResponderPayoff (n + 2) L) := by
  intro n m hnm
  dsimp only
  rw [equilibriumResponderPayoff_def, equilibriumResponderPayoff_def]
  have hn : 2 ≤ n + 2 := by omega
  have hs : equilibriumOffer (n + 2) L < equilibriumOffer (m + 2) L :=
    equilibriumOffer_strictMono_left hL hnm
  have hf : (((n + 2 : ℕ) : ℝ) / (L : ℝ)) * (1 - (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ L) <
      (((m + 2 : ℕ) : ℝ) / (L : ℝ)) * (1 - (1 - 1 / ((m + 2 : ℕ) : ℝ)) ^ L) :=
    responderMatchAvg_strictMono_left hL hnm
  have hs_pos : 0 < equilibriumOffer (n + 2) L := (equilibriumOffer_mem_Ioo hn hL).1
  have hf_pos : 0 < (((n + 2 : ℕ) : ℝ) / (L : ℝ)) * (1 - (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ L) := by
    rw [responder_match_factor_eq_avg hn hL]
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hsum : 0 < ∑ j ∈ Finset.range L, (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ j :=
      Finset.sum_pos (fun j _ ↦ pow_pos (one_sub_inv_mem_Ioo hn).1 j)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact div_pos hsum hLpos
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul'' hs hf hs_pos.le hf_pos.le

end Papers.arxiv_2408_02410
