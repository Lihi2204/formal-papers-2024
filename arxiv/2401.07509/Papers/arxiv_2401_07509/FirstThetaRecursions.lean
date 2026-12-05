module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_3$", arXiv:2401.07509, https://arxiv.org/abs/2401.07509.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07509.Foundations
public import Papers.arxiv_2401_07509.Operators
public import Papers.arxiv_2401_07509.FirstDifferenceEqs
public import Papers.arxiv_2401_07509.FirstRecursions

/-!
# First- and Second-Order Difference Recursions for `ℱ₃⁽¹⁾`

This module formalizes the 10 first-order difference relations and all 45 second-order difference
recursion relations for the first discrete Appell function `ℱ₃⁽¹⁾` in Section 5 of Dwivedi and
Sahai (`arXiv:2401.07509`, 2024-01-15), in the terminating discrete regime `t₁ = (N₁ : ℂ)`,
`t₂ = (N₂ : ℂ)` with `k₁, k₂ ≥ 1`:

1. **First-order difference relations** (`discreteF3First_thetaDiff_rel01`–`rel10`): contiguous
   identities relating `ℱ₃⁽¹⁾(a₁ ± 1)`, `ℱ₃⁽¹⁾(a₂ ± 1)`, `ℱ₃⁽¹⁾(b₁ ± 1)`, `ℱ₃⁽¹⁾(b₂ ± 1)`,
   `ℱ₃⁽¹⁾(c ± 1)` to `linThetaDiffOp` (`α₀ + (α₁ / k₁) Θ_{t₁} + (α₂ / k₂) Θ_{t₂}`) acting on
   `ℱ₃⁽¹⁾`.
2. **45 second-order difference recursion relations** (`discreteF3First_thetaDiff_rec01`–`rec45`):
   all pairwise operator eliminations of the 10 first-order relations, including the sharp
   repaired forms of eqs. (5.92) and (5.117).
3. **Compiling errata disproofs** (`discreteF3First_thetaDiff_rec17_literal_ne`,
   `discreteF3First_thetaDiff_rec42_literal_ne`): explicit counterexamples on genuine
   intended-domain parameters showing the literal text of eqs. (5.92) and (5.117) fails.

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15):
  - Section 5, lines 558–567 (eqs. (5.66)–(5.75), 10 first-order difference relations):
    `discreteF3First_thetaDiff_rel01` through `discreteF3First_thetaDiff_rel10`.
  - Section 5, lines 571–639 (eqs. (5.76)–(5.120), 45 second-order difference recursions):
    `discreteF3First_thetaDiff_rec01` through `discreteF3First_thetaDiff_rec45`
    (with #17 / eq. (5.92) at lines 599–600 and #42 / eq. (5.117) at line 635 repaired).

## Formalization Notes

* Lines 599–600 (difference recursion #17) write `a₂ (a₁ + (1/k₁) Θ_{t₁} - 1) ℱ₃⁽¹⁾(a₁ - 1)` in
  the first term, omitting `- 1` from the scalar factor `(a₂ - 1)`; disproved in
  `discreteF3First_thetaDiff_rec17_literal_ne` and repaired in `discreteF3First_thetaDiff_rec17`.
* Line 635 (difference recursion #42) writes `(c + (1/k)(Θ_{t₁} + Θ_{t₂})) ℱ₃⁽¹⁾(c + 1)` with an
  undefined shared step `k`, rather than `(c + (1/k₁) Θ_{t₁} + (1/k₂) Θ_{t₂})`; disproved for
  every `k : ℂ` in `discreteF3First_thetaDiff_rec42_literal_ne` and repaired in
  `discreteF3First_thetaDiff_rec42`.
-/

public section

noncomputable section

open scoped Nat BigOperators
open Finset

namespace Papers.arxiv_2401_07509

/-! ### 1. First-Order Difference Relations for `ℱ₃⁽¹⁾` -/

private lemma linThetaDiffOp_discreteF3First
    (α₀ α₁ α₂ a₁ a₂ b₁ b₂ c x y : ℂ) (M₁ M₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp α₀ α₁ α₂ k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) =
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1),
        (α₀ + α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)) *
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y p := by
  have hk₁C : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁
  have hk₂C : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂
  rw [linThetaDiffOp_apply,
    discreteF3First_eq_sum_of_nat _ _ _ _ _ M₁ M₂ k₁ k₂ hk₁ hk₂,
    thetaDiffOp_first_discreteF3First _ _ _ _ _ M₁ M₂ k₁ k₂ hk₁ hk₂,
    thetaDiffOp_second_discreteF3First _ _ _ _ _ M₁ M₂ k₁ k₂ hk₁ hk₂]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  push_cast
  field_simp [hk₁C, hk₂C]

private lemma linThetaDiffOp_swap (α₀ α₁ α₂ : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    linThetaDiffOp α₀ α₁ α₂ k₁ k₂ (fun u v ↦ G v u) t₁ t₂ =
      linThetaDiffOp α₀ α₂ α₁ k₂ k₁ G t₂ t₁ := by
  simp only [linThetaDiffOp_apply]
  ring

private lemma discreteF3First_symm_a1_b1 (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      discreteF3First b₁ a₂ a₁ b₂ c t₁ t₂ k₁ k₂ x y := by
  rw [discreteF3First_def, discreteF3First_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3FirstTerm_def]
  ring

/-- First-order difference relation raising `a₁` by `1`. -/
theorem discreteF3First_thetaDiff_rel01 (a₁ a₂ b₁ b₂ c x y : ℂ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    a₁ * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y =
      linThetaDiffOp a₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) := by
  rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ M₁ M₂ k₁ k₂ hk₁ hk₂,
    linThetaDiffOp_discreteF3First _ _ _ _ _ _ _ _ _ _ M₁ M₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  simp only [discreteF3FirstTerm_def, one_mul, zero_mul, add_zero]
  have hpoch : a₁ * poch (a₁ + 1) m = poch a₁ m * (a₁ + (m : ℂ)) := by
    rw [← poch_succ_left, poch_succ_right]
  linear_combination (poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
    poch (-(M₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(M₂ : ℂ)) (n * k₂) /
    (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) * hpoch

/-- First-order difference relation lowering `a₁` by `1`. -/
theorem discreteF3First_thetaDiff_rel02 (a₁ a₂ b₁ b₂ c x y : ℂ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) =
      (a₁ - 1) * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteF3First_thetaDiff_rel01 (a₁ - 1) a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂ M₁ M₂).symm

/-- First-order difference relation raising `a₂` by `1`. -/
theorem discreteF3First_thetaDiff_rel03 (a₁ a₂ b₁ b₂ c x y : ℂ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    a₂ * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y =
      linThetaDiffOp a₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) := by
  have hswap : (fun u v : ℂ ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) =
      fun u v ↦ discreteF3First a₂ a₁ b₂ b₁ c v u k₂ k₁ y x := by
    ext u v; exact discreteF3First_swap a₁ a₂ b₁ b₂ c u v k₁ k₂ x y
  rw [discreteF3First_swap, hswap, linThetaDiffOp_swap]
  exact discreteF3First_thetaDiff_rel01 a₂ a₁ b₂ b₁ c y x k₂ k₁ hk₂ hk₁ M₂ M₁

/-- First-order difference relation lowering `a₂` by `1`. -/
theorem discreteF3First_thetaDiff_rel04 (a₁ a₂ b₁ b₂ c x y : ℂ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) =
      (a₂ - 1) * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteF3First_thetaDiff_rel03 a₁ (a₂ - 1) b₁ b₂ c x y k₁ k₂ hk₁ hk₂ M₁ M₂).symm

/-- First-order difference relation raising `b₁` by `1`. -/
theorem discreteF3First_thetaDiff_rel05 (a₁ a₂ b₁ b₂ c x y : ℂ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    b₁ * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y =
      linThetaDiffOp b₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) := by
  have hsymm : (fun u v : ℂ ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) =
      fun u v ↦ discreteF3First b₁ a₂ a₁ b₂ c u v k₁ k₂ x y := by
    ext u v; exact discreteF3First_symm_a1_b1 a₁ a₂ b₁ b₂ c u v k₁ k₂ x y
  rw [discreteF3First_symm_a1_b1, hsymm]
  exact discreteF3First_thetaDiff_rel01 b₁ a₂ a₁ b₂ c x y k₁ k₂ hk₁ hk₂ M₁ M₂

/-- First-order difference relation lowering `b₁` by `1`. -/
theorem discreteF3First_thetaDiff_rel06 (a₁ a₂ b₁ b₂ c x y : ℂ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) =
      (b₁ - 1) * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteF3First_thetaDiff_rel05 a₁ a₂ (b₁ - 1) b₂ c x y k₁ k₂ hk₁ hk₂ M₁ M₂).symm

/-- First-order difference relation raising `b₂` by `1`. -/
theorem discreteF3First_thetaDiff_rel07 (a₁ a₂ b₁ b₂ c x y : ℂ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    b₂ * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y =
      linThetaDiffOp b₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) := by
  have hswap : (fun u v : ℂ ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) =
      fun u v ↦ discreteF3First a₂ a₁ b₂ b₁ c v u k₂ k₁ y x := by
    ext u v; exact discreteF3First_swap a₁ a₂ b₁ b₂ c u v k₁ k₂ x y
  rw [discreteF3First_swap, hswap, linThetaDiffOp_swap]
  exact discreteF3First_thetaDiff_rel05 a₂ a₁ b₂ b₁ c y x k₂ k₁ hk₂ hk₁ M₂ M₁

/-- First-order difference relation lowering `b₂` by `1`. -/
theorem discreteF3First_thetaDiff_rel08 (a₁ a₂ b₁ b₂ c x y : ℂ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) =
      (b₂ - 1) * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ (b₂ - 1) c x y k₁ k₂ hk₁ hk₂ M₁ M₂).symm

/-- First-order difference relation lowering `c` by `1`. -/
theorem discreteF3First_thetaDiff_rel09 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    (c - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y =
      linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) := by
  have hc : NonPosIntFree c := by simpa using hc1.add_one
  rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ M₁ M₂ k₁ k₂ hk₁ hk₂,
    linThetaDiffOp_discreteF3First _ _ _ _ _ _ _ _ _ _ M₁ M₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  simp only [discreteF3FirstTerm_def, one_mul]
  have hp1 : poch (c - 1) (m + n) ≠ 0 := hc1.poch_ne_zero (m + n)
  have hp0 : poch c (m + n) ≠ 0 := hc.poch_ne_zero (m + n)
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoch : poch (c - 1) (m + n) * (c - 1 + (m : ℂ) + (n : ℂ)) =
      (c - 1) * poch c (m + n) := by
    have hL : poch (c - 1) (m + n) * (c - 1 + (m : ℂ) + (n : ℂ)) =
        poch (c - 1) (m + n + 1) := by
      rw [poch_succ_right]; congr 1; push_cast; ring
    have hR : poch (c - 1) (m + n + 1) = (c - 1) * poch c (m + n) := by
      rw [poch_succ_left]; congr 2; ring
    exact hL.trans hR
  field_simp [hp1, hp0, hm, hn]
  linear_combination -(poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
    poch (-(M₁ : ℂ)) (m * k₁) * poch (-(M₂ : ℂ)) (n * k₂) * x ^ m * y ^ n) * hpoch

/-- First-order difference relation raising `c` by `1`. -/
theorem discreteF3First_thetaDiff_rel10 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (M₁ M₂ : ℕ) :
    linThetaDiffOp c 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ) =
      c * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y := by
  have hc1 : NonPosIntFree ((c + 1) - 1) := by simpa using hc
  simpa using
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ (c + 1) x y hc1 k₁ k₂ hk₁ hk₂ M₁ M₂).symm

/-! ### 2. Forty-Five Second-Order Difference Recursion Relations for `ℱ₃⁽¹⁾` -/

private lemma td_PM {a₁ a₂ b₁ b₂ c a₁' a₂' b₁' b₂' c' x y : ℂ} {k₁ k₂ : ℕ}
    {F₂ : ℂ → ℂ → ℂ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, c₁ * discreteF3First a₁' a₂' b₁' b₂' c' (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y =
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ))
    (h2 : ∀ M₁ M₂ : ℕ, linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ (M₁ : ℂ) (M₂ : ℂ) =
      c₂ * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y) (N₁ N₂ : ℕ) :
    c₁ * c₂ * discreteF3First a₁' a₂' b₁' b₂' c' (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂ (fun u v ↦ linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PM (F₀ := fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y)
    (F₁ := fun u v ↦ discreteF3First a₁' a₂' b₁' b₂' c' u v k₁ k₂ x y) h1 h2 N₁ N₂

private lemma td_PM_rev {a₁ a₂ b₁ b₂ c a₁' a₂' b₁' b₂' c' x y : ℂ} {k₁ k₂ : ℕ}
    {F₂ : ℂ → ℂ → ℂ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, c₁ * discreteF3First a₁' a₂' b₁' b₂' c' (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y =
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ))
    (h2 : ∀ M₁ M₂ : ℕ, linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ (M₁ : ℂ) (M₂ : ℂ) =
      c₂ * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y) (N₁ N₂ : ℕ) :
    c₁ * c₂ * discreteF3First a₁' a₂' b₁' b₂' c' (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp β₀ β₁ β₂ k₁ k₂ (fun u v ↦ linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₂ u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PM_rev (F₀ := fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y)
    (F₁ := fun u v ↦ discreteF3First a₁' a₂' b₁' b₂' c' u v k₁ k₂ x y) h1 h2 N₁ N₂

private lemma td_MP {a₁ a₂ b₁ b₂ c a₁' a₂' b₁' b₂' c' x y : ℂ} {k₁ k₂ : ℕ}
    {F₁ : ℂ → ℂ → ℂ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₁ (M₁ : ℂ) (M₂ : ℂ) =
      c₁ * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y)
    (h2 : ∀ M₁ M₂ : ℕ, c₂ * discreteF3First a₁' a₂' b₁' b₂' c' (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y =
      linThetaDiffOp β₀ β₁ β₂ k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (M₁ : ℂ) (M₂ : ℂ))
    (N₁ N₂ : ℕ) :
    linThetaDiffOp α₀ α₁ α₂ k₁ k₂ (fun u v ↦ linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₁ u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      c₂ * c₁ * discreteF3First a₁' a₂' b₁' b₂' c' (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  linThetaDiffOp_pair_MP (F₀ := fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y)
    (F₂ := fun u v ↦ discreteF3First a₁' a₂' b₁' b₂' c' u v k₁ k₂ x y) h1 h2 N₁ N₂

private lemma td_MM {a₁ a₂ b₁ b₂ c x y : ℂ} {k₁ k₂ : ℕ}
    {F₁ F₂ : ℂ → ℂ → ℂ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₁ (M₁ : ℂ) (M₂ : ℂ) =
      c₁ * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y)
    (h2 : ∀ M₁ M₂ : ℕ, linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ (M₁ : ℂ) (M₂ : ℂ) =
      c₂ * discreteF3First a₁ a₂ b₁ b₂ c (M₁ : ℂ) (M₂ : ℂ) k₁ k₂ x y) (N₁ N₂ : ℕ) :
    c₂ * linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₁ (N₁ : ℂ) (N₂ : ℂ) -
      c₁ * linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_MM (F₀ := fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) h1 h2 N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, a₁ - 1)`. -/
theorem discreteF3First_thetaDiff_rec01 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * (a₁ - 1) * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₁ 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂
        (fun s w ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, b₁ - 1)`. -/
theorem discreteF3First_thetaDiff_rec02 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * (b₁ - 1) * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₁ 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, b₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec03 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * (b₂ - 1) * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₁ 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec04 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * c * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₁ 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp c 1 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, b₁ + 1)`. -/
theorem discreteF3First_thetaDiff_rec05 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * linThetaDiffOp b₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ + 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      b₁ * linThetaDiffOp a₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ + 1) b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, b₂ + 1)`. -/
theorem discreteF3First_thetaDiff_rec06 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * linThetaDiffOp b₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ + 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      b₂ * linThetaDiffOp a₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ + 1) c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, c - 1)`. -/
theorem discreteF3First_thetaDiff_rec07 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ + 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * linThetaDiffOp a₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c - 1) u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ - 1, b₁ + 1)`. -/
theorem discreteF3First_thetaDiff_rec08 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp b₁ 1 0 k₁ k₂
        (fun s w ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      b₁ * (a₁ - 1) * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ - 1, b₂ + 1)`. -/
theorem discreteF3First_thetaDiff_rec09 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp b₂ 0 1 k₁ k₂
        (fun s w ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      b₂ * (a₁ - 1) * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ - 1, c - 1)`. -/
theorem discreteF3First_thetaDiff_rec10 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun s w ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * (a₁ - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ - 1, b₁ - 1)`. -/
theorem discreteF3First_thetaDiff_rec11 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₁ - 1) * linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a₁ - 1) * linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ - 1, b₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec12 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₂ - 1) * linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a₁ - 1) * linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ - 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec13 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a₁ - 1) * linThetaDiffOp c 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, a₂ + 1)`. -/
theorem discreteF3First_thetaDiff_rec14 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * linThetaDiffOp a₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ + 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      a₂ * linThetaDiffOp a₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ + 1) b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ + 1, a₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec15 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * (a₂ - 1) * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₁ 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel01 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₁ - 1, a₂ + 1)`. -/
theorem discreteF3First_thetaDiff_rec16 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp a₂ 0 1 k₁ k₂
        (fun s w ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      a₂ * (a₁ - 1) * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Sharp repaired second-order difference recursion for `(a₁ - 1, a₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec17 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (a₂ - 1) * linThetaDiffOp (a₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a₁ - 1) * linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel02 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ + 1, a₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec18 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * (a₂ - 1) * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₂ 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ + 1, b₁ - 1)`. -/
theorem discreteF3First_thetaDiff_rec19 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * (b₁ - 1) * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₂ 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ + 1, b₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec20 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * (b₂ - 1) * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₂ 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ + 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec21 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * c * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp a₂ 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp c 1 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ + 1, b₁ + 1)`. -/
theorem discreteF3First_thetaDiff_rec22 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * linThetaDiffOp b₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ + 1) b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      b₁ * linThetaDiffOp a₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ + 1) b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ + 1, b₂ + 1)`. -/
theorem discreteF3First_thetaDiff_rec23 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * linThetaDiffOp b₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ + 1) b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      b₂ * linThetaDiffOp a₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ + 1) c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ + 1, c - 1)`. -/
theorem discreteF3First_thetaDiff_rec24 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ + 1) b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * linThetaDiffOp a₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c - 1) u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel03 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ - 1, b₁ + 1)`. -/
theorem discreteF3First_thetaDiff_rec25 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp b₁ 1 0 k₁ k₂
        (fun s w ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      b₁ * (a₂ - 1) * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ - 1, b₂ + 1)`. -/
theorem discreteF3First_thetaDiff_rec26 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp b₂ 0 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      b₂ * (a₂ - 1) * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ - 1, c - 1)`. -/
theorem discreteF3First_thetaDiff_rec27 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * (a₂ - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ - 1, b₁ - 1)`. -/
theorem discreteF3First_thetaDiff_rec28 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₁ - 1) * linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a₂ - 1) * linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ - 1, b₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec29 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₂ - 1) * linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a₂ - 1) * linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(a₂ - 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec30 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * linThetaDiffOp (a₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (a₂ - 1) * linThetaDiffOp c 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel04 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₁ + 1, b₁ - 1)`. -/
theorem discreteF3First_thetaDiff_rec31 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * (b₁ - 1) * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp b₁ 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₁ + 1, b₂ + 1)`. -/
theorem discreteF3First_thetaDiff_rec32 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * linThetaDiffOp b₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ + 1) b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      b₂ * linThetaDiffOp b₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ + 1) c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₁ + 1, b₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec33 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * (b₂ - 1) * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp b₁ 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₁ + 1, c - 1)`. -/
theorem discreteF3First_thetaDiff_rec34 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ + 1) b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * linThetaDiffOp b₁ 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c - 1) u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₁ + 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec35 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * c * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp c 1 1 k₁ k₂ (fun u v ↦ linThetaDiffOp b₁ 1 0 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM_rev (discreteF3First_thetaDiff_rel05 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₂ + 1, b₁ - 1)`. -/
theorem discreteF3First_thetaDiff_rec36 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₂ * (b₁ - 1) * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp b₂ 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₂ + 1, b₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec37 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₂ * (b₂ - 1) * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp b₂ 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₂ + 1, c - 1)`. -/
theorem discreteF3First_thetaDiff_rec38 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₂ * linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ + 1) c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * linThetaDiffOp b₂ 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c - 1) u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  linThetaDiffOp_pair_PP (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₂ + 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec39 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₂ * c * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp c 1 1 k₁ k₂ (fun u v ↦ linThetaDiffOp b₂ 0 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_PM_rev (discreteF3First_thetaDiff_rel07 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₁ - 1, b₂ - 1)`. -/
theorem discreteF3First_thetaDiff_rec40 (a₁ a₂ b₁ b₂ c x y : ℂ) (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₂ - 1) * linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (b₁ - 1) * linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₁ - 1, c - 1)`. -/
theorem discreteF3First_thetaDiff_rec41 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂ (fun u v ↦ linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * (b₁ - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Sharp repaired second-order difference recursion for `(b₁ - 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec42 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * linThetaDiffOp (b₁ - 1) 1 0 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (b₁ - 1) * linThetaDiffOp c 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel06 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₂ - 1, c - 1)`. -/
theorem discreteF3First_thetaDiff_rec43 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂ (fun u v ↦ linThetaDiffOp (c - 1) 1 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      (c - 1) * (b₂ - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  td_MP (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(b₂ - 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec44 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc : NonPosIntFree c) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * linThetaDiffOp (b₂ - 1) 0 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) -
      (b₂ - 1) * linThetaDiffOp c 1 1 k₁ k₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) u v k₁ k₂ x y) (N₁ : ℂ) (N₂ : ℂ) = 0 :=
  td_MM (discreteF3First_thetaDiff_rel08 a₁ a₂ b₁ b₂ c x y k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-- Second-order difference recursion for `(c - 1, c + 1)`. -/
theorem discreteF3First_thetaDiff_rec45 (a₁ a₂ b₁ b₂ c x y : ℂ)
    (hc1 : NonPosIntFree (c - 1)) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * (c - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linThetaDiffOp (c - 1) 1 1 k₁ k₂ (fun u v ↦ linThetaDiffOp c 1 1 k₁ k₂
        (fun s w ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) s w k₁ k₂ x y) u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  have hc : NonPosIntFree c := by simpa using hc1.add_one
  rw [mul_comm c (c - 1)]
  exact td_PM
    (discreteF3First_thetaDiff_rel09 a₁ a₂ b₁ b₂ c x y hc1 k₁ k₂ hk₁ hk₂)
    (discreteF3First_thetaDiff_rel10 a₁ a₂ b₁ b₂ c x y hc k₁ k₂ hk₁ hk₂) N₁ N₂

/-! ### 3. Compiling Errata Counterexamples for Literal Difference Recursions #17 and #42 -/

/-- Disproof of the literal `(a₁ - 1, a₂ - 1)` difference recursion on genuine intended-domain
parameters: at `a₁ = a₂ = 2`, `b₁ = b₂ = c = 1`, `N₁ = N₂ = 1`, `k₁ = k₂ = 1`, `x = y = 1`,
replacing `(a₂ - 1)` by `a₂` gives `7 ≠ 0`. -/
theorem discreteF3First_thetaDiff_rec17_literal_ne :
    (2 : ℂ) * linThetaDiffOp ((2 : ℂ) - 1) 1 0 1 1
        (fun u v ↦ discreteF3First ((2 : ℂ) - 1) 2 1 1 1 u v 1 1 1 1) (1 : ℂ) (1 : ℂ) -
      ((2 : ℂ) - 1) * linThetaDiffOp ((2 : ℂ) - 1) 0 1 1 1
        (fun u v ↦ discreteF3First 2 ((2 : ℂ) - 1) 1 1 1 u v 1 1 1 1) (1 : ℂ) (1 : ℂ) ≠ 0 := by
  have h1 := discreteF3First_thetaDiff_rel02 2 2 1 1 1 1 1 1 1 one_ne_zero one_ne_zero 1 1
  have h2 := discreteF3First_thetaDiff_rel04 2 2 1 1 1 1 1 1 1 one_ne_zero one_ne_zero 1 1
  have hsum := discreteF3First_eq_sum_of_nat 2 2 1 1 1 1 1 1 1 one_ne_zero one_ne_zero 1 1
  simp only [Nat.cast_one, Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, discreteF3FirstTerm_def] at h1 h2 hsum
  have hval : discreteF3First 2 2 1 1 1 (1 : ℂ) (1 : ℂ) 1 1 1 1 = 7 := by
    rw [hsum]; norm_num [poch_zero, poch_one, poch_succ_right, poch_nat_one]
  rw [h1, h2, show (2 : ℂ) * ((2 - 1) * discreteF3First 2 2 1 1 1 1 1 1 1 1 1) -
      (2 - 1) * ((2 - 1) * discreteF3First 2 2 1 1 1 1 1 1 1 1 1) =
      discreteF3First 2 2 1 1 1 1 1 1 1 1 1 by ring, hval]
  norm_num

/-- Disproof of the literal `(b₁ - 1, c + 1)` difference recursion for every `k : ℂ` on genuine
intended-domain parameters: at `a₁ = a₂ = 1`, `b₁ = 2`, `b₂ = 1`, `c = 1`, `N₁ = 1`, `N₂ = 2`,
`k₁ = 1`, `k₂ = 2`, `x = -2`, `y = -1`, `Θ_{t₁} ℱ₃⁽¹⁾(c + 1) + Θ_{t₂} ℱ₃⁽¹⁾(c + 1) = 0`,
making the literal second term `-2/3` independently of `k` while the first term is `-1`. -/
theorem discreteF3First_thetaDiff_rec42_literal_ne (k : ℂ) :
    (1 : ℂ) * linThetaDiffOp ((2 : ℂ) - 1) 1 0 1 2
        (fun u v ↦ discreteF3First 1 1 ((2 : ℂ) - 1) 1 1 u v 1 2 (-2) (-1)) (1 : ℂ) (2 : ℂ) -
      ((2 : ℂ) - 1) *
        ((1 : ℂ) * discreteF3First 1 1 2 1 ((1 : ℂ) + 1) (1 : ℂ) (2 : ℂ) 1 2 (-2) (-1) +
          (1 / k) *
            (thetaDiffOp
                (fun u ↦ discreteF3First 1 1 2 1 ((1 : ℂ) + 1) u (2 : ℂ) 1 2 (-2) (-1))
                (1 : ℂ) +
              thetaDiffOp
                (fun v ↦ discreteF3First 1 1 2 1 ((1 : ℂ) + 1) (1 : ℂ) v 1 2 (-2) (-1))
                (2 : ℂ))) ≠ 0 := by
  have hk2 : (2 : ℕ) ≠ 0 := by omega
  have hL := discreteF3First_thetaDiff_rel06 1 1 2 1 1 (-2) (-1) 1 2 one_ne_zero hk2 1 2
  have hS1 := discreteF3First_eq_sum_of_nat 1 1 2 1 1 1 2 1 2 one_ne_zero hk2 (-2) (-1)
  have hS2 := discreteF3First_eq_sum_of_nat 1 1 2 1 ((1 : ℂ) + 1) 1 2 1 2 one_ne_zero hk2
    (-2) (-1)
  have hT1s := thetaDiffOp_first_discreteF3First 1 1 2 1 ((1 : ℂ) + 1) 1 2 1 2 one_ne_zero hk2
    (-2) (-1)
  have hT2s := thetaDiffOp_second_discreteF3First 1 1 2 1 ((1 : ℂ) + 1) 1 2 1 2 one_ne_zero hk2
    (-2) (-1)
  simp only [Nat.cast_one, Nat.cast_ofNat, Finset.sum_product, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, discreteF3FirstTerm_def] at hL hS1 hS2 hT1s hT2s
  have hp0 : poch (-(2 : ℂ)) 4 = 0 := by
    simpa using poch_neg_nat_eq_zero_of_lt (N := 2) (n := 4) (by omega)
  have hF1 : discreteF3First 1 1 2 1 1 (1 : ℂ) (2 : ℂ) 1 2 (-2) (-1) = -1 := by
    rw [hS1]; norm_num [poch_zero, poch_one, poch_succ_right, poch_nat_one, hp0]
  have hF2 : discreteF3First 1 1 2 1 ((1 : ℂ) + 1) (1 : ℂ) (2 : ℂ) 1 2 (-2) (-1) =
      -(2 / 3 : ℂ) := by
    rw [hS2]; norm_num [poch_zero, poch_one, poch_succ_right, poch_nat_one, hp0]
  have hT1 : thetaDiffOp
      (fun u ↦ discreteF3First 1 1 2 1 ((1 : ℂ) + 1) u (2 : ℂ) 1 2 (-2) (-1)) (1 : ℂ) =
      -(2 / 3 : ℂ) := by
    rw [hT1s]; norm_num [poch_zero, poch_one, poch_succ_right, poch_nat_one, hp0]
  have hT2 : thetaDiffOp
      (fun v ↦ discreteF3First 1 1 2 1 ((1 : ℂ) + 1) (1 : ℂ) v 1 2 (-2) (-1)) (2 : ℂ) =
      (2 / 3 : ℂ) := by
    rw [hT2s]; norm_num [poch_zero, poch_one, poch_succ_right, poch_nat_one, hp0]
  rw [hL, hF1, hF2, hT1, hT2]
  norm_num

end Papers.arxiv_2401_07509
