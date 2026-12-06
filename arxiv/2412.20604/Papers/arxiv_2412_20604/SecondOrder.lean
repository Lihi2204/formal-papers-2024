module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrea Delgado, Shuzhou
   Wang, Zhenhua Wang, "Error estimates and higher order Trotter product formulas in
   Jordan-Banach algebras", arXiv:2412.20604, https://arxiv.org/abs/2412.20604, DOI:
   https://doi.org/10.1016/j.laa.2025.10.032. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20604.TaylorSeries
public import PaperLib.Analysis.JordanBanach.ShirshovCohn

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Second-Order Jordan–Trotter Product Formulas and Error Estimates

Formalization of Section 3 of Chehade, Delgado, S. Wang, and Z. Wang
(`arXiv:2412.20604`), establishing second-order Taylor coincidences, explicit remainder bounds,
telescoping convergence estimates in general unital Jordan–Banach algebras (without assuming
`‖(1 : A)‖ ≤ 1`), asymptotic `O(t^3)` error bounds, and sharp unitary Trotter estimates in unital
complex JB*-algebras:

1. **Degree-2 Taylor coincidences and explicit remainder bounds**: shows that `trotterTargetCoeff`,
   `trotterJ2Coeff`, `trotterQS2PrefixCoeff`, `trotterQS2Coeff`, and `trotterS2Coeff` match the
   coefficients of `trotterT2` (respectively `trotterWTilde`) up to degree `2`, yielding explicit
   cubic remainder bounds `norm_trotterTarget_sub_trotterT2_le`,
   `norm_trotterJ2_sub_trotterT2_le`, `norm_trotterQS2Prefix_sub_trotterWTilde_le`,
   `norm_trotterQS2_sub_trotterT2_le`, `norm_trotterS2_sub_trotterT2_le`, and
   `norm_trotterTarget_sub_trotterJ2_le`.
2. **Non-associative telescoping and Theorem 3.1**:
   proves the power-associative telescoping formula
   `unitalMulPow_sub_unitalMulPow_eq_sum_mulLeftCLM` and the $O(1/n^2)$ convergence estimate
   `norm_trotterTarget_sub_pow_trotterJ2_le` without assuming `‖(1 : A)‖ ≤ 1`.
3. **Asymptotic and quasisymmetric bounds (Propositions 3.2, Theorem 3.3, Corollary 3.4)**:
   proves `trotterTarget_sub_trotterJ2_isBigO`, `norm_trotterTarget_sub_trotterQS2_le`,
   `trotterTarget_sub_trotterQS2_isBigO`, `norm_trotterTarget_sub_trotterS2_le`, and
   `trotterTarget_sub_trotterS2_isBigO`.
4. **Sharp complex JB*-algebra unitary estimates (Theorems 3.5 and 3.6)**: proves contraction
   bounds `norm_trotterJ2_I_le_one` and `norm_trotterS2_I_le_one` and the $O(1/n^2)$ estimates
   `norm_trotterTarget_I_sub_pow_trotterJ2_le` and `norm_trotterTarget_I_sub_pow_trotterS2_le`.
5. **Genuine non-JC and non-associative witnesses**: verifies non-vacuity on the non-JC spin
   factor `CommJordan.SpinFactor CommJordan.SpinFactor.threeInvDotBilin` and on the
   non-associative complex JB*-algebra of Pauli operators inside `NormSymAlg ℂ`.

## Main declarations

* `Papers.arxiv_2412_20604.trotterTargetCoeff_deg_zero`,
  `Papers.arxiv_2412_20604.trotterTargetCoeff_deg_one`,
  `Papers.arxiv_2412_20604.trotterTargetCoeff_deg_two`,
  `Papers.arxiv_2412_20604.trotterJ2Coeff_deg_zero`,
  `Papers.arxiv_2412_20604.trotterJ2Coeff_deg_one`,
  `Papers.arxiv_2412_20604.trotterJ2Coeff_deg_two`,
  `Papers.arxiv_2412_20604.trotterQS2PrefixCoeff_deg_zero`,
  `Papers.arxiv_2412_20604.trotterQS2PrefixCoeff_deg_one`,
  `Papers.arxiv_2412_20604.trotterQS2PrefixCoeff_deg_two`,
  `Papers.arxiv_2412_20604.trotterQS2Coeff_deg_zero`,
  `Papers.arxiv_2412_20604.trotterQS2Coeff_deg_one`,
  `Papers.arxiv_2412_20604.trotterQS2Coeff_deg_two`,
  `Papers.arxiv_2412_20604.trotterS2Coeff_deg_zero`,
  `Papers.arxiv_2412_20604.trotterS2Coeff_deg_one`,
  `Papers.arxiv_2412_20604.trotterS2Coeff_deg_two`
* `Papers.arxiv_2412_20604.sum_range_three_trotterTargetCoeff`,
  `Papers.arxiv_2412_20604.norm_trotterTarget_sub_trotterT2_le`,
  `Papers.arxiv_2412_20604.norm_trotterJ2_sub_trotterT2_le`,
  `Papers.arxiv_2412_20604.norm_trotterQS2Prefix_sub_trotterWTilde_le`,
  `Papers.arxiv_2412_20604.norm_trotterQS2_sub_trotterT2_le`,
  `Papers.arxiv_2412_20604.norm_trotterS2_sub_trotterT2_le`,
  `Papers.arxiv_2412_20604.norm_trotterTarget_sub_trotterJ2_le`
* `Papers.arxiv_2412_20604.unitalMulPow_sub_unitalMulPow_eq_sum_mulLeftCLM`,
  `Papers.arxiv_2412_20604.norm_trotterTarget_sub_pow_trotterJ2_le`,
  `Papers.arxiv_2412_20604.trotterTarget_sub_trotterJ2_isBigO`
* `Papers.arxiv_2412_20604.norm_trotterTarget_sub_trotterQS2_le`,
  `Papers.arxiv_2412_20604.trotterTarget_sub_trotterQS2_isBigO`,
  `Papers.arxiv_2412_20604.norm_trotterTarget_sub_trotterS2_le`,
  `Papers.arxiv_2412_20604.trotterTarget_sub_trotterS2_isBigO`
* `Papers.arxiv_2412_20604.norm_trotterJ2_I_le_one`,
  `Papers.arxiv_2412_20604.norm_trotterTarget_I_sub_pow_trotterJ2_le`,
  `Papers.arxiv_2412_20604.norm_trotterS2_I_le_one`,
  `Papers.arxiv_2412_20604.norm_trotterTarget_I_sub_pow_trotterS2_le`
* `Papers.arxiv_2412_20604.spinFactor_nonJC_trotter_witness`,
  `Papers.arxiv_2412_20604.pauli_jbStar_nonassoc_trotter_witness`

## Source correspondence

* `main_20251030.tex` (`arXiv:2412.20604`):
  - `\label{ineq:E-T2:error}`, `\label{ineq:F-T2:error}` — `norm_trotterTarget_sub_trotterT2_le`,
    `norm_trotterJ2_sub_trotterT2_le`
  - `\label{thm:Trotter:first:JordanBanach}`,
    `\label{ineq:En-Fn:error}` — `unitalMulPow_sub_unitalMulPow_eq_sum_mulLeftCLM`,
    `norm_trotterTarget_sub_pow_trotterJ2_le`
  - `\label{prop:Trotter:first:JordanBanach}` — `trotterTarget_sub_trotterJ2_isBigO`
  - `\label{thm:Trotter:quasisymmetric:JordanBanach}`, `\label{notion:Vj}` —
    `norm_trotterQS2Prefix_sub_trotterWTilde_le`, `norm_trotterTarget_sub_trotterQS2_le`,
    `trotterTarget_sub_trotterQS2_isBigO`
  - `\label{coro:Trotter:second:JordanBanach}` — `norm_trotterTarget_sub_trotterS2_le`,
    `trotterTarget_sub_trotterS2_isBigO`
  - `\label{thm:Trotter:first:JB*}`, `\label{ineq:Trotter:first:JB*}` —
    `norm_trotterJ2_I_le_one`, `norm_trotterTarget_I_sub_pow_trotterJ2_le`
  - `\label{thm:Trotter:second:JB*}` — `norm_trotterS2_I_le_one`,
    `norm_trotterTarget_I_sub_pow_trotterS2_le`

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter Topology PaperLib PaperLib.JordanBanach PaperLib.CommJordan
open JordanBanach CommJordan
open scoped JordanAlgHom Nat

namespace Papers.arxiv_2412_20604

/-! ### 1. Degree-2 Taylor Coincidences and Explicit Remainder Bounds -/

section DegreeTwoCoincidences

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

private lemma cauchyMulCoeff_eq_jordanBanach {J : Type*} [NonUnitalNonAssocSemiring J]
    (f g : ℕ → J) (n : ℕ) :
    cauchyMulCoeff f g n = JordanBanach.cauchyMul f g n := by
  rw [cauchyMulCoeff_def, JordanBanach.cauchyMul_eq_sum_range]

private lemma cauchyMulCoeff_congr_le {J : Type*} [Mul J] [AddCommMonoid J]
    {f f' g g' : ℕ → J} {N : ℕ} (hf : ∀ k ≤ N, f k = f' k) (hg : ∀ k ≤ N, g k = g' k)
    {n : ℕ} (hn : n ≤ N) :
    cauchyMulCoeff f g n = cauchyMulCoeff f' g' n := by
  rw [cauchyMulCoeff_def, cauchyMulCoeff_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hf k (hk_le.trans hn), hg (n - k) ((Nat.sub_le n k).trans hn)]

private lemma cauchyMulCoeff_expTerm_lt_three {f g : ℕ → A} (x y : A)
    (hf : ∀ k < 3, f k = JordanBanach.expTerm 𝕜 x k)
    (hg : ∀ k < 3, g k = JordanBanach.expTerm 𝕜 y k) :
    ∀ k < 3, cauchyMulCoeff f g k = JordanBanach.expTerm 𝕜 (x + y) k := by
  intro k hk
  have hle : k ≤ 2 := Nat.lt_succ_iff.mp hk
  rw [cauchyMulCoeff_congr_le (fun j hj ↦ hf j (by omega)) (fun j hj ↦ hg j (by omega)) hle,
    cauchyMulCoeff_eq_jordanBanach]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [JordanBanach.expTerm_cauchyMul_deg_zero, JordanBanach.expTerm_zero]
  · rw [JordanBanach.expTerm_cauchyMul_deg_one, JordanBanach.expTerm_one]
  · exact JordanBanach.expTerm_cauchyMul_deg_two 𝕜 x y

private lemma jordanTripleCoeff_expTerm_lt_three {f g h : ℕ → A} (x y z : A)
    (hf : ∀ k < 3, f k = JordanBanach.expTerm 𝕜 x k)
    (hg : ∀ k < 3, g k = JordanBanach.expTerm 𝕜 y k)
    (hh : ∀ k < 3, h k = JordanBanach.expTerm 𝕜 z k) :
    ∀ k < 3, jordanTripleCoeff f g h k = JordanBanach.expTerm 𝕜 (x + y + z) k := by
  intro k hk
  have hfg := cauchyMulCoeff_expTerm_lt_three 𝕜 x y hf hg
  have hgh := cauchyMulCoeff_expTerm_lt_three 𝕜 y z hg hh
  have hfh := cauchyMulCoeff_expTerm_lt_three 𝕜 x z hf hh
  have h1 := cauchyMulCoeff_expTerm_lt_three 𝕜 (x + y) z hfg hh k hk
  have h2 := cauchyMulCoeff_expTerm_lt_three 𝕜 (y + z) x hgh hf k hk
  have h3 := cauchyMulCoeff_expTerm_lt_three 𝕜 (x + z) y hfh hg k hk
  rw [show y + z + x = x + y + z by abel] at h2
  rw [show x + z + y = x + y + z by abel] at h3
  rw [jordanTripleCoeff_def, h1, h2, h3, add_sub_cancel_right]

private lemma quadOpCoeff_expTerm_lt_three {f g : ℕ → A} (x y : A)
    (hf : ∀ k < 3, f k = JordanBanach.expTerm 𝕜 x k)
    (hg : ∀ k < 3, g k = JordanBanach.expTerm 𝕜 y k) :
    ∀ k < 3, quadOpCoeff 𝕜 f g k = JordanBanach.expTerm 𝕜 ((2 : 𝕜) • x + y) k := by
  intro k hk
  rw [quadOpCoeff_eq_jordanTripleCoeff, two_smul]
  simpa only [add_assoc, add_comm y x] using
    jordanTripleCoeff_expTerm_lt_three 𝕜 x y x hf hg hf k hk

private lemma sum_fin_two_mul_add_one {E : Type*} [AddCommMonoid E] {p j : ℕ}
    (f : Fin (2 * p + 1) → E) (hj : j + 1 ≤ p) :
    ∑ i : Fin (2 * (j + 1) + 1), f ⟨i.1, by omega⟩ =
      f ⟨2 * j + 1, by omega⟩ + (∑ i : Fin (2 * j + 1), f ⟨i.1, by omega⟩) +
        f ⟨2 * j + 2, by omega⟩ := by
  change ∑ i : Fin (2 * j + 2 + 1), f ⟨i.1, by omega⟩ = _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  change (∑ i : Fin (2 * j + 1 + 1), f ⟨i.1, by omega⟩) + f ⟨2 * j + 2, by omega⟩ = _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  abel

private lemma trotterTargetCoeff_lt_three {m : ℕ} (a : Fin m → A) :
    ∀ k < 3, trotterTargetCoeff 𝕜 a k = JordanBanach.expTerm 𝕜 (∑ i, a i) k :=
  fun _ _ ↦ rfl

private lemma trotterJ2Coeff_lt_three {m : ℕ} (a : Fin m → A) :
    ∀ k < 3, trotterJ2Coeff 𝕜 a k = JordanBanach.expTerm 𝕜 (∑ i, a i) k := by
  induction m with
  | zero =>
    intro k hk
    rw [trotterJ2Coeff_def, Finset.univ_eq_empty, Finset.sum_empty]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp
    · simp [JordanBanach.expTerm_one]
    · simp [JordanBanach.expTerm_two]
  | succ n ih =>
    cases n with
    | zero =>
      intro k _
      rw [trotterJ2Coeff_def, Fin.sum_univ_one]
    | succ r =>
      intro k hk
      rw [trotterJ2Coeff_def]
      have hc := cauchyMulCoeff_expTerm_lt_three 𝕜 (a (Fin.last (r + 1)))
        (∑ i : Fin (r + 1), a i.castSucc) (fun j _ ↦ rfl) (ih fun i ↦ a i.castSucc) k hk
      rwa [add_comm (a (Fin.last (r + 1))), ← Fin.sum_univ_castSucc] at hc

private lemma trotterQS2PrefixCoeff_lt_three {p : ℕ} (a : Fin (2 * p + 1) → A) :
    ∀ (j : ℕ) (hj : j ≤ p) (k : ℕ), k < 3 →
      trotterQS2PrefixCoeff 𝕜 a j hj k =
        JordanBanach.expTerm 𝕜 (∑ i : Fin (2 * j + 1), a ⟨i.1, by omega⟩) k := by
  intro j
  induction j with
  | zero =>
    intro hj k _
    rw [trotterQS2PrefixCoeff_def, Fin.sum_univ_one]
    rfl
  | succ j ih =>
    intro hj k hk
    rw [trotterQS2PrefixCoeff_def]
    have htr := jordanTripleCoeff_expTerm_lt_three 𝕜 (a ⟨2 * j + 1, by omega⟩)
      (∑ i : Fin (2 * j + 1), a ⟨i.1, by omega⟩) (a ⟨2 * j + 2, by omega⟩)
      (fun l _ ↦ rfl) (ih (Nat.le_of_succ_le hj)) (fun l _ ↦ rfl) k hk
    rwa [← sum_fin_two_mul_add_one a hj] at htr

private lemma trotterQS2Coeff_lt_three {p : ℕ} (a : Fin (2 * p + 1) → A) :
    ∀ k < 3, trotterQS2Coeff 𝕜 a k = JordanBanach.expTerm 𝕜 (∑ i, a i) k := by
  intro k hk
  rw [trotterQS2Coeff_def, trotterQS2PrefixCoeff_lt_three 𝕜 a p le_rfl k hk]

private lemma trotterS2Coeff_lt_three {m : ℕ} (a : Fin m → A) :
    ∀ k < 3, trotterS2Coeff 𝕜 a k = JordanBanach.expTerm 𝕜 (∑ i, a i) k := by
  induction m with
  | zero =>
    intro k hk
    rw [trotterS2Coeff_def, Finset.univ_eq_empty, Finset.sum_empty]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp
    · simp [JordanBanach.expTerm_one]
    · simp [JordanBanach.expTerm_two]
  | succ n ih =>
    cases n with
    | zero =>
      intro k _
      rw [trotterS2Coeff_def, Fin.sum_univ_one]
    | succ r =>
      intro k hk
      rw [trotterS2Coeff_def]
      have hq := quadOpCoeff_expTerm_lt_three 𝕜 ((2⁻¹ : 𝕜) • a (Fin.last (r + 1)))
        (∑ i : Fin (r + 1), a i.castSucc) (fun l _ ↦ rfl) (ih fun i ↦ a i.castSucc) k hk
      have h2 : (2 : 𝕜) • ((2⁻¹ : 𝕜) • a (Fin.last (r + 1))) = a (Fin.last (r + 1)) := by
        rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]
      rwa [h2, add_comm (a (Fin.last (r + 1))), ← Fin.sum_univ_castSucc] at hq

theorem trotterTargetCoeff_deg_zero {m : ℕ} (a : Fin m → A) :
    trotterTargetCoeff 𝕜 a 0 = 1 := by
  rw [trotterTargetCoeff_lt_three 𝕜 a 0 (by omega), JordanBanach.expTerm_zero]

theorem trotterTargetCoeff_deg_one {m : ℕ} (a : Fin m → A) :
    trotterTargetCoeff 𝕜 a 1 = ∑ i, a i := by
  rw [trotterTargetCoeff_lt_three 𝕜 a 1 (by omega), JordanBanach.expTerm_one]

theorem trotterTargetCoeff_deg_two {m : ℕ} (a : Fin m → A) :
    trotterTargetCoeff 𝕜 a 2 = (2⁻¹ : 𝕜) • ((∑ i, a i) * (∑ i, a i)) := by
  rw [trotterTargetCoeff_lt_three 𝕜 a 2 (by omega), JordanBanach.expTerm_two]

theorem trotterJ2Coeff_deg_zero {m : ℕ} (a : Fin m → A) :
    trotterJ2Coeff 𝕜 a 0 = 1 := by
  rw [trotterJ2Coeff_lt_three 𝕜 a 0 (by omega), JordanBanach.expTerm_zero]

theorem trotterJ2Coeff_deg_one {m : ℕ} (a : Fin m → A) :
    trotterJ2Coeff 𝕜 a 1 = ∑ i, a i := by
  rw [trotterJ2Coeff_lt_three 𝕜 a 1 (by omega), JordanBanach.expTerm_one]

theorem trotterJ2Coeff_deg_two {m : ℕ} (a : Fin m → A) :
    trotterJ2Coeff 𝕜 a 2 = (2⁻¹ : 𝕜) • ((∑ i, a i) * (∑ i, a i)) := by
  rw [trotterJ2Coeff_lt_three 𝕜 a 2 (by omega), JordanBanach.expTerm_two]

theorem trotterQS2PrefixCoeff_deg_zero {p : ℕ} (a : Fin (2 * p + 1) → A) (j : ℕ) (hj : j ≤ p) :
    trotterQS2PrefixCoeff 𝕜 a j hj 0 = 1 := by
  rw [trotterQS2PrefixCoeff_lt_three 𝕜 a j hj 0 (by omega), JordanBanach.expTerm_zero]

theorem trotterQS2PrefixCoeff_deg_one {p : ℕ} (a : Fin (2 * p + 1) → A) (j : ℕ) (hj : j ≤ p) :
    trotterQS2PrefixCoeff 𝕜 a j hj 1 = ∑ i : Fin (2 * j + 1), a ⟨i.1, by omega⟩ := by
  rw [trotterQS2PrefixCoeff_lt_three 𝕜 a j hj 1 (by omega), JordanBanach.expTerm_one]

theorem trotterQS2PrefixCoeff_deg_two {p : ℕ} (a : Fin (2 * p + 1) → A) (j : ℕ) (hj : j ≤ p) :
    trotterQS2PrefixCoeff 𝕜 a j hj 2 =
      (2⁻¹ : 𝕜) • ((∑ i : Fin (2 * j + 1), a ⟨i.1, by omega⟩) *
        ∑ i : Fin (2 * j + 1), a ⟨i.1, by omega⟩) := by
  rw [trotterQS2PrefixCoeff_lt_three 𝕜 a j hj 2 (by omega), JordanBanach.expTerm_two]

theorem trotterQS2Coeff_deg_zero {p : ℕ} (a : Fin (2 * p + 1) → A) :
    trotterQS2Coeff 𝕜 a 0 = 1 := by
  rw [trotterQS2Coeff_lt_three 𝕜 a 0 (by omega), JordanBanach.expTerm_zero]

theorem trotterQS2Coeff_deg_one {p : ℕ} (a : Fin (2 * p + 1) → A) :
    trotterQS2Coeff 𝕜 a 1 = ∑ i, a i := by
  rw [trotterQS2Coeff_lt_three 𝕜 a 1 (by omega), JordanBanach.expTerm_one]

theorem trotterQS2Coeff_deg_two {p : ℕ} (a : Fin (2 * p + 1) → A) :
    trotterQS2Coeff 𝕜 a 2 = (2⁻¹ : 𝕜) • ((∑ i, a i) * (∑ i, a i)) := by
  rw [trotterQS2Coeff_lt_three 𝕜 a 2 (by omega), JordanBanach.expTerm_two]

theorem trotterS2Coeff_deg_zero {m : ℕ} (a : Fin m → A) :
    trotterS2Coeff 𝕜 a 0 = 1 := by
  rw [trotterS2Coeff_lt_three 𝕜 a 0 (by omega), JordanBanach.expTerm_zero]

theorem trotterS2Coeff_deg_one {m : ℕ} (a : Fin m → A) :
    trotterS2Coeff 𝕜 a 1 = ∑ i, a i := by
  rw [trotterS2Coeff_lt_three 𝕜 a 1 (by omega), JordanBanach.expTerm_one]

theorem trotterS2Coeff_deg_two {m : ℕ} (a : Fin m → A) :
    trotterS2Coeff 𝕜 a 2 = (2⁻¹ : 𝕜) • ((∑ i, a i) * (∑ i, a i)) := by
  rw [trotterS2Coeff_lt_three 𝕜 a 2 (by omega), JordanBanach.expTerm_two]

private lemma sum_range_three_eq_of_lt_three {c : ℕ → A} {x : A}
    (hc : ∀ k < 3, c k = JordanBanach.expTerm 𝕜 x k) (z : 𝕜) :
    ∑ k ∈ range 3, z ^ k • c k = 1 + z • x + ((2⁻¹ : 𝕜) * z ^ 2) • (x * x) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hc 0 (by omega), hc 1 (by omega), hc 2 (by omega)]
  simp only [pow_zero, one_smul, pow_one, JordanBanach.expTerm_zero, JordanBanach.expTerm_one,
    JordanBanach.expTerm_two, smul_smul, mul_comm (z ^ 2)]

/-- Degree-2 Taylor polynomial identity `∑ k ∈ range 3, z ^ k • trotterTargetCoeff 𝕜 a k = T_2(z)`.
-/
theorem sum_range_three_trotterTargetCoeff {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ∑ k ∈ range 3, z ^ k • trotterTargetCoeff 𝕜 a k = trotterT2 𝕜 a z := by
  rw [sum_range_three_eq_of_lt_three 𝕜 (trotterTargetCoeff_lt_three 𝕜 a) z, trotterT2_def]

/-- Degree-2 Taylor polynomial identity `∑ k ∈ range 3, z ^ k • trotterJ2Coeff 𝕜 a k = T_2(z)`. -/
theorem sum_range_three_trotterJ2Coeff {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ∑ k ∈ range 3, z ^ k • trotterJ2Coeff 𝕜 a k = trotterT2 𝕜 a z := by
  rw [sum_range_three_eq_of_lt_three 𝕜 (trotterJ2Coeff_lt_three 𝕜 a) z, trotterT2_def]

/-- Degree-2 Taylor polynomial identity for the prefix quasisymmetric approximant `W_j`. -/
theorem sum_range_three_trotterQS2PrefixCoeff {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜)
    (j : ℕ) (hj : j ≤ p) :
    ∑ k ∈ range 3, z ^ k • trotterQS2PrefixCoeff 𝕜 a j hj k = trotterWTilde 𝕜 a z j hj := by
  rw [sum_range_three_eq_of_lt_three 𝕜 (trotterQS2PrefixCoeff_lt_three 𝕜 a j hj) z,
    trotterWTilde_def]

/-- Degree-2 Taylor polynomial identity `∑ k ∈ range 3, z ^ k • trotterQS2Coeff 𝕜 a k = T_2(z)`. -/
theorem sum_range_three_trotterQS2Coeff {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) :
    ∑ k ∈ range 3, z ^ k • trotterQS2Coeff 𝕜 a k = trotterT2 𝕜 a z := by
  rw [sum_range_three_eq_of_lt_three 𝕜 (trotterQS2Coeff_lt_three 𝕜 a) z, trotterT2_def]

/-- Degree-2 Taylor polynomial identity `∑ k ∈ range 3, z ^ k • trotterS2Coeff 𝕜 a k = T_2(z)`. -/
theorem sum_range_three_trotterS2Coeff {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ∑ k ∈ range 3, z ^ k • trotterS2Coeff 𝕜 a k = trotterT2 𝕜 a z := by
  rw [sum_range_three_eq_of_lt_three 𝕜 (trotterS2Coeff_lt_three 𝕜 a) z, trotterT2_def]

private lemma norm_sub_sum_three_le {f : 𝕜 → A} {c : ℕ → A} {M r : ℝ}
    (hf : HasEntireCoeffSeries 𝕜 f c) (hc : IsNormalizedExpMajorized c M r) (z : 𝕜) :
    ‖f z - ∑ k ∈ range 3, z ^ k • c k‖ ≤
      (M / 6) * ‖z‖ ^ 3 * r ^ 3 * Real.exp (‖z‖ * r) := by
  have h := hc.norm_sub_sum_le hf (by norm_num : 1 ≤ 3) z
  have hfac : ((3 : ℕ)! : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at h
  refine h.trans_eq ?_
  rw [mul_pow]
  ring

/-- Second-order Taylor remainder bound for `trotterTarget`. -/
theorem norm_trotterTarget_sub_trotterT2_le {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ‖trotterTarget 𝕜 a z - trotterT2 𝕜 a z‖ ≤
      (1 / 6 : ℝ) * ‖z‖ ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (‖z‖ * ∑ k, ‖a k‖) := by
  rw [← sum_range_three_trotterTargetCoeff 𝕜 a z]
  have h := norm_sub_sum_three_le 𝕜 (hasEntireCoeffSeries_trotterTarget 𝕜 a)
    (isNormalizedExpMajorized_trotterTarget 𝕜 a) z
  have hnorm : ‖∑ k, a k‖ ≤ ∑ k, ‖a k‖ := norm_sum_le _ _
  refine h.trans ?_
  gcongr

/-- Second-order Taylor remainder bound for `trotterJ2`. -/
theorem norm_trotterJ2_sub_trotterT2_le {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ‖trotterJ2 𝕜 a z - trotterT2 𝕜 a z‖ ≤
      (1 / 6 : ℝ) * ‖z‖ ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (‖z‖ * ∑ k, ‖a k‖) := by
  rw [← sum_range_three_trotterJ2Coeff 𝕜 a z]
  exact norm_sub_sum_three_le 𝕜 (hasEntireCoeffSeries_trotterJ2 𝕜 a)
    (isNormalizedExpMajorized_trotterJ2 𝕜 a) z

/-- Second-order Taylor remainder bound for the prefix quasisymmetric approximant
`W_j - \widetilde{T}_j`. -/
theorem norm_trotterQS2Prefix_sub_trotterWTilde_le {p : ℕ} (a : Fin (2 * p + 1) → A)
    (z : 𝕜) (j : ℕ) (hj : j ≤ p) :
    ‖trotterQS2Prefix 𝕜 a z j hj - trotterWTilde 𝕜 a z j hj‖ ≤
      ((3 : ℝ) ^ j / 6) * ‖z‖ ^ 3 * (∑ k : Fin (2 * j + 1), ‖a ⟨k.1, by omega⟩‖) ^ 3 *
        Real.exp (‖z‖ * ∑ k : Fin (2 * j + 1), ‖a ⟨k.1, by omega⟩‖) := by
  rw [← sum_range_three_trotterQS2PrefixCoeff 𝕜 a z j hj]
  exact norm_sub_sum_three_le 𝕜 (hasEntireCoeffSeries_trotterQS2Prefix 𝕜 a j hj)
    (isNormalizedExpMajorized_trotterQS2Prefix 𝕜 a j hj) z

/-- Second-order Taylor remainder bound for `trotterQS2`. -/
theorem norm_trotterQS2_sub_trotterT2_le {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) :
    ‖trotterQS2 𝕜 a z - trotterT2 𝕜 a z‖ ≤
      ((3 : ℝ) ^ p / 6) * ‖z‖ ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (‖z‖ * ∑ k, ‖a k‖) := by
  rw [← sum_range_three_trotterQS2Coeff 𝕜 a z]
  exact norm_sub_sum_three_le 𝕜 (hasEntireCoeffSeries_trotterQS2 𝕜 a)
    (isNormalizedExpMajorized_trotterQS2 𝕜 a) z

/-- Second-order Taylor remainder bound for `trotterS2`. -/
theorem norm_trotterS2_sub_trotterT2_le {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ‖trotterS2 𝕜 a z - trotterT2 𝕜 a z‖ ≤
      ((3 : ℝ) ^ (m - 1) / 6) * ‖z‖ ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (‖z‖ * ∑ k, ‖a k‖) := by
  rw [← sum_range_three_trotterS2Coeff 𝕜 a z]
  exact norm_sub_sum_three_le 𝕜 (hasEntireCoeffSeries_trotterS2 𝕜 a)
    (isNormalizedExpMajorized_trotterS2 𝕜 a) z

/-- Third-order discrepancy bound between `trotterTarget` and `trotterJ2` for arbitrary `z : 𝕜`. -/
theorem norm_trotterTarget_sub_trotterJ2_le {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ‖trotterTarget 𝕜 a z - trotterJ2 𝕜 a z‖ ≤
      (1 / 3 : ℝ) * ‖z‖ ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (‖z‖ * ∑ k, ‖a k‖) := by
  have h1 := norm_trotterTarget_sub_trotterT2_le 𝕜 a z
  have h2 := norm_trotterJ2_sub_trotterT2_le 𝕜 a z
  calc
    ‖trotterTarget 𝕜 a z - trotterJ2 𝕜 a z‖
        = ‖(trotterTarget 𝕜 a z - trotterT2 𝕜 a z) - (trotterJ2 𝕜 a z - trotterT2 𝕜 a z)‖ := by
          rw [sub_sub_sub_cancel_right]
    _ ≤ ‖trotterTarget 𝕜 a z - trotterT2 𝕜 a z‖ + ‖trotterJ2 𝕜 a z - trotterT2 𝕜 a z‖ :=
          norm_sub_le _ _
    _ ≤ (1 / 6 : ℝ) * ‖z‖ ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (‖z‖ * ∑ k, ‖a k‖) +
          (1 / 6 : ℝ) * ‖z‖ ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (‖z‖ * ∑ k, ‖a k‖) :=
          add_le_add h1 h2
    _ = (1 / 3 : ℝ) * ‖z‖ ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (‖z‖ * ∑ k, ‖a k‖) := by ring

end DegreeTwoCoincidences

/-! ### 2. Non-Associative Telescoping and Theorem 3.1 -/

section FirstOrderAndSecondOrderJB

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

private lemma iterate_mulLeftCLM_one (F : A) (n : ℕ) :
    (JordanBanach.mulLeftCLM 𝕜 F)^[n] 1 = unitalMulPow F n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, JordanBanach.mulLeftCLM_apply,
      add_comm k 1, JordanBanach.unitalMulPow_add, unitalMulPow_one]

private lemma iterate_clm_sub (T : A →L[𝕜] A) (j : ℕ) (x y : A) :
    T^[j] x - T^[j] y = T^[j] (x - y) := by
  induction j with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', ← map_sub, ih]

private lemma norm_iterate_clm_le (T : A →L[𝕜] A) (j : ℕ) (x : A) :
    ‖T^[j] x‖ ≤ ‖T‖ ^ j * ‖x‖ := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc
      ‖T (T^[k] x)‖ ≤ ‖T‖ * ‖T^[k] x‖ := ContinuousLinearMap.le_opNorm T _
      _ ≤ ‖T‖ * (‖T‖ ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg T)
      _ = ‖T‖ * ‖T‖ ^ k * ‖x‖ := by ring

/-- Non-associative power-associative telescoping formula
`E^[n] - F^[n] = ∑ j ∈ range n, M_F^j ((E - F) * E^[n - 1 - j])`. -/
theorem unitalMulPow_sub_unitalMulPow_eq_sum_mulLeftCLM (E F : A) (n : ℕ) :
    unitalMulPow E n - unitalMulPow F n =
      ∑ j ∈ range n,
        (JordanBanach.mulLeftCLM 𝕜 F)^[j] ((E - F) * unitalMulPow E (n - 1 - j)) := by
  let g : ℕ → A := fun j ↦ (JordanBanach.mulLeftCLM 𝕜 F)^[j] (unitalMulPow E (n - j))
  have htel : ∑ j ∈ range n, (g j - g (j + 1)) = g 0 - g n :=
    Finset.sum_range_sub' g n
  have hg0 : g 0 = unitalMulPow E n := by simp [g]
  have hgn : g n = unitalMulPow F n := by
    simp only [g, Nat.sub_self, unitalMulPow_zero]
    exact iterate_mulLeftCLM_one 𝕜 F n
  rw [← hg0, ← hgn, ← htel]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hstep : unitalMulPow E (n - j) = E * unitalMulPow E (n - 1 - j) := by
    rw [show n - j = 1 + (n - 1 - j) by omega, JordanBanach.unitalMulPow_add, unitalMulPow_one]
  dsimp only [g]
  rw [Function.iterate_succ_apply, iterate_clm_sub, JordanBanach.mulLeftCLM_apply,
    show n - (j + 1) = n - 1 - j by omega, hstep, ← sub_mul]

/-- **Theorem 3.1**: $O(1/n^2)$ convergence of the
non-symmetric second-order Jordan–Trotter product `trotterJ2` in any unital Jordan–Banach algebra
without assuming `‖(1 : A)‖ ≤ 1`. -/
theorem norm_trotterTarget_sub_pow_trotterJ2_le {m n : ℕ} (a : Fin m → A) (hn : 0 < n) :
    ‖JordanBanach.exp 𝕜 (∑ k, a k) - unitalMulPow (trotterJ2 𝕜 a (1 / (n : 𝕜))) n‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ k, ‖a k‖) ^ 3 * Real.exp (∑ k, ‖a k‖) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnR_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let z : 𝕜 := 1 / (n : 𝕜)
  let E : A := trotterTarget 𝕜 a z
  let F : A := trotterJ2 𝕜 a z
  let S : ℝ := ∑ k, ‖a k‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hz_norm : ‖z‖ = 1 / (n : ℝ) := by
    simp only [z, norm_div, norm_one, RCLike.norm_natCast]
  have hEn : unitalMulPow E n = JordanBanach.exp 𝕜 (∑ k, a k) := by
    dsimp only [E, z]
    rw [trotterTarget_def, JordanBanach.unitalMulPow_exp, smul_smul, mul_one_div_cancel hn_ne,
      one_smul]
  have hF_op : ‖JordanBanach.mulLeftCLM 𝕜 F‖ ≤ Real.exp ((1 / (n : ℝ)) * S) := by
    simpa only [F, hz_norm] using norm_mulLeftCLM_trotterJ2_le 𝕜 a z
  have hterm : ∀ j ∈ range n,
      ‖(JordanBanach.mulLeftCLM 𝕜 F)^[j] ((E - F) * unitalMulPow E (n - 1 - j))‖ ≤
        Real.exp ((((n : ℝ) - 1) / (n : ℝ)) * S) * ‖E - F‖ := by
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    let k : ℕ := n - 1 - j
    have hEk : unitalMulPow E k = trotterTarget 𝕜 a ((k : 𝕜) * z) := by
      dsimp only [E]
      rw [trotterTarget_def, JordanBanach.unitalMulPow_exp, smul_smul]
      rfl
    have hEk_mul : (E - F) * unitalMulPow E k =
        JordanBanach.mulLeftCLM 𝕜 (trotterTarget 𝕜 a ((k : 𝕜) * z)) (E - F) := by
      rw [← hEk, mul_comm, JordanBanach.mulLeftCLM_apply]
    have hEk_op : ‖JordanBanach.mulLeftCLM 𝕜 (trotterTarget 𝕜 a ((k : 𝕜) * z))‖ ≤
        Real.exp (((k : ℝ) / (n : ℝ)) * S) := by
      have hkz : ‖(k : 𝕜) * z‖ = (k : ℝ) / (n : ℝ) := by
        rw [norm_mul, RCLike.norm_natCast, hz_norm, mul_one_div]
      simpa only [hkz] using norm_mulLeftCLM_trotterTarget_le 𝕜 a ((k : 𝕜) * z)
    have hprod_le : ‖(E - F) * unitalMulPow E k‖ ≤
        Real.exp (((k : ℝ) / (n : ℝ)) * S) * ‖E - F‖ := by
      rw [hEk_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hEk_op (norm_nonneg _))
    have hpow_le : ‖JordanBanach.mulLeftCLM 𝕜 F‖ ^ j ≤
        Real.exp ((j : ℝ) * ((1 / (n : ℝ)) * S)) := by
      calc
        ‖JordanBanach.mulLeftCLM 𝕜 F‖ ^ j
            ≤ (Real.exp ((1 / (n : ℝ)) * S)) ^ j :=
              pow_le_pow_left₀ (norm_nonneg _) hF_op j
        _ = Real.exp ((j : ℝ) * ((1 / (n : ℝ)) * S)) := (Real.exp_nat_mul _ j).symm
    have hjk : (j : ℝ) + (k : ℝ) = (n : ℝ) - 1 := by
      have hnat : j + k = n - 1 := by dsimp only [k]; omega
      have hreal : ((j + k : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub hn] at hreal
      exact hreal
    have hexp_eq : (j : ℝ) * ((1 / (n : ℝ)) * S) + ((k : ℝ) / (n : ℝ)) * S =
        (((n : ℝ) - 1) / (n : ℝ)) * S := by
      calc
        (j : ℝ) * ((1 / (n : ℝ)) * S) + ((k : ℝ) / (n : ℝ)) * S
            = (((j : ℝ) + (k : ℝ)) / (n : ℝ)) * S := by ring
        _ = (((n : ℝ) - 1) / (n : ℝ)) * S := by rw [hjk]
    calc
      ‖(JordanBanach.mulLeftCLM 𝕜 F)^[j] ((E - F) * unitalMulPow E k)‖
          ≤ ‖JordanBanach.mulLeftCLM 𝕜 F‖ ^ j * ‖(E - F) * unitalMulPow E k‖ :=
            norm_iterate_clm_le 𝕜 _ j _
      _ ≤ Real.exp ((j : ℝ) * ((1 / (n : ℝ)) * S)) *
            (Real.exp (((k : ℝ) / (n : ℝ)) * S) * ‖E - F‖) :=
          mul_le_mul hpow_le hprod_le (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp ((j : ℝ) * ((1 / (n : ℝ)) * S)) *
            Real.exp (((k : ℝ) / (n : ℝ)) * S)) * ‖E - F‖ := by ring
      _ = Real.exp ((((n : ℝ) - 1) / (n : ℝ)) * S) * ‖E - F‖ := by
          rw [← Real.exp_add, hexp_eq]
  have hEF : ‖E - F‖ ≤ (1 / 3 : ℝ) * (1 / (n : ℝ)) ^ 3 * S ^ 3 * Real.exp ((1 / (n : ℝ)) * S) := by
    simpa only [hz_norm] using norm_trotterTarget_sub_trotterJ2_le 𝕜 a z
  have hexp_sum : Real.exp ((((n : ℝ) - 1) / (n : ℝ)) * S) * Real.exp ((1 / (n : ℝ)) * S) =
      Real.exp S := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hnR_ne]
    ring
  rw [← hEn, unitalMulPow_sub_unitalMulPow_eq_sum_mulLeftCLM 𝕜 E F n]
  calc
    ‖∑ j ∈ range n, (JordanBanach.mulLeftCLM 𝕜 F)^[j] ((E - F) * unitalMulPow E (n - 1 - j))‖
        ≤ ∑ j ∈ range n,
            ‖(JordanBanach.mulLeftCLM 𝕜 F)^[j] ((E - F) * unitalMulPow E (n - 1 - j))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _j ∈ range n, Real.exp ((((n : ℝ) - 1) / (n : ℝ)) * S) * ‖E - F‖ :=
          Finset.sum_le_sum hterm
    _ = (n : ℝ) * (Real.exp ((((n : ℝ) - 1) / (n : ℝ)) * S) * ‖E - F‖) := by
          simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) * (Real.exp ((((n : ℝ) - 1) / (n : ℝ)) * S) *
          ((1 / 3 : ℝ) * (1 / (n : ℝ)) ^ 3 * S ^ 3 * Real.exp ((1 / (n : ℝ)) * S))) := by
          gcongr
    _ = ((n : ℝ) * ((1 / 3 : ℝ) * (1 / (n : ℝ)) ^ 3)) * S ^ 3 *
          (Real.exp ((((n : ℝ) - 1) / (n : ℝ)) * S) * Real.exp ((1 / (n : ℝ)) * S)) := by ring
    _ = (1 / (3 * (n : ℝ) ^ 2)) * S ^ 3 * Real.exp S := by
          rw [hexp_sum]
          field_simp [hnR_ne]

end FirstOrderAndSecondOrderJB

/-! ### 3. Asymptotic, Quasisymmetric, and Symmetric Second-Order Estimates -/

private lemma isBigO_pow_three_of_norm_le_exp {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hbound : ∀ t : ℝ, ‖g t‖ ≤ C * |t| ^ 3 * Real.exp (|t| * r)) :
    g =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
  refine Asymptotics.IsBigO.of_bound (C * Real.exp r) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
  rw [Real.norm_eq_abs, abs_pow]
  calc
    ‖g t‖ ≤ C * |t| ^ 3 * Real.exp (|t| * r) := hbound t
    _ ≤ C * |t| ^ 3 * Real.exp (1 * r) := by gcongr
    _ = C * Real.exp r * |t| ^ 3 := by rw [one_mul]; ring

section RealParamBounds

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- **Proposition 3.2**: cubic local error
`exp (t • ∑ k, a k) = J_2(t) + O(t^3)` in any unital Jordan–Banach algebra. -/
theorem trotterTarget_sub_trotterJ2_isBigO {m : ℕ} (a : Fin m → A) :
    (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - trotterJ2 𝕜 a (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 3 := by
  refine isBigO_pow_three_of_norm_le_exp (C := (1 / 3 : ℝ) * (∑ k, ‖a k‖) ^ 3)
    (r := ∑ k, ‖a k‖) (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun t ↦ ?_
  exact (norm_trotterTarget_sub_trotterJ2_le 𝕜 a (t : 𝕜)).trans_eq
    (by rw [RCLike.norm_ofReal]; ring)

/-- **Theorem 3.3 (error estimate)**:
explicit cubic error bound for the quasisymmetric approximant `Q_{S_2}` on `2 * p + 1` elements. -/
theorem norm_trotterTarget_sub_trotterQS2_le {p : ℕ} (a : Fin (2 * p + 1) → A) (t : ℝ) :
    ‖trotterTarget 𝕜 a (t : 𝕜) - trotterQS2 𝕜 a (t : 𝕜)‖ ≤
      (((3 : ℝ) ^ p + 1) / 6) * |t| ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (|t| * ∑ k, ‖a k‖) := by
  have h1 := norm_trotterTarget_sub_trotterT2_le 𝕜 a (t : 𝕜)
  have h2 := norm_trotterQS2_sub_trotterT2_le 𝕜 a (t : 𝕜)
  rw [RCLike.norm_ofReal] at h1 h2
  calc
    ‖trotterTarget 𝕜 a (t : 𝕜) - trotterQS2 𝕜 a (t : 𝕜)‖
        = ‖(trotterTarget 𝕜 a (t : 𝕜) - trotterT2 𝕜 a (t : 𝕜)) -
            (trotterQS2 𝕜 a (t : 𝕜) - trotterT2 𝕜 a (t : 𝕜))‖ := by
          rw [sub_sub_sub_cancel_right]
    _ ≤ ‖trotterTarget 𝕜 a (t : 𝕜) - trotterT2 𝕜 a (t : 𝕜)‖ +
          ‖trotterQS2 𝕜 a (t : 𝕜) - trotterT2 𝕜 a (t : 𝕜)‖ := norm_sub_le _ _
    _ ≤ (1 / 6 : ℝ) * |t| ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (|t| * ∑ k, ‖a k‖) +
          ((3 : ℝ) ^ p / 6) * |t| ^ 3 * (∑ k, ‖a k‖) ^ 3 * Real.exp (|t| * ∑ k, ‖a k‖) :=
        add_le_add h1 h2
    _ = (((3 : ℝ) ^ p + 1) / 6) * |t| ^ 3 * (∑ k, ‖a k‖) ^ 3 *
          Real.exp (|t| * ∑ k, ‖a k‖) := by ring

/-- **Theorem 3.3 (asymptotic order)**:
`exp (t • ∑ k, a k) = Q_{S_2}(t) + O(t^3)`. -/
theorem trotterTarget_sub_trotterQS2_isBigO {p : ℕ} (a : Fin (2 * p + 1) → A) :
    (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - trotterQS2 𝕜 a (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 3 :=
  isBigO_pow_three_of_norm_le_exp (C := (((3 : ℝ) ^ p + 1) / 6) * (∑ k, ‖a k‖) ^ 3)
    (r := ∑ k, ‖a k‖) (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun t ↦
      (norm_trotterTarget_sub_trotterQS2_le 𝕜 a t).trans_eq (by ring)

private lemma sum_fin_two_mul_add_one_paired {E : Type*} [AddCommMonoid E] {p : ℕ}
    (g : Fin (2 * p + 1) → E) (x₀ : E) (y : Fin p → E)
    (h0 : g 0 = x₀)
    (hodd : ∀ j : Fin p, g ⟨2 * j.1 + 1, by omega⟩ = y j)
    (heven : ∀ j : Fin p, g ⟨2 * j.1 + 2, by omega⟩ = y j) :
    ∑ i : Fin (2 * p + 1), g i = x₀ + ∑ j : Fin p, (y j + y j) := by
  induction p with
  | zero => simp [h0]
  | succ k ih =>
    let g' : Fin (2 * k + 1) → E := fun i ↦ g (Fin.castLE (by omega) i)
    have hih := ih g' (fun j ↦ y j.castSucc) h0
      (fun j ↦ hodd j.castSucc) (fun j ↦ heven j.castSucc)
    change ∑ i : Fin (2 * k + 2 + 1), g i = _
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (2 * k + 1 + 1), g i.castSucc) + g (Fin.last (2 * k + 2)) = _
    rw [Fin.sum_univ_castSucc]
    have hpre : ∑ i : Fin (2 * k + 1), g i.castSucc.castSucc = ∑ i : Fin (2 * k + 1), g' i := rfl
    have hk1 : g (Fin.last (2 * k + 1)).castSucc = y (Fin.last k) :=
      hodd ⟨k, Nat.lt_succ_self k⟩
    have hk2 : g (Fin.last (2 * k + 2)) = y (Fin.last k) :=
      heven ⟨k, Nat.lt_succ_self k⟩
    rw [hpre, hih, hk1, hk2, Fin.sum_univ_castSucc (fun j : Fin (k + 1) ↦ y j + y j)]
    abel

/-- **Corollary 3.4 (error estimate)**:
explicit cubic error bound for the symmetric second-order approximant `trotterS2` for all `m : ℕ`
and `t : ℝ`. -/
theorem norm_trotterTarget_sub_trotterS2_le {m : ℕ} (a : Fin m → A) (t : ℝ) :
    ‖trotterTarget 𝕜 a (t : 𝕜) - trotterS2 𝕜 a (t : 𝕜)‖ ≤
      (((3 : ℝ) ^ (m - 1) + 1) / 6) * |t| ^ 3 * (∑ k, ‖a k‖) ^ 3 *
        Real.exp (|t| * ∑ k, ‖a k‖) := by
  cases m with
  | zero => simp
  | succ p =>
    let b : Fin (2 * p + 1) → A := fun i ↦
      if i.1 = 0 then a 0 else (2⁻¹ : 𝕜) • a ⟨(i.1 + 1) / 2, by omega⟩
    have hb0 : b 0 = a 0 := by simp only [b, Fin.val_zero, ↓reduceIte]
    have hodd : ∀ j : Fin p, b ⟨2 * j.1 + 1, by omega⟩ = (2⁻¹ : 𝕜) • a j.succ := fun j ↦ by
      simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      congr 2
      ext
      simp only [Fin.val_succ]
      omega
    have heven : ∀ j : Fin p, b ⟨2 * j.1 + 2, by omega⟩ = (2⁻¹ : 𝕜) • a j.succ := fun j ↦ by
      simp only [b, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      congr 2
      ext
      simp only [Fin.val_succ]
      omega
    have hS2 : trotterS2 𝕜 a (t : 𝕜) = trotterQS2 𝕜 b (t : 𝕜) :=
      trotterS2_eq_trotterQS2 𝕜 a b (t : 𝕜) hb0 hodd heven
    have hsum_b : ∑ i : Fin (2 * p + 1), b i = ∑ k : Fin (p + 1), a k := by
      rw [sum_fin_two_mul_add_one_paired b (a 0) (fun j ↦ (2⁻¹ : 𝕜) • a j.succ) hb0 hodd heven,
        Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul]
      norm_num
    have hnorm_b : ∑ i : Fin (2 * p + 1), ‖b i‖ = ∑ k : Fin (p + 1), ‖a k‖ := by
      have hodd_n : ∀ j : Fin p, ‖b ⟨2 * j.1 + 1, by omega⟩‖ = 2⁻¹ * ‖a j.succ‖ := fun j ↦ by
        rw [hodd j, norm_smul, norm_inv, RCLike.norm_ofNat]
      have heven_n : ∀ j : Fin p, ‖b ⟨2 * j.1 + 2, by omega⟩‖ = 2⁻¹ * ‖a j.succ‖ := fun j ↦ by
        rw [heven j, norm_smul, norm_inv, RCLike.norm_ofNat]
      rw [sum_fin_two_mul_add_one_paired (fun i ↦ ‖b i‖) ‖a 0‖
        (fun j ↦ 2⁻¹ * ‖a j.succ‖) (by rw [hb0]) hodd_n heven_n, Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have htarget : trotterTarget 𝕜 a (t : 𝕜) = trotterTarget 𝕜 b (t : 𝕜) := by
      rw [trotterTarget_def, trotterTarget_def, hsum_b]
    rw [htarget, hS2, Nat.add_sub_cancel]
    simpa only [hnorm_b] using norm_trotterTarget_sub_trotterQS2_le 𝕜 b t

/-- **Corollary 3.4 (asymptotic order)**:
`exp (t • ∑ k, a k) = S_2(t) + O(t^3)`. -/
theorem trotterTarget_sub_trotterS2_isBigO {m : ℕ} (a : Fin m → A) :
    (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - trotterS2 𝕜 a (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 3 :=
  isBigO_pow_three_of_norm_le_exp (C := (((3 : ℝ) ^ (m - 1) + 1) / 6) * (∑ k, ‖a k‖) ^ 3)
    (r := ∑ k, ‖a k‖) (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun t ↦
      (norm_trotterTarget_sub_trotterS2_le 𝕜 a t).trans_eq (by ring)

end RealParamBounds

/-! ### 4. Sharp Complex JB*-Algebra Unitary Estimates (Theorems 3.5 and 3.6) -/

section JBStarEstimates

private lemma isSelfAdjoint_sum {A : Type*} [NonAssocCommRing A] [StarRing A] {m : ℕ}
    {a : Fin m → A} (ha : ∀ k, IsSelfAdjoint (a k)) : IsSelfAdjoint (∑ k, a k) := by
  rw [isSelfAdjoint_iff, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (ha k).star_eq

private lemma norm_trotterTarget_I_le_one {A : Type*} [JBStarAlgebra A] {m : ℕ}
    {a : Fin m → A} (ha : ∀ k, IsSelfAdjoint (a k)) (r : ℝ) :
    ‖trotterTarget ℂ a ((r : ℂ) * Complex.I)‖ ≤ 1 :=
  JBStarAlgebra.norm_le_one_of_isJordanUnitary
    (JordanBanach.isJordanUnitary_exp_real_I_smul (isSelfAdjoint_sum ha) r)

/-- Norm bound `‖trotterJ2 ℂ a (r * I)‖ ≤ 1` for self-adjoint elements in a unital complex
JB*-algebra. -/
theorem norm_trotterJ2_I_le_one {A : Type*} [JBStarAlgebra A] {m : ℕ} {a : Fin m → A}
    (ha : ∀ k, IsSelfAdjoint (a k)) (r : ℝ) :
    ‖trotterJ2 ℂ a ((r : ℂ) * Complex.I)‖ ≤ 1 := by
  induction m with
  | zero =>
    rw [trotterJ2_zero]
    exact JBStarAlgebra.norm_one_le
  | succ k ih =>
    cases k with
    | zero =>
      rw [trotterJ2_one]
      exact JBStarAlgebra.norm_le_one_of_isJordanUnitary
        (JordanBanach.isJordanUnitary_exp_real_I_smul (ha 0) r)
    | succ n =>
      rw [trotterJ2_add_two]
      have h1 : ‖JordanBanach.exp ℂ (((r : ℂ) * Complex.I) • a (Fin.last (n + 1)))‖ ≤ 1 :=
        JBStarAlgebra.norm_le_one_of_isJordanUnitary
          (JordanBanach.isJordanUnitary_exp_real_I_smul (ha (Fin.last (n + 1))) r)
      have h2 : ‖trotterJ2 ℂ (fun i : Fin (n + 1) ↦ a i.castSucc) ((r : ℂ) * Complex.I)‖ ≤ 1 :=
        ih (fun i ↦ ha i.castSucc)
      calc
        ‖JordanBanach.exp ℂ (((r : ℂ) * Complex.I) • a (Fin.last (n + 1))) *
            trotterJ2 ℂ (fun i : Fin (n + 1) ↦ a i.castSucc) ((r : ℂ) * Complex.I)‖
            ≤ ‖JordanBanach.exp ℂ (((r : ℂ) * Complex.I) • a (Fin.last (n + 1)))‖ *
                ‖trotterJ2 ℂ (fun i : Fin (n + 1) ↦ a i.castSucc) ((r : ℂ) * Complex.I)‖ :=
              JordanBanach.norm_mul_le' _ _
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- Norm bound `‖trotterS2 ℂ a (r * I)‖ ≤ 1` for self-adjoint elements in a unital complex
JB*-algebra. -/
theorem norm_trotterS2_I_le_one {A : Type*} [JBStarAlgebra A] {m : ℕ} {a : Fin m → A}
    (ha : ∀ k, IsSelfAdjoint (a k)) (r : ℝ) :
    ‖trotterS2 ℂ a ((r : ℂ) * Complex.I)‖ ≤ 1 :=
  JBStarAlgebra.norm_le_one_of_isJordanUnitary (isJordanUnitary_trotterS2_I_smul ha r)

private lemma norm_trotterTarget_I_sub_pow_le_of_norm_le_one {A : Type*} [JBStarAlgebra A]
    {m n : ℕ} {a : Fin m → A} (ha : ∀ k, IsSelfAdjoint (a k)) (hn : 0 < n) (F : A)
    (hF : ‖F‖ ≤ 1) :
    ‖JordanBanach.exp ℂ (Complex.I • ∑ k, a k) - unitalMulPow F n‖ ≤
      (n : ℝ) * (‖trotterTarget ℂ a (Complex.I / (n : ℂ)) -
          trotterT2 ℂ a (Complex.I / (n : ℂ))‖ +
        ‖F - trotterT2 ℂ a (Complex.I / (n : ℂ))‖) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let C : A := trotterTarget ℂ a (Complex.I / (n : ℂ))
  let T₂ : A := trotterT2 ℂ a (Complex.I / (n : ℂ))
  have hCn : unitalMulPow C n = JordanBanach.exp ℂ (Complex.I • ∑ k, a k) := by
    dsimp only [C]
    rw [trotterTarget_def, JordanBanach.unitalMulPow_exp, smul_smul, mul_div_cancel₀ _ hn_ne]
  have hC_le : ‖C‖ ≤ 1 := by
    have hz : Complex.I / (n : ℂ) = (((1 / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    simpa only [C, hz] using norm_trotterTarget_I_le_one ha (1 / (n : ℝ))
  have hmax : max ‖C‖ ‖F‖ ≤ 1 := max_le hC_le hF
  have hmax_pow : max ‖C‖ ‖F‖ ^ (n - 1) ≤ 1 :=
    (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax (n - 1)).trans_eq (one_pow _)
  have hpow := JordanBanach.norm_unitalMulPow_sub_unitalMulPow_le_max (𝕜 := ℂ) C F hn
  have hCD : ‖C - F‖ ≤ ‖C - T₂‖ + ‖F - T₂‖ := by
    calc
      ‖C - F‖ = ‖(C - T₂) - (F - T₂)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖C - T₂‖ + ‖F - T₂‖ := norm_sub_le _ _
  rw [← hCn]
  calc
    ‖unitalMulPow C n - unitalMulPow F n‖
        ≤ (n : ℝ) * ‖C - F‖ * max ‖C‖ ‖F‖ ^ (n - 1) := hpow
    _ ≤ (n : ℝ) * ‖C - F‖ * 1 := by gcongr
    _ = (n : ℝ) * ‖C - F‖ := mul_one _
    _ ≤ (n : ℝ) * (‖C - T₂‖ + ‖F - T₂‖) := by gcongr

/-- **Theorem 3.5**: sharp $O(1/n^2)$ unitary error estimate for
`trotterJ2` on self-adjoint elements in a unital complex JB*-algebra. -/
theorem norm_trotterTarget_I_sub_pow_trotterJ2_le {A : Type*} [JBStarAlgebra A] {m n : ℕ}
    {a : Fin m → A} (ha : ∀ k, IsSelfAdjoint (a k)) (hn : 0 < n) :
    ‖JordanBanach.exp ℂ (Complex.I • ∑ k, a k) -
        unitalMulPow (trotterJ2 ℂ a (Complex.I / (n : ℂ))) n‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ k, ‖a k‖) ^ 3 * Real.exp ((∑ k, ‖a k‖) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnR_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hz : Complex.I / (n : ℂ) = (((1 / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have hF_le : ‖trotterJ2 ℂ a (Complex.I / (n : ℂ))‖ ≤ 1 := by
    simpa only [hz] using norm_trotterJ2_I_le_one ha (1 / (n : ℝ))
  have hz_norm : ‖Complex.I / (n : ℂ)‖ = 1 / (n : ℝ) := by
    simp only [norm_div, Complex.norm_I, Complex.norm_natCast]
  have h1 := norm_trotterTarget_sub_trotterT2_le ℂ a (Complex.I / (n : ℂ))
  have h2 := norm_trotterJ2_sub_trotterT2_le ℂ a (Complex.I / (n : ℂ))
  rw [hz_norm] at h1 h2
  have hbase := norm_trotterTarget_I_sub_pow_le_of_norm_le_one ha hn
    (trotterJ2 ℂ a (Complex.I / (n : ℂ))) hF_le
  calc
    ‖JordanBanach.exp ℂ (Complex.I • ∑ k, a k) -
        unitalMulPow (trotterJ2 ℂ a (Complex.I / (n : ℂ))) n‖
        ≤ (n : ℝ) * (‖trotterTarget ℂ a (Complex.I / (n : ℂ)) -
              trotterT2 ℂ a (Complex.I / (n : ℂ))‖ +
            ‖trotterJ2 ℂ a (Complex.I / (n : ℂ)) - trotterT2 ℂ a (Complex.I / (n : ℂ))‖) :=
          hbase
    _ ≤ (n : ℝ) *
          ((1 / 6 : ℝ) * (1 / (n : ℝ)) ^ 3 * (∑ k, ‖a k‖) ^ 3 *
              Real.exp ((1 / (n : ℝ)) * ∑ k, ‖a k‖) +
            (1 / 6 : ℝ) * (1 / (n : ℝ)) ^ 3 * (∑ k, ‖a k‖) ^ 3 *
              Real.exp ((1 / (n : ℝ)) * ∑ k, ‖a k‖)) := by gcongr
    _ = (1 / (3 * (n : ℝ) ^ 2)) * (∑ k, ‖a k‖) ^ 3 * Real.exp ((∑ k, ‖a k‖) / (n : ℝ)) := by
          rw [one_div_mul_eq_div]
          field_simp [hnR_ne]
          ring

/-- **Theorem 3.6**: sharp $O(1/n^2)$ unitary error estimate for
`trotterS2` on self-adjoint elements in a unital complex JB*-algebra. -/
theorem norm_trotterTarget_I_sub_pow_trotterS2_le {A : Type*} [JBStarAlgebra A] {m n : ℕ}
    {a : Fin m → A} (ha : ∀ k, IsSelfAdjoint (a k)) (hn : 0 < n) :
    ‖JordanBanach.exp ℂ (Complex.I • ∑ k, a k) -
        unitalMulPow (trotterS2 ℂ a (Complex.I / (n : ℂ))) n‖ ≤
      (((3 : ℝ) ^ (m - 1) + 1) / (6 * (n : ℝ) ^ 2)) * (∑ k, ‖a k‖) ^ 3 *
        Real.exp ((∑ k, ‖a k‖) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnR_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hz : Complex.I / (n : ℂ) = (((1 / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have hF_le : ‖trotterS2 ℂ a (Complex.I / (n : ℂ))‖ ≤ 1 := by
    simpa only [hz] using norm_trotterS2_I_le_one ha (1 / (n : ℝ))
  have hz_norm : ‖Complex.I / (n : ℂ)‖ = 1 / (n : ℝ) := by
    simp only [norm_div, Complex.norm_I, Complex.norm_natCast]
  have h1 := norm_trotterTarget_sub_trotterT2_le ℂ a (Complex.I / (n : ℂ))
  have h2 := norm_trotterS2_sub_trotterT2_le ℂ a (Complex.I / (n : ℂ))
  rw [hz_norm] at h1 h2
  have hbase := norm_trotterTarget_I_sub_pow_le_of_norm_le_one ha hn
    (trotterS2 ℂ a (Complex.I / (n : ℂ))) hF_le
  calc
    ‖JordanBanach.exp ℂ (Complex.I • ∑ k, a k) -
        unitalMulPow (trotterS2 ℂ a (Complex.I / (n : ℂ))) n‖
        ≤ (n : ℝ) * (‖trotterTarget ℂ a (Complex.I / (n : ℂ)) -
              trotterT2 ℂ a (Complex.I / (n : ℂ))‖ +
            ‖trotterS2 ℂ a (Complex.I / (n : ℂ)) - trotterT2 ℂ a (Complex.I / (n : ℂ))‖) :=
          hbase
    _ ≤ (n : ℝ) *
          ((1 / 6 : ℝ) * (1 / (n : ℝ)) ^ 3 * (∑ k, ‖a k‖) ^ 3 *
              Real.exp ((1 / (n : ℝ)) * ∑ k, ‖a k‖) +
            ((3 : ℝ) ^ (m - 1) / 6) * (1 / (n : ℝ)) ^ 3 * (∑ k, ‖a k‖) ^ 3 *
              Real.exp ((1 / (n : ℝ)) * ∑ k, ‖a k‖)) := by gcongr
    _ = (((3 : ℝ) ^ (m - 1) + 1) / (6 * (n : ℝ) ^ 2)) * (∑ k, ‖a k‖) ^ 3 *
          Real.exp ((∑ k, ‖a k‖) / (n : ℝ)) := by
          rw [one_div_mul_eq_div]
          field_simp [hnR_ne]
          ring

end JBStarEstimates

/-! ### 5. Joint Non-Vacuity Witnesses (Non-JC Spin Factor and Non-Associative JB*-Algebra) -/

section Witnesses

/-- **Genuine non-JC Jordan–Banach witness**: on the 3-dimensional spin factor
`SpinFactor threeInvDotBilin` with the $\ell^1$-sup norm, there exist nonzero elements `a, b`
whose closed two-generated subalgebra `adjoinTwo ℝ a b` fails the JC quadratic norm bound
(`‖a‖ ^ 2 * ‖b‖ < ‖quadOp ℝ a b‖`), admits no isometric $C^*$-self-adjoint embedding, and
satisfies both Theorem 3.1 and Corollary 3.4. -/
theorem spinFactor_nonJC_trotter_witness :
    ∃ a b : CommJordan.SpinFactor CommJordan.SpinFactor.threeInvDotBilin,
      a ≠ 0 ∧ b ≠ 0 ∧
      ‖a‖ ^ 2 * ‖b‖ < ‖CommJordan.quadOp ℝ a b‖ ∧
      (¬ ∃ (C : Type) (_ : CStarAlgebra C)
        (Φ : CommJordan.ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
          CStarAlgebra.selfAdjointSubalgebra C), Isometry Φ) ∧
      (∀ n : ℕ, 0 < n →
        ‖JordanBanach.exp ℝ (a + b) - unitalMulPow (trotterJ2 ℝ ![a, b] (1 / (n : ℝ))) n‖ ≤
          (1 / (3 * (n : ℝ) ^ 2)) * (‖a‖ + ‖b‖) ^ 3 * Real.exp (‖a‖ + ‖b‖)) ∧
      (∀ t : ℝ,
        ‖JordanBanach.exp ℝ (t • (a + b)) - trotterS2 ℝ ![a, b] t‖ ≤
          (((3 : ℝ) ^ (2 - 1 : ℕ) + 1) / 6) * |t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 *
            Real.exp (|t| * (‖a‖ + ‖b‖))) := by
  obtain ⟨a, b, hgt⟩ := CommJordan.SpinFactor.exists_jordanBanach_norm_quadOp_gt
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, CommJordan.quadOp_zero, LinearMap.zero_apply, norm_zero] at hgt
    have hnn : (0 : ℝ) ≤ ‖(0 : CommJordan.SpinFactor CommJordan.SpinFactor.threeInvDotBilin)‖ ^ 2 *
        ‖b‖ := by positivity
    linarith
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hgt
    have hnn : (0 : ℝ) ≤ ‖a‖ ^ 2 *
        ‖(0 : CommJordan.SpinFactor CommJordan.SpinFactor.threeInvDotBilin)‖ := by positivity
    linarith
  have hno : ¬ ∃ (C : Type) (_ : CStarAlgebra C)
      (Φ : CommJordan.ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra C), Isometry Φ := by
    rintro ⟨C, _, Φ, hΦ⟩
    let S := CommJordan.ClosedJordanSubalgebra.adjoinTwo ℝ a b
    let a' : S := ⟨a, CommJordan.ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩
    let b' : S := ⟨b, CommJordan.ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩
    have hle := NormSymAlg.norm_quadOp_le_of_isometry
      ((_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom
        (CStarAlgebra.selfAdjointSubalgebra C)).comp Φ)
      ((_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom
        (CStarAlgebra.selfAdjointSubalgebra C)).comp hΦ) a' b'
    have hq : (CommJordan.quadOp ℝ a' b' :
          CommJordan.SpinFactor CommJordan.SpinFactor.threeInvDotBilin) =
        CommJordan.quadOp ℝ a b := by
      simpa only [_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom_apply] using
        (_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S).map_quadOp a' b'
    change ‖CommJordan.quadOp ℝ a' b'‖ ≤ ‖a'‖ ^ 2 * ‖b'‖ at hle
    rw [← CommJordan.ClosedJordanSubalgebra.norm_coe S (CommJordan.quadOp ℝ a' b'), hq] at hle
    change ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖ at hle
    linarith
  have hsum : ∑ k : Fin 2, (![a, b] k) = a + b := by simp [Fin.sum_univ_two]
  have hnorm_sum : ∑ k : Fin 2, ‖![a, b] k‖ = ‖a‖ + ‖b‖ := by simp [Fin.sum_univ_two]
  refine ⟨a, b, ha0, hb0, hgt, hno, fun n hn ↦ ?_, fun t ↦ ?_⟩
  · have h := norm_trotterTarget_sub_pow_trotterJ2_le ℝ ![a, b] hn
    simpa only [hsum, hnorm_sum] using h
  · simpa only [trotterTarget_def, hsum, hnorm_sum, RCLike.ofReal_real_eq_id, id_eq] using
      norm_trotterTarget_sub_trotterS2_le (m := 2) ℝ ![a, b] t

/-- **Genuine non-associative complex JB*-algebra witness**: in `NormSymAlg ℂ` on `2 × 2` qubit
operators, the self-adjoint Pauli elements `x, z` fail to associate (`x * z * z ≠ x * (z * z)`),
yield contractions under `trotterJ2` and `trotterS2` on imaginary steps, and satisfy Theorems 3.5
and 3.6. -/
theorem pauli_jbStar_nonassoc_trotter_witness :
    ∃ x z : NormSymAlg ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint x ∧ IsSelfAdjoint z ∧ x ≠ 0 ∧ z ≠ 0 ∧ x * z * z ≠ x * (z * z) ∧
      CommJordan.IsJordanUnitary (JordanBanach.exp ℂ (Complex.I • x)) ∧
      ‖JordanBanach.exp ℂ (Complex.I • x)‖ = 1 ∧
      (∀ n : ℕ, 0 < n →
        ‖trotterJ2 ℂ ![x, z] (Complex.I / (n : ℂ))‖ ≤ 1 ∧
        ‖JordanBanach.exp ℂ (Complex.I • (x + z)) -
            unitalMulPow (trotterJ2 ℂ ![x, z] (Complex.I / (n : ℂ))) n‖ ≤
          (1 / (3 * (n : ℝ) ^ 2)) * (‖x‖ + ‖z‖) ^ 3 * Real.exp ((‖x‖ + ‖z‖) / (n : ℝ)) ∧
        ‖trotterS2 ℂ ![x, z] (Complex.I / (n : ℂ))‖ ≤ 1 ∧
        ‖JordanBanach.exp ℂ (Complex.I • (x + z)) -
            unitalMulPow (trotterS2 ℂ ![x, z] (Complex.I / (n : ℂ))) n‖ ≤
          (((3 : ℝ) ^ (2 - 1 : ℕ) + 1) / (6 * (n : ℝ) ^ 2)) * (‖x‖ + ‖z‖) ^ 3 *
            Real.exp ((‖x‖ + ‖z‖) / (n : ℝ))) := by
  obtain ⟨x, z, hx, hz, hna, hu, hnorm⟩ := CStarAlgebra.pauli_jbStar_nonassoc_witness
  have hx0 : x ≠ 0 := by
    intro h0
    simp only [h0, zero_mul] at hna
    exact hna rfl
  have hz0 : z ≠ 0 := by
    intro h0
    simp only [h0, mul_zero] at hna
    exact hna rfl
  have hsa : ∀ k : Fin 2, IsSelfAdjoint (![x, z] k) := fun k ↦ by
    fin_cases k <;> assumption
  have hsum : ∑ k : Fin 2, (![x, z] k) = x + z := by simp [Fin.sum_univ_two]
  have hnorm_sum : ∑ k : Fin 2, ‖![x, z] k‖ = ‖x‖ + ‖z‖ := by simp [Fin.sum_univ_two]
  refine ⟨x, z, hx, hz, hx0, hz0, hna, hu, hnorm, fun n hn ↦ ?_⟩
  have harg : Complex.I / (n : ℂ) = (((1 / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [harg] using norm_trotterJ2_I_le_one hsa (1 / (n : ℝ))
  · simpa only [hsum, hnorm_sum] using norm_trotterTarget_I_sub_pow_trotterJ2_le hsa hn
  · simpa only [harg] using norm_trotterS2_I_le_one hsa (1 / (n : ℝ))
  · simpa only [hsum, hnorm_sum] using norm_trotterTarget_I_sub_pow_trotterS2_le hsa hn

end Witnesses

end Papers.arxiv_2412_20604

end
