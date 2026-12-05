module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Dickens, Eric Bax, Alexander
   Saydakov, "Key Compression Limits for $k$-Minimum Value Sketches", arXiv:2409.02852 (v1),
   https://arxiv.org/abs/2409.02852. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2409_02852.SubsetEntropy

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Entropy Bounds and Source Coding Limits for $k$-Least Subsets

Formalizes the asymptotic approximation `hkn_thm`, non-asymptotic and `Asymptotics.IsBigO`
error bounds `hkn_err_thm` in nats and bits, and Shannon source coding lower bounds for
communicating the `k` least elements of a uniformly random size-`n` subset of `Fin s`, from
Section 6 and Appendix A.3 of Dickens, Bax, and Saydakov (`arXiv:2409.02852v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02852

open scoped BigOperators

/-! ## Section 1: Harmonic Numbers and Binomial Summation Identities -/

/-- The `m`-th harmonic number $H_m = \sum_{i=1}^m i^{-1}$ in `ℝ`. -/
def harmonicNum (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹

/-- Definitional unfolding of `harmonicNum`. -/
theorem harmonicNum_def :
    harmonicNum = fun (m : ℕ) ↦ ∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹ := by
  funext m; rw [harmonicNum]

/-- Applied evaluation rule for `harmonicNum`. -/
@[simp]
theorem harmonicNum_apply (m : ℕ) :
    harmonicNum m = ∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹ := by
  rw [harmonicNum]

/-- `harmonicNum 0 = 0`. -/
theorem harmonicNum_zero : harmonicNum 0 = 0 := by simp

/-- `harmonicNum 1 = 1`. -/
theorem harmonicNum_one : harmonicNum 1 = 1 := by simp

/-- Recurrence `harmonicNum (m + 1) = harmonicNum m + (m + 1 : ℝ)⁻¹`. -/
theorem harmonicNum_succ (m : ℕ) :
    harmonicNum (m + 1) = harmonicNum m + ((m + 1 : ℕ) : ℝ)⁻¹ := by
  rw [harmonicNum_apply, harmonicNum_apply, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- `harmonicNum` is nonnegative. -/
theorem harmonicNum_nonneg (m : ℕ) : 0 ≤ harmonicNum m :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma sum_Ico_sub_tele (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ u ∈ Finset.Ico a b, (f u - f (u + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

private lemma harmonic_sub_log_step (u : ℕ) (hu : 1 ≤ u) :
    0 ≤ (harmonicNum u - Real.log u) - (harmonicNum (u + 1) - Real.log (u + 1)) ∧
      (harmonicNum u - Real.log u) - (harmonicNum (u + 1) - Real.log (u + 1)) ≤
        (u : ℝ)⁻¹ - ((u + 1 : ℕ) : ℝ)⁻¹ := by
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu
  have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos u
  have hcast : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
  have hdiff : (harmonicNum u - Real.log u) - (harmonicNum (u + 1) - Real.log (u + 1)) =
      Real.log (((u + 1 : ℕ) : ℝ) / u) - ((u + 1 : ℕ) : ℝ)⁻¹ := by
    rw [harmonicNum_succ, show (u : ℝ) + 1 = ((u + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.log_div hu1_pos.ne' hu_pos.ne']
    ring
  rw [hdiff]
  have hratio_pos : 0 < ((u + 1 : ℕ) : ℝ) / u := div_pos hu1_pos hu_pos
  have hlo := Real.one_sub_inv_le_log_of_pos hratio_pos
  have hhi := Real.log_le_sub_one_of_pos hratio_pos
  have hinv_eq : 1 - (((u + 1 : ℕ) : ℝ) / u)⁻¹ = ((u + 1 : ℕ) : ℝ)⁻¹ := by
    rw [hcast]; field_simp [hu_pos.ne', (show (u : ℝ) + 1 ≠ 0 by linarith)]; ring
  have hsub_eq : ((u + 1 : ℕ) : ℝ) / u - 1 = (u : ℝ)⁻¹ := by
    rw [hcast]; field_simp [hu_pos.ne']; ring
  rw [hinv_eq] at hlo; rw [hsub_eq] at hhi
  exact ⟨by linarith, by linarith⟩

/-- For `1 ≤ t ≤ M`, `H_t - log t` decreases monotonically to `H_M - log M` with gap
bounded above by `t⁻¹ - M⁻¹` (and hence by `t⁻¹`). -/
theorem harmonic_sub_log_antitone {t M : ℕ} (ht : 1 ≤ t) (htM : t ≤ M) :
    0 ≤ (harmonicNum t - Real.log t) - (harmonicNum M - Real.log M) ∧
      (harmonicNum t - Real.log t) - (harmonicNum M - Real.log M) ≤ (t : ℝ)⁻¹ - (M : ℝ)⁻¹ := by
  let f : ℕ → ℝ := fun u ↦ harmonicNum u - Real.log u
  have htele : f t - f M = ∑ u ∈ Finset.Ico t M, (f u - f (u + 1)) :=
    (sum_Ico_sub_tele f htM).symm
  have htele_inv : (t : ℝ)⁻¹ - (M : ℝ)⁻¹ =
      ∑ u ∈ Finset.Ico t M, ((u : ℝ)⁻¹ - ((u + 1 : ℕ) : ℝ)⁻¹) :=
    (sum_Ico_sub_tele (fun u : ℕ ↦ (u : ℝ)⁻¹) htM).symm
  change 0 ≤ f t - f M ∧ f t - f M ≤ (t : ℝ)⁻¹ - (M : ℝ)⁻¹
  rw [htele, htele_inv]
  refine ⟨Finset.sum_nonneg fun u hu ↦ ?_, Finset.sum_le_sum fun u hu ↦ ?_⟩
  · dsimp only [f]; simpa using (harmonic_sub_log_step u (le_trans ht (Finset.mem_Ico.mp hu).1)).1
  · dsimp only [f]; simpa using (harmonic_sub_log_step u (le_trans ht (Finset.mem_Ico.mp hu).1)).2

/-- Weakened form of `harmonic_sub_log_antitone`: for `1 ≤ t ≤ M`,
`0 ≤ (H_t - log t) - (H_M - log M) ≤ t⁻¹`. -/
theorem harmonic_sub_log_antitone_inv {t M : ℕ} (ht : 1 ≤ t) (htM : t ≤ M) :
    0 ≤ (harmonicNum t - Real.log t) - (harmonicNum M - Real.log M) ∧
      (harmonicNum t - Real.log t) - (harmonicNum M - Real.log M) ≤ (t : ℝ)⁻¹ := by
  have h := harmonic_sub_log_antitone ht htM
  exact ⟨h.1, h.2.trans (sub_le_self _ (by positivity))⟩

/-- For all `M ≥ 1`, `M⁻¹ ≤ harmonicNum M - Real.log M ≤ 1`. -/
theorem harmonicNum_sub_log_bounds {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ ≤ harmonicNum M - Real.log M ∧ harmonicNum M - Real.log M ≤ 1 := by
  have h := harmonic_sub_log_antitone (le_refl 1) hM
  simp only [harmonicNum_one, Nat.cast_one, Real.log_one, sub_zero, inv_one] at h
  exact ⟨by linarith, by linarith⟩

/-- For all `M ≥ 1`, `harmonicNum M ≤ Real.log M + 1`. -/
theorem harmonicNum_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    harmonicNum M ≤ Real.log M + 1 := by
  linarith [(harmonicNum_sub_log_bounds hM).2]

private lemma choose_succ_absorption {M m : ℕ} (hmM : m ≤ M) :
    (M + 1 - m) * Nat.choose (M + 1) m = (M + 1) * Nat.choose M m := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ M + 1 by omega)
  have h0 := Nat.choose_mul_factorial_mul_factorial hmM
  have hfacR : (M + 1 - m).factorial = (M + 1 - m) * (M - m).factorial := by
    rw [show M + 1 - m = (M - m) + 1 by omega, Nat.factorial_succ]
  refine Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (M - m))) ?_
  calc (M + 1 - m) * Nat.choose (M + 1) m * (m.factorial * (M - m).factorial)
      = Nat.choose (M + 1) m * m.factorial * ((M + 1 - m) * (M - m).factorial) := by ring
    _ = (M + 1).factorial := by rw [← hfacR, h]
    _ = (M + 1) * (Nat.choose M m * m.factorial * (M - m).factorial) := by
        rw [Nat.factorial_succ M, h0]
    _ = _ := by ring

private lemma choose_mul_succ_eq (a b : ℕ) (hba : b ≤ a) :
    (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  calc (a + 1) * Nat.choose a b
      = Nat.choose (a + 1) b * (a + 1 - b) := by rw [← choose_succ_absorption hba, Nat.mul_comm]
    _ = (b + 1) * Nat.choose (a + 1) (b + 1) := by
        rw [← Nat.choose_succ_right_eq (a + 1) b, Nat.mul_comm]

/-- Binomial-harmonic summation identity (`sum_choose_mul_harmonic`): for `1 ≤ m ≤ M`,
`∑ y ∈ Finset.Ico (m - 1) M, C(y, m - 1) * H_y = C(M, m) * (H_M - m⁻¹)`. -/
theorem sum_choose_mul_harmonic {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    ∑ y ∈ Finset.Ico (m - 1) M, (Nat.choose y (m - 1) : ℝ) * harmonicNum y =
      (Nat.choose M m : ℝ) * (harmonicNum M - (m : ℝ)⁻¹) := by
  induction M, hmM using Nat.le_induction with
  | base =>
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hsplit : Finset.Ico (m - 1) m = {m - 1} := by
      ext y; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hsplit, Finset.sum_singleton, Nat.choose_self, Nat.choose_self, Nat.cast_one, one_mul,
      one_mul]
    conv_rhs => rw [show m = (m - 1) + 1 by omega, harmonicNum_succ]
    push_cast
    rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring]
    field_simp [hm_ne]; ring
  | succ M hmM ih =>
    rw [Finset.sum_Ico_succ_top (by omega : m - 1 ≤ M), ih, harmonicNum_succ]
    have hpas : (Nat.choose (M + 1) m : ℝ) =
        (Nat.choose M m : ℝ) + (Nat.choose M (m - 1) : ℝ) := by
      have hpasN : Nat.choose (M + 1) m = Nat.choose M m + Nat.choose M (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [Nat.choose_succ_succ, show (m - 1).succ = m by omega, add_comm]
      exact_mod_cast hpasN
    have habs : ((M : ℝ) + 1 - m) * (Nat.choose (M + 1) m : ℝ) =
        ((M : ℝ) + 1) * (Nat.choose M m : ℝ) := by
      have hN : ((M + 1 - m : ℕ) : ℝ) * (Nat.choose (M + 1) m : ℝ) =
          ((M + 1 : ℕ) : ℝ) * (Nat.choose M m : ℝ) := by
        exact_mod_cast choose_succ_absorption hmM
      rw [Nat.cast_sub (by omega : m ≤ M + 1)] at hN; push_cast at hN; exact hN
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hdiff : (Nat.choose (M + 1) m : ℝ) * (((M + 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) =
        - ((Nat.choose M m : ℝ) * (m : ℝ)⁻¹) := by
      push_cast; field_simp [hm_ne, show (M : ℝ) + 1 ≠ 0 by positivity]; linarith [habs]
    calc (Nat.choose M m : ℝ) * (harmonicNum M - (m : ℝ)⁻¹) +
          (Nat.choose M (m - 1) : ℝ) * harmonicNum M
        = (Nat.choose (M + 1) m : ℝ) * harmonicNum M -
            (Nat.choose M m : ℝ) * (m : ℝ)⁻¹ := by rw [hpas]; ring
      _ = (Nat.choose (M + 1) m : ℝ) * harmonicNum M +
            (Nat.choose (M + 1) m : ℝ) * (((M + 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) := by
          rw [hdiff]; ring
      _ = (Nat.choose (M + 1) m : ℝ) * (harmonicNum M + ((M + 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) := by
          ring

/-- Binomial-inverse summation identity (`sum_choose_mul_inv`): for `2 ≤ m ≤ M`,
`∑ y ∈ Finset.Ico (m - 1) M, C(y, m - 1) * y⁻¹ = (m - 1)⁻¹ * C(M - 1, m - 1)`. -/
theorem sum_choose_mul_inv {m M : ℕ} (hm : 2 ≤ m) (hmM : m ≤ M) :
    ∑ y ∈ Finset.Ico (m - 1) M, (Nat.choose y (m - 1) : ℝ) * (y : ℝ)⁻¹ =
      ((m - 1 : ℕ) : ℝ)⁻¹ * (Nat.choose (M - 1) (m - 1) : ℝ) := by
  have hterm : ∀ y ∈ Finset.Ico (m - 1) M,
      (Nat.choose y (m - 1) : ℝ) * (y : ℝ)⁻¹ =
        ((m - 1 : ℕ) : ℝ)⁻¹ * (Nat.choose (y - 1) (m - 2) : ℝ) := fun y hy ↦ by
    have hyB := Finset.mem_Ico.mp hy
    have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hchoose : (Nat.choose (y - 1) (m - 2) : ℝ) * (y : ℝ) =
        (Nat.choose y (m - 1) : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      have hN := choose_mul_succ_eq (y - 1) (m - 2) (by omega)
      rw [show y - 1 + 1 = y by omega, show m - 2 + 1 = m - 1 by omega] at hN
      exact_mod_cast (by linarith [hN] :
        Nat.choose (y - 1) (m - 2) * y = Nat.choose y (m - 1) * (m - 1))
    field_simp [hy_pos.ne', hm1_pos.ne']; linarith [hchoose]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hshift : ∑ y ∈ Finset.Ico (m - 1) M, (Nat.choose (y - 1) (m - 2) : ℝ) =
      ∑ u ∈ Finset.Icc (m - 2) (M - 2), (Nat.choose u (m - 2) : ℝ) :=
    Finset.sum_bij (fun y _ ↦ y - 1)
      (fun y hy ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Ico] at hy; omega))
      (fun y₁ hy₁ y₂ hy₂ hEq ↦ by rw [Finset.mem_Ico] at hy₁ hy₂; omega)
      (fun u hu ↦ ⟨u + 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Icc] at hu; omega), by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift, ← Nat.cast_sum, Nat.sum_Icc_choose (M - 2) (m - 2),
    show M - 2 + 1 = M - 1 by omega, show m - 2 + 1 = m - 1 by omega]

private lemma sum_range_choose_mul_sub (m M : ℕ) (hm : 2 ≤ m) :
    ∑ y ∈ Finset.range M, Nat.choose y (m - 2) * (M - y) = Nat.choose (M + 1) m := by
  induction M with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m)]
  | succ M ih =>
    rw [Finset.sum_range_succ, show M + 1 - M = 1 by omega, mul_one]
    have hsplit : ∑ y ∈ Finset.range M, Nat.choose y (m - 2) * (M + 1 - y) =
        ∑ y ∈ Finset.range M, (Nat.choose y (m - 2) * (M - y) + Nat.choose y (m - 2)) :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [show M + 1 - y = (M - y) + 1 by have := Finset.mem_range.mp hy; omega,
          mul_add, mul_one]
    rw [hsplit, Finset.sum_add_distrib, ih, add_assoc, ← Finset.sum_range_succ]
    have hhoc : ∑ y ∈ Finset.range (M + 1), Nat.choose y (m - 2) =
        Nat.choose (M + 1) (m - 1) := by
      by_cases hM : M + 1 < m - 1
      · rw [Finset.sum_eq_zero fun y hy ↦ Nat.choose_eq_zero_of_lt (by
            rw [Finset.mem_range] at hy; omega), Nat.choose_eq_zero_of_lt hM]
      · have hIcc : ∑ y ∈ Finset.range (M + 1), Nat.choose y (m - 2) =
            ∑ y ∈ Finset.Icc (m - 2) M, Nat.choose y (m - 2) :=
          (Finset.sum_subset
            (fun y hy ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hy; omega))
            (fun y hy hnot ↦ Nat.choose_eq_zero_of_lt (by
              rw [Finset.mem_range] at hy; rw [Finset.mem_Icc] at hnot; omega))).symm
        rw [hIcc, Nat.sum_Icc_choose M (m - 2), show m - 2 + 1 = m - 1 by omega]
    rw [hhoc]
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.choose_succ_succ (M + 1) (m - 1)]
    rw [show (m - 1).succ = m by omega, add_comm]

/-- Binomial-difference ratio bound (`sum_choose_mul_sub_div`): for `2 ≤ m ≤ M`,
`∑ y ∈ Finset.Ico (m - 1) M, C(y, m - 1) * ((M - y) / (y - (m - 2))) ≤`
`(m - 1)⁻¹ * C(M + 1, m)`. -/
theorem sum_choose_mul_sub_div {m M : ℕ} (hm : 2 ≤ m) (_hmM : m ≤ M) :
    ∑ y ∈ Finset.Ico (m - 1) M,
        (Nat.choose y (m - 1) : ℝ) * (((M : ℝ) - y) / ((y : ℝ) - ((m - 2 : ℕ) : ℝ))) ≤
      ((m - 1 : ℕ) : ℝ)⁻¹ * (Nat.choose (M + 1) m : ℝ) := by
  have hterm : ∀ y ∈ Finset.Ico (m - 1) M,
      (Nat.choose y (m - 1) : ℝ) * (((M : ℝ) - y) / ((y : ℝ) - ((m - 2 : ℕ) : ℝ))) =
        ((m - 1 : ℕ) : ℝ)⁻¹ * ((Nat.choose y (m - 2) * (M - y) : ℕ) : ℝ) := fun y hy ↦ by
    have hyB := Finset.mem_Ico.mp hy
    have hden_pos : (0 : ℝ) < (y : ℝ) - ((m - 2 : ℕ) : ℝ) := by
      have : ((m - 2 : ℕ) : ℝ) < y := by exact_mod_cast (by omega : m - 2 < y)
      linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hid : Nat.choose y (m - 2) * (y - (m - 2)) = Nat.choose y (m - 1) * (m - 1) := by
      have h := Nat.choose_succ_right_eq y (m - 2)
      rw [show m - 2 + 1 = m - 1 by omega] at h; exact h.symm
    have hidR : (Nat.choose y (m - 2) : ℝ) * ((y : ℝ) - ((m - 2 : ℕ) : ℝ)) =
        (Nat.choose y (m - 1) : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sub (by omega : m - 2 ≤ y)]; exact_mod_cast hid
    rw [Nat.cast_mul, Nat.cast_sub hyB.2.le]
    field_simp [hden_pos.ne', hm1_pos.ne']; nlinarith [hidR]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∑ y ∈ Finset.Ico (m - 1) M, Nat.choose y (m - 2) * (M - y) ≤
      ∑ y ∈ Finset.range M, Nat.choose y (m - 2) * (M - y) :=
    Finset.sum_le_sum_of_subset fun _ hy ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hy).2
  rw [sum_range_choose_mul_sub m M hm] at hle
  exact_mod_cast hle

private lemma sum_Icc_choose_harmonic_aux {r m s : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hms : m + r ≤ s) :
    ∑ y ∈ Finset.Icc m (s - r),
        (Nat.choose (s - 1 - y) (r - 1) : ℝ) * (Nat.choose y m : ℝ) * harmonicNum y =
      (Nat.choose s (m + r) : ℝ) * (harmonicNum s - harmonicNum (m + r) + harmonicNum m) := by
  induction r, hr using Nat.le_induction generalizing m with
  | base =>
    have hIcc : Finset.Icc m (s - 1) = Finset.Ico m s := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hterm : ∀ y ∈ Finset.Icc m (s - 1),
        (Nat.choose (s - 1 - y) (1 - 1) : ℝ) * (Nat.choose y m : ℝ) * harmonicNum y =
          (Nat.choose y m : ℝ) * harmonicNum y := fun _ _ ↦ by simp
    rw [Finset.sum_congr rfl hterm, hIcc]
    have hsum := sum_choose_mul_harmonic (m := m + 1) (M := s) (by omega) (by omega)
    rw [show m + 1 - 1 = m from rfl] at hsum
    rw [hsum, harmonicNum_succ m]; push_cast; ring
  | succ r hr ih =>
    have hpas : ∀ y ∈ Finset.Icc m (s - (r + 1)), (Nat.choose (s - 1 - y) r : ℝ) =
        ∑ t ∈ Finset.Icc (y + 1) (s - r), (Nat.choose (s - 1 - t) (r - 1) : ℝ) := fun y hy ↦ by
      have hyB := Finset.mem_Icc.mp hy
      have hbij : ∑ t ∈ Finset.Icc (y + 1) (s - r), Nat.choose (s - 1 - t) (r - 1) =
          ∑ a ∈ Finset.Icc (r - 1) (s - 2 - y), Nat.choose a (r - 1) :=
        Finset.sum_bij (fun t _ ↦ s - 1 - t)
          (fun t ht ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at ht; omega))
          (fun t₁ ht₁ t₂ ht₂ hEq ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
          (fun a ha ↦ ⟨s - 1 - a, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at ha; omega),
            by rw [Finset.mem_Icc] at ha; omega⟩)
          (fun _ _ ↦ rfl)
      rw [← Nat.cast_sum, hbij, Nat.sum_Icc_choose (s - 2 - y) (r - 1),
        show s - 2 - y + 1 = s - 1 - y by omega, show r - 1 + 1 = r by omega]
    have houter : (∑ y ∈ Finset.Icc m (s - (r + 1)),
          (Nat.choose (s - 1 - y) r : ℝ) * (Nat.choose y m : ℝ) * harmonicNum y) =
        ∑ y ∈ Finset.Icc m (s - (r + 1)), ∑ t ∈ Finset.Icc (y + 1) (s - r),
          (Nat.choose (s - 1 - t) (r - 1) : ℝ) * ((Nat.choose y m : ℝ) * harmonicNum y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [hpas y hy, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap : (∑ y ∈ Finset.Icc m (s - (r + 1)), ∑ t ∈ Finset.Icc (y + 1) (s - r),
          (Nat.choose (s - 1 - t) (r - 1) : ℝ) * ((Nat.choose y m : ℝ) * harmonicNum y)) =
        ∑ t ∈ Finset.Icc (m + 1) (s - r), (Nat.choose (s - 1 - t) (r - 1) : ℝ) *
          ∑ y ∈ Finset.Ico m t, (Nat.choose y m : ℝ) * harmonicNum y := by
      have heq_rhs : (∑ t ∈ Finset.Icc (m + 1) (s - r), (Nat.choose (s - 1 - t) (r - 1) : ℝ) *
            ∑ y ∈ Finset.Ico m t, (Nat.choose y m : ℝ) * harmonicNum y) =
          ∑ t ∈ Finset.Icc (m + 1) (s - r), ∑ y ∈ Finset.Ico m t,
            (Nat.choose (s - 1 - t) (r - 1) : ℝ) * ((Nat.choose y m : ℝ) * harmonicNum y) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      rw [heq_rhs, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]; dsimp only; omega)
        (fun p₁ _ p₂ _ hEq ↦ by cases p₁; cases p₂; cases hEq; rfl)
        (fun ⟨t, y⟩ hq ↦ by
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hq; dsimp only at hq
          exact ⟨⟨y, t⟩, by
            rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]; dsimp only; omega, rfl⟩)
        (fun _ _ ↦ rfl)
    have hinner : (∑ t ∈ Finset.Icc (m + 1) (s - r), (Nat.choose (s - 1 - t) (r - 1) : ℝ) *
          ∑ y ∈ Finset.Ico m t, (Nat.choose y m : ℝ) * harmonicNum y) =
        (∑ t ∈ Finset.Icc (m + 1) (s - r),
          (Nat.choose (s - 1 - t) (r - 1) : ℝ) * (Nat.choose t (m + 1) : ℝ) * harmonicNum t) -
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (m + 1) (s - r),
            (Nat.choose (s - 1 - t) (r - 1) : ℝ) * (Nat.choose t (m + 1) : ℝ) := by
      have hsub_term : ∀ t ∈ Finset.Icc (m + 1) (s - r),
          (Nat.choose (s - 1 - t) (r - 1) : ℝ) *
              ∑ y ∈ Finset.Ico m t, (Nat.choose y m : ℝ) * harmonicNum y =
            (Nat.choose (s - 1 - t) (r - 1) : ℝ) * (Nat.choose t (m + 1) : ℝ) * harmonicNum t -
              ((m + 1 : ℕ) : ℝ)⁻¹ * ((Nat.choose (s - 1 - t) (r - 1) : ℝ) *
                (Nat.choose t (m + 1) : ℝ)) := fun t ht ↦ by
        have hsum := sum_choose_mul_harmonic (m := m + 1) (M := t) (by omega)
          (Finset.mem_Icc.mp ht).1
        rw [show m + 1 - 1 = m from rfl] at hsum; rw [hsum]; push_cast; ring
      rw [Finset.sum_congr rfl hsub_term, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hprob_sum : (∑ t ∈ Finset.Icc (m + 1) (s - r),
          (Nat.choose (s - 1 - t) (r - 1) : ℝ) * (Nat.choose t (m + 1) : ℝ)) =
        (Nat.choose s (m + 1 + r) : ℝ) := by
      have hsupp := sum_kthLeastProb_Icc_supp_eq_one hr (by omega : r ≤ m + 1 + r)
        (by omega : m + 1 + r ≤ s)
      have hreidx : ∑ j ∈ Finset.Icc r (s - (m + 1 + r) + r), kthLeastProb r (m + 1 + r) s j =
          (Nat.choose s (m + 1 + r) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (m + 1) (s - r),
            (Nat.choose (s - 1 - t) (r - 1) : ℝ) * (Nat.choose t (m + 1) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ s - j)
          (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
          (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun t ht ↦ ⟨s - t, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at ht; omega),
            by rw [Finset.mem_Icc] at ht; omega⟩)
          (fun j hj ↦ by
            have hjB := Finset.mem_Icc.mp hj
            rw [kthLeastProb_apply, show s - 1 - (s - j) = j - 1 by omega,
              show m + 1 + r - r = m + 1 by omega]; ring)
      rw [hreidx] at hsupp
      have hne : (Nat.choose s (m + 1 + r) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp [hne] at hsupp; linarith [hsupp]
    have hih := ih (m := m + 1) (by omega) (by omega)
    rw [show r + 1 - 1 = r from rfl, houter, hswap, hinner, hih, hprob_sum, harmonicNum_succ m,
      show m + 1 + r = m + (r + 1) by omega]
    push_cast; ring

/-- Expectation of `H_{s - j}` and `(s - j)⁻¹` under `kthLeastProb r n s j` for `1 ≤ r < n ≤ s`
(`expectation_kthLeast_harmonic_rem`). -/
theorem expectation_kthLeast_harmonic_rem {r n s : ℕ}
    (hr : 1 ≤ r) (hrn : r < n) (hns : n ≤ s) :
    (∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * harmonicNum (s - j) =
        harmonicNum s - (harmonicNum n - harmonicNum (n - r))) ∧
      (∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * ((s - j : ℕ) : ℝ)⁻¹ =
        (n : ℝ) / ((s : ℝ) * ((n - r : ℕ) : ℝ))) := by
  have hc_pos : (Nat.choose s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hns).ne'
  constructor
  · have hreidx : ∑ j ∈ Finset.Icc r (s - n + r),
          kthLeastProb r n s j * harmonicNum (s - j) =
        (Nat.choose s n : ℝ)⁻¹ * ∑ y ∈ Finset.Icc (n - r) (s - r),
          (Nat.choose (s - 1 - y) (r - 1) : ℝ) * (Nat.choose y (n - r) : ℝ) * harmonicNum y := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ s - j)
        (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun y hy ↦ ⟨s - y, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hy; omega),
          by rw [Finset.mem_Icc] at hy; omega⟩)
        (fun j hj ↦ by
          have hjB := Finset.mem_Icc.mp hj
          rw [kthLeastProb_apply, show s - 1 - (s - j) = j - 1 by omega]; ring)
    have haux := sum_Icc_choose_harmonic_aux (r := r) (m := n - r) (s := s)
      hr (by omega) (by omega)
    rw [show n - r + r = n by omega] at haux
    rw [hreidx, haux]; field_simp [hc_pos]; ring
  · have hterm : ∀ j ∈ Finset.Icc r (s - n + r),
        kthLeastProb r n s j * ((s - j : ℕ) : ℝ)⁻¹ =
          ((n : ℝ) / ((s : ℝ) * ((n - r : ℕ) : ℝ))) * kthLeastProb r (n - 1) (s - 1) j := by
      intro j hj
      have hjB := Finset.mem_Icc.mp hj
      have hsj_pos : (0 : ℝ) < ((s - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - j)
      have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have h1 : (Nat.choose (s - j - 1) (n - r - 1) : ℝ) * ((s - j : ℕ) : ℝ) =
          (Nat.choose (s - j) (n - r) : ℝ) * ((n - r : ℕ) : ℝ) := by
        have hN := choose_mul_succ_eq (s - j - 1) (n - r - 1) (by omega)
        rw [show s - j - 1 + 1 = s - j by omega, show n - r - 1 + 1 = n - r by omega] at hN
        exact_mod_cast (by linarith [hN] :
          Nat.choose (s - j - 1) (n - r - 1) * (s - j) = Nat.choose (s - j) (n - r) * (n - r))
      have h2 : (Nat.choose (s - 1) (n - 1) : ℝ) * (s : ℝ) =
          (Nat.choose s n : ℝ) * (n : ℝ) := by
        have hN := choose_mul_succ_eq (s - 1) (n - 1) (by omega)
        rw [show s - 1 + 1 = s by omega, show n - 1 + 1 = n by omega] at hN
        exact_mod_cast (by linarith [hN] :
          Nat.choose (s - 1) (n - 1) * s = Nat.choose s n * n)
      have hc_sn1 : (Nat.choose (s - 1) (n - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n - 1 ≤ s - 1)).ne'
      rw [kthLeastProb_apply, kthLeastProb_apply, show (s - 1) - j = s - j - 1 by omega,
        show (n - 1) - r = n - r - 1 by omega]
      field_simp [hsj_pos.ne', hnr_pos.ne', hs_pos.ne', hc_pos, hc_sn1]
      calc (Nat.choose (j - 1) (r - 1) : ℝ) * (Nat.choose (s - j) (n - r) : ℝ) *
            (s : ℝ) * ((n - r : ℕ) : ℝ) * (Nat.choose (s - 1) (n - 1) : ℝ)
          = (Nat.choose (j - 1) (r - 1) : ℝ) *
              ((Nat.choose (s - j) (n - r) : ℝ) * ((n - r : ℕ) : ℝ)) *
              ((Nat.choose (s - 1) (n - 1) : ℝ) * (s : ℝ)) := by ring
        _ = (Nat.choose (j - 1) (r - 1) : ℝ) *
              ((Nat.choose (s - j - 1) (n - r - 1) : ℝ) * ((s - j : ℕ) : ℝ)) *
              ((Nat.choose s n : ℝ) * (n : ℝ)) := by rw [h1, h2]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      show s - n + r = (s - 1) - (n - 1) + r by omega,
      sum_kthLeastProb_Icc_supp_eq_one hr (by omega : r ≤ n - 1) (by omega : n - 1 ≤ s - 1),
      mul_one]

/-! ## Section 2: Base-Case `k = 1` Entropy Approximation (`entropyOneLeast_err_bound`) -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma quarter_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 :=
    (Real.exp_le_exp.mpr half_le_log_two).trans_eq (Real.exp_log zero_lt_two)
  have h1 : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hsq : Real.exp 1 ≤ 4 := by rw [h1]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg]
  linarith [inv_anti₀ (Real.exp_pos 1) hsq]

private lemma eight_thirds_le_exp_one : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  exact h

private lemma exp_neg_one_le_three_eighths : Real.exp (-1) ≤ 3 / 8 := by
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith [eight_thirds_le_exp_one])

private lemma log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  have h1 : (8 / 3 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) eight_thirds_le_exp_one 3
  have h2 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  norm_num at h1
  have hlog := Real.log_lt_log (by positivity) (by linarith : (16 : ℝ) < Real.exp 3)
  rw [Real.log_exp, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  linarith

private lemma negMulLog_le_exp_neg_one {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ Real.exp (-1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.negMulLog_zero, (Real.exp_pos (-1 : ℝ)).le]
  · have h := Real.self_sub_one_le_mul_log (div_nonneg hx (Real.exp_pos (-1 : ℝ)).le)
    rw [Real.log_div hx_pos.ne' (Real.exp_pos (-1 : ℝ)).ne', Real.log_exp] at h
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-1 : ℝ)).le
    field_simp [(Real.exp_pos (-1 : ℝ)).ne'] at hm
    rw [Real.negMulLog_def]
    linarith

private lemma monotoneOn_negMulLog_unit :
    MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn
    (by rw [interior_Icc]; exact Real.differentiableOn_negMulLog.mono fun _ hx ↦ hx.1.ne')
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [Real.deriv_negMulLog hx.1.ne']
  have hlog := Real.log_le_log hx.1 hx.2.le
  rw [Real.log_exp] at hlog
  linarith

private lemma sum_Ico_mul_half_pow_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ t ∈ Finset.Ico 2 N, (t : ℝ) * (1 / 2 : ℝ) ^ t ≤ 3 / 2 := by
  let g : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) * (1 / 2 : ℝ) ^ (t - 1)
  have htele : ∀ t ∈ Finset.Ico 2 N, (t : ℝ) * (1 / 2 : ℝ) ^ t = g t - g (t + 1) := fun t ht ↦ by
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have hpow : (1 / 2 : ℝ) ^ (t - 1) = 2 * (1 / 2 : ℝ) ^ (t + 1 - 1) := by
      rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ]; ring
    dsimp only [g]; rw [hpow]; push_cast; ring
  rw [Finset.sum_congr rfl htele, sum_Ico_sub_tele g hN]
  have hg2 : g 2 = 3 / 2 := by dsimp only [g]; norm_num
  have hgN : 0 ≤ g N := by dsimp only [g]; positivity
  linarith

private lemma kthLeastProb_one_le_half_pow {m M j : ℕ}
    (hm : 2 ≤ m) (hmM : m ≤ M) (hM2m : M < 2 * m) (hj : 1 ≤ j) :
    kthLeastProb 1 m M j ≤ (1 / 2 : ℝ) ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero]
    have hle := Finset.single_le_sum (f := fun i ↦ kthLeastProb 1 m M i)
      (fun i _ ↦ kthLeastProb_nonneg 1 m M i)
      (Finset.mem_Icc.mpr ⟨le_refl 1, le_trans (by omega : 1 ≤ m) hmM⟩)
    exact hle.trans_eq (sum_kthLeastProb_eq_one (le_refl 1) (by omega) hmM)
  | succ j hj ih =>
    have hstep : kthLeastProb 1 m M (j + 1) ≤ (1 / 2 : ℝ) * kthLeastProb 1 m M j := by
      by_cases hgt : M - j < m
      · rw [kthLeastProb_one, Nat.choose_eq_zero_of_lt (by omega : M - (j + 1) < m - 1),
          Nat.cast_zero, zero_div]
        exact mul_nonneg (by positivity) (kthLeastProb_nonneg 1 m M j)
      · have hmj : m ≤ M - j := Nat.le_of_not_lt hgt
        have habs : (M - j - (m - 1)) * Nat.choose (M - j) (m - 1) =
            (M - j) * Nat.choose (M - j - 1) (m - 1) := by
          have h := choose_succ_absorption (M := M - j - 1) (m := m - 1) (by omega)
          rwa [show M - j - 1 + 1 = M - j by omega] at h
        have hnat : 2 * ((M - j) * Nat.choose (M - j - 1) (m - 1)) ≤
            (M - j) * Nat.choose (M - j) (m - 1) := by
          calc 2 * ((M - j) * Nat.choose (M - j - 1) (m - 1))
              = (2 * (M - j - (m - 1))) * Nat.choose (M - j) (m - 1) := by rw [← habs]; ring
            _ ≤ (M - j) * Nat.choose (M - j) (m - 1) := Nat.mul_le_mul_right _ (by omega)
        have hchoose : 2 * Nat.choose (M - j - 1) (m - 1) ≤ Nat.choose (M - j) (m - 1) := by
          rw [mul_left_comm] at hnat
          exact Nat.le_of_mul_le_mul_left hnat (by omega)
        have hchooseR : 2 * (Nat.choose (M - (j + 1)) (m - 1) : ℝ) ≤
            (Nat.choose (M - j) (m - 1) : ℝ) := by
          rw [show M - (j + 1) = M - j - 1 by omega]; exact_mod_cast hchoose
        have hc_pos : (0 : ℝ) < Nat.choose M m := Nat.cast_pos.mpr (Nat.choose_pos hmM)
        rw [kthLeastProb_one, kthLeastProb_one, ← mul_div_assoc]
        exact (div_le_div_iff_of_pos_right hc_pos).mpr (by linarith)
    calc kthLeastProb 1 m M (j + 1) ≤ (1 / 2 : ℝ) * kthLeastProb 1 m M j := hstep
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / 2 : ℝ) ^ (j + 1 - 1) := by rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']

private lemma entropyOneLeast_small_M_bound {m M : ℕ}
    (hm : 2 ≤ m) (hmM : m ≤ M) (hM2m : M < 2 * m) :
    |entropyKLeast (le_refl 1) (by omega : 1 ≤ m) hmM -
        (Real.log M - Real.log m + ((m : ℝ) - 1) / m)| ≤
      4 * (m : ℝ) / M := by
  have hm1 : 1 ≤ m := by omega
  have hent_eq : entropyKLeast (le_refl 1) hm1 hmM =
      ∑ j ∈ Finset.Icc 1 M, Real.negMulLog (kthLeastProb 1 m M j) := by
    rw [entropyKLeast_eq_one_term (le_refl 1) hm1 hmM, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.negMulLog_def]
  let N := max 2 (M - m + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNM : N ≤ M := max_le (by omega) (by omega)
  have hent_N : entropyKLeast (le_refl 1) hm1 hmM =
      ∑ j ∈ Finset.Icc 1 N, Real.negMulLog (kthLeastProb 1 m M j) := by
    rw [hent_eq]
    have hIcc : Finset.Icc 1 N ⊆ Finset.Icc 1 M := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans hNM⟩
    refine (Finset.sum_subset hIcc fun j hj hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hj hnot
    rw [kthLeastProb_eq_zero_of_gt hm1 hmM (by omega) hj.2, Real.negMulLog_zero]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 2 ∪ Finset.Icc 3 N := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 2) (Finset.Icc 3 N) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hent_split : entropyKLeast (le_refl 1) hm1 hmM =
      (∑ j ∈ Finset.Icc 1 2, Real.negMulLog (kthLeastProb 1 m M j)) +
        ∑ j ∈ Finset.Icc 3 N, Real.negMulLog (kthLeastProb 1 m M j) := by
    rw [hent_N, hsplit, Finset.sum_union hdisj]
  have h12_le : ∑ j ∈ Finset.Icc 1 2, Real.negMulLog (kthLeastProb 1 m M j) ≤
      2 * Real.exp (-1) := by
    calc ∑ j ∈ Finset.Icc 1 2, Real.negMulLog (kthLeastProb 1 m M j)
        ≤ ∑ _ ∈ Finset.Icc 1 2, Real.exp (-1) :=
          Finset.sum_le_sum fun j _ ↦ negMulLog_le_exp_neg_one (kthLeastProb_nonneg 1 m M j)
      _ = 2 * Real.exp (-1) := by simp
  have h3N_le : ∑ j ∈ Finset.Icc 3 N, Real.negMulLog (kthLeastProb 1 m M j) ≤
      (3 / 2 : ℝ) * Real.log 2 := by
    have hterm : ∀ j ∈ Finset.Icc 3 N, Real.negMulLog (kthLeastProb 1 m M j) ≤
        ((j - 1 : ℕ) : ℝ) * Real.log 2 * (1 / 2 : ℝ) ^ (j - 1) := fun j hj ↦ by
      have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
      have hp_le := kthLeastProb_one_le_half_pow hm hmM hM2m (by omega : 1 ≤ j)
      have hpow_le : (1 / 2 : ℝ) ^ (j - 1) ≤ Real.exp (-1) :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 2 ≤ j - 1)).trans
          (by linarith [quarter_le_exp_neg_one])
      have hmono := monotoneOn_negMulLog_unit
        ⟨kthLeastProb_nonneg 1 m M j, hp_le.trans hpow_le⟩ ⟨by positivity, hpow_le⟩ hp_le
      have hval : Real.negMulLog ((1 / 2 : ℝ) ^ (j - 1)) =
          ((j - 1 : ℕ) : ℝ) * Real.log 2 * (1 / 2 : ℝ) ^ (j - 1) := by
        simp only [Real.negMulLog_def, Real.log_pow, one_div, Real.log_inv]; ring
      exact hmono.trans_eq hval
    have hshift : ∑ j ∈ Finset.Icc 3 N, ((j - 1 : ℕ) : ℝ) * Real.log 2 * (1 / 2 : ℝ) ^ (j - 1) =
        Real.log 2 * ∑ t ∈ Finset.Ico 2 N, (t : ℝ) * (1 / 2 : ℝ) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun t ht ↦ ⟨t + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Ico] at ht; omega), by omega⟩)
        (fun _ _ ↦ by ring)
    calc ∑ j ∈ Finset.Icc 3 N, Real.negMulLog (kthLeastProb 1 m M j)
        ≤ Real.log 2 * ∑ t ∈ Finset.Ico 2 N, (t : ℝ) * (1 / 2 : ℝ) ^ t :=
          (Finset.sum_le_sum hterm).trans_eq hshift
      _ ≤ Real.log 2 * (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_Ico_mul_half_pow_le hN2) (Real.log_nonneg one_le_two)
      _ = (3 / 2 : ℝ) * Real.log 2 := by ring
  have hent_le2 : entropyKLeast (le_refl 1) hm1 hmM ≤ 2 := by
    rw [hent_split]; linarith [exp_neg_one_le_three_eighths, log_two_lt_three_quarters]
  have hent_nn : 0 ≤ entropyKLeast (le_refl 1) hm1 hmM := entropyKLeast_nonneg _ _ _
  have hm_pos : (0 : ℝ) < m := by positivity
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlog_bounds : 0 ≤ Real.log M - Real.log m ∧ Real.log M - Real.log m ≤ Real.log 2 := by
    rw [← Real.log_div hM_pos.ne' hm_pos.ne']
    exact ⟨Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hmM)),
      Real.log_le_log (div_pos hM_pos hm_pos)
        ((div_le_iff₀ hm_pos).mpr (by exact_mod_cast (by omega : M ≤ 2 * m)))⟩
  have hfrac_bounds : 0 ≤ ((m : ℝ) - 1) / m ∧ ((m : ℝ) - 1) / m ≤ 1 := by
    have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact ⟨div_nonneg (by linarith) hm_pos.le, (div_le_one hm_pos).mpr (by linarith)⟩
  have htarget_nn : 0 ≤ Real.log M - Real.log m + ((m : ℝ) - 1) / m := by linarith
  have htarget_le2 : Real.log M - Real.log m + ((m : ℝ) - 1) / m ≤ 2 := by
    linarith [log_two_lt_three_quarters]
  have h2le : (2 : ℝ) ≤ 4 * (m : ℝ) / M :=
    (le_div_iff₀ hM_pos).mpr (by exact_mod_cast (by omega : 2 * M ≤ 4 * m))
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans h2le

private lemma prob_one_choose_prod {m M y : ℕ} (hm : 2 ≤ m) (hym : m - 1 ≤ y) (hyM : y < M) :
    (Nat.choose y (m - 1) : ℝ) / (Nat.choose M m : ℝ) =
      ((m : ℝ) / ((M : ℝ) - ((m - 1 : ℕ) : ℝ))) *
        ∏ r ∈ Finset.range (m - 1), (((y : ℝ) - r) / ((M : ℝ) - r)) := by
  have hdesc : ∀ z : ℕ, m - 1 ≤ z →
      (∏ r ∈ Finset.range (m - 1), ((z : ℝ) - r)) = (z.descFactorial (m - 1) : ℝ) := by
    intro z hz
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun r hr ↦ by
      rw [Nat.cast_sub (by rw [Finset.mem_range] at hr; omega)]
  have hy_df : (∏ r ∈ Finset.range (m - 1), ((y : ℝ) - r)) =
      (((m - 1).factorial * Nat.choose y (m - 1) : ℕ) : ℝ) := by
    rw [hdesc y hym, Nat.descFactorial_eq_factorial_mul_choose]
  have hM_df : (∏ r ∈ Finset.range (m - 1), ((M : ℝ) - r)) * ((M : ℝ) - ((m - 1 : ℕ) : ℝ)) =
      ((m.factorial * Nat.choose M m : ℕ) : ℝ) := by
    rw [← Nat.cast_sub (by omega : m - 1 ≤ M), hdesc M (by omega), ← Nat.cast_mul, mul_comm,
      ← Nat.descFactorial_succ, show m - 1 + 1 = m by omega,
      Nat.descFactorial_eq_factorial_mul_choose]
  have hfac_m : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  have hden_ne : (M : ℝ) - ((m - 1 : ℕ) : ℝ) ≠ 0 := by
    have : ((m - 1 : ℕ) : ℝ) < M := by exact_mod_cast (by omega : m - 1 < M)
    linarith
  have hprod_ne : (∏ r ∈ Finset.range (m - 1), ((M : ℝ) - r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ by
      have : (r : ℝ) < M := by exact_mod_cast (by rw [Finset.mem_range] at hr; omega)
      linarith
  have hc_ne : (Nat.choose M m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m ≤ M)).ne'
  have hfac_ne : ((m - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  have h_eq : (Nat.choose y (m - 1) : ℝ) * ((M : ℝ) - ((m - 1 : ℕ) : ℝ)) *
        (∏ r ∈ Finset.range (m - 1), ((M : ℝ) - r)) =
      (m : ℝ) * (∏ r ∈ Finset.range (m - 1), ((y : ℝ) - r)) * (Nat.choose M m : ℝ) := by
    refine mul_right_cancel₀ hfac_ne ?_
    calc (Nat.choose y (m - 1) : ℝ) * ((M : ℝ) - ((m - 1 : ℕ) : ℝ)) *
          (∏ r ∈ Finset.range (m - 1), ((M : ℝ) - r)) * ((m - 1).factorial : ℝ)
        = (((m - 1).factorial * Nat.choose y (m - 1) : ℕ) : ℝ) *
            ((∏ r ∈ Finset.range (m - 1), ((M : ℝ) - r)) *
              ((M : ℝ) - ((m - 1 : ℕ) : ℝ))) := by push_cast; ring
      _ = (∏ r ∈ Finset.range (m - 1), ((y : ℝ) - r)) *
            ((m : ℝ) * ((m - 1).factorial : ℝ) * (Nat.choose M m : ℝ)) := by
          rw [← hy_df, hM_df, Nat.cast_mul, hfac_m]
      _ = _ := by ring
  rw [Finset.prod_div_distrib]
  field_simp [hden_ne, hprod_ne, hc_ne]
  rw [h_eq]; ring

private lemma neg_log_prob_one_decomp {m M y : ℕ} (hm : 2 ≤ m) (hym : m - 1 ≤ y) (hyM : y < M) :
    - Real.log ((Nat.choose y (m - 1) : ℝ) / (Nat.choose M m : ℝ)) =
      (Real.log M - Real.log m) + Real.log (1 - ((m - 1 : ℕ) : ℝ) / M) +
        ((m - 1 : ℕ) : ℝ) * (Real.log M - Real.log y) +
        ∑ r ∈ Finset.range (m - 1), Real.log ((1 - (r : ℝ) / M) / (1 - (r : ℝ) / y)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h1mM_pos : 0 < 1 - ((m - 1 : ℕ) : ℝ) / M :=
    sub_pos.mpr ((div_lt_one hM_pos).mpr (by exact_mod_cast (by omega : m - 1 < M)))
  have hm_div_eq : (m : ℝ) / ((M : ℝ) - ((m - 1 : ℕ) : ℝ)) =
      ((m : ℝ) / M) / (1 - ((m - 1 : ℕ) : ℝ) / M) := by field_simp [hM_pos.ne']
  have hprod_pos : ∀ r ∈ Finset.range (m - 1), 0 < ((y : ℝ) - r) / ((M : ℝ) - r) := fun r hr ↦ by
    have hr_lt : r < m - 1 := Finset.mem_range.mp hr
    have hry : (r : ℝ) < y := by exact_mod_cast (by omega : r < y)
    have hrM : (r : ℝ) < M := by exact_mod_cast (by omega : r < M)
    exact div_pos (by linarith) (by linarith)
  have hlog_term : ∀ r ∈ Finset.range (m - 1), Real.log (((y : ℝ) - r) / ((M : ℝ) - r)) =
      (Real.log y - Real.log M) -
        Real.log ((1 - (r : ℝ) / M) / (1 - (r : ℝ) / y)) := fun r hr ↦ by
    have hr_lt : r < m - 1 := Finset.mem_range.mp hr
    have h1y_pos : 0 < 1 - (r : ℝ) / y :=
      sub_pos.mpr ((div_lt_one hy_pos).mpr (by exact_mod_cast (by omega : r < y)))
    have h1M_pos : 0 < 1 - (r : ℝ) / M :=
      sub_pos.mpr ((div_lt_one hM_pos).mpr (by exact_mod_cast (by omega : r < M)))
    have hterm_eq : ((y : ℝ) - r) / ((M : ℝ) - r) =
        ((y : ℝ) / M) * ((1 - (r : ℝ) / y) / (1 - (r : ℝ) / M)) := by
      field_simp [hy_pos.ne', hM_pos.ne', h1y_pos.ne', h1M_pos.ne']
    rw [hterm_eq, Real.log_mul (div_pos hy_pos hM_pos).ne' (div_pos h1y_pos h1M_pos).ne',
      Real.log_div hy_pos.ne' hM_pos.ne', Real.log_div h1y_pos.ne' h1M_pos.ne',
      Real.log_div h1M_pos.ne' h1y_pos.ne']
    ring
  rw [prob_one_choose_prod hm hym hyM, hm_div_eq,
    Real.log_mul (div_pos (div_pos hm_pos hM_pos) h1mM_pos).ne' (Finset.prod_pos hprod_pos).ne',
    Real.log_div (div_pos hm_pos hM_pos).ne' h1mM_pos.ne', Real.log_div hm_pos.ne' hM_pos.ne',
    Real.log_prod (fun r hr ↦ (hprod_pos r hr).ne'), Finset.sum_congr rfl hlog_term,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma entropyOneLeast_large_M_bound {m M : ℕ} (hm : 2 ≤ m) (h2mM : 2 * m ≤ M) :
    |entropyKLeast (le_refl 1) (by omega : 1 ≤ m) (by omega : m ≤ M) -
        (Real.log M - Real.log m + ((m : ℝ) - 1) / m)| ≤
      4 * (m : ℝ) / M := by
  have hm1 : 1 ≤ m := by omega
  have hmM : m ≤ M := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hc_pos : (0 : ℝ) < Nat.choose M m := Nat.cast_pos.mpr (Nat.choose_pos hmM)
  let q : ℕ → ℝ := fun y ↦ (Nat.choose y (m - 1) : ℝ) / (Nat.choose M m : ℝ)
  have hq_nn : ∀ y, 0 ≤ q y := fun y ↦ by dsimp only [q]; positivity
  have hq_sum : ∑ y ∈ Finset.Ico (m - 1) M, q y = 1 := by
    have hreidx : ∑ y ∈ Finset.Ico (m - 1) M, q y =
        ∑ j ∈ Finset.Icc 1 (M - m + 1), kthLeastProb 1 m M j := by
      refine (Finset.sum_bij (fun j _ ↦ M - j)
        (fun j hj ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun y hy ↦ ⟨M - y, Finset.mem_Icc.mpr (by rw [Finset.mem_Ico] at hy; omega),
          by rw [Finset.mem_Ico] at hy; omega⟩)
        (fun j _ ↦ by dsimp only [q]; exact kthLeastProb_one m M j)).symm
    rw [hreidx, sum_kthLeastProb_Icc_supp_eq_one (le_refl 1) hm1 hmM]
  have hent_reidx : entropyKLeast (le_refl 1) hm1 hmM =
      ∑ y ∈ Finset.Ico (m - 1) M, q y * (- Real.log (q y)) := by
    rw [entropyKLeast_eq_one_term (le_refl 1) hm1 hmM]
    have hIcc : Finset.Icc 1 (M - m + 1) ⊆ Finset.Icc 1 M := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj ⊢; omega
    have hsplit : ∑ j ∈ Finset.Icc 1 M, kthLeastProb 1 m M j *
          Real.log (kthLeastProb 1 m M j * condSubsetProb 1 j) =
        ∑ j ∈ Finset.Icc 1 (M - m + 1),
          kthLeastProb 1 m M j * Real.log (kthLeastProb 1 m M j) := by
      rw [← Finset.sum_subset hIcc fun j hj hnot ↦ by
        rw [Finset.mem_Icc] at hj hnot
        rw [kthLeastProb_eq_zero_of_gt hm1 hmM (by omega) hj.2, zero_mul]]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hsplit, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ M - j)
      (fun j hj ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun y hy ↦ ⟨M - y, Finset.mem_Icc.mpr (by rw [Finset.mem_Ico] at hy; omega),
        by rw [Finset.mem_Ico] at hy; omega⟩)
      (fun j _ ↦ by dsimp only [q]; rw [← kthLeastProb_one m M j]; ring)
  have hent_decomp : entropyKLeast (le_refl 1) hm1 hmM =
      (Real.log M - Real.log m) + Real.log (1 - ((m - 1 : ℕ) : ℝ) / M) +
        ((m - 1 : ℕ) : ℝ) * ∑ y ∈ Finset.Ico (m - 1) M, q y * (Real.log M - Real.log y) +
        ∑ y ∈ Finset.Ico (m - 1) M, q y *
          ∑ r ∈ Finset.range (m - 1), Real.log ((1 - (r : ℝ) / M) / (1 - (r : ℝ) / y)) := by
    have hterm : ∀ y ∈ Finset.Ico (m - 1) M,
        q y * (- Real.log (q y)) =
          q y * ((Real.log M - Real.log m) + Real.log (1 - ((m - 1 : ℕ) : ℝ) / M)) +
          ((m - 1 : ℕ) : ℝ) * (q y * (Real.log M - Real.log y)) +
          q y * ∑ r ∈ Finset.range (m - 1),
            Real.log ((1 - (r : ℝ) / M) / (1 - (r : ℝ) / y)) := fun y hy ↦ by
      have hyB := Finset.mem_Ico.mp hy
      dsimp only [q]
      rw [neg_log_prob_one_decomp hm hyB.1 hyB.2]
      ring
    rw [hent_reidx, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hq_sum, one_mul, ← Finset.mul_sum]
  let a := Real.log (1 - ((m - 1 : ℕ) : ℝ) / M)
  let b := ((m - 1 : ℕ) : ℝ) * ∑ y ∈ Finset.Ico (m - 1) M, q y * (Real.log M - Real.log y) -
    ((m : ℝ) - 1) / m
  let c := ∑ y ∈ Finset.Ico (m - 1) M, q y *
    ∑ r ∈ Finset.range (m - 1), Real.log ((1 - (r : ℝ) / M) / (1 - (r : ℝ) / y))
  have hdiff_eq : entropyKLeast (le_refl 1) hm1 hmM -
      (Real.log M - Real.log m + ((m : ℝ) - 1) / m) = a + b + c := by
    dsimp only [a, b, c]; rw [hent_decomp]; ring
  have ha_bounds : - (2 * (m : ℝ) / M) ≤ a ∧ a ≤ 0 := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - ((m - 1 : ℕ) : ℝ) / M := by
      rw [le_sub_comm]; refine (div_le_iff₀ hM_pos).mpr ?_
      have : (2 : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : 2 * (m - 1) ≤ M)
      linarith
    have hle1 : 1 - ((m - 1 : ℕ) : ℝ) / M ≤ 1 := sub_le_self _ (by positivity)
    have hpos : 0 < 1 - ((m - 1 : ℕ) : ℝ) / M := by linarith
    have hinv_le : (1 - ((m - 1 : ℕ) : ℝ) / M)⁻¹ ≤ 2 :=
      inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have ha_lo := Real.one_sub_inv_le_log_of_pos hpos
    have hden2 : (M : ℝ) - ((m - 1 : ℕ) : ℝ) ≠ 0 := by
      have : ((m - 1 : ℕ) : ℝ) < M := by exact_mod_cast (by omega : m - 1 < M)
      linarith
    have hnum : 1 - (1 - ((m - 1 : ℕ) : ℝ) / M)⁻¹ =
        - (((m - 1 : ℕ) : ℝ) / M) * (1 - ((m - 1 : ℕ) : ℝ) / M)⁻¹ := by
      field_simp [hpos.ne', hM_pos.ne', hden2]; ring
    have hmul : (((m - 1 : ℕ) : ℝ) / M) * (1 - ((m - 1 : ℕ) : ℝ) / M)⁻¹ ≤
        (((m - 1 : ℕ) : ℝ) / M) * 2 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hm1_div : 2 * ((m - 1 : ℕ) : ℝ) / M ≤ 2 * (m : ℝ) / M :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2 * (m - 1) ≤ 2 * m)) hM_pos.le
    exact ⟨by dsimp only [a]; linarith [show 2 * ((m - 1 : ℕ) : ℝ) / M =
        (((m - 1 : ℕ) : ℝ) / M) * 2 by ring], Real.log_nonpos hpos.le hle1⟩
  have hb_bounds : 0 ≤ b ∧ b ≤ (m : ℝ) / M := by
    have hharm_exp : ∑ y ∈ Finset.Ico (m - 1) M, q y * (harmonicNum M - harmonicNum y) =
        (m : ℝ)⁻¹ := by
      have h1 : ∑ y ∈ Finset.Ico (m - 1) M, q y * harmonicNum y = harmonicNum M - (m : ℝ)⁻¹ := by
        have hre : ∑ y ∈ Finset.Ico (m - 1) M, q y * harmonicNum y = (Nat.choose M m : ℝ)⁻¹ *
            ∑ y ∈ Finset.Ico (m - 1) M, (Nat.choose y (m - 1) : ℝ) * harmonicNum y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [q]; ring
        rw [hre, sum_choose_mul_harmonic hm1 hmM]; field_simp [hc_pos.ne']
      calc ∑ y ∈ Finset.Ico (m - 1) M, q y * (harmonicNum M - harmonicNum y)
          = (∑ y ∈ Finset.Ico (m - 1) M, q y) * harmonicNum M -
              ∑ y ∈ Finset.Ico (m - 1) M, q y * harmonicNum y := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 1 * harmonicNum M - (harmonicNum M - (m : ℝ)⁻¹) := by rw [hq_sum, h1]
        _ = (m : ℝ)⁻¹ := by ring
    have hlog_ant : ∀ y ∈ Finset.Ico (m - 1) M,
        0 ≤ (Real.log M - Real.log y) - (harmonicNum M - harmonicNum y) ∧
          (Real.log M - Real.log y) - (harmonicNum M - harmonicNum y) ≤ (y : ℝ)⁻¹ := by
      intro y hy
      have hyB := Finset.mem_Ico.mp hy
      have hant := harmonic_sub_log_antitone_inv (by omega : 1 ≤ y) hyB.2.le
      have heq : (Real.log M - Real.log y) - (harmonicNum M - harmonicNum y) =
          (harmonicNum y - Real.log y) - (harmonicNum M - Real.log M) := by ring
      rw [heq]; exact hant
    have hsum_lo : (m : ℝ)⁻¹ ≤ ∑ y ∈ Finset.Ico (m - 1) M, q y * (Real.log M - Real.log y) := by
      rw [← hharm_exp]
      exact Finset.sum_le_sum fun y hy ↦
        mul_le_mul_of_nonneg_left (by linarith [(hlog_ant y hy).1]) (hq_nn y)
    have hsum_hi : ∑ y ∈ Finset.Ico (m - 1) M, q y * (Real.log M - Real.log y) - (m : ℝ)⁻¹ ≤
        ∑ y ∈ Finset.Ico (m - 1) M, q y * (y : ℝ)⁻¹ := by
      rw [← hharm_exp, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun y hy ↦ by
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hlog_ant y hy).2 (hq_nn y)
    have hinv_exp : ((m - 1 : ℕ) : ℝ) * ∑ y ∈ Finset.Ico (m - 1) M, q y * (y : ℝ)⁻¹ =
        (m : ℝ) / M := by
      have hre : ∑ y ∈ Finset.Ico (m - 1) M, q y * (y : ℝ)⁻¹ = (Nat.choose M m : ℝ)⁻¹ *
          ∑ y ∈ Finset.Ico (m - 1) M, (Nat.choose y (m - 1) : ℝ) * (y : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [q]; ring
      rw [hre, sum_choose_mul_inv hm hmM]
      have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
      have habs : (Nat.choose (M - 1) (m - 1) : ℝ) * (M : ℝ) = (Nat.choose M m : ℝ) * m := by
        have hN := choose_mul_succ_eq (M - 1) (m - 1) (by omega)
        rw [show M - 1 + 1 = M by omega, show m - 1 + 1 = m by omega] at hN
        exact_mod_cast (by linarith [hN] :
          Nat.choose (M - 1) (m - 1) * M = Nat.choose M m * m)
      field_simp [hm1_ne, hc_pos.ne', hM_pos.ne']; linarith [habs]
    have hm1_cast : ((m - 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ = ((m : ℝ) - 1) / m := by
      rw [Nat.cast_sub hm1, Nat.cast_one, div_eq_mul_inv]
    have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    exact ⟨by dsimp only [b]; rw [← hm1_cast]
              linarith [mul_le_mul_of_nonneg_left hsum_lo hm1_nn],
      by dsimp only [b]; rw [← hm1_cast, ← hinv_exp]
         linarith [mul_le_mul_of_nonneg_left hsum_hi hm1_nn]⟩
  have hc_bounds : 0 ≤ c ∧ c ≤ 2 * (m : ℝ) / M := by
    have hinner : ∀ y ∈ Finset.Ico (m - 1) M,
        0 ≤ (∑ r ∈ Finset.range (m - 1), Real.log ((1 - (r : ℝ) / M) / (1 - (r : ℝ) / y))) ∧
        (∑ r ∈ Finset.range (m - 1), Real.log ((1 - (r : ℝ) / M) / (1 - (r : ℝ) / y))) ≤
          ((m - 1 : ℕ) : ℝ) * (m : ℝ) / M * (((M : ℝ) - y) / ((y : ℝ) - ((m - 2 : ℕ) : ℝ))) := by
      intro y hy
      have hyB := Finset.mem_Ico.mp hy
      have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
      refine ⟨Finset.sum_nonneg fun r hr ↦ ?_, ?_⟩
      · have hr_lt : r < m - 1 := Finset.mem_range.mp hr
        have h1y_pos : 0 < 1 - (r : ℝ) / y :=
          sub_pos.mpr ((div_lt_one hy_pos).mpr (by exact_mod_cast (by omega : r < y)))
        have hdiv : (r : ℝ) / M ≤ (r : ℝ) / y :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg r) hy_pos (by exact_mod_cast hyB.2.le)
        exact Real.log_nonneg ((one_le_div h1y_pos).mpr (by linarith))
      · calc ∑ r ∈ Finset.range (m - 1), Real.log ((1 - (r : ℝ) / M) / (1 - (r : ℝ) / y))
            ≤ ∑ _ ∈ Finset.range (m - 1),
                (m : ℝ) / M * (((M : ℝ) - y) / ((y : ℝ) - ((m - 2 : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr_lt : r < m - 1 := Finset.mem_range.mp hr
              have h1y_pos : 0 < 1 - (r : ℝ) / y :=
                sub_pos.mpr ((div_lt_one hy_pos).mpr (by exact_mod_cast (by omega : r < y)))
              have h1M_pos : 0 < 1 - (r : ℝ) / M :=
                sub_pos.mpr ((div_lt_one hM_pos).mpr (by exact_mod_cast (by omega : r < M)))
              have hlog := Real.log_le_sub_one_of_pos (div_pos h1M_pos h1y_pos)
              have hsub : (1 - (r : ℝ) / M) / (1 - (r : ℝ) / y) - 1 =
                  ((r : ℝ) / M) * (((M : ℝ) - y) / ((y : ℝ) - r)) := by
                have hyr : (y : ℝ) - r ≠ 0 := by
                  have : (r : ℝ) < y := by exact_mod_cast (by omega : r < y)
                  linarith
                field_simp [hM_pos.ne', hy_pos.ne', h1y_pos.ne', hyr]; ring
              have hden_pos : 0 < (y : ℝ) - ((m - 2 : ℕ) : ℝ) := by
                have : ((m - 2 : ℕ) : ℝ) < y := by exact_mod_cast (by omega : m - 2 < y)
                linarith
              have hden_le : (y : ℝ) - ((m - 2 : ℕ) : ℝ) ≤ (y : ℝ) - r := by
                have : (r : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ m - 2)
                linarith
              have hMy_nn : 0 ≤ (M : ℝ) - y := by
                have : (y : ℝ) ≤ M := by exact_mod_cast hyB.2.le
                linarith
              have hdiv1 := div_le_div_of_nonneg_left hMy_nn hden_pos hden_le
              have hdiv2 : (r : ℝ) / M ≤ (m : ℝ) / M :=
                div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r ≤ m)) hM_pos.le
              rw [hsub] at hlog
              exact hlog.trans (mul_le_mul hdiv2 hdiv1 (div_nonneg hMy_nn (by linarith))
                (by positivity))
          _ = ((m - 1 : ℕ) : ℝ) * (m : ℝ) / M *
                (((M : ℝ) - y) / ((y : ℝ) - ((m - 2 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hc_lo : 0 ≤ c := Finset.sum_nonneg fun y hy ↦ mul_nonneg (hq_nn y) (hinner y hy).1
    have h1 : c ≤ ((m - 1 : ℕ) : ℝ) * (m : ℝ) / M * (Nat.choose M m : ℝ)⁻¹ *
        ∑ y ∈ Finset.Ico (m - 1) M, (Nat.choose y (m - 1) : ℝ) *
          (((M : ℝ) - y) / ((y : ℝ) - ((m - 2 : ℕ) : ℝ))) := by
      calc c ≤ ∑ y ∈ Finset.Ico (m - 1) M, q y * (((m - 1 : ℕ) : ℝ) * (m : ℝ) / M *
              (((M : ℝ) - y) / ((y : ℝ) - ((m - 2 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hinner y hy).2 (hq_nn y)
        _ = _ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [q]; ring
    have hratio : (Nat.choose (M + 1) m : ℝ) / (Nat.choose M m : ℝ) ≤ 2 := by
      have habs : ((M + 1 - m : ℕ) : ℝ) * (Nat.choose (M + 1) m : ℝ) =
          ((M + 1 : ℕ) : ℝ) * (Nat.choose M m : ℝ) := by exact_mod_cast choose_succ_absorption hmM
      have hden_pos : (0 : ℝ) < ((M + 1 - m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < M + 1 - m)
      have hle2 : ((M + 1 : ℕ) : ℝ) ≤ 2 * ((M + 1 - m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M + 1 ≤ 2 * (M + 1 - m))
      have hmul : ((M + 1 - m : ℕ) : ℝ) * (Nat.choose (M + 1) m : ℝ) ≤
          ((M + 1 - m : ℕ) : ℝ) * (2 * (Nat.choose M m : ℝ)) := by nlinarith
      exact (div_le_iff₀ hc_pos).mpr (by linarith [le_of_mul_le_mul_left hmul hden_pos])
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
    have hc_hi : c ≤ 2 * (m : ℝ) / M := calc
      c ≤ ((m - 1 : ℕ) : ℝ) * (m : ℝ) / M * (Nat.choose M m : ℝ)⁻¹ *
            (((m - 1 : ℕ) : ℝ)⁻¹ * (Nat.choose (M + 1) m : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left (sum_choose_mul_sub_div hm hmM) (by positivity))
      _ = ((m : ℝ) / M) * ((Nat.choose (M + 1) m : ℝ) / (Nat.choose M m : ℝ)) := by
          field_simp [hm1_ne, hM_pos.ne', hc_pos.ne']
      _ ≤ ((m : ℝ) / M) * 2 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 2 * (m : ℝ) / M := by ring
    exact ⟨hc_lo, hc_hi⟩
  rw [hdiff_eq]
  have hnn : (0 : ℝ) ≤ (m : ℝ) / M := by positivity
  exact abs_le.mpr ⟨by linarith [show 4 * (m : ℝ) / M = 4 * ((m : ℝ) / M) by ring,
      show 2 * (m : ℝ) / M = 2 * ((m : ℝ) / M) by ring],
    by linarith [show 4 * (m : ℝ) / M = 4 * ((m : ℝ) / M) by ring,
      show 2 * (m : ℝ) / M = 2 * ((m : ℝ) / M) by ring]⟩

/-- Base-case (`k = 1`) non-asymptotic entropy approximation bound
(`entropyOneLeast_err_bound`): for all `1 ≤ m ≤ M`,
`|H_{1|m}(M) - (ln M - ln m + (m - 1)/m)| ≤ 4 * m / M`. -/
theorem entropyOneLeast_err_bound {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    |entropyKLeast (le_refl 1) hm hmM - (Real.log M - Real.log m + ((m : ℝ) - 1) / m)| ≤
      4 * (m : ℝ) / M := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [entropyKLeast_one_one hmM]
    simp only [Nat.cast_one, Real.log_one, sub_zero, sub_self, zero_div, add_zero, abs_zero]
    positivity
  · by_cases hM2m : M < 2 * m
    · exact entropyOneLeast_small_M_bound hm2 hmM hM2m
    · exact entropyOneLeast_large_M_bound hm2 (Nat.le_of_not_lt hM2m)

/-! ## Section 3: Main Entropy Approximation Theorems (`hkn_thm`, `hkn_err_thm`) -/

private lemma log_succ_sub_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log ((n : ℝ) + 1) - Real.log n ∧
      Real.log ((n : ℝ) + 1) - Real.log n ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
  refine ⟨Real.log_nonneg ((one_le_div hn_pos).mpr (by linarith)), ?_⟩
  have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
  have h2 : ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']; ring
  linarith

private lemma abs_log_succ_sub_inv_le {n : ℕ} (hn : 1 ≤ n) :
    |Real.log ((n : ℝ) + 1) - Real.log n - (n : ℝ)⁻¹| ≤ (n : ℝ)⁻¹ := by
  have h := log_succ_sub_bounds hn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_log_succ_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |Real.log ((n : ℝ) + 1) - Real.log n| ≤ (n : ℝ)⁻¹ := by
  have h := log_succ_sub_bounds hn
  rw [abs_of_nonneg h.1]
  exact h.2

/-- Base-case (`k = 1`) comparison against the `ln s - ln (n + 1) + 1` target: for all
`1 ≤ n ≤ s`, `|H_{1|n}(s) - (ln s - ln (n + 1) + 1)| ≤ 4 * n / s + n⁻¹`. -/
theorem entropyOneLeast_sub_target_bound {n s : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) :
    |entropyKLeast (le_refl 1) hn hns - (Real.log s - Real.log ((n : ℝ) + 1) + 1)| ≤
      4 * (n : ℝ) / s + (n : ℝ)⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have heq : entropyKLeast (le_refl 1) hn hns - (Real.log s - Real.log ((n : ℝ) + 1) + 1) =
      (entropyKLeast (le_refl 1) hn hns - (Real.log s - Real.log n + ((n : ℝ) - 1) / n)) +
        (Real.log ((n : ℝ) + 1) - Real.log n - (n : ℝ)⁻¹) := by
    field_simp [hn_ne]; ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (entropyOneLeast_err_bound hn hns)
    (abs_log_succ_sub_inv_le hn))

private lemma chain_step_err_bound {r n s : ℕ} (hr : 1 ≤ r) (hrn : r < n) (hns : n ≤ s) :
    |(∑ j ∈ Finset.Icc r (s - n + r),
        if h : 1 ≤ n - r ∧ n - r ≤ s - j then
          kthLeastProb r n s j * entropyKLeast (le_refl 1) h.1 h.2 else 0) -
        (Real.log s - Real.log ((n : ℝ) + 1) + 1)| ≤
      4 * (n : ℝ) / s + (n : ℝ) / ((s : ℝ) * ((n - r : ℕ) : ℝ)) +
        ((n - r : ℕ) : ℝ)⁻¹ + (n : ℝ)⁻¹ := by
  have hnr_pos : 1 ≤ n - r := by omega
  have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - r ≠ 0)
  have hsupp := sum_kthLeastProb_Icc_supp_eq_one hr hrn.le hns
  let err : ℕ → ℝ := fun j ↦
    if h : 1 ≤ n - r ∧ n - r ≤ s - j then
      entropyKLeast (le_refl 1) h.1 h.2 - (Real.log ((s - j : ℕ) : ℝ) -
        Real.log ((n - r : ℕ) : ℝ) + (((n - r : ℕ) : ℝ) - 1) / ((n - r : ℕ) : ℝ))
    else 0
  have hdite : (∑ j ∈ Finset.Icc r (s - n + r),
        if h : 1 ≤ n - r ∧ n - r ≤ s - j then
          kthLeastProb r n s j * entropyKLeast (le_refl 1) h.1 h.2 else 0) =
      ∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * ((Real.log ((s - j : ℕ) : ℝ) -
        Real.log ((n - r : ℕ) : ℝ) + (((n - r : ℕ) : ℝ) - 1) / ((n - r : ℕ) : ℝ)) + err j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcond : 1 ≤ n - r ∧ n - r ≤ s - j := ⟨hnr_pos, by have := Finset.mem_Icc.mp hj; omega⟩
    dsimp only [err]; rw [dite_eq_left hcond, dite_eq_left hcond]; ring
  have herr_bound : ∀ j ∈ Finset.Icc r (s - n + r),
      |err j| ≤ 4 * ((n - r : ℕ) : ℝ) / ((s - j : ℕ) : ℝ) := fun j hj ↦ by
    have hcond : 1 ≤ n - r ∧ n - r ≤ s - j := ⟨hnr_pos, by have := Finset.mem_Icc.mp hj; omega⟩
    dsimp only [err]; rw [dite_eq_left hcond]
    exact entropyOneLeast_err_bound hcond.1 hcond.2
  have hexp := expectation_kthLeast_harmonic_rem hr hrn hns
  have hlog_sub : (∑ j ∈ Finset.Icc r (s - n + r),
        kthLeastProb r n s j * Real.log ((s - j : ℕ) : ℝ)) =
      Real.log s + harmonicNum (n - r) - harmonicNum n +
        ∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j *
          ((harmonicNum s - Real.log s) -
            (harmonicNum (s - j) - Real.log ((s - j : ℕ) : ℝ))) := by
    have hterm : ∀ j ∈ Finset.Icc r (s - n + r),
        kthLeastProb r n s j * Real.log ((s - j : ℕ) : ℝ) =
          kthLeastProb r n s j * harmonicNum (s - j) -
            kthLeastProb r n s j * (harmonicNum s - Real.log s) +
            kthLeastProb r n s j * ((harmonicNum s - Real.log s) -
              (harmonicNum (s - j) - Real.log ((s - j : ℕ) : ℝ))) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hexp.1, ← Finset.sum_mul, hsupp, one_mul]; ring
  have hmain_eq : (∑ j ∈ Finset.Icc r (s - n + r),
        if h : 1 ≤ n - r ∧ n - r ≤ s - j then
          kthLeastProb r n s j * entropyKLeast (le_refl 1) h.1 h.2 else 0) -
        (Real.log s - Real.log ((n : ℝ) + 1) + 1) =
      (∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * err j) +
        (∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j *
          ((harmonicNum s - Real.log s) -
            (harmonicNum (s - j) - Real.log ((s - j : ℕ) : ℝ)))) +
        ((harmonicNum (n - r) - Real.log ((n - r : ℕ) : ℝ)) -
          (harmonicNum n - Real.log n) - ((n - r : ℕ) : ℝ)⁻¹) +
        (Real.log ((n : ℝ) + 1) - Real.log n) := by
    have hsplit : ∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j *
          ((Real.log ((s - j : ℕ) : ℝ) - Real.log ((n - r : ℕ) : ℝ) +
            (((n - r : ℕ) : ℝ) - 1) / ((n - r : ℕ) : ℝ)) + err j) =
        (∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * Real.log ((s - j : ℕ) : ℝ)) +
          (∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j) *
            (- Real.log ((n - r : ℕ) : ℝ) + (((n - r : ℕ) : ℝ) - 1) / ((n - r : ℕ) : ℝ)) +
          ∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * err j := by
      have hterm : ∀ j ∈ Finset.Icc r (s - n + r),
          kthLeastProb r n s j * ((Real.log ((s - j : ℕ) : ℝ) - Real.log ((n - r : ℕ) : ℝ) +
              (((n - r : ℕ) : ℝ) - 1) / ((n - r : ℕ) : ℝ)) + err j) =
            kthLeastProb r n s j * Real.log ((s - j : ℕ) : ℝ) + kthLeastProb r n s j *
              (- Real.log ((n - r : ℕ) : ℝ) + (((n - r : ℕ) : ℝ) - 1) / ((n - r : ℕ) : ℝ)) +
            kthLeastProb r n s j * err j := fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul]
    rw [hdite, hsplit, hsupp, one_mul, hlog_sub]; field_simp [hnr_ne]; ring
  have h1 : |∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * err j| ≤ 4 * (n : ℝ) / s := by
    calc |∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * err j|
        ≤ ∑ j ∈ Finset.Icc r (s - n + r), |kthLeastProb r n s j * err j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc r (s - n + r),
            kthLeastProb r n s j * (4 * ((n - r : ℕ) : ℝ) / ((s - j : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [abs_mul, abs_of_nonneg (kthLeastProb_nonneg r n s j)]
            exact mul_le_mul_of_nonneg_left (herr_bound j hj) (kthLeastProb_nonneg r n s j)
      _ = 4 * ((n - r : ℕ) : ℝ) *
            ∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * ((s - j : ℕ) : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 4 * (n : ℝ) / s := by rw [hexp.2]; field_simp [hnr_ne]
  have h2 : |∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j *
        ((harmonicNum s - Real.log s) -
          (harmonicNum (s - j) - Real.log ((s - j : ℕ) : ℝ)))| ≤
      (n : ℝ) / ((s : ℝ) * ((n - r : ℕ) : ℝ)) := by
    calc |∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j *
            ((harmonicNum s - Real.log s) -
              (harmonicNum (s - j) - Real.log ((s - j : ℕ) : ℝ)))|
        ≤ ∑ j ∈ Finset.Icc r (s - n + r), |kthLeastProb r n s j *
            ((harmonicNum s - Real.log s) -
              (harmonicNum (s - j) - Real.log ((s - j : ℕ) : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc r (s - n + r), kthLeastProb r n s j * ((s - j : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjB := Finset.mem_Icc.mp hj
          have hant := harmonic_sub_log_antitone_inv (by omega : 1 ≤ s - j) (by omega : s - j ≤ s)
          rw [abs_mul, abs_of_nonneg (kthLeastProb_nonneg r n s j)]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
            (kthLeastProb_nonneg r n s j)
      _ = (n : ℝ) / ((s : ℝ) * ((n - r : ℕ) : ℝ)) := hexp.2
  have h3 : |(harmonicNum (n - r) - Real.log ((n - r : ℕ) : ℝ)) -
        (harmonicNum n - Real.log n) - ((n - r : ℕ) : ℝ)⁻¹| ≤ ((n - r : ℕ) : ℝ)⁻¹ := by
    have hant := harmonic_sub_log_antitone_inv hnr_pos (by omega : n - r ≤ n)
    have hnn : (0 : ℝ) ≤ ((n - r : ℕ) : ℝ)⁻¹ := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : |Real.log ((n : ℝ) + 1) - Real.log n| ≤ (n : ℝ)⁻¹ :=
    abs_log_succ_sub_le (by omega : 1 ≤ n)
  rw [hmain_eq]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans
    ?_
  linarith [h1, h2, h3, h4]

private lemma sum_Ico_sub_inv_le_harmonic {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∑ r ∈ Finset.Ico 1 k, ((n - r : ℕ) : ℝ)⁻¹ ≤ harmonicNum (k - 1) := by
  have hle : ∑ r ∈ Finset.Ico 1 k, ((n - r : ℕ) : ℝ)⁻¹ ≤
      ∑ r ∈ Finset.Ico 1 k, ((k - r : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrB := Finset.mem_Ico.mp hr
    exact inv_anti₀ (by exact_mod_cast (by omega : 0 < k - r))
      (by exact_mod_cast (by omega : k - r ≤ n - r))
  have hbij : ∑ r ∈ Finset.Ico 1 k, ((k - r : ℕ) : ℝ)⁻¹ = harmonicNum (k - 1) := by
    rw [harmonicNum_apply]
    exact Finset.sum_bij (fun r _ ↦ k - r)
      (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Ico] at hr; omega))
      (fun r₁ hr₁ r₂ hr₂ hEq ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
      (fun u hu ↦ ⟨k - u, Finset.mem_Ico.mpr (by rw [Finset.mem_Icc] at hu; omega),
        by rw [Finset.mem_Icc] at hu; omega⟩) (fun _ _ ↦ rfl)
  exact hle.trans_eq hbij

private lemma harmonicNum_le_nat (m : ℕ) : harmonicNum m ≤ m := by
  rw [harmonicNum_apply]
  calc ∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹
      ≤ ∑ _ ∈ Finset.Icc 1 m, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦
        inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
    _ = m := by simp

/-- Sharp non-asymptotic per-hash-code entropy approximation bound (`hkn_thm`, `hkn_err_thm`)
for `2 ≤ k ≤ n ≤ s`:
`|H_{K|N}/k - (ln s - ln (n + 1) + 1)| ≤ 5 * n / s + (ln k + 2) / k`. -/
theorem entropyKLeast_div_sub_approx_le_sharp {s n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    |entropyKLeast (by omega : 1 ≤ k) hkn hns / k -
        (Real.log s - Real.log ((n : ℝ) + 1) + 1)| ≤
      5 * (n : ℝ) / s + (Real.log k + 2) / k := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let T := Real.log s - Real.log ((n : ℝ) + 1) + 1
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  have hdecomp : entropyKLeast hk1 hkn hns - (k : ℝ) * T =
      (entropyKLeast (le_refl 1) (le_trans hk1 hkn) hns - T) +
        ∑ r ∈ Finset.Ico 1 k, ((∑ j ∈ Finset.Icc r (s - n + r),
          if h : 1 ≤ n - r ∧ n - r ≤ s - j then
            kthLeastProb r n s j * entropyKLeast (le_refl 1) h.1 h.2 else 0) - T) := by
    rw [entropyKLeast_eq_sum_chain hk1 hkn hns, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, hk_sub]; ring
  have hstep : ∀ r ∈ Finset.Ico 1 k,
      |(∑ j ∈ Finset.Icc r (s - n + r), if h : 1 ≤ n - r ∧ n - r ≤ s - j then
          kthLeastProb r n s j * entropyKLeast (le_refl 1) h.1 h.2 else 0) - T| ≤
        4 * (n : ℝ) / s + ((n : ℝ) / s) * ((n - r : ℕ) : ℝ)⁻¹ +
          ((n - r : ℕ) : ℝ)⁻¹ + (n : ℝ)⁻¹ := fun r hr ↦ by
    have hrB := Finset.mem_Ico.mp hr
    have hcb := chain_step_err_bound hrB.1 (lt_of_lt_of_le hrB.2 hkn) hns
    have heq : (n : ℝ) / ((s : ℝ) * ((n - r : ℕ) : ℝ)) =
        ((n : ℝ) / s) * ((n - r : ℕ) : ℝ)⁻¹ := by ring
    linarith
  have hsum_step : |∑ r ∈ Finset.Ico 1 k, ((∑ j ∈ Finset.Icc r (s - n + r),
        if h : 1 ≤ n - r ∧ n - r ≤ s - j then
          kthLeastProb r n s j * entropyKLeast (le_refl 1) h.1 h.2 else 0) - T)| ≤
      4 * ((k - 1 : ℕ) : ℝ) * ((n : ℝ) / s) +
        ((n : ℝ) / s) * (∑ r ∈ Finset.Ico 1 k, ((n - r : ℕ) : ℝ)⁻¹) +
        (∑ r ∈ Finset.Ico 1 k, ((n - r : ℕ) : ℝ)⁻¹) + ((k - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
    calc |∑ r ∈ Finset.Ico 1 k, _|
        ≤ ∑ r ∈ Finset.Ico 1 k, |_ - T| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.Ico 1 k, (4 * (n : ℝ) / s + ((n : ℝ) / s) * ((n - r : ℕ) : ℝ)⁻¹ +
            ((n - r : ℕ) : ℝ)⁻¹ + (n : ℝ)⁻¹) := Finset.sum_le_sum hstep
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            ← Finset.mul_sum]; ring
  have hharm := sum_Ico_sub_inv_le_harmonic hk hkn
  have hharm_le_k : harmonicNum (k - 1) ≤ k :=
    (harmonicNum_le_nat (k - 1)).trans (by exact_mod_cast (by omega : k - 1 ≤ k))
  have hharm_le_log : harmonicNum (k - 1) ≤ Real.log k + 1 := by
    have h1 := harmonicNum_le_log_add_one (by omega : 1 ≤ k - 1)
    have h2 : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log k :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k - 1))
        (by exact_mod_cast (by omega : k - 1 ≤ k))
    linarith
  have hkn_div : (k : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hn_pos]; exact_mod_cast hkn
  have hmul_harm : ((n : ℝ) / s) * (∑ r ∈ Finset.Ico 1 k, ((n - r : ℕ) : ℝ)⁻¹) ≤
      ((n : ℝ) / s) * k := mul_le_mul_of_nonneg_left (hharm.trans hharm_le_k) (by positivity)
  have htri := (abs_add_le _ _).trans (add_le_add
    (entropyOneLeast_sub_target_bound (le_trans hk1 hkn) hns) hsum_step)
  rw [← hdecomp] at htri
  have htot : |entropyKLeast hk1 hkn hns - (k : ℝ) * T| ≤
      5 * (k : ℝ) * ((n : ℝ) / s) + Real.log k + 2 := by
    have h1 : 4 * (n : ℝ) / s + 4 * ((k - 1 : ℕ) : ℝ) * ((n : ℝ) / s) =
        4 * (k : ℝ) * ((n : ℝ) / s) := by rw [hk_sub]; ring
    have h2 : (n : ℝ)⁻¹ + ((k - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ = (k : ℝ) * (n : ℝ)⁻¹ := by
      rw [hk_sub]; ring
    linarith
  have hdiv_eq : entropyKLeast hk1 hkn hns / k - T =
      (entropyKLeast hk1 hkn hns - (k : ℝ) * T) / k := by field_simp [hk_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
  calc |entropyKLeast hk1 hkn hns - (k : ℝ) * T|
      ≤ 5 * (k : ℝ) * ((n : ℝ) / s) + Real.log k + 2 := htot
    _ = (5 * (n : ℝ) / s + (Real.log k + 2) / k) * k := by field_simp [hk_pos.ne']; ring

/-- Non-asymptotic per-hash-code entropy approximation bound in nats (`hkn_thm`, `hkn_err_thm`)
for all `2 ≤ k ≤ n ≤ s`:
`|H_{K|N}/k - (ln s - ln (n + 1) + 1)| ≤ 20 * max (n * ln n / s) (ln k / k)`. -/
theorem entropyKLeast_div_sub_approx_le {s n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    |entropyKLeast (by omega : 1 ≤ k) hkn hns / k -
        (Real.log s - Real.log ((n : ℝ) + 1) + 1)| ≤
      20 * max ((n : ℝ) * Real.log n / s) (Real.log k / k) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log k :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hk))
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n)))
  have h1 : 5 * (n : ℝ) / s ≤ 10 * ((n : ℝ) * Real.log n / s) := by
    have hmul : (n : ℝ) ≤ 2 * ((n : ℝ) * Real.log n) := by nlinarith
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : 5 * (n : ℝ) ≤ 10 * ((n : ℝ) * Real.log n)) hs_pos.le
    linarith [show (10 * ((n : ℝ) * Real.log n)) / s = 10 * ((n : ℝ) * Real.log n / s) by ring]
  have h2 : (Real.log k + 2) / k ≤ 5 * (Real.log k / k) := by
    have hdiv := div_le_div_of_nonneg_right (by linarith : Real.log k + 2 ≤ 5 * Real.log k)
      hk_pos.le
    linarith [show (5 * Real.log k) / k = 5 * (Real.log k / k) by ring]
  have hmax1 := le_max_left ((n : ℝ) * Real.log n / s) (Real.log k / k)
  have hmax2 := le_max_right ((n : ℝ) * Real.log n / s) (Real.log k / k)
  have hmax_nn : 0 ≤ max ((n : ℝ) * Real.log n / s) (Real.log k / k) :=
    le_trans (div_nonneg (by linarith) hk_pos.le) hmax2
  have hsharp := entropyKLeast_div_sub_approx_le_sharp hk hkn hns
  linarith

/-- Non-asymptotic per-hash-code entropy approximation bound in bits (`hkn_thm`, `hkn_err_thm`)
for all `2 ≤ k ≤ n ≤ s`:
`|H_{K|N,bits}/k - (ln s - ln (n + 1) + 1) / ln 2| ≤`
`(20 / ln 2) * max (n * ln n / s) (ln k / k)`. -/
theorem entropyKLeastBits_div_sub_approx_le {s n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    |entropyKLeastBits (by omega : 1 ≤ k) hkn hns / k -
        (Real.log s - Real.log ((n : ℝ) + 1) + 1) / Real.log 2| ≤
      (20 / Real.log 2) * max ((n : ℝ) * Real.log n / s) (Real.log k / k) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [entropyKLeastBits_eq_div_log_two]
  have heq : entropyKLeast (by omega : 1 ≤ k) hkn hns / Real.log 2 / k -
        (Real.log s - Real.log ((n : ℝ) + 1) + 1) / Real.log 2 =
      (entropyKLeast (by omega : 1 ≤ k) hkn hns / k -
        (Real.log s - Real.log ((n : ℝ) + 1) + 1)) / Real.log 2 := by ring
  rw [heq, abs_div, abs_of_pos hlog2_pos]
  calc |entropyKLeast (by omega : 1 ≤ k) hkn hns / k -
          (Real.log s - Real.log ((n : ℝ) + 1) + 1)| / Real.log 2
      ≤ (20 * max ((n : ℝ) * Real.log n / s) (Real.log k / k)) / Real.log 2 :=
        div_le_div_of_nonneg_right (entropyKLeast_div_sub_approx_le hk hkn hns) hlog2_pos.le
    _ = (20 / Real.log 2) * max ((n : ℝ) * Real.log n / s) (Real.log k / k) := by ring

/-- Existential constant formulation of Theorem `hkn_err_thm` in bits per hash code. -/
theorem hkn_err_exists_bits :
    ∃ C > (0 : ℝ), ∀ (k n s : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hns : n ≤ s),
      |entropyKLeastBits (by omega : 1 ≤ k) hkn hns / k -
          (Real.log s - Real.log ((n : ℝ) + 1) + 1) / Real.log 2| ≤
        C * max ((n : ℝ) * Real.log n / s) (Real.log k / k) :=
  ⟨20 / Real.log 2, div_pos (by norm_num) (Real.log_pos one_lt_two),
    fun _ _ _ hk hkn hns ↦ entropyKLeastBits_div_sub_approx_le hk hkn hns⟩

/-- Joint asymptotic `O(max(n ln n / s, ln k / k))` error bound in nats per hash code
(`hkn_err_thm`). -/
theorem entropyKLeast_error_isBigO_atTop :
    (fun p : ℕ × ℕ × ℕ ↦
        if h : 2 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 then
          entropyKLeast (by omega : 1 ≤ p.1) h.2.1 h.2.2 / p.1 -
            (Real.log p.2.2 - Real.log ((p.2.1 : ℝ) + 1) + 1)
        else 0) =O[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ ↦
        max ((p.2.1 : ℝ) * Real.log p.2.1 / p.2.2) (Real.log p.1 / p.1)) := by
  refine Asymptotics.IsBigO.of_bound 20 ?_
  rw [Filter.eventually_atTop]
  refine ⟨(2, 2, 2), fun p hp ↦ ?_⟩
  have hk2 : 2 ≤ p.1 := hp.1
  have hmax_nn : 0 ≤ max ((p.2.1 : ℝ) * Real.log p.2.1 / p.2.2) (Real.log p.1 / p.1) :=
    le_max_of_le_right (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.1)))
      (Nat.cast_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hmax_nn]
  split_ifs with h
  · exact entropyKLeast_div_sub_approx_le h.1 h.2.1 h.2.2
  · rw [abs_zero]; positivity

/-- Joint asymptotic `O(max(n ln n / s, ln k / k))` error bound in bits per hash code
(`hkn_err_thm`). -/
theorem entropyKLeastBits_error_isBigO_atTop :
    (fun p : ℕ × ℕ × ℕ ↦
        if h : 2 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 then
          entropyKLeastBits (by omega : 1 ≤ p.1) h.2.1 h.2.2 / p.1 -
            (Real.log p.2.2 - Real.log ((p.2.1 : ℝ) + 1) + 1) / Real.log 2
        else 0) =O[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ ↦
        max ((p.2.1 : ℝ) * Real.log p.2.1 / p.2.2) (Real.log p.1 / p.1)) := by
  refine Asymptotics.IsBigO.of_bound (20 / Real.log 2) ?_
  rw [Filter.eventually_atTop]
  refine ⟨(2, 2, 2), fun p hp ↦ ?_⟩
  have hk2 : 2 ≤ p.1 := hp.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmax_nn : 0 ≤ max ((p.2.1 : ℝ) * Real.log p.2.1 / p.2.2) (Real.log p.1 / p.1) :=
    le_max_of_le_right (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.1)))
      (Nat.cast_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hmax_nn]
  split_ifs with h
  · exact entropyKLeastBits_div_sub_approx_le h.1 h.2.1 h.2.2
  · rw [abs_zero]; positivity

/-! ## Section 4: Shannon Source Coding Lower Bounds and Non-Vacuity Witnesses -/

/-- Exact Shannon source coding converse for uniquely decodable binary codes over
`subsetKLeastPMF`: `H_{K|N,bits} ≤ E[|c(B)|]`. -/
theorem entropyKLeastBits_le_expectedCodeLength_uniquelyDecodable {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) {c : NSubset s k → List Bool}
    (hc : InformationTheory.IsUniquelyDecodableCode c) :
    entropyKLeastBits hk hkn hns ≤
      InformationTheory.expectedCodeLength (subsetKLeastPMF hk hkn hns)
        (fun B ↦ (c B).length) := by
  rw [entropyKLeastBits_def]
  have hA : 2 ≤ Fintype.card Bool := by decide
  simpa using hc.pmfEntropyBase_le_expectedCodeLength hA (subsetKLeastPMF hk hkn hns)

/-- Exact Shannon source coding converse for prefix-free binary codes over
`subsetKLeastPMF`: `H_{K|N,bits} ≤ E[|c(B)|]`. -/
theorem entropyKLeastBits_le_expectedCodeLength_prefixFree {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) {c : NSubset s k → List Bool}
    (hc : InformationTheory.IsPrefixFreeCode c) :
    entropyKLeastBits hk hkn hns ≤
      InformationTheory.expectedCodeLength (subsetKLeastPMF hk hkn hns)
        (fun B ↦ (c B).length) := by
  rw [entropyKLeastBits_def]
  have hA : 2 ≤ Fintype.card Bool := by decide
  simpa using hc.pmfEntropyBase_le_expectedCodeLength hA (subsetKLeastPMF hk hkn hns)

/-- Asymptotic-regime Shannon source coding lower bound (`hkn_thm` + Shannon converse):
for any uniquely decodable binary code `c : NSubset s k → List Bool` (`2 ≤ k ≤ n ≤ s`),
the expected bits per hash code satisfies
`(ln s - ln (n + 1) + 1) / ln 2 - (20 / ln 2) * max (n ln n / s) (ln k / k) ≤ E[|c(B)|] / k`. -/
theorem shannon_lower_bound_uniquelyDecodable {s n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) {c : NSubset s k → List Bool}
    (hc : InformationTheory.IsUniquelyDecodableCode c) :
    (Real.log s - Real.log ((n : ℝ) + 1) + 1) / Real.log 2 -
        (20 / Real.log 2) * max ((n : ℝ) * Real.log n / s) (Real.log k / k) ≤
      InformationTheory.expectedCodeLength (subsetKLeastPMF (by omega : 1 ≤ k) hkn hns)
          (fun B ↦ (c B).length) / k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hdiv : entropyKLeastBits (by omega : 1 ≤ k) hkn hns / k ≤
      InformationTheory.expectedCodeLength (subsetKLeastPMF (by omega : 1 ≤ k) hkn hns)
        (fun B ↦ (c B).length) / k :=
    div_le_div_of_nonneg_right
      (entropyKLeastBits_le_expectedCodeLength_uniquelyDecodable _ hkn hns hc) hk_pos.le
  have herr := (abs_le.mp (entropyKLeastBits_div_sub_approx_le hk hkn hns)).1
  linarith

/-- Prefix-free specialization of `shannon_lower_bound_uniquelyDecodable`. -/
theorem shannon_lower_bound_prefixFree {s n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) {c : NSubset s k → List Bool}
    (hc : InformationTheory.IsPrefixFreeCode c) :
    (Real.log s - Real.log ((n : ℝ) + 1) + 1) / Real.log 2 -
        (20 / Real.log 2) * max ((n : ℝ) * Real.log n / s) (Real.log k / k) ≤
      InformationTheory.expectedCodeLength (subsetKLeastPMF (by omega : 1 ≤ k) hkn hns)
          (fun B ↦ (c B).length) / k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hdiv : entropyKLeastBits (by omega : 1 ≤ k) hkn hns / k ≤
      InformationTheory.expectedCodeLength (subsetKLeastPMF (by omega : 1 ≤ k) hkn hns)
        (fun B ↦ (c B).length) / k :=
    div_le_div_of_nonneg_right
      (entropyKLeastBits_le_expectedCodeLength_prefixFree _ hkn hns hc) hk_pos.le
  have herr := (abs_le.mp (entropyKLeastBits_div_sub_approx_le hk hkn hns)).1
  linarith

/-- Compression savings limit relative to fixed `log₂ s`-bit uncompressed hash codes:
no uniquely decodable binary code `c : NSubset s k → List Bool` (`2 ≤ k ≤ n ≤ s`) can save more
than `(ln (n + 1) - 1) / ln 2 + (20 / ln 2) * max (n ln n / s) (ln k / k)` bits per hash code. -/
theorem compression_savings_le_uniquelyDecodable {s n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) {c : NSubset s k → List Bool}
    (hc : InformationTheory.IsUniquelyDecodableCode c) :
    Real.log s / Real.log 2 -
        InformationTheory.expectedCodeLength (subsetKLeastPMF (by omega : 1 ≤ k) hkn hns)
          (fun B ↦ (c B).length) / k ≤
      (Real.log ((n : ℝ) + 1) - 1) / Real.log 2 +
        (20 / Real.log 2) * max ((n : ℝ) * Real.log n / s) (Real.log k / k) := by
  have hlo := shannon_lower_bound_uniquelyDecodable hk hkn hns hc
  have heq : Real.log s / Real.log 2 -
        (Real.log s - Real.log ((n : ℝ) + 1) + 1) / Real.log 2 =
      (Real.log ((n : ℝ) + 1) - 1) / Real.log 2 := by ring
  linarith

/-- Concrete non-vacuity witness at DataSketches-scale parameters `k = 2 ^ 12`, `n = 2 ^ 20`,
`s = 2 ^ 63`: all hypotheses hold simultaneously, the non-asymptotic approximation error in nats
and bits is `< 1 / 10`, and the per-hash-code entropies are strictly positive (`> 20` nats). -/
theorem subsetAsymptotics_nonvacuity :
    let k := 2 ^ 12
    let n := 2 ^ 20
    let s := 2 ^ 63
    ∃ (hk : 2 ≤ k) (hkn : k ≤ n) (hns : n ≤ s),
      Nonempty (NSubset s k) ∧
      20 * max ((n : ℝ) * Real.log n / s) (Real.log k / k) < 1 / 10 ∧
      (20 / Real.log 2) * max ((n : ℝ) * Real.log n / s) (Real.log k / k) < 1 / 10 ∧
      20 < entropyKLeast (Nat.le_of_succ_le hk) hkn hns / k ∧
      0 < entropyKLeastBits (Nat.le_of_succ_le hk) hkn hns / k := by
  have hk : 2 ≤ 2 ^ 12 := by decide
  have hk1 : 1 ≤ 2 ^ 12 := by omega
  have hkn : 2 ^ 12 ≤ 2 ^ 20 := by decide
  have hns : 2 ^ 20 ≤ 2 ^ 63 := by decide
  have hlog2_ge := half_le_log_two
  have hlog2_lt := log_two_lt_three_quarters
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog_pow : ∀ m : ℕ, Real.log ((2 ^ m : ℕ) : ℝ) = m * Real.log 2 := fun m ↦ by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog_s : Real.log ((2 ^ 63 : ℕ) : ℝ) = 63 * Real.log 2 := by simpa using hlog_pow 63
  have hlog_n : Real.log ((2 ^ 20 : ℕ) : ℝ) = 20 * Real.log 2 := by simpa using hlog_pow 20
  have hlog_k : Real.log ((2 ^ 12 : ℕ) : ℝ) = 12 * Real.log 2 := by simpa using hlog_pow 12
  have hlog_n1 : Real.log (((2 ^ 20 : ℕ) : ℝ) + 1) ≤ 21 * Real.log 2 := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ 20 : ℕ) : ℝ) + 1)
      (by norm_num : ((2 ^ 20 : ℕ) : ℝ) + 1 ≤ ((2 ^ 21 : ℕ) : ℝ))
    have h2 : Real.log ((2 ^ 21 : ℕ) : ℝ) = 21 * Real.log 2 := by simpa using hlog_pow 21
    linarith
  have hterm1 : ((2 ^ 20 : ℕ) : ℝ) * Real.log ((2 ^ 20 : ℕ) : ℝ) / ((2 ^ 63 : ℕ) : ℝ) <
      1 / 1000 := by rw [hlog_n]; norm_num; linarith
  have hterm2 : Real.log ((2 ^ 12 : ℕ) : ℝ) / ((2 ^ 12 : ℕ) : ℝ) < 1 / 400 := by
    rw [hlog_k]; norm_num; linarith
  let M : ℝ := max
    (((2 ^ 20 : ℕ) : ℝ) * Real.log ((2 ^ 20 : ℕ) : ℝ) / ((2 ^ 63 : ℕ) : ℝ))
    (Real.log ((2 ^ 12 : ℕ) : ℝ) / ((2 ^ 12 : ℕ) : ℝ))
  have hmax : M < 1 / 400 := max_lt (hterm1.trans (by norm_num)) hterm2
  have hmax_nn : 0 ≤ M :=
    le_max_of_le_right (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  have hdiv_le : (20 : ℝ) / Real.log 2 ≤ 40 := (div_le_iff₀ hlog2_pos).mpr (by linarith)
  have herr : -(20 * M) ≤ entropyKLeast hk1 hkn hns / ((2 ^ 12 : ℕ) : ℝ) -
      (63 * Real.log 2 - Real.log (((2 ^ 20 : ℕ) : ℝ) + 1) + 1) := by
    have h := (abs_le.mp (entropyKLeast_div_sub_approx_le hk hkn hns)).1
    rwa [hlog_s] at h
  have hM_lt : 20 * M < 1 / 20 := by linarith only [hmax]
  have hsub_ge : (22 : ℝ) ≤ 63 * Real.log 2 - Real.log (((2 ^ 20 : ℕ) : ℝ) + 1) + 1 := by
    linarith only [hlog2_ge, hlog_n1]
  have h1 : (22 : ℝ) - 1 / 20 <
      (63 * Real.log 2 - Real.log (((2 ^ 20 : ℕ) : ℝ) + 1) + 1) - 20 * M := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_lt_add_of_le_of_lt hsub_ge (neg_lt_neg hM_lt)
  have h2 : (63 * Real.log 2 - Real.log (((2 ^ 20 : ℕ) : ℝ) + 1) + 1) - 20 * M ≤
      entropyKLeast hk1 hkn hns / ((2 ^ 12 : ℕ) : ℝ) := by linarith only [herr]
  have hent_gt : 20 < entropyKLeast hk1 hkn hns / ((2 ^ 12 : ℕ) : ℝ) :=
    (by norm_num : (20 : ℝ) < 22 - 1 / 20).trans (h1.trans_le h2)
  have hbits_gt : 0 < entropyKLeastBits hk1 hkn hns / ((2 ^ 12 : ℕ) : ℝ) := by
    rw [entropyKLeastBits_eq_div_log_two, div_right_comm]
    exact div_pos (by linarith only [hent_gt]) hlog2_pos
  refine ⟨hk, hkn, hns, nonempty_NSubset (by omega : 2 ^ 12 ≤ 2 ^ 63),
    (show 20 * M < 1 / 10 by linarith only [hM_lt]),
    (mul_le_mul_of_nonneg_right hdiv_le hmax_nn).trans_lt (by linarith only [hmax]),
    hent_gt, hbits_gt⟩

end Papers.arxiv_2409_02852
